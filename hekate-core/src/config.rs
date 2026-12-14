// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
// SPDX-License-Identifier: AGPL-3.0-only

use core::fmt;
use hekate_crypto::merkle::MerkleArity;

use crate::errors;

/// Production soundness floor, per Fiat-Shamir round: a proof
/// is as strong as its weakest round (round-by-round soundness).
pub const MIN_PRODUCTION_BITS: usize = 128;

/// Most row variables one table may carry. The verifier
/// rejects a proof that claims a taller table.
pub const MAX_TABLE_VARS: usize = 32;

/// Largest `fold_arity_log`: bounds the leaf width and the
/// verifier's interpolation for a bundle-supplied config.
pub const MAX_FOLD_ARITY_LOG: usize = 4;

/// Outer row-code rate `1/2^OUTER_RATE_LOG2`.
/// Below 2 the quadratic test has no soundness.
pub const OUTER_RATE_LOG2: u32 = 4;

/// Precision of `log2_ratio_fixed`:
/// 32 holds the truncation error below
/// `num_queries · 2⁻³²`, under one bit.
pub(crate) const LOG2_FRAC_BITS: u32 = 32;

/// The multiplicity `m` of the Guruswami-Sudan decoder
/// behind the Johnson estimate, which runs at proximity
/// `1 − (1 + 1/(2m))·√ρ`.
const JOHNSON_MULTIPLICITY: u128 = 64;

/// Failures of the `Config` checks and the `CodeRate` decode.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Error {
    /// Estimated security of `round` fell below `min_security_bits`.
    SecurityTooLow {
        round: &'static str,
        estimated_bits: usize,
        min_bits: usize,
    },

    /// No scalar to mask or no claim to bind;
    /// an oracle of length zero proves nothing.
    EmptyOuterStatement,

    /// No column opening;
    /// an unopened oracle proves nothing.
    ZeroOuterQueries,

    /// The outer code outgrew the largest
    /// additive-FFT domain we encode.
    OuterDomainTooLarge { code_len: usize, max_log2: u32 },

    /// `log_inv_rate` decodes to no [`CodeRate`]:
    /// only 1 (rate 1/2), 2 (rate 1/4) and 3 (rate 1/8) do.
    UnsupportedCodeRate { log_inv_rate: u32 },

    /// `fold_arity_log` is 0 or above [`MAX_FOLD_ARITY_LOG`].
    FoldArity { fold_arity_log: usize },

    /// `early_stop_vars + 1 < fold_arity_log`: some
    /// heights then admit no stop with whole rounds.
    EarlyStopBelowArity {
        early_stop_vars: usize,
        fold_arity_log: usize,
    },

    /// The largest polynomial has fewer variables
    /// than one committed round binds.
    PoolBelowArity {
        num_vars: usize,
        fold_arity_log: usize,
    },

    /// The codeword of `num_vars + log_inv_rate` index bits
    /// does not fit a machine word, where shifts would wrap.
    PoolAboveWord {
        num_vars: usize,
        log_inv_rate: usize,
    },

    /// The uniform blocks of polynomial `poly` cannot hold its
    /// noise: its unopened leaves would be fixed by the witness.
    TableBelowNoise {
        poly: usize,
        row_vars: usize,
        noise_cells: usize,
    },

    /// Under zero knowledge a tree of committed polynomials
    /// has leaves of one symbol, outside the hiding bound.
    OneSymbolLeaf,

    /// Four-ary trees under zero knowledge: the outer argument
    /// and the hiding lemmas are argued for binary trees alone.
    FourAryUnderZeroKnowledge,

    /// Fixed tree under zero knowledge: public polynomials beside
    /// hidden ones carry no hiding or outer-row argument.
    FixedTreeUnderZeroKnowledge,
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::SecurityTooLow {
                round,
                estimated_bits,
                min_bits,
            } => write!(
                f,
                "Security too low ({round}): estimated {estimated_bits} bits, \
                 but {min_bits} required",
            ),
            Self::EmptyOuterStatement => {
                write!(f, "outer statement has no masked scalar or no claim")
            }
            Self::ZeroOuterQueries => write!(f, "outer_queries cannot be zero"),
            Self::OuterDomainTooLarge { code_len, max_log2 } => write!(
                f,
                "outer code length {code_len} needs a domain above the 2^{max_log2} cap",
            ),
            Self::UnsupportedCodeRate { log_inv_rate } => {
                write!(
                    f,
                    "code rate 1/2^{log_inv_rate} is not one of 1/2, 1/4, 1/8"
                )
            }
            Self::FoldArity { fold_arity_log } => write!(
                f,
                "fold_arity_log ({fold_arity_log}) must lie in 1..={MAX_FOLD_ARITY_LOG}",
            ),
            Self::EarlyStopBelowArity {
                early_stop_vars,
                fold_arity_log,
            } => write!(
                f,
                "early_stop_vars ({early_stop_vars}) must be at least \
                 fold_arity_log - 1 ({fold_arity_log} - 1)",
            ),
            Self::PoolBelowArity {
                num_vars,
                fold_arity_log,
            } => write!(
                f,
                "largest polynomial has {num_vars} variables, \
                 below one fold round of {fold_arity_log}",
            ),
            Self::PoolAboveWord {
                num_vars,
                log_inv_rate,
            } => write!(
                f,
                "largest polynomial has {num_vars} variables at rate 2^-{log_inv_rate}, \
                 past the {}-bit codeword index",
                usize::BITS,
            ),
            Self::TableBelowNoise {
                poly,
                row_vars,
                noise_cells,
            } => write!(
                f,
                "polynomial {poly}: uniform blocks of 2^{row_vars} rows \
                 cannot hold its {noise_cells} noise cells",
            ),
            Self::OneSymbolLeaf => write!(
                f,
                "zero knowledge needs two or more symbols per leaf of every polynomial \
                 tree: raise fold_arity_log or widen the trace",
            ),
            Self::FourAryUnderZeroKnowledge => write!(
                f,
                "four-ary Merkle trees run in base mode only: \
                 set merkle_arity to Two or zero_knowledge to false",
            ),
            Self::FixedTreeUnderZeroKnowledge => write!(
                f,
                "the fixed tree runs in base mode only: \
                 set fixed_tree or zero_knowledge to false",
            ),
        }
    }
}

/// RS code rate `1/inv_rate` of every fold codeword.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
#[repr(u32)]
pub enum CodeRate {
    Half = 1,
    Quarter = 2,
    Eighth = 3,
}

impl CodeRate {
    pub const fn log_inv_rate(self) -> u32 {
        self as u32
    }

    pub const fn inv_rate(self) -> usize {
        1 << self.log_inv_rate()
    }
}

impl TryFrom<u32> for CodeRate {
    type Error = Error;

    fn try_from(log_inv_rate: u32) -> Result<Self, Error> {
        match log_inv_rate {
            1 => Ok(Self::Half),
            2 => Ok(Self::Quarter),
            3 => Ok(Self::Eighth),
            _ => Err(Error::UnsupportedCodeRate { log_inv_rate }),
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Config {
    /// Code rate of the fold's RS codewords;
    /// [`Config::prod_at`] derives the query count from it.
    pub code_rate: CodeRate,

    /// Number of LDT spot-check queries.
    pub num_queries: usize,

    /// Variables one committed round of the fold binds;
    /// its leaves hold `2^fold_arity_log` symbols.
    pub fold_arity_log: usize,

    /// Bound on the variables of the fold's final layer;
    /// [`crate::fold::FoldLayout`] derives the stop under it.
    pub early_stop_vars: usize,

    /// Children per node of every fold tree;
    /// [`MerkleArity::Four`] runs in base mode only.
    pub merkle_arity: MerkleArity,

    /// Fold layouts and draws whose estimated
    /// bits fall below this are rejected.
    pub min_security_bits: usize,

    /// Column openings of the outer argument.
    pub outer_queries: usize,

    /// Blind units, one-time pad and outer
    /// argument on; `false` proves in the clear.
    pub zero_knowledge: bool,

    /// Commits pinned columns and rank clocks in their own
    /// tree, derived from the program; base mode only.
    pub fixed_tree: bool,
}

impl Default for Config {
    fn default() -> Self {
        Self::prod()
    }
}

impl Config {
    /// Production parameters: 128-bit soundness with the
    /// `MIN_PRODUCTION_BITS` acceptance threshold. The `Default`.
    pub fn prod() -> Self {
        Self::prod_at(CodeRate::Half)
    }

    /// [`Config::prod`] at `code_rate`.
    pub fn prod_at(code_rate: CodeRate) -> Self {
        Self::at_bits(MIN_PRODUCTION_BITS, code_rate)
    }

    /// `bits` of soundness at `code_rate`: the fewest fold
    /// and outer queries whose query terms clear `bits`,
    /// which every draw, layout and hasher is then held to.
    pub fn at_bits(bits: usize, code_rate: CodeRate) -> Self {
        Self {
            code_rate,
            num_queries: fold_floor_queries(bits, code_rate),
            fold_arity_log: 4,
            early_stop_vars: 11,
            merkle_arity: MerkleArity::Two,
            fixed_tree: false,
            min_security_bits: bits,
            outer_queries: outer_floor_queries(bits),
            zero_knowledge: true,
        }
    }

    /// Fast, low-soundness parameters for tests and experiments;
    /// `min_security_bits = 0` accepts weak layouts. Never deploy.
    pub fn dev() -> Self {
        Self {
            num_queries: 4,
            min_security_bits: 0,
            outer_queries: 4,
            zero_knowledge: false,
            ..Self::prod()
        }
    }

    /// Blind columns committed with the whole eval master.
    pub fn blind_units(&self) -> usize {
        usize::from(self.zero_knowledge)
    }

    /// Rejects a fold arity outside `1..=MAX_FOLD_ARITY_LOG`, an early stop
    /// below one fold round, and four-ary or fixed trees under zero knowledge.
    pub fn check_fold(&self) -> errors::Result<()> {
        let arity_log = self.fold_arity_log;

        if !(1..=MAX_FOLD_ARITY_LOG).contains(&arity_log) {
            return Err(Error::FoldArity {
                fold_arity_log: arity_log,
            }
            .into());
        }

        if self.early_stop_vars < arity_log - 1 {
            return Err(Error::EarlyStopBelowArity {
                early_stop_vars: self.early_stop_vars,
                fold_arity_log: arity_log,
            }
            .into());
        }

        if self.zero_knowledge && self.merkle_arity == MerkleArity::Four {
            return Err(Error::FourAryUnderZeroKnowledge.into());
        }

        if self.zero_knowledge && self.fixed_tree {
            return Err(Error::FixedTreeUnderZeroKnowledge.into());
        }

        Ok(())
    }

    /// Rejects a draw whose [`Config::draw_bits`]
    /// fall below `min_security_bits`; 0 waives it.
    pub fn check_draw(
        &self,
        round: &'static str,
        field_bits: usize,
        events: u128,
    ) -> errors::Result<()> {
        if self.min_security_bits == 0 {
            return Ok(());
        }

        let bits = self.draw_bits(field_bits, events);

        if bits < self.min_security_bits {
            return Err(Error::SecurityTooLow {
                round,
                estimated_bits: bits,
                min_bits: self.min_security_bits,
            }
            .into());
        }

        Ok(())
    }

    /// One Fiat-Shamir draw from a `2^field_bits` field that at most
    /// `events` values defeat, in bits: `field_bits − ⌈log₂ events⌉`.
    pub fn draw_bits(&self, field_bits: usize, events: u128) -> usize {
        let log_events = events
            .max(1)
            .checked_next_power_of_two()
            .map_or(u128::BITS, u128::ilog2) as usize;

        field_bits.saturating_sub(log_events)
    }

    /// Rejects a `digest_bytes`-wide hash whose collision resistance,
    /// half its bits, falls below `min_security_bits`; 0 waives it.
    pub fn check_digest(&self, digest_bytes: usize) -> errors::Result<()> {
        let bits = 4 * digest_bytes;

        if self.min_security_bits != 0 && bits < self.min_security_bits {
            return Err(Error::SecurityTooLow {
                round: "digest",
                estimated_bits: bits,
                min_bits: self.min_security_bits,
            }
            .into());
        }

        Ok(())
    }
}

/// `floor(log₂(n / m) · 2^LOG2_FRAC_BITS)` for `n > m >= 1`.
/// The Q60 mantissa keeps the squaring `y² < 2¹²²`, inside `u128`.
pub(crate) const fn log2_ratio_fixed(n: u128, m: u128) -> u128 {
    const S: u32 = 60;

    let mut scaled_m = m;
    let mut int_part: u128 = 0;

    while scaled_m <= n / 2 {
        scaled_m <<= 1;
        int_part += 1;
    }

    // m·2^int_part ∈ (n/2, n],
    // y = n/(m·2^int_part) ∈ [1, 2) in Q_S.
    let mut y = (n << S) / scaled_m;
    let mut frac: u128 = 0;

    let mut i = 0;
    while i < LOG2_FRAC_BITS {
        y = (y * y) >> S;

        if y >= 2u128 << S {
            y >>= 1;
            frac |= 1u128 << (LOG2_FRAC_BITS - 1 - i);
        }

        i += 1;
    }

    (int_part << LOG2_FRAC_BITS) | frac
}

/// Returns the bits `num_queries` queries prove at unique decoding:
/// `⌊t · log₂(2/(1 + ρ))⌋` in integers, as libm `powf`/`log2` are not
/// bit-reproducible and prover and verifier derive one geometry.
pub(crate) const fn unique_query_bits(num_queries: usize, log_inv_rate: usize) -> usize {
    let inv_rate = 1u128 << log_inv_rate;
    let log2_ratio = log2_ratio_fixed(2 * inv_rate, inv_rate + 1);

    ((num_queries as u128 * log2_ratio) >> LOG2_FRAC_BITS) as usize
}

/// Returns the bits `num_queries` queries prove at the
/// Johnson radius: `⌊t · (ω/2 − log₂(1 + 1/(2m)))⌋`.
pub(crate) const fn johnson_query_bits(num_queries: usize, log_inv_rate: usize) -> usize {
    let m = JOHNSON_MULTIPLICITY;
    let gap_upper = log2_ratio_fixed(2 * m + 1, 2 * m) + 1;
    let per_query = ((log_inv_rate as u128) << (LOG2_FRAC_BITS - 1)) - gap_upper;

    ((num_queries as u128 * per_query) >> LOG2_FRAC_BITS) as usize
}

/// Returns the log₂ of the factor the Johnson proximity error
/// puts on `|D|²/|F|`, rounded up: `(m + ½)^7 / (3ρ^{3/2})`
/// (ePrint 2024/1571 Thm 2).
pub(crate) const fn johnson_factor_log2(log_inv_rate: usize) -> usize {
    let two_m_plus_one = 2 * JOHNSON_MULTIPLICITY + 1;
    let upper = log2_ratio_fixed(two_m_plus_one.pow(7), 3 << 7)
        + 1
        + ((3 * log_inv_rate as u128) << (LOG2_FRAC_BITS - 1));

    upper.div_ceil(1 << LOG2_FRAC_BITS) as usize
}

/// Returns the most codewords within the Johnson-radius proximity
/// of any word: `⌈(m + ½)/√ρ⌉` (ePrint 2024/1571 Prop. 1).
pub(crate) const fn johnson_list_bound(log_inv_rate: usize) -> u128 {
    let two_m_plus_one = 2 * JOHNSON_MULTIPLICITY + 1;
    let target = (two_m_plus_one * two_m_plus_one) << log_inv_rate;

    let mut bound = 1;
    while 4 * bound * bound < target {
        bound += 1;
    }

    bound
}

/// Fewest queries whose fold term clears `bits` at `code_rate`.
const fn fold_floor_queries(bits: usize, code_rate: CodeRate) -> usize {
    let log_inv_rate = code_rate.log_inv_rate() as usize;
    let johnson = bits <= MIN_PRODUCTION_BITS;

    let mut queries = 1;
    loop {
        let term = match johnson {
            true => johnson_query_bits(queries, log_inv_rate),
            false => unique_query_bits(queries, log_inv_rate),
        };

        if term >= bits {
            return queries;
        }

        queries += 1;
    }
}

/// Fewest outer queries clearing `bits` (Ligero journal Lemma 4.6).
const fn outer_floor_queries(bits: usize) -> usize {
    let inv_rate = 1u128 << OUTER_RATE_LOG2;
    let per_query = log2_ratio_fixed(2 * inv_rate, inv_rate + 2);

    let mut queries = 1;
    while ((queries as u128 * per_query) >> LOG2_FRAC_BITS) < bits as u128 {
        queries += 1;
    }

    queries
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn default_is_prod() {
        assert_eq!(Config::default().min_security_bits, MIN_PRODUCTION_BITS);
        assert_eq!(Config::default().num_queries, Config::prod().num_queries);
    }

    #[test]
    fn prod_queries_are_fewest_clearing_fold_floor() {
        for (rate, queries) in [
            (CodeRate::Half, 262),
            (CodeRate::Quarter, 130),
            (CodeRate::Eighth, 86),
        ] {
            let t = Config::prod_at(rate).num_queries;
            let log_inv_rate = rate.log_inv_rate() as usize;

            assert_eq!(t, queries);
            assert!(johnson_query_bits(t, log_inv_rate) >= MIN_PRODUCTION_BITS);
            assert!(johnson_query_bits(t - 1, log_inv_rate) < MIN_PRODUCTION_BITS);
        }
    }

    #[test]
    fn at_bits_derives_fold_and_outer_queries() {
        for (bits, half, quarter, eighth, outer) in [
            (100, 205, 102, 68, 121),
            (128, 262, 130, 86, 155),
            (220, 531, 325, 266, 266),
        ] {
            let config = Config::at_bits(bits, CodeRate::Half);

            assert_eq!(config.min_security_bits, bits);
            assert_eq!(config.num_queries, half);
            assert_eq!(config.outer_queries, outer);
            assert_eq!(
                Config::at_bits(bits, CodeRate::Quarter).num_queries,
                quarter
            );
            assert_eq!(Config::at_bits(bits, CodeRate::Eighth).num_queries, eighth);
        }

        assert_eq!(
            Config::prod().outer_queries,
            outer_floor_queries(MIN_PRODUCTION_BITS)
        );
    }

    #[test]
    fn digest_clears_half_its_bits() {
        let prod = Config::prod();
        let wide = Config::at_bits(220, CodeRate::Half);

        assert!(prod.check_digest(32).is_ok());
        assert!(wide.check_digest(64).is_ok());
        assert!(Config::dev().check_digest(16).is_ok());

        assert!(matches!(
            wide.check_digest(32),
            Err(errors::Error::Config(Error::SecurityTooLow {
                round: "digest",
                estimated_bits: 128,
                min_bits: 220,
            }))
        ));
        assert!(prod.check_digest(16).is_err());
    }

    #[test]
    fn unique_query_bits_matches_float_within_one_bit() {
        for rate in [CodeRate::Half, CodeRate::Quarter, CodeRate::Eighth] {
            let inv_rate = rate.inv_rate();
            let per_query = (1.0 + 1.0 / inv_rate as f64) / 2.0;

            for num_queries in (50..=400).step_by(7) {
                let reference = (-per_query.powf(num_queries as f64).log2()).floor();
                let integer = unique_query_bits(num_queries, rate.log_inv_rate() as usize) as f64;

                assert!(
                    (integer - reference).abs() <= 1.0,
                    "rate 1/{inv_rate}, {num_queries} queries: {integer} vs {reference}",
                );
            }
        }
    }

    #[test]
    fn draw_sits_on_production_floor_edge() {
        let prod = Config::prod();
        let edge = 1u128 << (128 - MIN_PRODUCTION_BITS);

        assert_eq!(prod.draw_bits(128, edge), MIN_PRODUCTION_BITS);
        assert_eq!(prod.draw_bits(128, edge + 1), MIN_PRODUCTION_BITS - 1);

        assert!(prod.check_draw("bus draw", 128, edge).is_ok());
        assert!(matches!(
            prod.check_draw("bus draw", 128, edge + 1),
            Err(errors::Error::Config(Error::SecurityTooLow {
                round: "bus draw",
                ..
            }))
        ));
    }

    #[test]
    fn draw_clears_for_one_event_and_dev_configs() {
        let prod = Config::prod();

        assert_eq!(prod.draw_bits(128, 0), 128);
        assert_eq!(prod.draw_bits(128, 1), 128);
        assert!(prod.check_draw("bus draw", 128, 0).is_ok());

        let dev = Config::dev();

        assert_eq!(dev.min_security_bits, 0);
        assert!(dev.check_draw("bus draw", 128, 1 << 60).is_ok());
    }

    #[test]
    fn draw_saturates_past_u128_events() {
        assert_eq!(Config::prod().draw_bits(256, u128::MAX), 128);
    }

    #[test]
    fn bus_weight_past_128_bit_floor_clears_at_256_bits() {
        let prod = Config::prod();
        let weight = 1u128 << 30;

        assert!(prod.check_draw("bus draw", 128, weight).is_err());
        assert!(prod.check_draw("bus draw", 256, weight).is_ok());
    }

    #[test]
    fn code_rate_decode() {
        for rate in [CodeRate::Half, CodeRate::Quarter, CodeRate::Eighth] {
            assert_eq!(CodeRate::try_from(rate.log_inv_rate()), Ok(rate));
        }

        for log_inv_rate in [0, 4, u32::MAX] {
            assert_eq!(
                CodeRate::try_from(log_inv_rate),
                Err(Error::UnsupportedCodeRate { log_inv_rate })
            );
        }
    }

    #[test]
    fn johnson_query_bits_matches_float_within_one_bit() {
        let gap = (1.0 + 1.0 / (2 * JOHNSON_MULTIPLICITY) as f64).log2();
        for rate in [CodeRate::Half, CodeRate::Quarter, CodeRate::Eighth] {
            let log_inv_rate = rate.log_inv_rate() as usize;
            let per_query = log_inv_rate as f64 / 2.0 - gap;

            for num_queries in (50..=400).step_by(7) {
                let reference = (num_queries as f64 * per_query).floor();
                let integer = johnson_query_bits(num_queries, log_inv_rate) as f64;

                assert!(
                    (integer - reference).abs() <= 1.0,
                    "rate 1/{}, {num_queries} queries: {integer} vs {reference}",
                    rate.inv_rate(),
                );
            }
        }
    }

    #[test]
    fn johnson_factor_and_list_bound_round_up() {
        let half_m = JOHNSON_MULTIPLICITY as f64 + 0.5;
        for log_inv_rate in [1, 2, 3] {
            let rho = 0.5f64.powi(log_inv_rate as i32);
            let factor = (half_m.powi(7) / (3.0 * rho.powf(1.5))).log2().ceil();
            let list = (half_m / rho.sqrt()).ceil();

            assert_eq!(johnson_factor_log2(log_inv_rate), factor as usize);
            assert_eq!(johnson_list_bound(log_inv_rate), list as u128);
        }
    }

    #[test]
    fn johnson_list_bound_covers_counting_bound() {
        let m = JOHNSON_MULTIPLICITY as f64;
        for log_inv_rate in [1, 2, 3] {
            let rho = 0.5f64.powi(log_inv_rate as i32);
            let alpha = (1.0 + 1.0 / (2.0 * m)) * rho.sqrt();
            let counting = (alpha - rho) / (alpha * alpha - rho);

            assert!(
                counting < johnson_list_bound(log_inv_rate) as f64,
                "rate 1/{}: {counting}",
                1 << log_inv_rate
            );
        }
    }

    #[test]
    fn johnson_binding_error_edges() {
        let polys = 64.0f64;
        let m = JOHNSON_MULTIPLICITY as f64;
        let floor = 2f64.powi(-(MIN_PRODUCTION_BITS as i32));

        // Largest pool whose summed fold and query terms clear the floor;
        // 86 queries leave rate 1/8 the least room under 2^-128.
        for (rate, edge) in [
            (CodeRate::Half, 36),
            (CodeRate::Quarter, 36),
            (CodeRate::Eighth, 32),
        ] {
            let log_inv_rate = rate.log_inv_rate() as usize;
            let omega = log_inv_rate as f64;
            let queries = Config::prod_at(rate).num_queries as f64;

            let kappa = (m + 0.5).powi(7) * 2f64.powf(1.5 * omega) / 3.0;
            let nu = johnson_list_bound(log_inv_rate) as f64;
            let per_query = (1.0 + 1.0 / (2.0 * m)) * 2f64.powf(-omega / 2.0);

            let error = |vars: f64| {
                let domain = 2f64.powf(vars + omega);
                let degrees = (polys + 1.0) * kappa * domain * domain
                    + nu * (2.0 * polys - 1.0 + vars)
                    + 2.0 * vars * nu;

                degrees * 2f64.powi(-256) + per_query.powf(queries)
            };

            for vars in 1..=edge {
                assert!(
                    error(vars as f64) < floor,
                    "rate 1/{}, {vars} vars",
                    rate.inv_rate()
                );
            }

            assert!(
                error((edge + 1) as f64) >= floor,
                "rate 1/{}",
                rate.inv_rate()
            );
        }
    }
}
