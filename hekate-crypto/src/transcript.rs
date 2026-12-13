// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
// SPDX-License-Identifier: AGPL-3.0-only

use crate::{DefaultHasher, Digest, Hasher};
use alloc::vec::Vec;
use core::fmt;
use core::marker::PhantomData;
use core::num::NonZeroU64;
use hekate_math::TowerField;

const CHALLENGE_BYTES: usize = 32;

pub type Result<T> = core::result::Result<T, Error>;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Error {
    /// Field is wider than the `CHALLENGE_BYTES` a challenge
    /// reads, too few for a uniform element of it.
    FieldTooLargeForChallenge {
        field_bytes: usize,
        challenge_bytes: usize,
    },
    EmptyIndexRange,
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::FieldTooLargeForChallenge {
                field_bytes,
                challenge_bytes,
            } => write!(
                f,
                "field of {field_bytes} bytes is wider than the {challenge_bytes} bytes a challenge reads",
            ),
            Self::EmptyIndexRange => write!(f, "index challenge over an empty range"),
        }
    }
}

/// Op-by-op trace of transcript activity, enabled under `transcript-trace`.
/// Prover/verifier traces must match step-for-step or Fiat-Shamir diverges.
#[cfg(feature = "transcript-trace")]
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TranscriptOp {
    AppendMessage {
        label: &'static [u8],
        digest: Vec<u8>,
    },
    AppendU64 {
        label: &'static [u8],
        value: u64,
    },
    AppendField {
        label: &'static [u8],
        digest: Vec<u8>,
    },
    AppendFieldList {
        label: &'static [u8],
        count: u64,
        digest: Vec<u8>,
    },
    ChallengeField {
        label: &'static [u8],
    },
    ChallengeIndices {
        label: &'static [u8],
        count: u64,
    },
}

/// Fiat-Shamir transcript as a continuous hash chain:
/// inputs update the running state; challenges are
/// produced by finalizing a clone and re-absorbing the
/// digest and each squeeze depends on every prior op.
///
/// Generic over `H`:
/// SHA3 / Blake3 / SHA-256 backends are interchangeable.
#[derive(Clone, Debug)]
pub struct Transcript<H: Hasher = DefaultHasher> {
    hasher: H,
    #[cfg(feature = "transcript-trace")]
    trace: Vec<TranscriptOp>,
    _marker: PhantomData<H>,
}

impl<H: Hasher> Transcript<H> {
    /// Create a new transcript with a domain separator.
    pub fn new(label: &'static [u8]) -> Self {
        let mut transcript = Self {
            hasher: H::new(),
            #[cfg(feature = "transcript-trace")]
            trace: Vec::new(),
            _marker: PhantomData,
        };

        transcript.absorb_label(b"hekate-transcript-v2");
        transcript
            .hasher
            .update(&(label.len() as u64).to_le_bytes());
        transcript.absorb_label(label);

        transcript
    }

    #[cfg(feature = "transcript-trace")]
    pub fn take_trace(&mut self) -> Vec<TranscriptOp> {
        core::mem::take(&mut self.trace)
    }

    #[cfg(feature = "transcript-trace")]
    pub fn trace(&self) -> &[TranscriptOp] {
        &self.trace
    }

    /// Append labelled bytes. The length prefix is required
    /// to block length-extension collisions between messages.
    pub fn append_message(&mut self, label: &'static [u8], message: &[u8]) {
        self.absorb_label(label);

        self.hasher.update(&(message.len() as u64).to_le_bytes());
        self.hasher.update(message);

        self.pad(message.len());

        #[cfg(feature = "transcript-trace")]
        self.trace.push(TranscriptOp::AppendMessage {
            label,
            digest: payload_digest::<H>(message),
        });
    }

    /// Append a `u64` for protocol context
    /// (`num_rows`, `num_cols`, bus heights, …).
    pub fn append_u64(&mut self, label: &'static [u8], value: u64) {
        self.absorb_label(label);
        self.hasher.update(&value.to_le_bytes());

        #[cfg(feature = "transcript-trace")]
        self.trace.push(TranscriptOp::AppendU64 { label, value });
    }

    pub fn append_field<F: TowerField>(&mut self, label: &'static [u8], element: F) {
        self.absorb_label(label);

        let bytes = element.to_bytes();
        self.hasher.update(&bytes);

        self.pad(bytes.len());

        #[cfg(feature = "transcript-trace")]
        self.trace.push(TranscriptOp::AppendField {
            label,
            digest: payload_digest::<H>(&bytes),
        });
    }

    /// Append a list of field elements
    /// (e.g. a polynomial's round coefficients).
    /// Length-prefixed and serialized as `TowerField::to_bytes()`
    /// for canonical, endian-agnostic hashing.
    pub fn append_field_list<F: TowerField>(&mut self, label: &'static [u8], elements: &[F]) {
        self.absorb_label(label);

        self.hasher.update(&(elements.len() as u64).to_le_bytes());
        self.hasher.update_fields(elements.iter().copied());

        self.pad(elements.iter().map(|e| e.serialized_size()).sum());

        #[cfg(feature = "transcript-trace")]
        self.trace.push(TranscriptOp::AppendFieldList {
            label,
            count: elements.len() as u64,
            digest: {
                let mut digest_h = H::new();
                digest_h.update_fields(elements.iter().copied());

                digest_h.finalize().as_ref().to_vec()
            },
        });
    }

    /// Draw a field challenge via the wide-pipe Fiat-Shamir pattern:
    /// finalize a clone of the running hasher (preserving full internal entropy),
    /// then re-absorb the digest; the next challenge depends on this one.
    pub fn challenge_field<F: TowerField>(&mut self, label: &'static [u8]) -> Result<F> {
        let field_bytes = size_of::<F>();

        if field_bytes > CHALLENGE_BYTES {
            return Err(Error::FieldTooLargeForChallenge {
                field_bytes,
                challenge_bytes: CHALLENGE_BYTES,
            });
        }

        let digest = self.squeeze(label);

        #[cfg(feature = "transcript-trace")]
        self.trace.push(TranscriptOp::ChallengeField { label });

        let leading: [u8; CHALLENGE_BYTES] = digest.leading();

        Ok(F::from_uniform_bytes(&leading))
    }

    /// Draws `count` indices below `bound`, one per 8-byte
    /// little-endian word of each digest, modulo `bound`.
    /// Errors with `EmptyIndexRange` if `bound` is zero.
    pub fn challenge_indices(
        &mut self,
        label: &'static [u8],
        count: usize,
        bound: usize,
    ) -> Result<Vec<usize>> {
        let Some(bound) = NonZeroU64::new(bound as u64) else {
            return Err(Error::EmptyIndexRange);
        };

        let mut indices = Vec::with_capacity(count);
        while indices.len() < count {
            let digest = self.squeeze(label);
            let missing = count - indices.len();

            indices.extend(
                digest
                    .as_ref()
                    .as_chunks::<8>()
                    .0
                    .iter()
                    .take(missing)
                    .map(|word| (u64::from_le_bytes(*word) % bound) as usize),
            );
        }

        #[cfg(feature = "transcript-trace")]
        self.trace.push(TranscriptOp::ChallengeIndices {
            label,
            count: count as u64,
        });

        Ok(indices)
    }

    fn squeeze(&mut self, label: &'static [u8]) -> H::Digest {
        self.absorb_label(label);

        let digest = self.hasher.clone().finalize();

        self.hasher.update(digest.as_ref());

        digest
    }

    fn absorb_label(&mut self, label: &'static [u8]) {
        self.hasher.update(label);
        self.pad(label.len());
    }

    fn pad(&mut self, len: usize) {
        self.hasher.update(&[0u8; 8][..(8 - len % 8) % 8]);
    }
}

#[cfg(feature = "transcript-trace")]
fn payload_digest<H: Hasher>(bytes: &[u8]) -> Vec<u8> {
    let mut h = H::new();
    h.update(bytes);

    h.finalize().as_ref().to_vec()
}

#[cfg(test)]
mod tests {
    use super::*;
    use hekate_math::{Bit, Block128, Block256, CanonicalSerialize};

    type D = <DefaultHasher as Hasher>::Digest;

    #[derive(Clone, Debug)]
    struct Recorder {
        bytes: Vec<u8>,
    }

    impl Hasher for Recorder {
        type Digest = D;

        fn new() -> Self {
            Self { bytes: Vec::new() }
        }

        fn update(&mut self, data: &[u8]) {
            self.bytes.extend_from_slice(data);
        }

        fn finalize(self) -> D {
            DefaultHasher::digest(&self.bytes)
        }

        fn finalize_reset(&mut self) -> D {
            DefaultHasher::digest(&core::mem::take(&mut self.bytes))
        }
    }

    fn known_answers<H: Hasher>() -> (Block256, Block128) {
        let mut transcript = Transcript::<H>::new(b"hekate-kat");
        transcript.append_u64(b"n", 7);

        (
            transcript.challenge_field(b"c256").unwrap(),
            transcript.challenge_field(b"c128").unwrap(),
        )
    }

    #[test]
    fn stream_layout_matches_hand_built_bytes() {
        let mut transcript = Transcript::<Recorder>::new(b"t");

        transcript.append_message(b"root", &[0xAA; 32]);
        transcript.append_message(b"odd", &[1, 2, 3]);
        transcript.append_u64(b"num_rows", 7);
        transcript.append_field(b"claim", Block128(5));
        transcript.append_field_list(b"q", &[Block128(1), Block128(2)]);

        let _: Block128 = transcript.challenge_field(b"alpha").unwrap();
        let indices = transcript.challenge_indices(b"idx", 5, 1000).unwrap();

        let mut expected = Vec::new();
        expected.extend_from_slice(b"hekate-transcript-v2\0\0\0\0");
        expected.extend_from_slice(&1u64.to_le_bytes());
        expected.extend_from_slice(b"t\0\0\0\0\0\0\0");
        expected.extend_from_slice(b"root\0\0\0\0");
        expected.extend_from_slice(&32u64.to_le_bytes());
        expected.extend_from_slice(&[0xAA; 32]);
        expected.extend_from_slice(b"odd\0\0\0\0\0");
        expected.extend_from_slice(&3u64.to_le_bytes());
        expected.extend_from_slice(&[1, 2, 3, 0, 0, 0, 0, 0]);
        expected.extend_from_slice(b"num_rows");
        expected.extend_from_slice(&7u64.to_le_bytes());
        expected.extend_from_slice(b"claim\0\0\0");
        expected.extend_from_slice(&Block128(5).to_bytes());
        expected.extend_from_slice(b"q\0\0\0\0\0\0\0");
        expected.extend_from_slice(&2u64.to_le_bytes());
        expected.extend_from_slice(&Block128(1).to_bytes());
        expected.extend_from_slice(&Block128(2).to_bytes());
        expected.extend_from_slice(b"alpha\0\0\0");

        let digest = DefaultHasher::digest(&expected);
        expected.extend_from_slice(digest.as_ref());

        let mut words = Vec::new();
        for _ in 0..5usize.div_ceil(D::BYTES / 8) {
            expected.extend_from_slice(b"idx\0\0\0\0\0");

            let digest = DefaultHasher::digest(&expected);
            expected.extend_from_slice(digest.as_ref());

            words.extend(
                digest
                    .as_ref()
                    .as_chunks::<8>()
                    .0
                    .iter()
                    .map(|w| u64::from_le_bytes(*w)),
            );
        }

        assert_eq!(transcript.hasher.bytes, expected);
        assert_eq!(
            indices,
            words[..5]
                .iter()
                .map(|w| (w % 1000) as usize)
                .collect::<Vec<_>>()
        );
    }

    #[test]
    fn challenge_indices_rejects_empty_range() {
        let mut transcript = Transcript::<DefaultHasher>::new(b"t");

        assert_eq!(
            transcript.challenge_indices(b"idx", 3, 0),
            Err(Error::EmptyIndexRange)
        );
    }

    #[test]
    fn domain_labels_differing_in_trailing_zeros_diverge() {
        let short = Transcript::<Recorder>::new(b"app");
        let long = Transcript::<Recorder>::new(b"app\0");

        assert_ne!(short.hasher.bytes, long.hasher.bytes);
    }

    #[test]
    fn challenge_known_answers() {
        // Drawn at `e044d6a`; other values here
        // change every proof's challenges.
        #[cfg(feature = "blake3")]
        assert_eq!(
            known_answers::<crate::blake3::Blake3Hasher>(),
            (
                Block256([
                    0x3be764587a0b25604115e36cc4b224d5,
                    0xf6d50634b8783b9e694356c83acfc770,
                ]),
                Block128(0xaf76d883fbb6581a05765711252faf46),
            ),
        );

        #[cfg(feature = "sha2")]
        assert_eq!(
            known_answers::<crate::sha256::Sha256Hasher>(),
            (
                Block256([
                    0x9da068b68c184c907161ac560b7e3347,
                    0x1ad5619a41fa935ea1d064eeb589d423,
                ]),
                Block128(0x7ee1e6e2c4f8ccd03c037eda5d162385),
            ),
        );

        #[cfg(feature = "sha3")]
        assert_eq!(
            known_answers::<crate::sha3::Sha3_256Hasher>(),
            (
                Block256([
                    0x3c8a061b5da407aa3e936a9fa1c65396,
                    0x7e286e7c683257f0af41968830d3f435,
                ]),
                Block128(0x62f3e2fcacb0273cc762694f967147b4),
            ),
        );

        #[cfg(feature = "shake256")]
        assert_eq!(
            known_answers::<crate::shake256::Shake256Hasher>(),
            (
                Block256([
                    0x0f35f36af433c2136e9ff1ef369ac705,
                    0xccd21f21fc416ac90100ea35ef682a00,
                ]),
                Block128(0x048bbccfafc777309397faa4cbd627cb),
            ),
        );
    }

    #[test]
    fn bit_challenges_are_bits() {
        let mut transcript = Transcript::<DefaultHasher>::new(b"bits");
        for _ in 0..64 {
            let bit: Bit = transcript.challenge_field(b"bit").unwrap();
            assert!(bit == Bit::ZERO || bit == Bit::ONE);
        }
    }
}
