// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
// SPDX-License-Identifier: AGPL-3.0-only

use std::fmt::Write as _;
use std::path::PathBuf;

use hekate_core::trace::ColumnType;
use hekate_gadgets::chiplets::modmul::air::{Cell, Form, Plan, Root, Step};
use hekate_gadgets::chiplets::modmul::{
    ModmulChiplet, ModmulParams, Modulus, PALLAS_P, PALLAS_Q, PRODUCT_64, PRODUCT_768,
    PRODUCT_7040, RSA_2048, RSA_3072, RSA_4096,
};
use hekate_math::{Block256, Flat, HardwareField};
use hekate_program::circuit::CircuitProgram;
use hekate_program::expander::ExpansionEntry;
use hekate_program::permutation::{BusKind, PermutationCheckSpec, Side, Source};
use hekate_program::{Air, FixedShape};

use crate::record::{self, F, coords256, word};

const FORMAT: &str = "hekate-formal-modmul 1";
const GUIDE: &str =
    "hekate-gadgets/formal/README.md, \"The modmul record\", says when and how to rewrite it";
const ROOTS_PER_LINE: usize = 64;
const MAX_ROWS: usize = 1 << 24;
const PLAN_PRIME: u64 = (1 << 61) - 1;

const MERSENNE_61: [u32; 4] = [0xFFFF_FFFF, 0x1FFF_FFFF, 0, 0];
const MERSENNE_95: [u32; 3] = [0xFFFF_FFFF, 0xFFFF_FFFF, 0x7FFF_FFFF];
const MERSENNE_127: [u32; 4] = [0xFFFF_FFFF, 0xFFFF_FFFF, 0xFFFF_FFFF, 0x7FFF_FFFF];
const ONE: [u32; 4] = [1, 0, 0, 0];

const FIXED: ModmulParams = ModmulParams {
    name: "FormalModmulFixed",
    bus_id: "formal_modmul_fixed",
    words: 4,
    digit_bits: 32,
    limb_digits: 1,
    limbs_per_row: 4,
    degree: 5,
    modulus: Modulus::Fixed(&MERSENNE_127),
};

const PUBLIC: ModmulParams = ModmulParams {
    name: "FormalModmulPublic",
    bus_id: "formal_modmul_public",
    words: 16,
    digit_bits: 32,
    limb_digits: 2,
    limbs_per_row: 1,
    degree: 5,
    modulus: Modulus::Public,
};

const SETS: [(ModmulParams, &[usize]); 34] = [
    (FIXED, &[1]),
    (
        ModmulParams {
            modulus: Modulus::Fixed(&MERSENNE_61),
            ..FIXED
        },
        &[1, 3],
    ),
    (PUBLIC, &[1, 3]),
    (RSA_2048, &[1, 3]),
    (RSA_3072, &[1]),
    (RSA_4096, &[1]),
    (PALLAS_P, &[0, 1, 3, MAX_ROWS, MAX_ROWS + 1]),
    (PALLAS_Q, &[1]),
    (ModmulParams { words: 0, ..PUBLIC }, &[1]),
    (
        ModmulParams {
            words: 1025,
            ..PUBLIC
        },
        &[1],
    ),
    (
        ModmulParams {
            digit_bits: 4,
            limb_digits: 8,
            ..FIXED
        },
        &[1],
    ),
    (
        ModmulParams {
            digit_bits: 12,
            limb_digits: 8,
            limbs_per_row: 2,
            ..FIXED
        },
        &[1],
    ),
    (
        ModmulParams {
            digit_bits: 48,
            limb_digits: 2,
            limbs_per_row: 2,
            ..FIXED
        },
        &[1],
    ),
    (
        ModmulParams {
            limb_digits: 0,
            ..FIXED
        },
        &[1],
    ),
    (
        ModmulParams {
            digit_bits: 8,
            limbs_per_row: 16,
            ..FIXED
        },
        &[1],
    ),
    (
        ModmulParams {
            limb_digits: 4,
            limbs_per_row: 1,
            ..FIXED
        },
        &[1],
    ),
    (ModmulParams { degree: 3, ..FIXED }, &[1]),
    (
        ModmulParams {
            degree: 15,
            ..FIXED
        },
        &[1],
    ),
    (ModmulParams { degree: 6, ..FIXED }, &[1]),
    (
        ModmulParams {
            limbs_per_row: 0,
            ..FIXED
        },
        &[1],
    ),
    (
        ModmulParams {
            limbs_per_row: 3,
            ..FIXED
        },
        &[1],
    ),
    (
        ModmulParams {
            limbs_per_row: 2,
            ..FIXED
        },
        &[1],
    ),
    (
        ModmulParams {
            limbs_per_row: 8,
            ..PUBLIC
        },
        &[1],
    ),
    (
        ModmulParams {
            limbs_per_row: 2,
            ..PUBLIC
        },
        &[1],
    ),
    (
        ModmulParams {
            modulus: Modulus::Fixed(&MERSENNE_95),
            ..FIXED
        },
        &[1],
    ),
    (
        ModmulParams {
            modulus: Modulus::Fixed(&ONE),
            ..FIXED
        },
        &[1],
    ),
    (
        ModmulParams {
            words: 4,
            digit_bits: 16,
            limb_digits: 6,
            ..PUBLIC
        },
        &[1],
    ),
    (
        ModmulParams {
            words: 32,
            limb_digits: 3,
            ..PUBLIC
        },
        &[1],
    ),
    (
        ModmulParams {
            words: 3,
            limb_digits: 3,
            limbs_per_row: 1,
            modulus: Modulus::Fixed(&MERSENNE_95),
            ..FIXED
        },
        &[1],
    ),
    (PRODUCT_64, &[1, 3]),
    (PRODUCT_768, &[1]),
    (PRODUCT_7040, &[1]),
    (
        ModmulParams {
            name: "FormalModmulProduct768",
            bus_id: "formal_modmul_product768",
            limbs_per_row: 1,
            ..PRODUCT_768
        },
        &[1],
    ),
    (
        ModmulParams {
            name: "FormalModmulProduct7040",
            bus_id: "formal_modmul_product7040",
            digit_bits: 32,
            limb_digits: 3,
            ..PRODUCT_7040
        },
        &[1],
    ),
];

struct PlanHash<'a> {
    plan: &'a Plan,
    base: u64,
    value: u64,
}

impl PlanHash<'_> {
    fn word(&mut self, x: u64) {
        let next = (u128::from(self.value) * u128::from(self.base) + u128::from(x))
            % u128::from(PLAN_PRIME);

        self.value = next as u64;
    }

    fn coords(&mut self, v: u128) {
        for shift in [0, 32, 64, 96] {
            self.word((v >> shift) as u64 & 0xFFFF_FFFF);
        }
    }

    fn cell(&mut self, c: Cell) {
        self.word(c.col as u64);
        self.word(u64::from(c.next));
    }

    fn affine(&mut self, index: usize) {
        let plan = self.plan;
        let affine = plan.affines[index];

        self.coords(affine.constant.0);
        self.word(affine.terms.len as u64);

        for term in &plan.terms[affine.terms.range()] {
            self.cell(term.cell);
            self.coords(term.coeff.0);
        }
    }

    fn root(&mut self, root: &Root) {
        let plan = self.plan;
        self.affine(root.out);

        match root.form {
            Form::Linear => self.word(0),
            Form::Product { affines, factors } => {
                self.word(1);
                self.word(affines.len as u64);

                for index in affines.range() {
                    self.affine(index);
                }

                self.word(factors.len as u64);

                for factor in &plan.factors[factors.range()] {
                    self.cell(factor.bit);

                    match factor.step {
                        Step::Const(v) => {
                            self.word(0);
                            self.coords(v.0);
                        }
                        Step::Cell(c) => {
                            self.word(1);
                            self.cell(c);
                        }
                    }
                }
            }
            Form::Select { gate, on, off } => {
                self.word(2);
                self.cell(gate);
                self.affine(on);
                self.affine(off);
            }
        }
    }
}

pub fn check() {
    let path =
        PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../hekate-gadgets/formal/data/modmul.txt");

    record::check_file(&path, &render(), GUIDE);
}

fn render() -> String {
    let mut out = String::new();
    writeln!(out, "{FORMAT}").unwrap();

    for (params, calls) in SETS {
        write_params(&mut out, &params);

        let mut described = false;
        for &count in calls {
            match ModmulChiplet::new(params, count) {
                Ok(chiplet) => {
                    if !described {
                        write_table(&mut out, &chiplet);
                        described = true;
                    }

                    write_calls(&mut out, &chiplet);
                }
                Err(e) => writeln!(out, "calls {count} rejected {e}").unwrap(),
            }
        }
    }

    out
}

fn write_params(out: &mut String, p: &ModmulParams) {
    write!(
        out,
        "params {} {} {} {} {} {} {}",
        p.name, p.bus_id, p.words, p.digit_bits, p.limb_digits, p.limbs_per_row, p.degree,
    )
    .unwrap();

    match p.modulus {
        Modulus::Public => out.push_str(" public"),
        Modulus::Fixed(words) => {
            out.push_str(" fixed");

            for w in words {
                write!(out, " {w:x}").unwrap();
            }
        }
        Modulus::Unreduced => out.push_str(" unreduced"),
    }

    out.push('\n');
}

fn write_table(out: &mut String, chiplet: &ModmulChiplet) {
    let program = chiplet.program();

    write_runs(out, "layout", program.column_layout());
    write_runs(out, "virtual", program.virtual_column_layout());

    match program.virtual_expander() {
        Some(expander) => {
            writeln!(out, "expander some").unwrap();

            for entry in expander.expansion_entries() {
                writeln!(out, "entry {}", entry_line(entry)).unwrap();
            }
        }
        None => writeln!(out, "expander none").unwrap(),
    }

    writeln!(out, "boundaries {}", program.boundary_constraints().len()).unwrap();

    for (bus_id, spec) in program.permutation_checks() {
        write_bus(out, &bus_id, &spec);
    }

    writeln!(out, "roots {}", program.constraint_ast().roots.len()).unwrap();
    write_plan(out, chiplet.plan());
    write_sums(out, program);
}

fn write_calls(out: &mut String, chiplet: &ModmulChiplet) {
    writeln!(out, "calls {} rows {}", chiplet.calls(), chiplet.num_rows()).unwrap();

    for fixed in chiplet.program().fixed_columns() {
        match &fixed.shape {
            FixedShape::Cadence {
                stride,
                count,
                origin,
                values,
            } => writeln!(
                out,
                "fixed {} cadence {stride} {count} {origin} {}",
                fixed.col_idx,
                values_hex(values),
            )
            .unwrap(),
            FixedShape::Segments(segments) => {
                writeln!(out, "fixed {} segments", fixed.col_idx).unwrap();

                for s in segments {
                    writeln!(
                        out,
                        "segment {} {} {} {}",
                        s.stride,
                        s.count,
                        s.origin,
                        values_hex(&s.values),
                    )
                    .unwrap();
                }
            }
            other => panic!(
                "modmul pins column {} to {other:?}, which the record has no line for",
                fixed.col_idx,
            ),
        }
    }
}

fn write_runs(out: &mut String, label: &str, layout: &[ColumnType]) {
    out.push_str(label);

    for run in layout.chunk_by(|a, b| a == b) {
        write!(out, " {} {}", type_name(run[0]), run.len()).unwrap();
    }

    out.push('\n');
}

fn write_bus(out: &mut String, bus_id: &str, spec: &PermutationCheckSpec) {
    let kind = match spec.kind {
        BusKind::Permutation => "permutation",
        BusKind::Lookup => "lookup",
    };

    write!(
        out,
        "bus {bus_id} {kind} {} {}",
        column_or_dash(spec.selector),
        column_or_dash(spec.recv_selector),
    )
    .unwrap();

    for (source, _) in &spec.sources {
        match source {
            Source::Column(c) => write!(out, " column:{c}"),
            Source::EmitRank(Side::Request) => write!(out, " emitRank:request"),
            Source::EmitRank(Side::Response) => write!(out, " emitRank:response"),
            other => {
                panic!("modmul's bus {bus_id} reads {other:?}, which the record has no word for")
            }
        }
        .unwrap();
    }

    out.push('\n');
}

fn write_plan(out: &mut String, plan: &Plan) {
    for roots in plan.roots.chunks(ROOTS_PER_LINE) {
        let mut hash = PlanHash {
            plan,
            base: word(6, 0) % PLAN_PRIME,
            value: 0,
        };

        for root in roots {
            hash.root(root);
        }

        writeln!(out, "plan {:x}", hash.value).unwrap();
    }
}

fn write_sums(out: &mut String, program: &CircuitProgram<F>) {
    let width = program.virtual_column_layout().len();
    let current: Vec<Flat<F>> = (0..width).map(|col| pseudo(0, col)).collect();
    let next: Vec<Flat<F>> = (0..width).map(|col| pseudo(2, col)).collect();
    let roots = program.constraint_ast().evaluate(&current, &next);

    for (chunk, values) in roots.chunks(ROOTS_PER_LINE).enumerate() {
        let sum = values
            .iter()
            .enumerate()
            .fold(Flat::from_raw(Block256([0, 0])), |acc, (i, &value)| {
                acc + pseudo(4, chunk * ROOTS_PER_LINE + i) * value
            });

        writeln!(out, "sum {}", coords256(sum.to_tower())).unwrap();
    }
}

fn pseudo(salt: u64, index: usize) -> Flat<F> {
    let lo = u128::from(word(salt, index));
    let hi = u128::from(word(salt + 1, index));

    Block256([lo | hi << 64, 0]).to_hardware()
}

fn entry_line(entry: ExpansionEntry) -> String {
    match entry {
        ExpansionEntry::ExpandBits { count, storage } => {
            format!("expandBits {count} {}", type_name(storage))
        }
        ExpansionEntry::PassThrough { count, storage } => {
            format!("passThrough {count} {}", type_name(storage))
        }
        ExpansionEntry::ControlBits { count } => format!("controlBits {count}"),
        ExpansionEntry::ReusePassThrough {
            phy_col_start,
            count,
            storage,
        } => format!(
            "reusePassThrough {phy_col_start} {count} {}",
            type_name(storage)
        ),
        ExpansionEntry::ReuseExpandBits {
            phy_col_start,
            count,
            storage,
        } => format!(
            "reuseExpandBits {phy_col_start} {count} {}",
            type_name(storage)
        ),
    }
}

fn type_name(ty: ColumnType) -> &'static str {
    match ty {
        ColumnType::Bit => "bit",
        ColumnType::B8 => "b8",
        ColumnType::B16 => "b16",
        ColumnType::B32 => "b32",
        ColumnType::B64 => "b64",
        ColumnType::B128 => "b128",
    }
}

fn values_hex(values: &[F]) -> String {
    values
        .iter()
        .map(|&v| coords256(v))
        .collect::<Vec<_>>()
        .join(" ")
}

fn column_or_dash(col: Option<usize>) -> String {
    col.map_or_else(|| "-".to_owned(), |c| c.to_string())
}
