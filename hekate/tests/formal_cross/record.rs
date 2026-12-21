// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
// SPDX-License-Identifier: AGPL-3.0-only

use std::fmt::Write as _;
use std::path::{Path, PathBuf};

use hekate_core::config::Config;
use hekate_core::errors;
use hekate_core::trace::{ColumnTrace, ColumnType, TraceBuilder, TraceColumn};
use hekate_crypto::merkle::MerkleArity;
use hekate_crypto::transcript::{Transcript, TranscriptOp};
use hekate_crypto::{DefaultHasher, Digest, Hasher};
use hekate_math::{Bit, Block8, Block16, Block32, Block64, Block128, Block256, HardwareField};
use hekate_program::circuit::CircuitProgram;
use hekate_program::digest::program_preimage;
use hekate_program::{FixedShape, ProgramInstance, ProgramWitness};
use hekate_sdk::preflight::{PreflightReport, preflight};
use hekate_verifier::prepared::{Heights, PreparedProgram, VerifierScratch};
use hekate_verifier::rejection::Rejection;
use hekate_verifier::{HekateVerifier, Verified};

pub type F = Block256;

type H = DefaultHasher;

const FORMAT: &str = "hekate-formal-cross 2";
const LABEL: &[u8] = b"hekate_formal_cross";
const WRITE: &str = "HEKATE_FORMAL_WRITE";
const GUIDE: &str = "formal/README.md, \"The known answers\", says when and how to rewrite it";

/// Arbitrary blinding seed, which the cdylib mixes with fresh OS bytes.
const BLINDING: [u8; 32] = [0x3C; 32];

pub struct Case {
    pub name: &'static str,
    pub program: CircuitProgram<F>,
    pub heights: Heights,
    pub public: Vec<F>,
    pub witness: ProgramWitness<F>,
    pub breaks: Vec<Break>,
}

pub struct Break {
    pub name: &'static str,
    pub edits: Vec<Edit>,
}

/// Cell set to `value` in tower coordinates; `table` 0 is
/// the main table and `i + 1` chiplet `i`.
pub struct Edit {
    pub table: usize,
    pub col: usize,
    pub row: usize,
    pub value: u128,
}

/// Renders the case and compares it with the committed file.
/// Under `HEKATE_FORMAL_WRITE=1` it rewrites the file and fails.
pub fn check(case: Case) {
    let rendered = render(&case);

    check_file(
        &data_dir().join(format!("{}.txt", case.name)),
        &rendered,
        GUIDE,
    );
}

/// Fails unless the committed file at `path` holds `rendered`.
/// Under `HEKATE_FORMAL_WRITE=1` it rewrites the file and fails.
pub fn check_file(path: &Path, rendered: &str, guide: &str) {
    if std::env::var(WRITE).as_deref() == Ok("1") {
        let before = std::fs::read_to_string(path).unwrap_or_default();
        std::fs::write(path, rendered).unwrap();

        match first_moved(&before, rendered) {
            Some((line, old, new)) => panic!(
                "{}:{line}: rewritten from `{old}` to `{new}`; \
                 read `git diff -- {}` before committing",
                path.display(),
                path.display(),
            ),
            None => panic!("{}: rewritten unchanged; {WRITE}=1 fails", path.display()),
        }
    }

    let committed = std::fs::read_to_string(path)
        .unwrap_or_else(|e| panic!("{}: {e}; {guide}", path.display()));

    if let Some((line, old, new)) = first_moved(&committed, rendered) {
        panic!(
            "{}:{line}: committed `{old}`, the code writes `{new}`; {guide}",
            path.display(),
        );
    }
}

/// Fails on a file of `formal/data` that no case named in
/// `names` renders, which `formal/tools/Cross.lean` still reads.
pub fn check_data(names: &[&str]) {
    for entry in std::fs::read_dir(data_dir()).unwrap() {
        let path = entry.unwrap().path();
        let rendered = path
            .file_stem()
            .and_then(|stem| stem.to_str())
            .is_some_and(|stem| names.contains(&stem));

        if path.extension().is_some_and(|ext| ext == "txt") && !rendered {
            panic!("{}: no case renders it; {GUIDE}", path.display());
        }
    }
}

pub fn fixed_value(shape: &FixedShape<F>, row: usize, num_vars: usize) -> u128 {
    let Block256([lo, hi]) = shape.value_at_row(row, num_vars).to_tower();
    assert_eq!(hi, 0);

    lo
}

pub fn word(salt: u64, row: usize) -> u64 {
    (row as u64 + 1)
        .wrapping_mul(0x9E37_79B9_7F4A_7C15)
        .wrapping_add(salt.wrapping_mul(0xD1B5_4A32_D192_ED03))
        .rotate_left(23)
}

pub fn coords256(x: Block256) -> String {
    let [lo, hi] = x.0;
    match hi {
        0 => format!("{lo:x}"),
        _ => format!("{hi:x}{lo:032x}"),
    }
}

pub fn fill_fixed(
    tb: &mut TraceBuilder,
    layout: &[ColumnType],
    shapes: &[(usize, FixedShape<F>)],
    num_vars: usize,
) -> errors::Result<()> {
    for (col, shape) in shapes {
        let ty = layout[*col];

        for row in 0..1 << num_vars {
            let v = fixed_value(shape, row, num_vars);
            assert!(
                fits(ty, v),
                "fixed column {col} row {row}: {v:#x} overflows {ty:?}"
            );

            match ty {
                ColumnType::Bit => tb.set_bit(*col, row, Bit::new(v as u8))?,
                ColumnType::B8 => tb.set_b8(*col, row, Block8(v as u8))?,
                ColumnType::B16 => tb.set_b16(*col, row, Block16(v as u16))?,
                ColumnType::B32 => tb.set_b32(*col, row, Block32(v as u32))?,
                ColumnType::B64 => tb.set_b64(*col, row, Block64(v as u64))?,
                ColumnType::B128 => tb.set_b128(*col, row, Block128(v))?,
            }
        }
    }

    Ok(())
}

fn render(case: &Case) -> String {
    let mut out = String::new();

    let instance = ProgramInstance::new(case.heights.main_rows, case.public.clone());
    let configs = configs();
    let prepared: Vec<PreparedProgram<F>> = configs
        .iter()
        .map(|(_, config)| prepare(case, config))
        .collect();

    writeln!(out, "{FORMAT}").unwrap();
    writeln!(out, "case {}", case.name).unwrap();
    writeln!(out, "digest {}", <<H as Hasher>::Digest as Digest>::BYTES).unwrap();
    writeln!(
        out,
        "preimage {}",
        hex(&program_preimage(&case.program).unwrap())
    )
    .unwrap();

    let heights: Vec<String> = core::iter::once(case.heights.main_rows)
        .chain(case.heights.chiplet_rows.iter().copied())
        .map(|r| r.trailing_zeros().to_string())
        .collect();

    writeln!(out, "heights {}", heights.join(" ")).unwrap();

    let public: Vec<String> = core::iter::once("public".to_owned())
        .chain(case.public.iter().map(|&x| coords256(x)))
        .collect();

    writeln!(out, "{}", public.join(" ")).unwrap();

    let report = preflight(&case.program, &instance, &case.witness).unwrap();
    assert!(
        report.is_clean(),
        "{}: honest witness fails preflight\n{report}",
        case.name
    );

    for (index, trace) in tables(&case.witness).enumerate() {
        write_table(&mut out, index, trace);
    }

    for b in &case.breaks {
        let mut witness = clone_witness(&case.witness);
        for edit in &b.edits {
            set_cell(&mut witness, edit);
        }

        let report = preflight(&case.program, &instance, &witness).unwrap();
        writeln!(out, "break {} {}", b.name, verdict(&report)).unwrap();

        for e in &b.edits {
            writeln!(out, "edit {} {} {} {:x}", e.table, e.col, e.row, e.value).unwrap();
        }

        for ((name, config), prepared) in configs.iter().zip(&prepared) {
            match prove_and_verify(case, &instance, &witness, config, prepared).0 {
                Ok(_) => writeln!(out, "proof {name} 1").unwrap(),
                Err(rejection) => writeln!(out, "proof {name} 0 {}", token(&rejection)).unwrap(),
            }
        }
    }

    for ((name, config), prepared) in configs.iter().zip(&prepared) {
        let (accepted, ops) = prove_and_verify(case, &instance, &case.witness, config, prepared);

        if let Err(rejection) = accepted {
            panic!(
                "{}: {name} refuses the honest proof: {rejection:?}",
                case.name
            );
        }

        let values = [
            u64::from(config.zero_knowledge),
            config.num_queries as u64,
            u64::from(config.code_rate.log_inv_rate()),
            config.fold_arity_log as u64,
            config.early_stop_vars as u64,
            config.merkle_arity.log() as u64,
            u64::from(config.fixed_tree),
            config.outer_queries as u64,
        ]
        .map(|v| v.to_string());

        writeln!(out, "config {name} {}", values.join(" ")).unwrap();

        for op in ops {
            write_op(&mut out, &op);
        }
    }

    out
}

fn prepare(case: &Case, config: &Config) -> PreparedProgram<F> {
    match config.fixed_tree {
        true => PreparedProgram::keyed::<_, H>(
            &case.program,
            config,
            core::slice::from_ref(&case.heights),
        ),
        false => PreparedProgram::new(&case.program, config),
    }
    .unwrap()
}

fn prove_and_verify(
    case: &Case,
    instance: &ProgramInstance<F>,
    witness: &ProgramWitness<F>,
    config: &Config,
    prepared: &PreparedProgram<F>,
) -> (Result<Verified, Rejection>, Vec<TranscriptOp>) {
    let proof = hekate_prover_sys::prove(
        LABEL,
        &case.program,
        instance,
        witness,
        config,
        BLINDING,
        None,
    )
    .unwrap_or_else(|e| panic!("{}: the prover refuses a witness: {e}", case.name));

    let mut transcript = Transcript::<H>::new(LABEL);
    let accepted = HekateVerifier::<F, H>::verify_prepared(
        prepared.program_id(),
        prepared,
        instance,
        &proof,
        &mut transcript,
        &mut VerifierScratch::new(),
    );

    (accepted, transcript.take_trace())
}

fn configs() -> [(&'static str, Config); 3] {
    let small = Config {
        num_queries: 4,
        fold_arity_log: 2,
        early_stop_vars: 1,
        ..Config::dev()
    };

    [
        (
            "zero_knowledge",
            Config {
                zero_knowledge: true,
                ..small.clone()
            },
        ),
        (
            "base",
            Config {
                fold_arity_log: 1,
                ..small.clone()
            },
        ),
        (
            "fixed_tree",
            Config {
                fixed_tree: true,
                merkle_arity: MerkleArity::Four,
                ..small
            },
        ),
    ]
}

fn tables(witness: &ProgramWitness<F>) -> impl Iterator<Item = &ColumnTrace> {
    core::iter::once(&witness.trace).chain(witness.chiplet_traces.iter())
}

fn write_table(out: &mut String, index: usize, trace: &ColumnTrace) {
    writeln!(out, "table {index} {}", trace.columns.len()).unwrap();

    for column in &trace.columns {
        let cells: Vec<String> = match column {
            TraceColumn::Bit(v) => v.iter().map(|b| format!("{:x}", b.get())).collect(),
            TraceColumn::B8(v) => v.iter().map(|x| format!("{:x}", x.to_tower().0)).collect(),
            TraceColumn::B16(v) => v.iter().map(|x| format!("{:x}", x.to_tower().0)).collect(),
            TraceColumn::B32(v) => v.iter().map(|x| format!("{:x}", x.to_tower().0)).collect(),
            TraceColumn::B64(v) => v.iter().map(|x| format!("{:x}", x.to_tower().0)).collect(),
            TraceColumn::B128(v) => v.iter().map(|x| format!("{:x}", x.to_tower().0)).collect(),
        };

        writeln!(out, "col {}", cells.join(" ")).unwrap();
    }
}

/// Reads the bus kind from imbalance and Lookup rows alone,
/// the flags `Sat` and the verifier share. A kind conflict,
/// which hides Lookup rows from preflight, is refused.
fn verdict(report: &PreflightReport<F>) -> String {
    for d in &report.bus_diagnostics {
        assert!(!d.kind_conflict, "bus {} mixes kinds", d.bus_id);
    }

    let buses_close = report
        .bus_diagnostics
        .iter()
        .all(|d| !d.bus_imbalance && d.mismatching_rows.is_empty());

    [
        report.constraint_violations.is_empty(),
        report.boundary_violations.is_empty(),
        report.fixed_column_violations.is_empty(),
        buses_close,
    ]
    .map(|holds| u8::from(holds).to_string())
    .join(" ")
}

/// Names the check that refused a proof by its kind, table and
/// stage, and a refusal moving to another check moves the data.
fn token(rejection: &Rejection) -> String {
    match rejection {
        Rejection::Program(_) => "program".to_owned(),
        Rejection::Malformed(_) => "malformed".to_owned(),
        Rejection::Zerocheck { table, stage } => format!("zerocheck/{table:?}/{stage:?}"),
        Rejection::HEval { table } => format!("h_eval/{table:?}"),
        Rejection::BusSum => "bus_sum".to_owned(),
        Rejection::PoolEval(stage) => format!("pool_eval/{stage:?}"),
        Rejection::Fold(stage) => format!("fold/{stage:?}"),
        Rejection::Outer(stage) => format!("outer/{stage:?}"),
    }
}

fn write_op(out: &mut String, op: &TranscriptOp) {
    let text = |label: &[u8]| core::str::from_utf8(label).unwrap().to_owned();

    let line = match op {
        TranscriptOp::AppendMessage { label, .. } => format!("op m {}", text(label)),
        TranscriptOp::AppendU64 { label, value } => format!("op u {} {value}", text(label)),
        TranscriptOp::AppendField { label, .. } => format!("op f {}", text(label)),
        TranscriptOp::AppendFieldList { label, count, .. } => {
            format!("op l {} {count}", text(label))
        }
        TranscriptOp::ChallengeField { label } => format!("op c {}", text(label)),
        TranscriptOp::ChallengeIndices { label, count } => format!("op i {} {count}", text(label)),
    };

    writeln!(out, "{line}").unwrap();
}

fn set_cell(witness: &mut ProgramWitness<F>, edit: &Edit) {
    let trace = match edit.table {
        0 => &mut witness.trace,
        i => &mut witness.chiplet_traces[i - 1],
    };

    let column = &mut trace.columns[edit.col];
    let ty = column.column_type();
    let v = edit.value;

    assert!(
        fits(ty, v),
        "edit of table {} column {} row {}: {v:#x} overflows {ty:?}",
        edit.table,
        edit.col,
        edit.row,
    );

    match column {
        TraceColumn::Bit(c) => c[edit.row] = Bit::new(v as u8),
        TraceColumn::B8(c) => c[edit.row] = Block8(v as u8).to_hardware(),
        TraceColumn::B16(c) => c[edit.row] = Block16(v as u16).to_hardware(),
        TraceColumn::B32(c) => c[edit.row] = Block32(v as u32).to_hardware(),
        TraceColumn::B64(c) => c[edit.row] = Block64(v as u64).to_hardware(),
        TraceColumn::B128(c) => c[edit.row] = Block128(v).to_hardware(),
    }
}

fn fits(ty: ColumnType, value: u128) -> bool {
    match ty {
        ColumnType::Bit => value <= 1,
        ColumnType::B128 => true,
        _ => value >> (8 * ty.byte_size()) == 0,
    }
}

fn clone_witness(witness: &ProgramWitness<F>) -> ProgramWitness<F> {
    let copy = |trace: &ColumnTrace| {
        let mut out = ColumnTrace::new(trace.num_vars).unwrap();
        for column in &trace.columns {
            out.add_column(column.clone()).unwrap();
        }

        out
    };

    ProgramWitness::new(copy(&witness.trace))
        .with_chiplets(witness.chiplet_traces.iter().map(copy).collect())
}

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

fn data_dir() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../formal/data")
}

fn first_moved<'a>(old: &'a str, new: &'a str) -> Option<(usize, &'a str, &'a str)> {
    let old: Vec<&str> = old.lines().collect();
    let new: Vec<&str> = new.lines().collect();
    let line = (0..old.len().max(new.len())).find(|&i| old.get(i) != new.get(i))?;
    let end = "the end of the file";

    Some((
        line + 1,
        old.get(line).copied().unwrap_or(end),
        new.get(line).copied().unwrap_or(end),
    ))
}
