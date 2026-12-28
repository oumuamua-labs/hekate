# hekate-scribble

[![Crates.io](https://img.shields.io/crates/v/hekate-scribble.svg)](https://crates.io/crates/hekate-scribble)
[![Docs.rs](https://docs.rs/hekate-scribble/badge.svg)](https://docs.rs/hekate-scribble)
[![CI](https://github.com/oumuamua-labs/hekate/actions/workflows/ci.yml/badge.svg)](https://github.com/oumuamua-labs/hekate/actions/workflows/ci.yml)
[![License: AGPL-3.0-only](https://img.shields.io/badge/License-AGPL--3.0--only-blue.svg)](https://github.com/oumuamua-labs/hekate/blob/main/hekate-scribble/LICENSE)

*Copyright (c) 2026 Andrei Kochergin and Oumuamua Labs.*

A trace mutation fuzzer for [Hekate](https://oumuamua.dev/hekate) programs and chiplets. It tampers with a valid
trace, at random or bit by bit, runs preflight on each tamper and reports what preflight missed. A tamper that
passes is a hole in your constraints, unless your program allows the change.

Scribble never calls the prover or the verifier, which keeps a run to seconds in a debug build. It tests constraints
on the concrete trace: transcript binding and the evaluation argument need prove-and-verify tests. Catching every
tamper shows the constraints you wrote are wired up; a constraint missing where no tamper lands goes unnoticed.

## Usage

```bash
cargo add --dev hekate-scribble hekate-core hekate-math hekate-program
```

A circuit that tests words for zero, first with one constraint forgotten and then complete:

```rust
use hekate_core::errors;
use hekate_core::trace::TraceBuilder;
use hekate_math::{Bit, Block32, Block256, TowerField};
use hekate_program::circuit::{Circuit, CircuitProgram};
use hekate_program::{ProgramInstance, ProgramWitness, define_columns};
use hekate_scribble::{
    MutationKind, ScribbleConfig, Verdict, assert_all_caught_all_targets, check_single_mutation,
    escaped_bit_flips,
};

type F = Block256;

// IS_ZERO tells whether X is zero, and INV holds the inverse of X, or 0
define_columns! {
    ZeroTest {
        X: B32,
        INV: B32,
        IS_ZERO: Bit,
    }
}

fn zero_test(complete: bool) -> errors::Result<CircuitProgram<F>> {
    let mut cx = Circuit::<F>::new("ZeroTest", 4)?;
    cx.schema(&ZeroTest::build_layout());

    let cs = cx.cs();

    let x = cs.col(ZeroTest::X);
    let inv = cs.col(ZeroTest::INV);
    let is_zero = cs.col(ZeroTest::IS_ZERO);

    // IS_ZERO is 1 + X * INV, and INV is 0 where IS_ZERO is 1
    cs.constrain(x * inv + is_zero + cs.one());
    cs.constrain(is_zero * inv);

    // Easy to forget: without it, a nonzero X can pass as zero
    if complete {
        cs.constrain(is_zero * x);
    }

    cx.compile()
}

#[test]
fn zero_test_leaves_no_bit_free() -> errors::Result<()> {
    let (broken, fixed) = (zero_test(false)?, zero_test(true)?);

    // An honest trace of 2^2 rows, which both circuits accept: X is 0, 1, 7 and 9
    let mut trace = TraceBuilder::new(&ZeroTest::build_layout(), 2)?;
    trace.set_bit(ZeroTest::IS_ZERO, 0, Bit::ONE)?;

    for (row, x) in [0, 1, 7, 9].map(Block32).into_iter().enumerate() {
        trace.set_b32(ZeroTest::X, row, x)?;
        trace.set_b32(ZeroTest::INV, row, x.invert())?;
    }

    let witness = ProgramWitness::new(trace.build());
    let instance = ProgramInstance::new(4, vec![]);

    // Flips every bit of the trace in turn and returns the flips preflight missed:
    // the 32 bits of X on row 0, where IS_ZERO stays 1 whatever X becomes
    let all = ScribbleConfig::default();
    let escaped = escaped_bit_flips(&broken, &instance, &witness, all.clone());

    assert_eq!(escaped.len(), 32);
    assert!(escaped_bit_flips(&fixed, &instance, &witness, all).is_empty());

    // Runs one tamper you choose. The complete circuit catches the first escape
    let verdict = check_single_mutation(&fixed, &instance, &witness, &escaped[0]);
    assert!(matches!(verdict, Verdict::Caught(_)));

    // Rows of this circuit may trade places, and the run sticks to single-cell kinds
    let config = ScribbleConfig::default()
        .mutations([MutationKind::BitFlip, MutationKind::OutOfBounds])
        .cases(512);

    // 512 random tampers of each trace. Panics with the smallest one preflight misses
    assert_all_caught_all_targets(&fixed, &instance, &witness, config);

    Ok(())
}
```

| Tampers                | Kinds                                                                                                                              |
|:-----------------------|:-----------------------------------------------------------------------------------------------------------------------------------|
| Random                 | `BitFlip`, `OutOfBounds`, `FlipSelector`, `SwapRows`, `DuplicateRow`, `ColumnUniformWrite`, `RowSegmentZero`, `MonotonicReplace`   |
| Hand-made, in addition | `SwapColumns`, `CopyColumns`, and `Compound`: several tampers at once, such as a chiplet trace and the main trace changed together |

`ScribbleConfig` narrows a run with `target`, `include_cols`, `exclude_cols`, `include_rows` and `exclude_rows`,
and `mutations` picks the kinds of a random run. Going bit by bit through a tall trace takes long, and
`include_rows` keeps it to a few rows.

## Documentation

- [Preflight: keep it in your tests](https://oumuamua.dev/hekate/docs/basics/preflight#keep-it-in-your-tests): tests
  that break one cell on purpose and assert the check that catches it
- [Preflight](https://oumuamua.dev/hekate/docs/basics/preflight): what each check covers, and what a clean report does
  not prove
- [API reference](https://docs.rs/hekate-scribble)

## License

AGPL-3.0-only. See [LICENSE](https://github.com/oumuamua-labs/hekate/blob/main/hekate-scribble/LICENSE) and
[NOTICE](https://github.com/oumuamua-labs/hekate/blob/main/hekate-scribble/NOTICE).
Commercial licenses are available from Oumuamua Labs <info@oumuamua.dev>.
