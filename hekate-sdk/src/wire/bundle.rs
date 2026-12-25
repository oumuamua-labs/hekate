// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
// SPDX-License-Identifier: AGPL-3.0-only

use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;
use core::convert::Infallible;
use core::ops::{Deref, DerefMut};
use flatbuffers::{Allocator, FlatBufferBuilder};
use hekate_core::config::Config;
use hekate_core::errors::Result;
use hekate_core::trace::{ColumnType, Trace};
use hekate_math::TowerField;
use hekate_program::chiplet::ChipletDef;
use hekate_program::constraint::{BoundaryConstraint, ConstraintAst};
use hekate_program::expander::VirtualExpander;
use hekate_program::permutation::PermutationCheckSpec;
use hekate_program::{
    Air, FixedColumn, InlineKernelHint, Program, ProgramInstance, ProgramWitness,
};
use zeroize::Zeroizing;

use super::{Interner, verifier_err, verifier_opts, wire_err};
use crate::generated::program as fb;
use crate::wire::{ast, boundary, chiplet, config, expander, fixed_column, permutation, trace};

const WIRE_FORMAT_VERSION: u32 = 10;

pub struct DeserializedBundle<F: TowerField> {
    pub name: String,
    pub num_columns: usize,
    pub num_public_inputs: usize,
    pub column_layout: Vec<ColumnType>,
    pub virtual_column_layout: Vec<ColumnType>,
    pub virtual_expander: Option<VirtualExpander>,
    pub constraint_ast: ConstraintAst<F>,
    pub boundary_constraints: Vec<BoundaryConstraint<F>>,
    pub fixed_columns: Vec<FixedColumn<F>>,
    pub permutation_checks: Vec<(String, PermutationCheckSpec)>,
    pub chiplet_defs: Vec<ChipletDef<F>>,
    pub inline_chiplets: Vec<ChipletDef<F>>,
    pub inline_chiplet_kernels: Vec<InlineKernelHint>,
    pub instance: ProgramInstance<F>,
    pub witness: ProgramWitness<F>,
    pub config: Config,
}

struct Wiping(Zeroizing<Vec<u8>>);

impl Deref for Wiping {
    type Target = [u8];

    fn deref(&self) -> &[u8] {
        &self.0
    }
}

impl DerefMut for Wiping {
    fn deref_mut(&mut self) -> &mut [u8] {
        &mut self.0
    }
}

/// # Safety
/// `grow_downwards` moves the old contents to the end of
/// a buffer twice as long, as `FlatBufferBuilder` expects.
unsafe impl Allocator for Wiping {
    type Error = Infallible;

    fn grow_downwards(&mut self) -> core::result::Result<(), Infallible> {
        let len = self.0.len();
        let mut grown = Zeroizing::new(vec![0u8; (2 * len).max(1)]);

        let at = grown.len() - len;
        grown[at..].copy_from_slice(&self.0);

        self.0 = grown;

        Ok(())
    }

    fn len(&self) -> usize {
        self.0.len()
    }
}

pub fn serialize_bundle<F, P, T>(
    program: &P,
    instance: &ProgramInstance<F>,
    witness: &ProgramWitness<F, T>,
    cfg: &Config,
) -> Result<Zeroizing<Vec<u8>>>
where
    F: TowerField,
    P: Program<F>,
    T: Trace,
{
    // Alignment pads at most double the program part the header measures.
    let capacity = 2 * serialize_bundle_header(program, instance, cfg)?.len()
        + trace::serialized_size_bound(&witness.trace)
        + witness
            .chiplet_traces
            .iter()
            .map(trace::serialized_size_bound)
            .sum::<usize>();

    let mut fbb = FlatBufferBuilder::new_in(Wiping(Zeroizing::new(vec![0u8; capacity])));

    let main_trace = trace::serialize_trace(&mut fbb, &witness.trace);

    let chiplet_trace_offsets: Vec<_> = witness
        .chiplet_traces
        .iter()
        .map(|t| trace::serialize_trace(&mut fbb, t))
        .collect();
    let chiplet_traces = fbb.create_vector(&chiplet_trace_offsets);

    let fbb = finish_bundle(fbb, program, instance, cfg, main_trace, chiplet_traces)?;

    let (Wiping(mut bundle), head) = fbb.collapse_in();

    bundle.drain(..head);

    Ok(bundle)
}

/// Serialize program + instance + config + chiplet defs
/// without witness data. `main_trace` is a zero-column
/// `ColumnTrace` with `num_rows = instance.num_rows()`;
/// `chiplet_traces` is empty.
pub fn serialize_bundle_header<F, P>(
    program: &P,
    instance: &ProgramInstance<F>,
    cfg: &Config,
) -> Result<Vec<u8>>
where
    F: TowerField,
    P: Program<F>,
{
    let mut fbb = FlatBufferBuilder::with_capacity(1024 * 1024);

    let empty_columns = fbb.create_vector::<flatbuffers::WIPOffset<fb::TraceColumn>>(&[]);
    let main_trace = fb::ColumnTrace::create(
        &mut fbb,
        &fb::ColumnTraceArgs {
            columns: Some(empty_columns),
            num_rows: instance.num_rows() as u64,
        },
    );

    let chiplet_traces = fbb.create_vector::<flatbuffers::ForwardsUOffset<fb::ColumnTrace>>(&[]);

    let fbb = finish_bundle(fbb, program, instance, cfg, main_trace, chiplet_traces)?;

    Ok(fbb.finished_data().to_vec())
}

pub fn deserialize_bundle<F: TowerField>(bytes: &[u8]) -> Result<DeserializedBundle<F>> {
    let mut interner = Interner::new();

    let opts = verifier_opts(bytes.len());
    let bundle = flatbuffers::root_with_opts::<fb::ProgramBundle>(&opts, bytes)
        .map_err(|err| verifier_err(err, "invalid FlatBuffer"))?;

    if bundle.version() != WIRE_FORMAT_VERSION {
        return Err(wire_err("wire format version mismatch"));
    }

    let name = String::from(
        bundle
            .name()
            .ok_or(wire_err("bundle missing program name"))?,
    );

    let column_layout = bundle
        .column_layout()
        .map(|v| trace::deserialize_column_layout(v))
        .transpose()?
        .unwrap_or_default();

    let virtual_column_layout = bundle
        .virtual_column_layout()
        .map(|v| trace::deserialize_column_layout(v))
        .transpose()?
        .ok_or(wire_err("missing virtual_column_layout"))?;

    let constraint_ast = bundle
        .constraint_ast()
        .map(|a| ast::deserialize_ast::<F>(a, &mut interner))
        .transpose()?
        .ok_or(wire_err("missing constraint_ast"))?;

    let boundary_constraints: Vec<BoundaryConstraint<F>> = match bundle.boundary_constraints() {
        Some(bcs) => boundary::deserialize_boundaries(bcs)?,
        None => Vec::new(),
    };

    let permutation_checks = match bundle.permutation_checks() {
        Some(eps) => {
            let mut checks = Vec::with_capacity(eps.len());
            for i in 0..eps.len() {
                checks.push(permutation::deserialize_bus_endpoint(
                    eps.get(i),
                    &mut interner,
                )?);
            }

            checks
        }
        None => Vec::new(),
    };

    let virtual_expander = bundle
        .virtual_expander()
        .map(|e| {
            expander::deserialize_expander(e, column_layout.len(), virtual_column_layout.len())
        })
        .transpose()?;

    let chiplet_defs = match bundle.chiplet_defs() {
        Some(cds) => chiplet::deserialize_chiplets::<F>(cds, &mut interner)?,
        None => Vec::new(),
    };

    let inline_chiplets = match bundle.inline_chiplets() {
        Some(cds) => chiplet::deserialize_chiplets::<F>(cds, &mut interner)?,
        None => Vec::new(),
    };

    let inline_chiplet_kernels = match bundle.inline_chiplet_kernels() {
        Some(hints) => chiplet::deserialize_kernel_hints(hints),
        None => Vec::new(),
    };

    let public_inputs: Vec<F> = match bundle.public_inputs() {
        Some(pis) => {
            let mut inputs = Vec::with_capacity(pis.len());
            for i in 0..pis.len() {
                let block = pis.get(i);
                inputs.push(super::field::words_to_field([
                    block.w0(),
                    block.w1(),
                    block.w2(),
                    block.w3(),
                ])?);
            }

            inputs
        }
        None => Vec::new(),
    };

    let num_rows =
        usize::try_from(bundle.num_rows()).map_err(|_| wire_err("num_rows exceeds usize"))?;

    if num_rows == 0 || !num_rows.is_power_of_two() {
        return Err(wire_err("num_rows must be a non-zero power of two"));
    }

    let instance = ProgramInstance::new(num_rows, public_inputs);

    let main_trace = bundle
        .main_trace()
        .map(|t| trace::deserialize_trace(t))
        .transpose()?
        .ok_or(wire_err("missing main_trace"))?;

    let chiplet_traces = match bundle.chiplet_traces() {
        Some(cts) => {
            let mut traces = Vec::with_capacity(cts.len());
            for i in 0..cts.len() {
                traces.push(trace::deserialize_trace(cts.get(i))?);
            }

            traces
        }
        None => Vec::new(),
    };

    let witness = ProgramWitness::new(main_trace).with_chiplets(chiplet_traces);

    let cfg = bundle
        .config()
        .map(|c| config::deserialize_config(c))
        .transpose()?
        .ok_or(wire_err("missing config"))?;

    let fixed_columns = match bundle.fixed_columns() {
        Some(v) => fixed_column::deserialize_fixed_columns(v)?,
        None => Vec::new(),
    };

    Ok(DeserializedBundle {
        name,
        num_columns: bundle.num_columns() as usize,
        num_public_inputs: bundle.num_public_inputs() as usize,
        column_layout,
        virtual_column_layout,
        virtual_expander,
        constraint_ast,
        boundary_constraints,
        fixed_columns,
        permutation_checks,
        chiplet_defs,
        inline_chiplets,
        inline_chiplet_kernels,
        instance,
        witness,
        config: cfg,
    })
}

fn finish_bundle<'a, F, P, A>(
    mut fbb: FlatBufferBuilder<'a, A>,
    program: &P,
    instance: &ProgramInstance<F>,
    cfg: &Config,
    main_trace: flatbuffers::WIPOffset<fb::ColumnTrace<'a>>,
    chiplet_traces: flatbuffers::WIPOffset<
        flatbuffers::Vector<'a, flatbuffers::ForwardsUOffset<fb::ColumnTrace<'a>>>,
    >,
) -> Result<FlatBufferBuilder<'a, A>>
where
    F: TowerField,
    P: Program<F>,
    A: Allocator + 'a,
{
    let layout = trace::serialize_column_layout(&mut fbb, program.column_layout());
    let virtual_layout = trace::serialize_column_layout(&mut fbb, program.virtual_column_layout());

    let constraint_ast = ast::serialize_ast(&mut fbb, &program.constraint_ast());

    let boundaries = boundary::serialize_boundaries(&mut fbb, &program.boundary_constraints());

    let perm_offsets: Vec<_> = program
        .permutation_checks()
        .iter()
        .map(|(bus_id, spec)| permutation::serialize_bus_endpoint(&mut fbb, bus_id, spec))
        .collect();
    let perms = fbb.create_vector(&perm_offsets);

    let virtual_exp = program
        .virtual_expander()
        .map(|e| expander::serialize_expander(&mut fbb, e));

    let chiplets = chiplet::serialize_chiplets(&mut fbb, &program.chiplet_defs()?);

    let inline_chiplets =
        chiplet::serialize_chiplets(&mut fbb, &<P as Air<F>>::inline_chiplets(program)?);

    let inline_chiplet_kernels =
        chiplet::serialize_kernel_hints(&mut fbb, &<P as Air<F>>::inline_chiplet_kernels(program));

    let public_inputs_blocks: Vec<fb::Block256> = instance
        .public_inputs()
        .iter()
        .map(|f| {
            let [w0, w1, w2, w3] = super::field::field_to_words(f);

            fb::Block256::new(w0, w1, w2, w3)
        })
        .collect();
    let public_inputs = fbb.create_vector(&public_inputs_blocks);

    let cfg_offset = config::serialize_config(&mut fbb, cfg);

    let fixed = program.fixed_columns();
    let fixed_columns = fixed_column::serialize_fixed_columns(&mut fbb, &fixed);

    let name = fbb.create_string(&program.name());

    let bundle = fb::ProgramBundle::create(
        &mut fbb,
        &fb::ProgramBundleArgs {
            version: WIRE_FORMAT_VERSION,
            name: Some(name),
            num_columns: program.num_columns() as u32,
            num_public_inputs: program.num_public_inputs() as u32,
            column_layout: Some(layout),
            virtual_column_layout: Some(virtual_layout),
            virtual_expander: virtual_exp,
            constraint_ast: Some(constraint_ast),
            boundary_constraints: Some(boundaries),
            fixed_columns: Some(fixed_columns),
            permutation_checks: Some(perms),
            chiplet_defs: Some(chiplets),
            inline_chiplets: Some(inline_chiplets),
            inline_chiplet_kernels: Some(inline_chiplet_kernels),
            num_rows: instance.num_rows() as u64,
            public_inputs: Some(public_inputs),
            main_trace: Some(main_trace),
            chiplet_traces: Some(chiplet_traces),
            config: Some(cfg_offset),
        },
    );

    fbb.finish(bundle, None);

    Ok(fbb)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::wire::{APPARENT_SIZE_FACTOR, MAX_LABEL_LEN, MAX_TOTAL_LEAKED};
    use hekate_core::errors::Error;
    use hekate_core::trace::TraceBuilder;
    use hekate_math::Block128;
    use hekate_program::constraint::builder::ConstraintSystem;

    #[derive(Clone)]
    struct LabelChiplet {
        labels: Vec<&'static str>,
    }

    impl Air<Block128> for LabelChiplet {
        fn num_columns(&self) -> usize {
            1
        }

        fn column_layout(&self) -> &[ColumnType] {
            &[ColumnType::Bit]
        }

        fn constraint_ast(&self) -> ConstraintAst<Block128> {
            labelled_ast(&self.labels)
        }
    }

    #[derive(Clone)]
    struct LabelProgram {
        main: Vec<&'static str>,
        chiplet: Vec<&'static str>,
    }

    impl Air<Block128> for LabelProgram {
        fn num_columns(&self) -> usize {
            1
        }

        fn column_layout(&self) -> &[ColumnType] {
            &[ColumnType::Bit]
        }

        fn constraint_ast(&self) -> ConstraintAst<Block128> {
            labelled_ast(&self.main)
        }
    }

    impl Program<Block128> for LabelProgram {
        fn chiplet_defs(&self) -> Result<Vec<ChipletDef<Block128>>> {
            Ok(vec![ChipletDef::from_air(&LabelChiplet {
                labels: self.chiplet.clone(),
            })?])
        }
    }

    fn labelled_ast(labels: &[&'static str]) -> ConstraintAst<Block128> {
        let cs = ConstraintSystem::new();

        for &label in labels {
            cs.constrain_named(label, cs.col(0));
        }

        cs.build()
    }

    fn round_trip(program: &LabelProgram) -> Result<DeserializedBundle<Block128>> {
        let num_vars = 3;

        let main = TraceBuilder::new(&[ColumnType::Bit], num_vars)?.build();
        let chip = TraceBuilder::new(&[ColumnType::Bit], num_vars)?.build();

        let instance = ProgramInstance::new(1 << num_vars, Vec::new());
        let witness = ProgramWitness::new(main).with_chiplets(vec![chip]);

        let bytes = serialize_bundle(program, &instance, &witness, &Config::default())?;

        deserialize_bundle(&bytes)
    }

    fn distinct_labels(ids: core::ops::Range<usize>) -> Vec<&'static str> {
        ids.map(|i| -> &'static str { format!("{i:0>MAX_LABEL_LEN$}").leak() })
            .collect()
    }

    fn bundle_with_expander(
        layout: &[fb::ColumnType],
        virtual_layout: &[fb::ColumnType],
        entries: &[fb::ExpansionEntryArgs],
    ) -> Vec<u8> {
        let mut fbb = FlatBufferBuilder::new();

        let name = fbb.create_string("expander");
        let column_layout = fbb.create_vector(layout);
        let virtual_column_layout = fbb.create_vector(virtual_layout);
        let constraint_ast = ast::serialize_ast(&mut fbb, &labelled_ast(&[]));

        let entry_offsets: Vec<_> = entries
            .iter()
            .map(|entry| fb::ExpansionEntry::create(&mut fbb, entry))
            .collect();

        let entries = fbb.create_vector(&entry_offsets);

        let virtual_expander = fb::VirtualExpander::create(
            &mut fbb,
            &fb::VirtualExpanderArgs {
                entries: Some(entries),
            },
        );

        let bundle = fb::ProgramBundle::create(
            &mut fbb,
            &fb::ProgramBundleArgs {
                version: WIRE_FORMAT_VERSION,
                name: Some(name),
                column_layout: Some(column_layout),
                virtual_column_layout: Some(virtual_column_layout),
                virtual_expander: Some(virtual_expander),
                constraint_ast: Some(constraint_ast),
                ..Default::default()
            },
        );

        fbb.finish(bundle, None);

        fbb.finished_data().to_vec()
    }

    #[test]
    fn previous_wire_format_is_rejected() {
        let mut fbb = FlatBufferBuilder::new();
        let bundle = fb::ProgramBundle::create(
            &mut fbb,
            &fb::ProgramBundleArgs {
                version: WIRE_FORMAT_VERSION - 1,
                ..Default::default()
            },
        );

        fbb.finish(bundle, None);

        assert_eq!(
            deserialize_bundle::<Block128>(fbb.finished_data()).err(),
            Some(Error::Protocol {
                protocol: "wire",
                message: "wire format version mismatch",
            })
        );
    }

    #[test]
    fn repeated_labels_decode_past_budget() {
        let repeats = MAX_TOTAL_LEAKED / "boolean".len() + 1;
        let program = LabelProgram {
            main: vec!["boolean"; repeats],
            chiplet: vec!["boolean"; repeats],
        };

        let restored = round_trip(&program).unwrap();

        assert_eq!(
            restored.constraint_ast.labels,
            vec![Some("boolean"); repeats]
        );
        assert_eq!(
            restored.chiplet_defs[0].constraint_ast().labels,
            vec![Some("boolean"); repeats]
        );
    }

    #[test]
    fn distinct_labels_share_one_budget_per_bundle() {
        let fit = MAX_TOTAL_LEAKED / MAX_LABEL_LEN;
        let program = LabelProgram {
            main: distinct_labels(0..fit / 2),
            chiplet: distinct_labels(fit / 2..fit + 1),
        };

        assert_eq!(
            round_trip(&program).err(),
            Some(Error::Protocol {
                protocol: "wire",
                message: "distinct label bytes exceed 64 KB",
            })
        );
    }

    #[test]
    fn wiping_growth_matches_default_builder() {
        let mut wiping = FlatBufferBuilder::new_in(Wiping(Zeroizing::new(Vec::new())));
        let mut default = FlatBufferBuilder::new();

        let root = wiping.create_vector(&[7u8; 300]);
        wiping.finish(root, None);

        let root = default.create_vector(&[7u8; 300]);
        default.finish(root, None);

        assert_eq!(wiping.finished_data(), default.finished_data());
    }

    #[test]
    fn aliased_trace_columns_rejected_under_size_cap() {
        let mut fbb = FlatBufferBuilder::new();

        let data = fbb.create_vector(&vec![0u8; 128 * 1024]);
        let column = fb::TraceColumn::create(
            &mut fbb,
            &fb::TraceColumnArgs {
                data: Some(data),
                ..Default::default()
            },
        );

        let columns = fbb.create_vector(&vec![column; 4 * APPARENT_SIZE_FACTOR]);
        let main_trace = fb::ColumnTrace::create(
            &mut fbb,
            &fb::ColumnTraceArgs {
                columns: Some(columns),
                ..Default::default()
            },
        );

        let bundle = fb::ProgramBundle::create(
            &mut fbb,
            &fb::ProgramBundleArgs {
                version: WIRE_FORMAT_VERSION,
                main_trace: Some(main_trace),
                ..Default::default()
            },
        );

        fbb.finish(bundle, None);

        let bytes = fbb.finished_data();

        assert!(bytes.len() < 256 * 1024);
        assert_eq!(
            deserialize_bundle::<Block128>(bytes).err(),
            Some(Error::Protocol {
                protocol: "wire",
                message: "FlatBuffer exceeds the apparent size limit",
            })
        );
    }

    #[test]
    fn expander_entry_past_layout_rejected() {
        // one past the layout is enough, and u32::MAX would
        // ask for 256 GiB on the day the check is lost
        let bytes = bundle_with_expander(
            &[fb::ColumnType::B64],
            &[fb::ColumnType::Bit; 64],
            &[fb::ExpansionEntryArgs {
                kind: fb::ExpansionKind::ExpandBits,
                count: 2,
                storage: fb::ColumnType::B64,
                phy_col_start: 0,
            }],
        );

        assert_eq!(
            deserialize_bundle::<Block128>(&bytes).err(),
            Some(Error::Protocol {
                protocol: "wire",
                message: "expander entry exceeds the column layout",
            })
        );
    }

    #[test]
    fn reuse_past_virtual_layout_rejected() {
        let bytes = bundle_with_expander(
            &[fb::ColumnType::B64],
            &[fb::ColumnType::Bit; 64],
            &[
                fb::ExpansionEntryArgs {
                    kind: fb::ExpansionKind::ExpandBits,
                    count: 1,
                    storage: fb::ColumnType::B64,
                    phy_col_start: 0,
                },
                fb::ExpansionEntryArgs {
                    kind: fb::ExpansionKind::ReusePassThrough,
                    count: 1,
                    storage: fb::ColumnType::B64,
                    phy_col_start: 0,
                },
            ],
        );

        assert_eq!(
            deserialize_bundle::<Block128>(&bytes).err(),
            Some(Error::Protocol {
                protocol: "wire",
                message: "expander exceeds the virtual column layout",
            })
        );
    }

    #[test]
    fn expand_past_virtual_layout_rejected() {
        // one B64 column expands to 64 bits, one past the 63 declared
        let bytes = bundle_with_expander(
            &[fb::ColumnType::B64],
            &[fb::ColumnType::Bit; 63],
            &[fb::ExpansionEntryArgs {
                kind: fb::ExpansionKind::ExpandBits,
                count: 1,
                storage: fb::ColumnType::B64,
                phy_col_start: 0,
            }],
        );

        assert_eq!(
            deserialize_bundle::<Block128>(&bytes).err(),
            Some(Error::Protocol {
                protocol: "wire",
                message: "expander exceeds the virtual column layout",
            })
        );
    }

    #[test]
    fn reuse_expand_past_virtual_layout_rejected() {
        // 1 column passed through and its 64 bits make 65, past the 64
        // declared; by the B8 the reuse entry states they would make 9
        let bytes = bundle_with_expander(
            &[fb::ColumnType::B64],
            &[fb::ColumnType::Bit; 64],
            &[
                fb::ExpansionEntryArgs {
                    kind: fb::ExpansionKind::PassThrough,
                    count: 1,
                    storage: fb::ColumnType::B64,
                    phy_col_start: 0,
                },
                fb::ExpansionEntryArgs {
                    kind: fb::ExpansionKind::ReuseExpandBits,
                    count: 1,
                    storage: fb::ColumnType::B8,
                    phy_col_start: 0,
                },
            ],
        );

        assert_eq!(
            deserialize_bundle::<Block128>(&bytes).err(),
            Some(Error::Protocol {
                protocol: "wire",
                message: "expander exceeds the virtual column layout",
            })
        );
    }

    #[test]
    fn unknown_expansion_kind_rejected() {
        // count 2 runs past the 1 column declared, which the bounds
        // would report if they ran ahead of the kind
        let bytes = bundle_with_expander(
            &[fb::ColumnType::B64],
            &[fb::ColumnType::Bit; 64],
            &[fb::ExpansionEntryArgs {
                kind: fb::ExpansionKind(fb::ExpansionKind::ENUM_MAX + 1),
                count: 2,
                storage: fb::ColumnType::B64,
                phy_col_start: 0,
            }],
        );

        assert_eq!(
            deserialize_bundle::<Block128>(&bytes).err(),
            Some(Error::Protocol {
                protocol: "wire",
                message: "unknown ExpansionKind",
            })
        );
    }

    #[test]
    fn reuse_past_layout_rejected() {
        // the view of columns 1 and 2 ends one past the 2 declared; with the
        // 2 passed through it makes the 4 virtual columns stated
        let bytes = bundle_with_expander(
            &[fb::ColumnType::B64; 2],
            &[fb::ColumnType::B64; 4],
            &[
                fb::ExpansionEntryArgs {
                    kind: fb::ExpansionKind::PassThrough,
                    count: 2,
                    storage: fb::ColumnType::B64,
                    phy_col_start: 0,
                },
                fb::ExpansionEntryArgs {
                    kind: fb::ExpansionKind::ReusePassThrough,
                    count: 2,
                    storage: fb::ColumnType::B64,
                    phy_col_start: 1,
                },
            ],
        );

        assert_eq!(
            deserialize_bundle::<Block128>(&bytes).err(),
            Some(Error::Protocol {
                protocol: "wire",
                message: "expander entry exceeds the column layout",
            })
        );
    }

    #[test]
    fn chiplet_expander_entry_past_layout_rejected() {
        let mut fbb = FlatBufferBuilder::new();

        let name = fbb.create_string("expander");
        let column_layout = fbb.create_vector(&[fb::ColumnType::B64]);
        let virtual_column_layout = fbb.create_vector(&[fb::ColumnType::Bit; 64]);
        let constraint_ast = ast::serialize_ast(&mut fbb, &labelled_ast(&[]));

        let entry = fb::ExpansionEntry::create(
            &mut fbb,
            &fb::ExpansionEntryArgs {
                kind: fb::ExpansionKind::ExpandBits,
                count: 2,
                storage: fb::ColumnType::B64,
                phy_col_start: 0,
            },
        );

        let entries = fbb.create_vector(&[entry]);
        let virtual_expander = fb::VirtualExpander::create(
            &mut fbb,
            &fb::VirtualExpanderArgs {
                entries: Some(entries),
            },
        );

        let chiplet = fb::ChipletDef::create(
            &mut fbb,
            &fb::ChipletDefArgs {
                name: Some(name),
                column_layout: Some(column_layout),
                virtual_column_layout: Some(virtual_column_layout),
                virtual_expander: Some(virtual_expander),
                constraint_ast: Some(constraint_ast),
                ..Default::default()
            },
        );

        let chiplet_defs = fbb.create_vector(&[chiplet]);
        let main_layout = fbb.create_vector::<fb::ColumnType>(&[]);
        let main_ast = ast::serialize_ast(&mut fbb, &labelled_ast(&[]));

        let bundle = fb::ProgramBundle::create(
            &mut fbb,
            &fb::ProgramBundleArgs {
                version: WIRE_FORMAT_VERSION,
                name: Some(name),
                virtual_column_layout: Some(main_layout),
                constraint_ast: Some(main_ast),
                chiplet_defs: Some(chiplet_defs),
                ..Default::default()
            },
        );

        fbb.finish(bundle, None);

        assert_eq!(
            deserialize_bundle::<Block128>(fbb.finished_data()).err(),
            Some(Error::Protocol {
                protocol: "wire",
                message: "expander entry exceeds the column layout",
            })
        );
    }
}
