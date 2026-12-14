// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
// SPDX-License-Identifier: AGPL-3.0-only

use alloc::vec::Vec;
use core::any::TypeId;
use hekate_core::config::{Config, MAX_TABLE_VARS};
use hekate_core::errors;
use hekate_core::ligero::RowEncoder;
use hekate_core::outer::OuterGeometry;
use hekate_crypto::{Digest, Hasher};
use hekate_math::{BinaryFieldExtras, HardwareField, TowerField};
use hekate_program::chiplet::ChipletDef;
use hekate_program::constraint::{ConstraintAst, ConstraintExpr, ExprId};
use hekate_program::digest::{self, ProgramId};
use hekate_program::expander::RingSwitchPlan;
use hekate_program::fixed_tree::{FixedSource, FixedTree};
use hekate_program::fold_pool::FoldPool;
use hekate_program::outer::{TableShape, table_plan};
use hekate_program::permutation::{
    RankTable, TableHeight, rank_clocks, validate_bus_tags, validate_fixed_selectors,
};
use hekate_program::predicate::LevelEntry;
use hekate_program::{Air, Program, validate_fixed_columns};
use tracing::instrument;

use crate::rejection::Rejection;

/// Rows of every table one proof commits: the main
/// table's, then each chiplet's in `chiplet_defs` order.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Heights {
    pub main_rows: usize,
    pub chiplet_rows: Vec<usize>,
}

/// Verifying keys of a fixed-tree program: the hasher its
/// roots were derived under, and each shape's row variables
/// in pool order with the fixed root derived at them.
struct FixedRoots {
    hasher: TypeId,
    keys: Vec<(Vec<usize>, Option<Vec<u8>>)>,
}

/// What verifying `program` under one `Config` needs before
/// any proof: chiplet definitions, table parts, ring-switch
/// plans, shapes without heights, the program id and keys.
pub struct PreparedProgram<F: TowerField> {
    pub(crate) config: Config,
    pub(crate) program_id: ProgramId,
    pub(crate) num_public_inputs: usize,
    pub(crate) main: ChipletDef<F>,
    pub(crate) main_plan: RingSwitchPlan,
    pub(crate) main_shape: TableShape,
    pub(crate) main_levels: Vec<Vec<LevelEntry>>,
    pub(crate) chiplets: Vec<ChipletDef<F>>,
    pub(crate) chiplet_plans: Vec<RingSwitchPlan>,
    pub(crate) chiplet_shapes: Vec<TableShape>,
    pub(crate) chiplet_levels: Vec<Vec<Vec<LevelEntry>>>,

    fixed_roots: Option<FixedRoots>,
}

impl<F: TowerField> PreparedProgram<F> {
    /// Checks `program` and `config` and derives what every
    /// proof of the program is verified against. Errs under
    /// `fixed_tree`, which prepares through [`Self::keyed`].
    pub fn new<P: Program<F>>(program: &P, config: &Config) -> errors::Result<Self> {
        if config.fixed_tree {
            return Err(errors::Error::Protocol {
                protocol: "verifier",
                message: "fixed_tree prepares through PreparedProgram::keyed",
            });
        }

        Self::checked(program, config)
    }

    pub fn program_id(&self) -> &ProgramId {
        &self.program_id
    }

    /// Returns every table's rank inputs, the main table's first,
    /// at `main_vars` and each chiplet's of `chiplet_vars`.
    pub(crate) fn rank_tables(
        &self,
        main_vars: usize,
        chiplet_vars: impl IntoIterator<Item = usize>,
    ) -> Vec<RankTable<'_, F>> {
        let main = RankTable {
            specs: &self.main.permutation_checks,
            fixed: self.main.pins(),
            height: TableHeight::Main(main_vars),
        };

        let chiplets = self
            .chiplets
            .iter()
            .zip(chiplet_vars)
            .map(|(def, num_vars)| RankTable {
                specs: &def.permutation_checks,
                fixed: def.pins(),
                height: TableHeight::Chiplet(Some(num_vars)),
            });

        [main].into_iter().chain(chiplets).collect()
    }

    /// Returns the fixed root keyed at `vars`, every table's
    /// row variables in pool order; `None` without `fixed_tree`.
    /// Rejects heights no key names and another hasher.
    pub(crate) fn fixed_root<H: Hasher>(
        &self,
        vars: impl Iterator<Item = usize> + Clone,
    ) -> Result<Option<H::Digest>, Rejection> {
        let Some(roots) = &self.fixed_roots else {
            return Ok(None);
        };

        if roots.hasher != TypeId::of::<H>() {
            return Err(Rejection::Program(errors::Error::Protocol {
                protocol: "verifier",
                message: "fixed roots keyed under another hasher",
            }));
        }

        let key = roots
            .keys
            .iter()
            .find(|(key, _)| key.iter().copied().eq(vars.clone()));

        match key {
            None => Err(Rejection::Malformed(errors::Error::Protocol {
                protocol: "verifier",
                message: "proof heights name no keyed fixed root",
            })),
            Some((_, None)) => Ok(None),
            Some((_, Some(bytes))) => {
                H::Digest::from_slice(bytes)
                    .map(Some)
                    .ok_or(Rejection::Program(errors::Error::Protocol {
                        protocol: "verifier",
                        message: "keyed fixed root of another digest width",
                    }))
            }
        }
    }

    fn checked<P: Program<F>>(program: &P, config: &Config) -> errors::Result<Self> {
        if config.num_queries == 0 {
            return Err(errors::Error::Protocol {
                protocol: "verifier",
                message: "num_queries cannot be zero",
            });
        }

        config.check_fold()?;

        // One read: the id hashes the table the proofs are checked against
        let main = ChipletDef::from_main_table(program)?;
        let chiplets = program.chiplet_defs()?;
        let inline_chiplets = program.inline_chiplets()?;
        let num_public_inputs = program.num_public_inputs();

        for def in [&main].into_iter().chain(&chiplets).chain(&inline_chiplets) {
            check_cell_columns(def.statics().ast)?;
        }

        for def in [&main].into_iter().chain(&chiplets) {
            validate_fixed_columns(def.pins(), Air::<F>::virtual_column_layout(def), None)?;
            validate_fixed_selectors(&def.permutation_checks, def.pins())?;
        }

        let endpoints = main
            .permutation_checks
            .iter()
            .chain(chiplets.iter().flat_map(|def| &def.permutation_checks))
            .map(|(bus_id, spec)| (bus_id.as_str(), spec));

        validate_bus_tags::<F>(endpoints)?;

        let main_statics = main.statics();
        let (main_shape, main_levels) = TableShape::leveled(&main, &main_statics, config)?;
        let main_plan = table_plan(&main, &main_statics, &main_shape, config)?;

        check_next_reads(main_statics.ast, &main_plan)?;

        let mut chiplet_plans = Vec::with_capacity(chiplets.len());
        let mut chiplet_shapes = Vec::with_capacity(chiplets.len());
        let mut chiplet_levels = Vec::with_capacity(chiplets.len());

        for def in &chiplets {
            let statics = def.statics();
            let (shape, levels) = TableShape::leveled(def, &statics, config)?;
            let plan = table_plan(def, &statics, &shape, config)?;

            check_next_reads(statics.ast, &plan)?;

            chiplet_plans.push(plan);
            chiplet_shapes.push(shape);
            chiplet_levels.push(levels);
        }

        let program_id = digest::program_id_from_parts(
            &main,
            num_public_inputs,
            &chiplets,
            &inline_chiplets,
            &program.inline_chiplet_kernels(),
        );

        Ok(Self {
            config: config.clone(),
            program_id,
            num_public_inputs,
            main,
            main_plan,
            main_shape,
            main_levels,
            chiplets,
            chiplet_plans,
            chiplet_shapes,
            chiplet_levels,
            fixed_roots: None,
        })
    }
}

impl<F: TowerField + HardwareField> PreparedProgram<F> {
    /// [`Self::new`] under `fixed_tree`, keyed at each of `shapes`
    /// by its fixed root, derived once under `H`. Errs without
    /// the flag, without shapes and on shapes the program refuses.
    #[instrument(skip_all, level = "trace", name = "PreparedProgram::keyed")]
    pub fn keyed<P: Program<F>, H: Hasher>(
        program: &P,
        config: &Config,
        shapes: &[Heights],
    ) -> errors::Result<Self> {
        if !config.fixed_tree || shapes.is_empty() {
            return Err(errors::Error::Protocol {
                protocol: "verifier",
                message: "keyed preparation takes fixed_tree and one shape or more",
            });
        }

        let prepared = Self::checked(program, config)?;

        let keys = shapes
            .iter()
            .map(|shape| {
                let (main_vars, mut vars) = prepared.shape_vars(shape)?;
                let root = prepared.derive_root::<H>(main_vars, &vars)?;

                vars.push(main_vars);

                Ok((vars, root.map(|root| root.as_ref().to_vec())))
            })
            .collect::<errors::Result<Vec<_>>>()?;

        Ok(Self {
            fixed_roots: Some(FixedRoots {
                hasher: TypeId::of::<H>(),
                keys,
            }),
            ..prepared
        })
    }

    fn shape_vars(&self, shape: &Heights) -> errors::Result<(usize, Vec<usize>)> {
        if shape.chiplet_rows.len() != self.chiplets.len() {
            return Err(errors::Error::Protocol {
                protocol: "verifier",
                message: "shape's chiplet count differs from the program's",
            });
        }

        let vars = |rows: usize| {
            let num_vars = rows.trailing_zeros() as usize;
            match rows.is_power_of_two() && num_vars <= MAX_TABLE_VARS {
                true => Ok(num_vars),
                false => Err(errors::Error::Protocol {
                    protocol: "verifier",
                    message: "shape's rows are no power of two within the height bound",
                }),
            }
        };

        let chiplet_vars = shape
            .chiplet_rows
            .iter()
            .map(|&rows| vars(rows))
            .collect::<errors::Result<Vec<_>>>()?;

        Ok((vars(shape.main_rows)?, chiplet_vars))
    }

    fn derive_root<H: Hasher>(
        &self,
        main_vars: usize,
        chiplet_vars: &[usize],
    ) -> errors::Result<Option<H::Digest>> {
        let main_layout = Air::<F>::virtual_column_layout(&self.main);
        validate_fixed_columns(self.main.pins(), main_layout, Some(main_vars))?;

        for (def, &num_vars) in self.chiplets.iter().zip(chiplet_vars) {
            validate_fixed_columns(
                def.pins(),
                Air::<F>::virtual_column_layout(def),
                Some(num_vars),
            )?;
        }

        let heights: Vec<(&RingSwitchPlan, usize)> = self
            .chiplet_plans
            .iter()
            .zip(chiplet_vars.iter().copied())
            .chain([(&self.main_plan, main_vars)])
            .collect();

        let pool = FoldPool::new(&heights, &self.config)?;
        let clocks = rank_clocks(&self.rank_tables(main_vars, chiplet_vars.iter().copied()))?;

        let sources: Vec<FixedSource<'_, F>> = self
            .chiplets
            .iter()
            .zip(&clocks[1..])
            .map(|(def, clocks)| FixedSource {
                layout: Air::<F>::column_layout(def),
                expander: Air::<F>::virtual_expander(def),
                pins: def.pins(),
                clocks,
            })
            .chain([FixedSource {
                layout: Air::<F>::column_layout(&self.main),
                expander: Air::<F>::virtual_expander(&self.main),
                pins: self.main.pins(),
                clocks: &clocks[0],
            }])
            .collect();

        FixedTree::<H>::root(&pool, &sources)
    }
}

/// State one thread reuses across verifies:
/// the outer encoder of the last geometry seen.
pub struct VerifierScratch<F> {
    outer: Option<(OuterGeometry, RowEncoder<F>)>,
}

impl<F: BinaryFieldExtras + HardwareField> VerifierScratch<F> {
    pub fn new() -> Self {
        Self { outer: None }
    }

    pub(crate) fn encoder(&mut self, geom: &OuterGeometry) -> errors::Result<&RowEncoder<F>> {
        let entry = match self.outer.take() {
            Some((cached, encoder)) if cached == *geom => (cached, encoder),
            _ => (*geom, RowEncoder::new(geom)?),
        };

        Ok(&self.outer.insert(entry).1)
    }
}

impl<F: BinaryFieldExtras + HardwareField> Default for VerifierScratch<F> {
    fn default() -> Self {
        Self::new()
    }
}

/// Errs unless `plan` ships a claim for each next-row cell
/// of `ast`. The match has no wildcard arm: a new expression
/// kind fails to compile until it says whether it reads one.
fn check_next_reads<F: TowerField>(
    ast: &ConstraintAst<F>,
    plan: &RingSwitchPlan,
) -> errors::Result<()> {
    let slots = plan.next_slots();

    for id in 0..ast.arena.len() as u32 {
        let shipped = match ast.arena.get(ExprId(id)) {
            ConstraintExpr::Cell(cell) if cell.next_row => {
                slots.get(cell.col_idx).copied().flatten().is_some()
            }
            ConstraintExpr::Cell(_)
            | ConstraintExpr::Const(_)
            | ConstraintExpr::Add(..)
            | ConstraintExpr::Mul(..)
            | ConstraintExpr::Scale(..)
            | ConstraintExpr::Sum(_) => true,
        };

        if !shipped {
            return Err(errors::Error::Protocol {
                protocol: "verifier",
                message: "AST reads a next-row cell its plan ships no claim for",
            });
        }
    }

    Ok(())
}

/// Errs on a cell past `u32::MAX`, since the program id writes
/// a column in four bytes and a wider one would name another.
/// The match has no wildcard arm, as in `check_next_reads`.
fn check_cell_columns<F: TowerField>(ast: &ConstraintAst<F>) -> errors::Result<()> {
    for id in 0..ast.arena.len() as u32 {
        let fits = match ast.arena.get(ExprId(id)) {
            ConstraintExpr::Cell(cell) => u32::try_from(cell.col_idx).is_ok(),
            ConstraintExpr::Const(_)
            | ConstraintExpr::Add(..)
            | ConstraintExpr::Mul(..)
            | ConstraintExpr::Scale(..)
            | ConstraintExpr::Sum(_) => true,
        };

        if !fits {
            return Err(errors::Error::Protocol {
                protocol: "verifier",
                message: "AST reads a column past u32::MAX, which the program id cannot write",
            });
        }
    }

    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use alloc::sync::Arc;
    use core::sync::atomic::{AtomicBool, Ordering};
    use hekate_core::trace::ColumnType;
    use hekate_crypto::DefaultHasher;
    use hekate_math::Block128;
    use hekate_program::Air;
    use hekate_program::constraint::ConstraintAst;
    use hekate_program::constraint::builder::ConstraintSystem;

    type F = Block128;

    #[derive(Clone, Default)]
    struct OrderDependent {
        chiplets_read: Arc<AtomicBool>,
    }

    impl Air<F> for OrderDependent {
        fn column_layout(&self) -> &[ColumnType] {
            &[ColumnType::B32, ColumnType::B32]
        }

        fn constraint_ast(&self) -> ConstraintAst<F> {
            let cs = ConstraintSystem::<F>::new();
            cs.constrain(cs.col(0) + cs.col(1));

            if self.chiplets_read.load(Ordering::Relaxed) {
                cs.constrain(cs.col(0) * cs.col(1));
            }

            cs.build()
        }
    }

    impl Program<F> for OrderDependent {
        fn chiplet_defs(&self) -> errors::Result<Vec<ChipletDef<F>>> {
            self.chiplets_read.store(true, Ordering::Relaxed);

            Ok(Vec::new())
        }
    }

    #[derive(Clone)]
    struct Narrowed;

    impl Air<F> for Narrowed {
        fn column_layout(&self) -> &[ColumnType] {
            &[ColumnType::B32, ColumnType::B128]
        }

        fn virtual_column_layout(&self) -> &[ColumnType] {
            &[ColumnType::B32, ColumnType::B64]
        }

        fn constraint_ast(&self) -> ConstraintAst<F> {
            ConstraintSystem::<F>::new().build()
        }
    }

    impl Program<F> for Narrowed {}

    #[derive(Clone)]
    struct Column(usize);

    impl Air<F> for Column {
        fn column_layout(&self) -> &[ColumnType] {
            &[ColumnType::B32]
        }

        fn constraint_ast(&self) -> ConstraintAst<F> {
            let cs = ConstraintSystem::<F>::new();
            cs.constrain(cs.col(self.0));

            cs.build()
        }
    }

    impl Program<F> for Column {}

    /// Main table on column 0, inlining chiplet on column `.0`.
    #[derive(Clone)]
    struct Inlined(usize);

    impl Air<F> for Inlined {
        fn column_layout(&self) -> &[ColumnType] {
            &[ColumnType::B32]
        }

        fn constraint_ast(&self) -> ConstraintAst<F> {
            Column(0).constraint_ast()
        }

        fn inline_chiplets(&self) -> errors::Result<Vec<ChipletDef<F>>> {
            Ok(vec![ChipletDef::from_air(&Column(self.0))?])
        }
    }

    impl Program<F> for Inlined {}

    #[derive(Clone, Debug)]
    struct Twin(DefaultHasher);

    impl Hasher for Twin {
        type Digest = <DefaultHasher as Hasher>::Digest;

        fn new() -> Self {
            Self(DefaultHasher::new())
        }

        fn update(&mut self, data: &[u8]) {
            self.0.update(data);
        }

        fn finalize(self) -> Self::Digest {
            self.0.finalize()
        }

        fn finalize_reset(&mut self) -> Self::Digest {
            self.0.finalize_reset()
        }
    }

    fn keyed_config() -> Config {
        Config {
            fixed_tree: true,
            fold_arity_log: 1,
            early_stop_vars: 1,
            ..Config::dev()
        }
    }

    #[test]
    fn program_id_binds_checked_main_table() {
        let program = OrderDependent::default();
        let prepared = PreparedProgram::new(&program, &Config::default()).unwrap();
        let audited = digest::program_id::<F, _>(&OrderDependent::default()).unwrap();

        assert_eq!(prepared.main.ast().roots.len(), 1);
        assert_ne!(prepared.program_id, audited);
        assert_eq!(
            prepared.program_id,
            digest::program_id_from_parts(&prepared.main, 0, &[], &[], &[])
        );
    }

    #[test]
    fn plan_without_next_row_slot_rejected() {
        let cs = ConstraintSystem::<F>::new();
        cs.constrain(cs.next(1) + cs.col(0));

        let ast = cs.build();
        let layout = [ColumnType::B32; 2];

        let shipped = RingSwitchPlan::new(&layout, None, 0, 0, &[false, true]).unwrap();
        let unshipped = RingSwitchPlan::new(&layout, None, 0, 0, &[false; 2]).unwrap();

        assert_eq!(check_next_reads(&ast, &shipped), Ok(()));
        assert_eq!(
            check_next_reads(&ast, &unshipped),
            Err(errors::Error::Protocol {
                protocol: "verifier",
                message: "AST reads a next-row cell its plan ships no claim for",
            })
        );
    }

    #[test]
    fn prepare_rejects_stated_virtual_layout() {
        assert_eq!(
            PreparedProgram::new(&Narrowed, &Config::default()).err(),
            Some(errors::Error::Protocol {
                protocol: "chiplet",
                message: "virtual_column_layout does not match column_layout and virtual_expander",
            })
        );
    }

    #[cfg(target_pointer_width = "64")]
    #[test]
    fn prepare_refuses_column_past_u32() {
        assert_eq!(
            PreparedProgram::new(&Column(u32::MAX as usize + 1), &Config::default()).err(),
            Some(errors::Error::Protocol {
                protocol: "verifier",
                message: "AST reads a column past u32::MAX, which the program id cannot write",
            })
        );
    }

    #[cfg(target_pointer_width = "64")]
    #[test]
    fn prepare_refuses_inline_column_past_u32() {
        assert!(PreparedProgram::new(&Inlined(0), &Config::default()).is_ok());
        assert_eq!(
            PreparedProgram::new(&Inlined(u32::MAX as usize + 1), &Config::default()).err(),
            Some(errors::Error::Protocol {
                protocol: "verifier",
                message: "AST reads a column past u32::MAX, which the program id cannot write",
            })
        );
    }

    #[test]
    fn prepare_refuses_fixed_tree() {
        assert_eq!(
            PreparedProgram::new(&OrderDependent::default(), &keyed_config()).err(),
            Some(errors::Error::Protocol {
                protocol: "verifier",
                message: "fixed_tree prepares through PreparedProgram::keyed",
            })
        );
    }

    #[test]
    fn keyed_refuses_unkeyed_inputs() {
        let program = OrderDependent::default();

        let shape = |main_rows, chiplet_rows| Heights {
            main_rows,
            chiplet_rows,
        };

        let keyed = |config: &Config, shapes: &[Heights]| {
            PreparedProgram::keyed::<_, DefaultHasher>(&program, config, shapes).err()
        };

        let refusal = |message| {
            Some(errors::Error::Protocol {
                protocol: "verifier",
                message,
            })
        };

        let unkeyed = refusal("keyed preparation takes fixed_tree and one shape or more");
        let off_bound = refusal("shape's rows are no power of two within the height bound");

        assert_eq!(keyed(&Config::dev(), &[shape(16, vec![])]), unkeyed);
        assert_eq!(keyed(&keyed_config(), &[]), unkeyed);

        for rows in [0, 24, 1 << (MAX_TABLE_VARS + 1)] {
            assert_eq!(keyed(&keyed_config(), &[shape(rows, vec![])]), off_bound);
        }

        assert_eq!(
            keyed(&keyed_config(), &[shape(16, vec![16])]),
            refusal("shape's chiplet count differs from the program's")
        );
    }

    #[test]
    fn keyed_root_names_its_shapes() {
        let shape = Heights {
            main_rows: 16,
            chiplet_rows: vec![],
        };

        let prepared = PreparedProgram::keyed::<_, DefaultHasher>(
            &OrderDependent::default(),
            &keyed_config(),
            &[shape],
        )
        .unwrap();

        assert_eq!(
            prepared.fixed_root::<DefaultHasher>([4].into_iter()),
            Ok(None)
        );
        assert_eq!(
            prepared.fixed_root::<DefaultHasher>([5].into_iter()),
            Err(Rejection::Malformed(errors::Error::Protocol {
                protocol: "verifier",
                message: "proof heights name no keyed fixed root",
            }))
        );
        assert_eq!(
            prepared.fixed_root::<Twin>([4].into_iter()),
            Err(Rejection::Program(errors::Error::Protocol {
                protocol: "verifier",
                message: "fixed roots keyed under another hasher",
            }))
        );
    }

    #[test]
    fn prepare_refuses_four_ary_under_zero_knowledge() {
        let config = Config {
            merkle_arity: hekate_crypto::merkle::MerkleArity::Four,
            ..Config::default()
        };

        assert_eq!(
            PreparedProgram::new(&OrderDependent::default(), &config).err(),
            Some(hekate_core::config::Error::FourAryUnderZeroKnowledge.into())
        );
    }
}
