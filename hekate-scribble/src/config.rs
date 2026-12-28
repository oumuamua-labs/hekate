// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
// SPDX-License-Identifier: AGPL-3.0-only

//! A [`ScribbleConfig`] says what a run may change, by table, column, row and
//! kind of tamper, and how many random tampers it tries. Each filter narrows
//! the run, and an empty list allows everything.
//!
//! # Examples
//!
//! ```
//! use hekate_scribble::config::ScribbleConfig;
//! use hekate_scribble::{MutationKind, Target};
//!
//! // 512 random bit flips in the main trace, none of them in column 3
//! let config = ScribbleConfig::default()
//!     .target(Target::Main)
//!     .mutations([MutationKind::BitFlip])
//!     .exclude_cols([3])
//!     .cases(512);
//!
//! assert!(config.is_col_allowed(2));
//! assert!(!config.is_col_allowed(3));
//! ```

use crate::mutation::MutationKind;
use crate::target::Target;

/// What a run may change, and how many random tampers it tries. The default
/// allows everything and tries 256. Kinds that write whole rows ignore column
/// filters, and kinds that write whole columns ignore row filters.
#[derive(Clone, Debug)]
pub struct ScribbleConfig {
    cases: u32,
    targets: Vec<Target>,
    kinds: Vec<MutationKind>,
    include_cols: Vec<usize>,
    exclude_cols: Vec<usize>,
    include_rows: Vec<usize>,
    exclude_rows: Vec<usize>,
}

impl Default for ScribbleConfig {
    fn default() -> Self {
        Self {
            cases: 256,
            targets: Vec::new(),
            kinds: Vec::new(),
            include_cols: Vec::new(),
            exclude_cols: Vec::new(),
            include_rows: Vec::new(),
            exclude_rows: Vec::new(),
        }
    }
}

impl ScribbleConfig {
    /// Sets how many random tampers a run tries.
    /// Those that change no cell do not count.
    pub fn cases(mut self, cases: u32) -> Self {
        self.cases = cases;
        self
    }

    /// Limits the run to one table.
    pub fn target(mut self, target: Target) -> Self {
        self.targets = vec![target];
        self
    }

    /// Limits the run to these tables.
    pub fn targets<I: IntoIterator<Item = Target>>(mut self, targets: I) -> Self {
        self.targets = targets.into_iter().collect();
        self
    }

    /// Limits a random run to these kinds of tamper.
    pub fn mutations<I: IntoIterator<Item = MutationKind>>(mut self, kinds: I) -> Self {
        self.kinds = kinds.into_iter().collect();
        self
    }

    /// Limits the run to the columns at these positions in each trace.
    pub fn include_cols<I: IntoIterator<Item = usize>>(mut self, cols: I) -> Self {
        self.include_cols = cols.into_iter().collect();
        self
    }

    /// Leaves out the columns at these positions in each trace.
    pub fn exclude_cols<I: IntoIterator<Item = usize>>(mut self, cols: I) -> Self {
        self.exclude_cols = cols.into_iter().collect();
        self
    }

    /// Limits the run to these rows.
    pub fn include_rows<I: IntoIterator<Item = usize>>(mut self, rows: I) -> Self {
        self.include_rows = rows.into_iter().collect();
        self
    }

    /// Leaves out these rows.
    pub fn exclude_rows<I: IntoIterator<Item = usize>>(mut self, rows: I) -> Self {
        self.exclude_rows = rows.into_iter().collect();
        self
    }

    /// Gives the number of random tampers that [`Self::cases`] sets.
    pub fn case_count(&self) -> u32 {
        self.cases
    }

    /// Tests whether the run may change `target`.
    pub fn is_target_allowed(&self, target: Target) -> bool {
        self.targets.is_empty() || self.targets.contains(&target)
    }

    /// Tests whether the run may draw tampers of `kind`.
    pub fn is_kind_allowed(&self, kind: MutationKind) -> bool {
        self.kinds.is_empty() || self.kinds.contains(&kind)
    }

    /// Tests whether the column filters let `col` through.
    pub fn is_col_allowed(&self, col: usize) -> bool {
        if !self.include_cols.is_empty() && !self.include_cols.contains(&col) {
            return false;
        }

        !self.exclude_cols.contains(&col)
    }

    /// Tests whether the row filters let `row` through.
    pub fn is_row_allowed(&self, row: usize) -> bool {
        if !self.include_rows.is_empty() && !self.include_rows.contains(&row) {
            return false;
        }

        !self.exclude_rows.contains(&row)
    }
}
