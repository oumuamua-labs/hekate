// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
// SPDX-License-Identifier: AGPL-3.0-only

//! The names a scribble test uses, which the crate root re-exports too.

pub use crate::apply::apply_mutation;
pub use crate::check::{
    Verdict, assert_all_caught, assert_all_caught_all_targets, check_single_mutation,
};
pub use crate::config::ScribbleConfig;
pub use crate::mutation::{Mutation, MutationKind};
pub use crate::strategy::mutation_strategy;
pub use crate::sweep::escaped_bit_flips;
pub use crate::target::Target;
