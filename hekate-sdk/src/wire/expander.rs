// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
// SPDX-License-Identifier: AGPL-3.0-only

use alloc::vec::Vec;
use flatbuffers::{Allocator, FlatBufferBuilder};
use hekate_core::errors::Result;
use hekate_core::trace::ColumnType;
use hekate_program::expander::{ExpansionEntry, VirtualExpander};

use super::wire_err;
use crate::generated::program as fb;
use crate::wire::trace::column_type_to_fb;

pub fn serialize_expander<'a, A: Allocator + 'a>(
    fbb: &mut FlatBufferBuilder<'a, A>,
    expander: &VirtualExpander,
) -> flatbuffers::WIPOffset<fb::VirtualExpander<'a>> {
    let specs = expander.expansion_entries();
    let entry_offsets: Vec<_> = specs
        .iter()
        .map(|entry| {
            let (kind, count, storage, phy_col_start) = match *entry {
                ExpansionEntry::ExpandBits { count, storage } => {
                    (fb::ExpansionKind::ExpandBits, count, storage, 0)
                }
                ExpansionEntry::PassThrough { count, storage } => {
                    (fb::ExpansionKind::PassThrough, count, storage, 0)
                }
                ExpansionEntry::ControlBits { count } => {
                    (fb::ExpansionKind::ControlBits, count, ColumnType::Bit, 0)
                }
                ExpansionEntry::ReusePassThrough {
                    phy_col_start,
                    count,
                    storage,
                } => (
                    fb::ExpansionKind::ReusePassThrough,
                    count,
                    storage,
                    phy_col_start,
                ),
                ExpansionEntry::ReuseExpandBits {
                    phy_col_start,
                    count,
                    storage,
                } => (
                    fb::ExpansionKind::ReuseExpandBits,
                    count,
                    storage,
                    phy_col_start,
                ),
            };

            fb::ExpansionEntry::create(
                fbb,
                &fb::ExpansionEntryArgs {
                    kind,
                    count: count as u32,
                    storage: column_type_to_fb(storage),
                    phy_col_start: phy_col_start as u32,
                },
            )
        })
        .collect();

    let entries = fbb.create_vector(&entry_offsets);

    fb::VirtualExpander::create(
        fbb,
        &fb::VirtualExpanderArgs {
            entries: Some(entries),
        },
    )
}

pub fn deserialize_expander(
    fb_exp: fb::VirtualExpander<'_>,
    physical_width: usize,
    virtual_width: usize,
) -> Result<VirtualExpander> {
    let fb_entries = fb_exp
        .entries()
        .ok_or(wire_err("missing expander entries"))?;

    let mut builder = VirtualExpander::new();
    let mut declared: Vec<ColumnType> = Vec::new();

    for i in 0..fb_entries.len() {
        let fb_entry = fb_entries.get(i);
        let count = fb_entry.count() as usize;
        let phy_col_start = fb_entry.phy_col_start() as usize;
        let storage = crate::wire::trace::column_type_from_fb(fb_entry.storage())?;

        let entry = match fb_entry.kind() {
            fb::ExpansionKind::ExpandBits => ExpansionEntry::ExpandBits { count, storage },
            fb::ExpansionKind::PassThrough => ExpansionEntry::PassThrough { count, storage },
            fb::ExpansionKind::ControlBits => ExpansionEntry::ControlBits { count },
            fb::ExpansionKind::ReusePassThrough => ExpansionEntry::ReusePassThrough {
                phy_col_start,
                count,
                storage,
            },
            fb::ExpansionKind::ReuseExpandBits => ExpansionEntry::ReuseExpandBits {
                phy_col_start,
                count,
                storage,
            },
            _ => return Err(wire_err("unknown ExpansionKind")),
        };

        let fresh = builder.num_physical_columns();

        let (start, cell) = match entry {
            ExpansionEntry::ExpandBits { storage, .. }
            | ExpansionEntry::PassThrough { storage, .. } => (fresh, Some(storage)),
            ExpansionEntry::ControlBits { .. } => (fresh, Some(ColumnType::Bit)),
            ExpansionEntry::ReusePassThrough { phy_col_start, .. }
            | ExpansionEntry::ReuseExpandBits { phy_col_start, .. } => {
                (phy_col_start, declared.get(phy_col_start).copied())
            }
        };

        let fits = start
            .checked_add(count)
            .is_some_and(|end| end <= physical_width);

        if !fits {
            return Err(wire_err("expander entry exceeds the column layout"));
        }

        let bits = match entry {
            ExpansionEntry::ExpandBits { .. } | ExpansionEntry::ReuseExpandBits { .. } => {
                cell.map_or(0, |ty| ty.byte_size() * 8)
            }
            ExpansionEntry::PassThrough { .. }
            | ExpansionEntry::ControlBits { .. }
            | ExpansionEntry::ReusePassThrough { .. } => 1,
        };

        // Bounded before the call, which allocates each column it adds
        let fits = count
            .checked_mul(bits)
            .and_then(|added| added.checked_add(builder.num_virtual_columns()))
            .is_some_and(|width| width <= virtual_width);

        if !fits {
            return Err(wire_err("expander exceeds the virtual column layout"));
        }

        builder = match entry {
            ExpansionEntry::ExpandBits { count, storage } => builder.expand_bits(count, storage),
            ExpansionEntry::PassThrough { count, storage } => builder.pass_through(count, storage),
            ExpansionEntry::ControlBits { count } => builder.control_bits(count),
            ExpansionEntry::ReusePassThrough {
                phy_col_start,
                count,
                ..
            } => builder.reuse_pass_through(phy_col_start, count),
            ExpansionEntry::ReuseExpandBits {
                phy_col_start,
                count,
                ..
            } => builder.reuse_expand_bits(phy_col_start, count),
        };

        if let Some(cell) = cell {
            declared.resize(builder.num_physical_columns(), cell);
        }
    }

    builder.build()
}
