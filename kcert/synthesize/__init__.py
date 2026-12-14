"""Untrusted AST-level candidate IR synthesizers (strictly on normalized JSON AST)."""
from __future__ import annotations

from kcert.synthesize.expand import (
    EXPANDERS,
    synthesize_bn_split_stats,
    synthesize_collapse_conv_transpose_mean,
    synthesize_nhwc_layout,
    synthesize_space_to_depth,
    synthesize_split_k,
    synthesize_winograd_f2x2,
)
from kcert.synthesize.horizontal import synthesize_horizontal_fusion
from kcert.synthesize.inline_producer import synthesize_inline_producer
from kcert.synthesize.same_group import synthesize_same_group_fusion
from kcert.synthesize.same_index import synthesize_same_index_fusion

SYNTHESIZERS = {
    "same_index": synthesize_same_index_fusion,
    "horizontal": synthesize_horizontal_fusion,
    "inline_producer": synthesize_inline_producer,
    "same_group": synthesize_same_group_fusion,
}

__all__ = [
    "EXPANDERS",
    "SYNTHESIZERS",
    "synthesize_bn_split_stats",
    "synthesize_collapse_conv_transpose_mean",
    "synthesize_horizontal_fusion",
    "synthesize_inline_producer",
    "synthesize_nhwc_layout",
    "synthesize_same_group_fusion",
    "synthesize_same_index_fusion",
    "synthesize_space_to_depth",
    "synthesize_split_k",
    "synthesize_winograd_f2x2",
]
