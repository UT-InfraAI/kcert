(** Pass name for [contraction.ordered_fp32_tiles_balanced].
    Proved sync-SMEM emission lives in [core/OrderedTileSmemCompositeEmission.v]. *)
From Stdlib Require Import Strings.String.
Open Scope string_scope.

Definition source_ordered_tile_balanced_pass_name : string := "contraction.ordered_fp32_tiles_balanced".
