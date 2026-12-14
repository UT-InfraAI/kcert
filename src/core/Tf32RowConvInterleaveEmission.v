(** Pass name of [contraction.tf32_row_conv_interleave]. Native emission uses the
    async-sync-proved composite (core/Tf32RowConvCompositeEmission.v; legacy
    printer retired in #1706 Wave 2). *)
From Stdlib Require Import Strings.String.
Open Scope string_scope.

Definition source_tf32_row_conv_interleave_pass_name : string := "contraction.tf32_row_conv_interleave".
