(** Pass name of [contraction.tf32_row_conv_epilogue]. Native emission uses the
    async-sync-proved composites (core/Tf32RowConvCompositeEmission.v and
    core/Tf32ConvCompositeEmission.v; legacy printer retired in #1706 Wave 2). *)
From Stdlib Require Import Strings.String.
Open Scope string_scope.

Definition source_tf32_row_conv_epilogue_pass_name : string := "contraction.tf32_row_conv_epilogue".
