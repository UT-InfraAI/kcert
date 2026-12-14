(** Decoded source forms for the original 382-by-382 pool and ordered channel sum. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import RuntimeBinding RuntimeTypes Scalar ScalarOps NormalizedPrimitive
  StructuredIR FloatingBits FloatingOps.
From Kcert.Analyses.execution Require Import StructuredEquality.
From Kcert.Analyses.samefusion Require Import OrderedPoolTapTrace OrderedPoolSourceFold
  OrderedPoolCallerAddresses.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax.
From Kcert.Analyses.winograd Require Import WinogradBlock.
Import ListNotations.
Open Scope nat_scope.

Definition opc65_index_constants first (words:list Z) :=
  map (fun '(id,word) => ScalarInstruction id (tc_op (Constant word) [] Index) [])
    (combine (seq first (length words)) words).

Definition opc65_float_constants first (words:list Z) :=
  map (fun '(id,word) => FloatingInstruction id (FloatConstant Binary32 word) [])
    (combine (seq first (length words)) words).

Definition opc65_decoded_instruction instruction :=
  match instruction with
  | ScalarInstruction id op operands =>
      match scalar_instruction op with
      | Binary Add | Binary Mul => ScalarInstruction id
          (scalar_declaration (scalar_instruction op) (scalar_operands op) (scalar_result op)
             [OverflowFlags false false]) operands
      | _ => instruction end
  | _ => instruction end.

Definition opc65_decoded_program inputs results program :=
  map opc65_decoded_instruction (wb_instructions inputs results program).

Definition opc65_pool_syntax : warp_fold_syntax :=
  {| wf_root:=opc65_index_constants 4 [0;1;64;145924;9025;16;95;4;382;4;4]%Z ++
      opc65_float_constants 15 [0;1065353216;3212836864;0;1098907648]%Z;
     wf_zero:=4; wf_one:=5; wf_rows:=3; wf_row:=20;
     wf_row_prefix:=opc65_decoded_program [20;6;7;8] [21;22;23] opc65_pool_row_program;
     wf_columns:=8; wf_column:=24; wf_column_prefix:=[LoadInstruction 25 1 [21]];
     wf_count:=9; wf_induction:=26; wf_arguments:=[27]; wf_initial:=[18]; wf_results:=[42];
     wf_types:=[FloatingType Binary32]; wf_yields:=[41];
     wf_body:=opc65_decoded_program [24;10;26;11;13;14;12;22;0;25;27] (seq 28 14) opc_serial_tap_program;
     wf_tail:=opc65_decoded_program [42;19;15;16;17] (seq 43 8) opc_average_sigmoid_program ++
       [opc65_decoded_instruction (ScalarInstruction 51 (tc_index_op Add) [23;24])];
     wf_view:=2; wf_value:=50; wf_index:=51 |}.

Definition opc65_channels_syntax : warp_fold_syntax :=
  {| wf_root:=opc65_index_constants 3 [0;1;9025;64;9025;577600]%Z ++ opc65_float_constants 9 [0]%Z;
     wf_zero:=3; wf_one:=4; wf_rows:=2; wf_row:=10;
     wf_row_prefix:=opc65_decoded_program [10;8;5] [11;12] opc65_separate_row_program;
     wf_columns:=5; wf_column:=13; wf_column_prefix:=[];
     wf_count:=6; wf_induction:=14; wf_arguments:=[15]; wf_initial:=[9]; wf_results:=[21];
     wf_types:=[FloatingType Binary32]; wf_yields:=[20];
     wf_body:=opc65_decoded_program [14;7;11;13;0] (seq 16 4) opc65_consumer_load_program ++
       [FloatingInstruction 20 opc_add32 [15;19]];
     wf_tail:=[opc65_decoded_instruction (ScalarInstruction 22 (tc_index_op Add) [12;13])];
     wf_view:=1; wf_value:=21; wf_index:=22 |}.

Definition opc65_fused_tap_ids := [0;45;44;27;5;6] ++ seq 13 14.

Definition opc65_fused_syntax : warp_fold_syntax :=
  {| wf_root:=opc65_index_constants 5 [0;1;9025;64;4;145924;95;1528;2;3;382;383;384;385;764;765;766;767;1146;1147;1148;1149]%Z ++
       opc65_float_constants 27 [0;1098907648;1065353216;3212836864]%Z;
     wf_zero:=5; wf_one:=6; wf_rows:=4; wf_row:=31;
     wf_row_prefix:=opc65_decoded_program [31;8;7] [32;33] opc65_separate_row_program;
     wf_columns:=7; wf_column:=34;
     wf_column_prefix:=opc65_decoded_program [34;11;12;9] (seq 35 5) opc65_fused_position_program;
     wf_count:=8; wf_induction:=40; wf_arguments:=[41]; wf_initial:=[27]; wf_results:=[119];
     wf_types:=[FloatingType Binary32]; wf_yields:=[118];
     wf_body:=opc65_decoded_program [32;40;10;39;1] (seq 42 4) opc65_fused_window_header ++
       opc65_decoded_program opc65_fused_tap_ids (seq 46 64) opc_inline_window_program ++
       opc65_decoded_program [109;28;27;29;30] (seq 110 8) opc_average_sigmoid_program ++
       [FloatingInstruction 118 opc_add32 [41;117]];
     wf_tail:=[opc65_decoded_instruction (ScalarInstruction 120 (tc_index_op Add) [33;34])];
     wf_view:=3; wf_value:=119; wf_index:=120 |}.

Definition opc65_canonical_sources_check producer reducer fused :=
  structured_region_equalb producer (wf_kernel opc65_pool_syntax) &&
  structured_region_equalb reducer (wf_kernel opc65_channels_syntax) &&
  structured_region_equalb fused (wf_kernel opc65_fused_syntax).

Theorem opc65_canonical_sources_checked producer reducer fused :
  opc65_canonical_sources_check producer reducer fused = true ->
  producer = wf_kernel opc65_pool_syntax /\ reducer = wf_kernel opc65_channels_syntax /\ fused = wf_kernel opc65_fused_syntax.
Proof.
  unfold opc65_canonical_sources_check; repeat rewrite andb_true_iff.
  intros [[A B] F]; repeat split; now apply structured_region_equalb_spec.
Qed.
