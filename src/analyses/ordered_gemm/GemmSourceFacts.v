(** Structural facts established by the ordered GEMM source template check. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps RuntimeTypes StructuredIR FloatingBits FloatingCompute FloatingOps.
From Kcert.Spec.machine Require Import OrderedTileGemm.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate.
From Kcert.Analyses.ordered_gemm Require Import GemmSourceTemplate.
Import ListNotations.
Open Scope nat_scope.

Record gm_source_facts f arith syntax ids d : Prop := {
  gsf_body:map tc_erase (wf_body syntax)=gm_body_template f arith syntax ids;
  gsf_row:map tc_erase (wf_row_prefix syntax)=gm_row_template f syntax ids;
  gsf_column:wf_column_prefix syntax=[];
  gsf_tail:map tc_erase (wf_tail syntax)=gm_tail_template (gm_mask_of syntax) syntax ids;
  gsf_index:wf_index syntax=gid_cidx ids;
  gsf_arguments:wf_arguments syntax=[nth 0 (wf_arguments syntax) 0];
  gsf_yields:wf_yields syntax=[gid_next ids];
  gsf_results:wf_results syntax=[gm_fold_result (gm_mask_of syntax) syntax ids];
  gsf_types:wf_types syntax=[FloatingType Binary32];
  gsf_initial:exists init,wf_initial syntax=[init] /\ tc_root_float_zero (wf_root syntax) init=true;
  gsf_zero:tc_constant_is (wf_root syntax) (wf_zero syntax) Index 0=true;
  gsf_one:tc_constant_is (wf_root syntax) (wf_one syntax) Index 1=true;
  gsf_pitch:tc_constant_is (wf_root syntax) (gid_pitch ids) Index (Z.of_nat (gmd_pitch d))=true;
  gsf_columns_constant:tc_constant_is (wf_root syntax) (gid_columns ids) Index (Z.of_nat (gmd_columns d))=true;
  gsf_bpitch:gf_bt f=true -> tc_constant_is (wf_root syntax) (gid_bpitch ids) Index (Z.of_nat (gmd_bpitch d))=true;
  gsf_bpitch_absent:gf_bt f=false -> gmd_bpitch d=0;
  gsf_brows:gf_batched f=true -> tc_constant_is (wf_root syntax) (gid_brows ids) Index (Z.of_nat (gmd_brows d))=true;
  gsf_bstride:gf_batched f=true -> tc_constant_is (wf_root syntax) (gid_bstride ids) Index (Z.of_nat (gmd_bstride d))=true;
  gsf_brows_positive:gf_batched f=true -> 0<gmd_brows d;
  gsf_batch_absent:gf_batched f=false -> gmd_brows d=0 /\ gmd_bstride d=0;
  gsf_columns:wf_columns syntax=gid_columns ids;
  gsf_columns_positive:0<gmd_columns d;
  gsf_distinct:tc_distinctb (gm_checked_ids f arith syntax ids)=true;
  gsf_root:tc_root_constantsb (wf_root syntax)=true;
  gsf_astride:gf_ab f=true -> tc_constant_is (wf_root syntax) (gid_astride ids) Index (Z.of_nat (gmd_astride d))=true;
  gsf_astride_absent:gf_ab f=false -> gmd_astride d=0;
  gsf_ab_batched:gf_ab f=true -> gf_batched f=true;
  gsf_split:gm_split_checkb arith (wf_root syntax) ids=true}.   (* the split body's word constants (#433) *)

Theorem gm_source_checkb_sound : forall f arith syntax ids d,gm_source_checkb f arith syntax ids d=true ->
  gm_source_facts f arith syntax ids d.
Proof.
  intros f arith syntax ids d Checked;unfold gm_source_checkb,gm_bpitch_checkb,gm_batch_checkb,gm_astride_checkb in Checked;
    rewrite !tc_fast_z_spec in Checked.
  repeat rewrite Bool.andb_true_iff in Checked.
  destruct Checked as [[[[[[[[[[[[[[[[[[[[Body Row] Column] Tail] Index] Arguments] Yields] Results] Types] Initial]
    Zero] One] Pitch] Columns] BPitch] Batch] Split] ColumnsId] ColumnsPositive] Distinct] Root].
  destruct Batch as [Batch AStride].
  apply tc_instructions_equalb_spec in Body,Row,Column,Tail.
  unfold tc_nat_listb in Arguments,Yields,Results.
  destruct (list_eq_dec Nat.eq_dec _ _) as [A|];[|discriminate].
  destruct (list_eq_dec Nat.eq_dec (wf_yields syntax) _) as [Y|];[|discriminate].
  destruct (list_eq_dec Nat.eq_dec (wf_results syntax) _) as [Rs|];[|discriminate].
  apply Nat.eqb_eq in Index,ColumnsId;apply Nat.ltb_lt in ColumnsPositive.
  constructor;try assumption.
  - destruct (wf_types syntax) as [|ty [|]];try discriminate;destruct ty;try discriminate;
    match goal with f:floating_format |- _=>destruct f end;try discriminate;reflexivity.
  - destruct (wf_initial syntax) as [|init [|]];try discriminate;exists init;split;[reflexivity|exact Initial].
  - intros Bt;rewrite Bt in BPitch;exact BPitch.
  - intros Bt;rewrite Bt in BPitch;apply Nat.eqb_eq in BPitch;exact BPitch.
  - intros Batched;rewrite Batched in Batch.
    repeat rewrite Bool.andb_true_iff in Batch;tauto.
  - intros Batched;rewrite Batched in Batch.
    repeat rewrite Bool.andb_true_iff in Batch;tauto.
  - intros Batched;rewrite Batched in Batch;repeat rewrite Bool.andb_true_iff in Batch.
    destruct Batch as [_ P];apply Nat.ltb_lt in P;exact P.
  - intros Batched;rewrite Batched in Batch;repeat rewrite Bool.andb_true_iff in Batch;destruct Batch as [[R S] _].
    apply Nat.eqb_eq in R,S;split;assumption.
  - intros Ab;rewrite Ab in AStride;exact AStride.
  - intros Ab;rewrite Ab in AStride;apply Nat.eqb_eq in AStride;exact AStride.
  - intros Ab;destruct (gf_batched f);[reflexivity|].
    repeat rewrite Bool.andb_true_iff in Batch;destruct Batch as [_ N];rewrite Ab in N;discriminate.
Qed.
