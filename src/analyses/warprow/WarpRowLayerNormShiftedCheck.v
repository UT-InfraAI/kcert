(** Boolean checks for the LayerNorm lane fold templates. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat.
From Kcert.Spec.ir Require Import Scalar ScalarOps RuntimeTypes StructuredIR StaticStructured StaticTypes FloatingValue FloatingOps RuntimeBinding NormalizedOrderedTree.
From Kcert.Spec.machine Require Import OrderedWarpRow AddressBinding.
From Kcert.Analyses.execution Require Import StructuredEquality RuntimeResultReadFrames.
From Kcert.Analyses.readonly Require Import ReadonlyPrefixReadSetTransport.
From Kcert.Analyses.warpfold Require Import WarpFoldValues WarpFoldComponent WarpFoldSyntax WarpFoldPlan WarpFoldCheck.
From Kcert.Analyses.warprow Require Import WarpRowSingleFold WarpRowSingleTail WarpRowSingleCheck WarpRowLayerNormFold WarpRowTail WarpRowTailRun WarpRowCheck WarpRowLayerNormFinish WarpRowLayerNormShiftedFold WarpRowLayerNormShiftedTail WarpRowLayerNormShiftedPhase WarpRowLayerNormResidualFold.
Import ListNotations.
Open Scope nat_scope.
Definition rlnhc_fold_checkb maximum syntax s comps:=
 wf_instructions_eqb(wf_body syntax)(rlnh_body_code maximum s comps)&&
 Nat.eqb(ws_induction s)(wf_induction syntax)&&
 list_equalb Nat.eqb(wf_arguments syntax)(map wc_carry comps)&&
 list_equalb Nat.eqb(wf_yields syntax)(map wc_result comps)&&
 list_equalb runtime_type_eqb(wf_types syntax)(repeat warp_fold_f32(List.length comps))&&
 wrs_mul_indexb(ws_mul s)&&wrs_add_indexb(ws_base_add s)&&forallb(fun c=>wrs_add_indexb(wc_add c))comps&&
 readonly_prefix_checkb(wf_body syntax).
Theorem rlnhc_fold_checkb_sound:forall maximum syntax s comps,
 rlnhc_fold_checkb maximum syntax s comps=true->rlnh_fold_facts maximum syntax s comps.
Proof.
 intros maximum syntax s comps Checked;unfold rlnhc_fold_checkb in Checked;repeat rewrite Bool.andb_true_iff in Checked.
 destruct Checked as[[[[[[[[Body Induction]Arguments]Yields]Types]Mul]Add]Adds]Readonly].
 constructor.
 - apply wrs_instructions_eqb_spec;exact Body.
 - apply Nat.eqb_eq;exact Induction.
 - apply wf_nat_list_equalb;exact Arguments.
 - apply wf_nat_list_equalb;exact Yields.
 - apply(list_equalb_spec _ _ runtime_type_eqb_spec);exact Types.
 - apply wrs_mul_indexb_sound;exact Mul.
 - apply wrs_add_indexb_sound;exact Add.
 - apply Forall_forall;intros c Member;rewrite forallb_forall in Adds;apply wrs_add_indexb_sound,Adds,Member.
 - exact Readonly.
Qed.



Definition rlnqc_fold_checkb anchor maximum syntax s comps:=
 wf_instructions_eqb(wf_body syntax)(rlnq_body_code anchor maximum s comps)&&
 Nat.eqb(ws_induction s)(wf_induction syntax)&&
 list_equalb Nat.eqb(wf_arguments syntax)(map wc_carry comps)&&
 list_equalb Nat.eqb(wf_yields syntax)(map wc_result comps)&&
 list_equalb runtime_type_eqb(wf_types syntax)(repeat warp_fold_f32(List.length comps))&&
 wrs_mul_indexb(ws_mul s)&&wrs_add_indexb(ws_base_add s)&&forallb(fun c=>wrs_add_indexb(wc_add c))comps&&
 readonly_prefix_checkb(wf_body syntax).
Theorem rlnqc_fold_checkb_sound:forall anchor maximum syntax s comps,
 rlnqc_fold_checkb anchor maximum syntax s comps=true->rlnq_fold_facts anchor maximum syntax s comps.
Proof.
 intros anchor maximum syntax s comps Checked;unfold rlnqc_fold_checkb in Checked;repeat rewrite Bool.andb_true_iff in Checked.
 destruct Checked as[[[[[[[[Body Induction]Arguments]Yields]Types]Mul]Add]Adds]Readonly].
 constructor.
 - apply wrs_instructions_eqb_spec;exact Body.
 - apply Nat.eqb_eq;exact Induction.
 - apply wf_nat_list_equalb;exact Arguments.
 - apply wf_nat_list_equalb;exact Yields.
 - apply(list_equalb_spec _ _ runtime_type_eqb_spec);exact Types.
 - apply wrs_mul_indexb_sound;exact Mul.
 - apply wrs_add_indexb_sound;exact Add.
 - apply Forall_forall;intros c Member;rewrite forallb_forall in Adds;apply wrs_add_indexb_sound,Adds,Member.
 - exact Readonly.
Qed.



(** The executable first-phase certificate, independent of the eventual
    second-fold and output centering profile. *)
Definition rlnhc_initialb lanes syntax:=Nat.eqb(List.length(wf_initial syntax))lanes&&
 forallb(fun position=>Nat.eqb(nth position(wf_initial syntax)0)(nth 0(wf_initial syntax)0))(seq 0 lanes).
Lemma rlnhc_initialb_sound:forall lanes syntax,rlnhc_initialb lanes syntax=true->
 List.length(wf_initial syntax)=lanes /\forall position,(position<lanes)%nat->
 nth position(wf_initial syntax)0=nth 0(wf_initial syntax)0.
Proof.
 intros lanes syntax Checked;unfold rlnhc_initialb in Checked;apply Bool.andb_true_iff in Checked as[Length Same].
 split;[apply Nat.eqb_eq;exact Length|intros position Position].
 rewrite forallb_forall in Same;apply Nat.eqb_eq,Same,in_seq;split;[apply Nat.le_0_l|exact Position].
Qed.
Definition rlnhc_phase_checkb levels first shared comps anchor nodes sum_root:=
 rlnhc_fold_checkb(rha_value anchor)first shared comps&&
 Nat.eqb(List.length comps)(warp_row_width levels)&&Nat.eqb(List.length(wf_results first))(warp_row_width levels)&&
 wr_tree_rootb levels(wf_results first)nodes sum_root&&
 Nat.eqb(rha_base anchor)(ws_base shared)&&Nat.eqb(rha_zero anchor)(wf_zero first)&&
 Nat.eqb(rha_view anchor)(ws_view shared)&&wrs_add_indexb(rha_add anchor)&&
 rlnhc_initialb(warp_row_width levels)first.
Theorem rlnhc_phase_checkb_sound:forall levels first shared comps anchor nodes sum_root,
 rlnhc_phase_checkb levels first shared comps anchor nodes sum_root=true->
 rlnh_phase_facts levels first shared comps anchor nodes sum_root.
Proof.
 intros levels first shared comps anchor nodes sum_root Checked;unfold rlnhc_phase_checkb in Checked.
 repeat rewrite Bool.andb_true_iff in Checked.
 destruct Checked as[[[[[[[[Fold Lanes]Results]Tree]Base]Zero]View]Add]Initial].
 constructor.
 - apply rlnhc_fold_checkb_sound;exact Fold.
 - apply Nat.eqb_eq;exact Lanes.
 - apply Nat.eqb_eq;exact Results.
 - exact Tree.
 - apply Nat.eqb_eq;exact Base.
 - apply Nat.eqb_eq;exact Zero.
 - apply Nat.eqb_eq;exact View.
 - apply wrs_add_indexb_sound;exact Add.
 - apply rlnhc_initialb_sound;exact Initial.
Qed.
