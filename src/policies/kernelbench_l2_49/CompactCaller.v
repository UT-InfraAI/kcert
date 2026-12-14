(** The compact launch uses the caller contract's output alignment and
    separation, and the rows bound checked against its scalar argument. *)
From Stdlib Require Import Lists.List ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding.
From Kcert.Spec.machine Require Import ByteMemory FiniteMemory Memref.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses.base Require Import NativeArgumentAlignment NativeArgumentSeparation.
From Kcert.Analyses.integer Require Import SubgroupNativeOrigin.
From Kcert.Analyses.memory Require Import NativeIndexBounds.
From Kcert.Analyses.tf32conv Require Import Tf32ConvRecipe CompactVolumeSource.
From Kcert.Emit Require Import ContractBoundsPrinter SubgroupNativeAdmission CompactVolumePlan.
Import ListNotations.
Local Open Scope Z_scope.

Lemma l49_aligned_argument_eight : forall bindings values position alignment,
  8<=alignment -> alignment mod 8=0 ->
  native_aligned_argument bindings values position alignment ->
  native_aligned_argument bindings values position 8.
Proof.
  intros bindings values position alignment Positive Divide [view [Argument [mapping [Mapping Address]]]].
  exists view. split; [exact Argument|]. exists mapping. split; [exact Mapping|].
  apply Z.mod_divide in Address, Divide; [|lia|lia].
  destruct Address as [a A]. destruct Divide as [d D].
  apply Z.mod_divide; [lia|]. exists (a*d). rewrite A, D. ring.
Qed.

Theorem l49_native_compact_caller : forall original source function schema cfg values entries aligned sites plan compact,
  let parameters:=subgroup_origin_parameters original in
  input_contract_valid Index64 cfg (map snd parameters) schema values entries ->
  contract_native_alignment_plan parameters schema source=Some aligned ->
  contract_native_bound_plan Index64 parameters schema source=Some sites ->
  wcv_native_plan_of (Some original) 64 (native_noalias_mask (map snd parameters) schema)
    aligned sites function=Some (plan,compact) ->
  let recipe:=wcv_dense compact in
  native_noalias_argument values (tgr_output_position recipe) /\
  native_aligned_argument (listed_bindings entries) values (tgr_output_position recipe) 8 /\
  exists rows,
    nth_error values (tgr_rows_position recipe)=Some (ScalarBinding (Bits Index rows)) /\ 0<=rows<=1024.
Proof.
  intros original source function schema cfg values entries aligned sites plan compact parameters
    Contract AlignPlan BoundPlan Selection recipe.
  destruct (wcv_native_plan_sound _ _ _ _ _ _ _ _ Selection)
    as [_ [_ [_ [_ [_ [Noalias Remaining]]]]]].
  destruct Remaining as (alignment & ty & identity & upper & A & Positive & Divide & B & Lower & Upper).
  fold recipe in Noalias,A,B.
  split.
  - eapply native_noalias_mask_sound; [exact Contract|].
    destruct (nth_error (native_noalias_mask (map snd parameters) schema) (tgr_output_position recipe))
      as [flag|] eqn:E.
    + apply nth_error_nth with (d:=false) in E. congruence.
    + apply nth_error_None in E. rewrite nth_overflow in Noalias by exact E. discriminate.
  - destruct (contract_native_alignment_plan_true _ _ _ _ _ _ _ _ Contract AlignPlan _ _ _ _ A) as [_ [_ Aligned]].
    split; [eapply l49_aligned_argument_eight; eassumption|].
    pose proof (subgroup_bound_plan_upper _ _ _ _ _ _ _ _ BoundPlan B) as Bound.
    destruct (native_index_upper_sound _ _ _ _ _ _ _ _ Contract Bound) as [rows [Value [_ [Range _]]]].
    exists rows. split; [exact Value|lia].
Qed.
