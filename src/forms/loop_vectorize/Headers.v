(** * Actual prefix execution establishes both loop headers.
    Original dependencies retain their checked scalar reference values.
    Fresh generated names remain absent before loop entry. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR StaticStructured.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import KernelArguments LaunchContext.
From Kcert.Analyses Require Import base.BoundedEnvironment prefix.PurePrefix prefix.PurePrefixCorrespondence execution.IterationControl execution.SequentialIterationControl.
From Kcert.Forms.loop_vectorize Require Import VectorMacroTotal VectorSourceScope.
From Kcert.Analyses Require Import admission.MappedCollectiveAdmission affine.GridStride.
From Kcert.Forms.loop_parallelize Require Import Rewrite Generated Decoded.
From Kcert.Forms.loop_vectorize Require Import Description Decoded Executor Prefix Progress.
Import ListNotations.
Open Scope Z_scope.

Definition vector_actual_saved_prefix width limits fresh description arguments context parent:=
  eval_pure_prefix (launch_index_width limits) (PhysicalContext limits context)
    (vector_decoded_full_prefix width fresh description) (argument_environment arguments)=Returned parent.

Theorem vector_actual_prefix_headers : forall width description fresh parameters values arguments limits grid block
    reference_context context first parent count expanded,
  (width=4 \/ width=8)%nat ->
  forallb (bounded_scalar_prefix_instructionb (vector_mapping_base description)) (vector_common_prefix description)=true ->
  (vector_mapping_base description+6<fresh)%nat ->
  (vector_original_upper description<vector_mapping_base description)%nat ->
  (vector_original_induction description<vector_mapping_base description)%nat ->
  Forall (fun parameter=>(fst parameter<vector_mapping_base description)%nat) parameters ->
  NoDup (map fst parameters++flat_map instruction_result_ids (vector_common_prefix description)++vector_decoded_local_ids description) ->
  attach_arguments parameters values=Returned arguments ->
  check_execution_context (launch_index_width limits) reference_context=Returned tt ->
  check_bound_launch_context limits (parallel_shape grid block) context=Returned tt ->
  eval_pure_prefix (launch_index_width limits) reference_context (vector_common_prefix description)
    (argument_environment arguments)=Returned first ->
  first (vector_original_upper description)=Some (ScalarBinding (Bits Index count)) ->
  0<=count<scalar_half (launch_index_width limits) Index ->
  0<grid_stride grid block<scalar_half (launch_index_width limits) Index ->
  count+grid_stride grid block<=scalar_half (launch_index_width limits) Index ->
  vector_actual_saved_prefix width limits fresh description arguments context parent ->
  environments_agree_below (vector_mapping_base description) first parent /\
  vector_group_saved_parent parameters values width (fresh+width+4)%nat (fresh+width)%nat (vector_decoded_constants width fresh)
    (vector_decoded_divisors description) parent /\
  sequential_loop_headers (launch_index_width limits) (grid_stride grid block)
    (vector_checked_loops width fresh description expanded (parallel_context_owner block) (count/Z.of_nat width) count context) parent /\
  parent (vector_original_induction description)=None /\ parent (fresh+width+4)%nat=None.
Proof.
  intros width description fresh parameters values arguments limits grid block reference_context context first parent count expanded
    Hwidth Hprefix Hfresh Hupper Hinduction Hparameters Hunique Earguments Hreference Hcontext Efirst Bcount Hcount Hstride Hlast Efull.
  pose proof (bound_context_execution _ _ _ Hcontext) as Hphysical.
  pose proof (parallel_context_owner_range _ _ _ _ Hcontext) as Howner.
  assert (Hmapped:forall mapped,eval_pure_prefix (launch_index_width limits) (PhysicalContext limits context)
    (vector_common_prefix description++parallel_decoded_generated (vector_mapping_base description))
    (argument_environment arguments)=Returned mapped ->
    mapped (vector_original_upper description)=Some (ScalarBinding (Bits Index count)) /\
    mapped (vector_mapping_base description+5)%nat=Some (ScalarBinding (Bits Index (parallel_context_owner block context)))).
  { intros mapped Emapped;split.
    - rewrite <-(retained_prefix_fresh_agreement _ _ _ _ _ _ _ _ _ Hreference Hphysical Hprefix
        (parallel_generated_fresh_below _) Efirst Emapped _ Hupper);exact Bcount.
    - exact (proj1 (parallel_full_prefix_bindings _ _ _ _ _ _ _ _ _ Hphysical
        (proj1 (check_bound_launch_context_sound _ _ _ Hcontext)) Hstride Emapped)). }
  assert (Hparameter_unique:NoDup (map fst parameters)) by (exact (NoDup_app_remove_r _ _ Hunique)).
  assert (Hpositive:(0<width)%nat) by lia.
  pose proof (vector_small_width (launch_index_width limits) width Hwidth) as Hsmall.
  destruct (vector_full_prefix_saved_parent width description fresh parameters values arguments (launch_index_width limits)
    reference_context (PhysicalContext limits context) first parent count (parallel_context_owner block context)
    Hpositive Hsmall Hprefix Hfresh Hparameters Hparameter_unique Earguments Hreference Hphysical Efirst Bcount Hcount
    ltac:(lia) ltac:(pose proof (Z.div_mod count (Z.of_nat width) ltac:(lia));pose proof (Z.mod_pos_bound count (Z.of_nat width) ltac:(lia));nia)
    Hmapped Efull)
    as [Hagree [Hsaved [Bgroups [Bbase Btail]]]].
  assert (Bupper:parent (vector_original_upper description)=Some (ScalarBinding (Bits Index count))) by (rewrite <-(Hagree _ Hupper);exact Bcount).
  assert (Eparts:eval_pure_prefix (launch_index_width limits) (PhysicalContext limits context)
    ((vector_common_prefix description++parallel_decoded_generated (vector_mapping_base description))++
      vector_decoded_outer_prefix width fresh (vector_original_upper description) (vector_mapping_base description+5)%nat)
    (argument_environment arguments)=Returned parent).
  { unfold vector_actual_saved_prefix,vector_decoded_full_prefix in Efull;rewrite app_assoc in Efull;exact Efull. }
  rewrite pure_prefix_append in Eparts.
  destruct (eval_pure_prefix _ _ (vector_common_prefix description++parallel_decoded_generated (vector_mapping_base description))
    (argument_environment arguments)) as [mapped|r| |r|r] eqn:Emapped;cbn [bind_execution] in Eparts;try discriminate.
  destruct (parallel_full_prefix_bindings _ _ _ _ _ _ _ _ _ Hphysical
    (proj1 (check_bound_launch_context_sound _ _ _ Hcontext)) Hstride Emapped) as [Bowner Bstride].
  assert (Blower:parent (vector_mapping_base description+5)%nat=Some (ScalarBinding (Bits Index (parallel_context_owner block context)))) by
    (eapply pure_prefix_preserves_existing;[exact Eparts|exact Bowner]).
  assert (Bstep:parent (vector_mapping_base description+6)%nat=Some (ScalarBinding (Bits Index (grid_stride grid block)))) by
    (eapply pure_prefix_preserves_existing;[exact Eparts|exact Bstride]).
  split;[exact Hagree|];split;[exact Hsaved|];split.
  - unfold sequential_loop_headers,vector_checked_loops;intros loop Hin;cbn in Hin;
      destruct Hin as [<-|[<-|Hfalse]];[| |contradiction];
      cbn [vector_checked_group_loop vector_checked_tail_loop sequential_loop_lower sequential_loop_upper sequential_loop_step
        sequential_loop_start sequential_loop_limit];repeat split;assumption.
  - split.
    + rewrite <-(Hagree _ Hinduction);apply (proj2 (vector_source_local_scope _ _ _ _ _ _ _ _ Earguments Hunique Efirst)).
      unfold vector_decoded_local_ids;left;reflexivity.
    + exact (proj1 Hsaved _ (Nat.le_refl _)).
Qed.
