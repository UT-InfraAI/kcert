(** * [program_same_group_fuse_check3]: same-group fusion with runtime (scaled) counts (#1639).
    Tries [program_same_group_fuse_check] first (counts as integers); when it refuses, tries the
    scaled checks of [SourcePipelineGroupScaled] with the pipeline's slot table ([group_slot_bounds]).
    It returns the intermediates' positions and the slot facts the acceptance used ([[]] when
    [program_same_group_fuse_check] accepted). The soundness theorem is
    [program_same_group_fuse_check_sound]'s statement plus the premise [scaled_slots_hold used values]. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR PipelineProgram.
From Kcert.Spec.machine Require Import ByteMemory Memref MemoryEquivalence FiniteMemory KernelArguments.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses.samefusion Require Import SameIndexMemory SameGroupStores.
From Kcert.Framework Require Import SourceLaunch SourcePipeline SourcePipelineFusion SourcePipelineChain
  SourcePipelinePruneFusion SourcePipelineScaledFusion SourcePipelineGroupFusion SourcePipelineGroupScaled
  ProgramSession ProgramSessionGroup.
From Kcert.Core Require Import ProgramCheck.
Import ListNotations.

Definition program_same_group_fuse_check3 target (cA cB cF : source_pipeline_component target)
    (mode : program_fuse_mode) (later : list (source_pipeline_component target))
    (internal_args : list nat) (seps : list (nat * nat)) (slots : list (nat * nat * Z * Z))
    : option (list nat * list (nat * nat * Z * Z)) :=
  match program_same_group_fuse_check target cA cB cF mode later internal_args seps with
  | Some positions => Some (positions, [])
  | None =>
      match mode with
      | ProgramFuseKeep => same_group_keep_scaled_fusable target cA cB cF seps slots
      | ProgramFuseInplace => None
      | ProgramFuseDrop =>
          match same_group_scaled_fusable target cA cB cF seps slots with
          | Some (tpos, used) =>
              match pipeline_slots (pipeline_arguments _ cA) tpos with
              | Some ks =>
                  if forallb (fun k => existsb (Nat.eqb k) internal_args) ks &&
                     forallb (component_loads_separated_fromb target seps ks) later
                  then Some (tpos, used) else None
              | None => None
              end
          | None => None
          end
      end
  end.

Theorem program_same_group_fuse_check3_sound : forall target prefix cA cB cF suffix mode slots
    positions used values vp aA aB aF vs internal_args seps entries m_fused,
  program_same_group_fuse_check3 target cA cB cF mode suffix internal_args seps slots = Some (positions, used) ->
  scaled_slots_hold used values ->
  Forall (argument_separation values) seps ->
  List.length vp = List.length prefix ->
  source_pipeline_arguments target [cA; cB] values = Some [aA; aB] ->
  bind_pipeline_arguments (pipeline_arguments _ cF) values = Some aF ->
  source_pipeline_arguments target suffix values = Some vs ->
  source_pipeline_callers target (prefix ++ [cA; cB] ++ suffix) (vp ++ [aA; aB] ++ vs) entries ->
  pipeline_component_callers target cF aF entries ->
  source_pipeline_outcome target false (prefix ++ cF :: suffix) (vp ++ aF :: vs) entries m_fused ->
  exists m_orig,
    source_pipeline_outcome target false (prefix ++ [cA; cB] ++ suffix) (vp ++ [aA; aB] ++ vs) entries m_orig /\
    byte_memory_equiv_outside_set (pipeline_arg_allocations values internal_args) m_orig m_fused.
Proof.
  intros target prefix cA cB cF suffix mode slots positions used values vp aA aB aF vs internal_args seps
    entries m_fused Hchk Hold Hseps Hlen Hab Haf Hvs Callers CF OutFused.
  unfold program_same_group_fuse_check3 in Hchk.
  destruct (program_same_group_fuse_check target cA cB cF mode suffix internal_args seps) as [pos0|] eqn:Horig.
  - injection Hchk as <- _.
    eapply program_same_group_fuse_check_sound; eassumption.
  - destruct (source_pipeline_callers_app _ _ _ _ _ _ Hlen Callers) as [_ [CA [CB CSuf]]].
    destruct mode; try discriminate.
    + (* ProgramFuseKeep *)
      eapply (program_fuse_step_refines target (pipeline_arg_allocations values internal_args)
        prefix cA cB cF suffix vp aA aB aF vs None entries m_fused); try assumption; [|exact I].
      intros e mF CAe CBe CFe OutFe.
      exact (same_group_keep_scaled_fusion_refines target cA cB cF seps slots positions used values e aA aB aF mF
        Hchk Hold Hseps Hab Haf (conj CAe (conj CBe I)) CFe OutFe).
    + (* ProgramFuseDrop *)
      destruct (same_group_scaled_fusable target cA cB cF seps slots) as [[tpos used0]|] eqn:Hfus; [|discriminate].
      destruct (pipeline_slots (pipeline_arguments _ cA) tpos) as [ks|] eqn:Hslots; [|discriminate].
      destruct (forallb (fun k => existsb (Nat.eqb k) internal_args) ks &&
                forallb (component_loads_separated_fromb target seps ks) suffix) eqn:Hcond; [|discriminate].
      injection Hchk as Ep Eu; subst positions used.
      apply Bool.andb_true_iff in Hcond as [HkInt Hlater].
      assert (Hab' := Hab).
      cbn [source_pipeline_arguments] in Hab.
      destruct (bind_pipeline_arguments (pipeline_arguments _ cA) values) as [aA'|] eqn:Hba; [|discriminate].
      destruct (bind_pipeline_arguments (pipeline_arguments _ cB) values) as [aB'|] eqn:Hbb; [|discriminate].
      injection Hab as -> ->.
      eapply (program_fuse_step_refines_dead target (pipeline_arg_allocations values internal_args)
        prefix cA cB cF suffix vp aA aB aF vs (pipeline_arg_allocations values ks) entries m_fused);
        try assumption.
      * intros e mF CAe CBe CFe OutFe.
        destruct (same_group_scaled_fusion_refines target cA cB cF seps slots tpos used0 values e aA aB aF mF
          Hfus Hold Hseps Hab' Haf (conj CAe (conj CBe I)) CFe OutFe) as [mAB [Tl [OutAB [Views Rel]]]].
        exists mAB; split; [exact OutAB|split].
        -- intros d Hd.
           destruct (pipeline_arg_allocations_spec _ _ _ Hd) as [k [view [Hk [Hview <-]]]].
           rewrite forallb_forall in HkInt; specialize (HkInt k Hk).
           apply existsb_exists in HkInt as [k' [Hk' Heq]]; apply Nat.eqb_eq in Heq; subst k'.
           eapply pipeline_arg_allocations_in; eassumption.
        -- intros id Hnot; apply Rel; intro Hin; apply Hnot.
           exact (pipeline_slots_allocations _ _ _ _ _ _ Hslots Hba Views id Hin).
      * exact (pipeline_loads_avoid_from_sep target suffix values vs entries seps ks Hseps Hvs CSuf Hlater).
Qed.
