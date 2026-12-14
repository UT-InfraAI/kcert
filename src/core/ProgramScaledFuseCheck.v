(** * [program_same_index_fuse_check3]: same-index fusion with scaled runtime counts (#1637).
    Tries [program_same_index_fuse_check2] first; when it refuses, tries the scaled nest check
    ([SourcePipelineScaledFusion]) with the pipeline's scaled-slot table. It returns the accepted
    intermediate position and the scaled-slot facts the acceptance used: [[]] when [check2] accepted.
    The soundness theorem is [program_same_index_fuse_check2_sound]'s statement plus the premise
    [scaled_slots_hold used values]; with [used = []] that premise is trivially true. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR PipelineProgram.
From Kcert.Spec.machine Require Import ByteMemory Memref MemoryEquivalence FiniteMemory KernelArguments.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses.samefusion Require Import SameIndexMemory.
From Kcert.Framework Require Import SourceLaunch SourcePipeline SourcePipelineFusion SourcePipelineChain
  SourcePipelinePruneFusion SourcePipelineScaledFusion ProgramSession.
From Kcert.Core Require Import ProgramCheck.
Import ListNotations.

Definition program_same_index_fuse_check3 target (cA cB cF : source_pipeline_component target)
    (mode : program_fuse_mode) (later : list (source_pipeline_component target))
    (internal_args : list nat) (seps : list (nat * nat)) (slots : list (nat * nat * Z * Z))
    : option (nat * list (nat * nat * Z * Z)) :=
  match program_same_index_fuse_check2 target cA cB cF mode later internal_args seps with
  | Some pos => Some (pos, [])
  | None =>
      match mode with
      | ProgramFuseKeep => same_index_prune_scaled_fusable target cA cB cF seps true false slots
      | ProgramFuseInplace => same_index_prune_scaled_fusable target cA cB cF seps false true slots
      | ProgramFuseDrop =>
          match same_index_prune_scaled_fusable target cA cB cF seps false false slots with
          | Some (pos, used) =>
              match nth_error (pipeline_arguments _ cA) pos with
              | Some (PipelineArgument k) =>
                  if existsb (Nat.eqb k) internal_args &&
                     forallb (component_loads_separated_fromb target seps [k]) later
                  then Some (pos, used)
                  else None
              | _ => None
              end
          | None => None
          end
      end
  end.

Theorem program_same_index_fuse_check3_sound : forall target prefix cA cB cF suffix mode slots
    position used values vp aA aB aF vs internal_args seps entries m_fused,
  program_same_index_fuse_check3 target cA cB cF mode suffix internal_args seps slots = Some (position, used) ->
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
  intros target prefix cA cB cF suffix mode slots position used values vp aA aB aF vs internal_args seps
    entries m_fused Hchk Hold Hseps Hlen Hab Haf Hvs Callers CF OutFused.
  unfold program_same_index_fuse_check3 in Hchk.
  destruct (program_same_index_fuse_check2 target cA cB cF mode suffix internal_args seps) as [pos0|] eqn:Horig.
  - injection Hchk as <- _.
    eapply program_same_index_fuse_check2_sound; eassumption.
  - destruct (source_pipeline_callers_app _ _ _ _ _ _ Hlen Callers) as [_ [CA [CB CSuf]]].
    destruct mode.
    + (* ProgramFuseKeep *)
      eapply (program_fuse_step_refines target (pipeline_arg_allocations values internal_args)
        prefix cA cB cF suffix vp aA aB aF vs None entries m_fused); try assumption; [|exact I].
      intros e mF CAe CBe CFe OutFe.
      destruct (same_index_prune_scaled_fusion_refines target cA cB cF seps true false slots position used
        values e aA aB aF mF Hchk Hold Hseps Hab Haf (conj CAe (conj CBe I)) CFe OutFe)
        as [mAB [view [OutAB [_ Heq]]]].
      exists mAB; split; assumption.
    + (* ProgramFuseDrop *)
      destruct (same_index_prune_scaled_fusable target cA cB cF seps false false slots) as [[pos used0]|] eqn:Hfus;
        [|discriminate].
      destruct (nth_error (pipeline_arguments _ cA) pos) as [[k|z]|] eqn:Hpb; [|discriminate|discriminate].
      destruct (existsb (Nat.eqb k) internal_args && forallb (component_loads_separated_fromb target seps [k]) suffix)
        eqn:Hcond; [|discriminate].
      injection Hchk as <- <-.
      apply Bool.andb_true_iff in Hcond as [HkInt Hlater].
      cbn [source_pipeline_arguments] in Hab.
      destruct (bind_pipeline_arguments (pipeline_arguments _ cA) values) as [aA'|] eqn:Hba; [|discriminate].
      destruct (bind_pipeline_arguments (pipeline_arguments _ cB) values) as [aB'|] eqn:Hbb; [|discriminate].
      injection Hab as H1; inversion H1; subst aA' aB'.
      assert (Hab' : source_pipeline_arguments target [cA; cB] values = Some [aA; aB]).
      { cbn; rewrite Hba, Hbb; reflexivity. }
      destruct (source_stage_outcome_exists _ _ _ _ _ _ CF) as [mF0 OutF0].
      destruct (same_index_prune_scaled_fusion_refines target cA cB cF seps false false slots pos used0 values
        entries aA aB aF mF0 Hfus Hold Hseps Hab' Haf (conj CA (conj CB I)) CF OutF0) as [_ [view [_ [HviewA _]]]].
      assert (HviewK : argument_view values k = Some view).
      { pose proof (bind_pipeline_arguments_nth _ _ _ _ _ Hba Hpb) as Hnth.
        cbn [pipeline_argument_value] in Hnth.
        unfold argument_view in HviewA |- *; rewrite <- Hnth; exact HviewA. }
      eapply (program_fuse_step_refines target (pipeline_arg_allocations values internal_args)
        prefix cA cB cF suffix vp aA aB aF vs (Some (view_allocation view)) entries m_fused); try assumption.
      * intros e mF CAe CBe CFe OutFe.
        destruct (same_index_prune_scaled_fusion_refines target cA cB cF seps false false slots pos used0 values
          e aA aB aF mF Hfus Hold Hseps Hab' Haf (conj CAe (conj CBe I)) CFe OutFe)
          as [mAB [view' [OutAB [HviewA' Hout]]]].
        rewrite HviewA in HviewA'; injection HviewA' as <-.
        exists mAB; split; [exact OutAB|split; [|exact Hout]].
        apply existsb_exists in HkInt as [k' [Hk' Heq]]; apply Nat.eqb_eq in Heq; subst k'.
        eapply pipeline_arg_allocations_in; eassumption.
      * pose proof (pipeline_loads_avoid_from_sep target suffix values vs entries seps [k] Hseps Hvs CSuf Hlater) as Hla.
        cbn in Hla; rewrite HviewK in Hla.
        clear - Hla.
        induction suffix as [|c rest IH] in vs, Hla |- *; destruct vs as [|a vs]; try contradiction; [exact I|].
        destruct Hla as [Hc Hrest]; split; [|apply IH; exact Hrest].
        intros att Hatt v Hv; destruct (Hc att Hatt v Hv) as [b [d [Eb [El Hnot]]]].
        exists b, d; repeat split; [exact Eb|exact El|intro Heq; apply Hnot; left; symmetry; exact Heq].
    + (* ProgramFuseInplace *)
      eapply (program_fuse_step_refines target (pipeline_arg_allocations values internal_args)
        prefix cA cB cF suffix vp aA aB aF vs None entries m_fused); try assumption; [|exact I].
      intros e mF CAe CBe CFe OutFe.
      destruct (same_index_prune_scaled_fusion_refines target cA cB cF seps false true slots position used
        values e aA aB aF mF Hchk Hold Hseps Hab Haf (conj CAe (conj CBe I)) CFe OutFe)
        as [mAB [view [OutAB [_ Heq]]]].
      exists mAB; split; assumption.
Qed.
