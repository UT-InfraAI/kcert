(** * [program_fuse_step_refines] with a list of dead (dropped) internal allocations (#1639).
    [fuse.same_group] in drop mode may remove several group intermediates (for example mean and denom) at once. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeTypes
  RuntimeMemory Structured RuntimeStructured NormalizedStructured NormalizedDeclarations StructuredIR
  PipelineProgram.
From Kcert.Spec.target Require Import Baseline.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref MemoryEquivalence MemoryTotality
  FiniteMemory AddressBinding KernelArguments Invocation NormalizedInvocation LaunchContext
  SerialInvocation ThreadStep ThreadCorrespondence OperationalMemory.
From Kcert.Spec.problem Require Import InputContract BaselineSource.
From Kcert.Analyses Require Import admission.SourceAdmission memory.InitializedCallerTransport
  execution.IterationFootprints execution.StoreViewFrame execution.StructuredBindingFrame.
From Kcert.Analyses.samefusion Require Import SameIndexMemory SameIndexForm.
From Kcert.Framework Require Import SourceInputContract SourceAdmission SourceFamily SourceLaunch
  SourcePass SourceApi LaunchRefinement SourcePipeline SourcePipelineFusion SourcePipelineChain
  SourceMixedPipeline ProgramSession.
Import ListNotations.

Theorem program_fuse_step_refines_dead : forall target internal_allocs prefix cA cB cF suffix
  vp aA aB aF vs (dead : list nat) entries m_fused,
  length vp = length prefix ->
  source_pipeline_callers target (prefix ++ [cA; cB] ++ suffix) (vp ++ [aA; aB] ++ vs) entries ->
  pipeline_component_callers target cF aF entries ->
  (forall e mF,
    pipeline_component_callers target cA aA e ->
    pipeline_component_callers target cB aB e ->
    pipeline_component_callers target cF aF e ->
    pipeline_component_outcome target false cF aF e mF ->
    exists mAB,
      source_pipeline_outcome target false [cA; cB] [aA; aB] e mAB /\
      (forall d, In d dead -> In d internal_allocs) /\ byte_memory_equiv_outside_set dead mAB mF) ->
  pipeline_loads_avoid target suffix vs (fun id => In id dead) ->
  source_pipeline_outcome target false (prefix ++ cF :: suffix) (vp ++ aF :: vs) entries m_fused ->
  exists m_orig,
    source_pipeline_outcome target false (prefix ++ [cA; cB] ++ suffix) (vp ++ [aA; aB] ++ vs) entries m_orig /\
    byte_memory_equiv_outside_set internal_allocs m_orig m_fused.
Proof.
  intros target internal_allocs prefix cA cB cF suffix vp aA aB aF vs dead entries m_fused
    Hlen CallersOrig CF Hfuse Hloads OutFused.
  destruct (source_pipeline_callers_app _ _ _ _ _ _ Hlen CallersOrig) as [CPre [CA [CB CSuf]]].
  assert (CallersFused : source_pipeline_callers target (prefix ++ cF :: suffix) (vp ++ aF :: vs) entries).
  { apply source_pipeline_callers_app_intro; [exact CPre|split; [exact CF|exact CSuf]]. }
  destruct (source_pipeline_outcome_split _ _ _ _ _ _ _ Hlen CallersFused OutFused)
    as [mid [Hshape [HextPre [[CFMid CSufMid] [OutPre OutTailFused]]]]].
  assert (CAMid : pipeline_component_callers target cA aA mid).
  { pose proof (pipeline_callers_refresh target [cA] [aA] entries (listed_memory mid) (conj CA I) HextPre) as [C' _].
    eapply component_callers_entries_equiv; [exact C'|apply entries_shape_ext_equiv; assumption]. }
  assert (CBMid : pipeline_component_callers target cB aB mid).
  { pose proof (pipeline_callers_refresh target [cB] [aB] entries (listed_memory mid) (conj CB I) HextPre) as [C' _].
    eapply component_callers_entries_equiv; [exact C'|apply entries_shape_ext_equiv; assumption]. }
  inversion OutTailFused as [|? ? ? ? ? mF ? OutF OutSufFused]; subst.
  pose proof (pipeline_original_initialized_extension _ _ _ _ _ CFMid OutF) as HextF.
  destruct (Hfuse mid mF CAMid CBMid CFMid OutF) as [mAB [OutAB Hrel]].
  (* Obtain initialized extension of [cA; cB] on mid *)
  inversion OutAB as [|? ? ? ? ? mA ? OutA OutBEnd]; subst.
  inversion OutBEnd as [|? ? ? ? ? mB ? OutB OutEnd]; subst.
  inversion OutEnd as [? ? HeqAB|]; subst.
  pose proof (pipeline_original_initialized_extension _ _ _ _ _ CAMid OutA) as HextA.
  pose proof (pipeline_callers_refresh target [cB] [aB] mid mA (conj CBMid I) HextA) as [CBMidA _].
  pose proof (pipeline_original_initialized_extension _ _ _ _ _ CBMidA OutB) as HextB.
  assert (HextAB : memory_initialized_extension (listed_memory mid) mAB).
  { eapply memory_initialized_extension_trans; [exact HextA|].
    eapply memory_initialized_extension_trans; [apply initialized_extension_equiv, byte_memory_equiv_sym, refreshed_memory_equiv; exact HextA|].
    eapply memory_initialized_extension_trans; [exact HextB|].
    eapply memory_initialized_extension_trans; [apply initialized_extension_equiv, byte_memory_equiv_sym, refreshed_memory_equiv; exact HextB|].
    apply initialized_extension_equiv; exact HeqAB. }
  pose proof (pipeline_callers_refresh target suffix vs mid mF CSufMid HextF) as CSufF.
  pose proof (pipeline_callers_refresh target suffix vs mid mAB CSufMid HextAB) as CSufAB.
  destruct Hrel as [HdInt Hout_d].
  assert (HeqOut : entries_equiv_outside (fun id => In id dead) (refreshed_entries mF mid) (refreshed_entries mAB mid)).
  { split.
    - eapply entries_shape_trans; [apply entries_shape_refresh|apply entries_shape_sym, entries_shape_refresh].
    - pose proof (refreshed_memory_equiv _ _ HextF) as HrF.
      pose proof (refreshed_memory_equiv _ _ HextAB) as HrAB.
      split.
      + eapply memory_headers_match_trans; [apply memory_headers_match_of_equiv; exact HrF|].
        eapply memory_headers_match_trans; [apply memory_headers_match_sym, memory_headers_match_of_extension; exact HextF|].
        eapply memory_headers_match_trans; [apply memory_headers_match_of_extension; exact HextAB|].
        apply memory_headers_match_sym, memory_headers_match_of_equiv; exact HrAB.
      + intros id Hneq.
        eapply allocation_agree_trans; [exact (HrF id)|].
        eapply allocation_agree_trans; [apply allocation_agree_sym; exact (Hout_d id Hneq)|apply allocation_agree_sym; exact (HrAB id)]. }
  destruct (pipeline_outcome_transport_outside _ suffix vs (fun id => In id dead) (refreshed_entries mF mid) m_fused
    OutSufFused CSufF Hloads (refreshed_entries mAB mid) CSufAB HeqOut)
    as [m_orig [OutSufOrig [_ HagFinal]]].
  eapply (pipeline_outcome_app _ prefix vp entries (listed_memory mid) OutPre ([cA; cB] ++ suffix) ([aA; aB] ++ vs)
    (fun m => byte_memory_equiv_outside_set internal_allocs m m_fused)).
  intros e HeShape HeMem.
  assert (HeEquiv : entries_equiv mid e).
  { split; [eapply entries_shape_trans; [exact Hshape|apply entries_shape_sym; exact HeShape]|apply byte_memory_equiv_sym; exact HeMem]. }
  destruct (pipeline_outcome_transport _ [cA; cB] [aA; aB] mid mAB OutAB (conj CAMid (conj CBMid I)) e HeEquiv)
    as [mAB' [OutAB' EquivAB']].
  apply (pipeline_outcome_app _ [cA; cB] [aA; aB] e mAB' OutAB' suffix vs
    (fun m => byte_memory_equiv_outside_set internal_allocs m m_fused)).
  intros e2 He2Shape He2Mem.
  assert (He2Equiv : entries_equiv (refreshed_entries mAB mid) e2).
  { split.
    - eapply entries_shape_trans; [apply entries_shape_refresh|].
      eapply entries_shape_trans; [exact Hshape|].
      eapply entries_shape_trans; [apply entries_shape_sym; exact HeShape|apply entries_shape_sym; exact He2Shape].
    - eapply byte_memory_equiv_trans; [apply refreshed_memory_equiv; exact HextAB|].
      eapply byte_memory_equiv_trans; [exact EquivAB'|apply byte_memory_equiv_sym; exact He2Mem]. }
  destruct (pipeline_outcome_transport _ suffix vs (refreshed_entries mAB mid) m_orig OutSufOrig CSufAB e2 He2Equiv)
    as [m_orig' [OutSufOrig' EquivFinal]].
  exists m_orig'; split; [exact OutSufOrig'|].
  intros id HnotInt.
  assert (Hneq : ~ In id dead) by (intro Hd; exact (HnotInt (HdInt id Hd))).
  eapply allocation_agree_trans; [apply allocation_agree_sym; exact (EquivFinal id)|apply allocation_agree_sym; exact (HagFinal id Hneq)].
Qed.
