(** * Hybrid native-subgraph lowering (K -> M) and source expansion (1 -> K) refinement.

    Additive Layer-3 bridge into [framework/ProgramSession.v] (zero edits to
    existing framework files). Proves:
    1. [program_subgraph_replace_refines]: replacing a contiguous serial slice
       [K_orig] with a verified native launch step dropping internal scratch
       allocations [dropped] refines the original serial pipeline on all public
       allocations (outside [internal_allocs]).
    2. [program_subgraph_mixed_refines]: chains a budget/policy-gated native
       step [R_native] (e.g., TF32-RNE WGMMA) through arbitrary serial prefix
       and suffix while preserving scratch liveness.
    3. [program_expand_step_refines]: exact 1 -> K source-to-source expansion
       introducing fresh internal scratch allocations [new_internals] refines
       the original pipeline outside [internal_allocs ++ new_internals].
    4. [program_expand_budget_refines]: policy-gated 1 -> K expansion recording
       the local numerical relation [R_expand] while framing all other
       allocations outside [written_allocs ++ new_internals]. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import RuntimeBinding PipelineProgram.
From Kcert.Spec.machine Require Import ByteMemory Memref MemoryEquivalence MemoryTotality FiniteMemory OperationalMemory.
From Kcert.Analyses Require Import memory.InitializedCallerTransport.
From Kcert.Analyses.samefusion Require Import SameIndexMemory.
From Kcert.Framework Require Import SourceApi SourceLaunch SourcePipeline SourcePipelineChain ProgramSession.
Import ListNotations.

(** ** Hybrid serial + native pipeline model. *)
Inductive hybrid_stage target :=
  | HybridSerial (comp : source_pipeline_component target)
                 (args : list runtime_binding)
  | HybridNative (orig_comps : list (source_pipeline_component target))
                 (orig_args : list (list runtime_binding))
                 (dropped_internal : list nat)
                 (native_step : list allocation_entry -> byte_memory -> Prop).

Inductive hybrid_pipeline_outcome target
  : list (hybrid_stage target) -> list allocation_entry -> byte_memory -> Prop :=
  | HybridPipelineEnd : forall entries memory,
      byte_memory_equiv (listed_memory entries) memory ->
      hybrid_pipeline_outcome target [] entries memory
  | HybridPipelineSerialStep : forall c args rest entries middle final,
      pipeline_component_outcome target false c args entries middle ->
      hybrid_pipeline_outcome target rest (refreshed_entries middle entries) final ->
      hybrid_pipeline_outcome target (HybridSerial target c args :: rest) entries final
  | HybridPipelineNativeStep : forall orig_comps orig_args dropped step rest entries middle final,
      step entries middle ->
      hybrid_pipeline_outcome target rest (refreshed_entries middle entries) final ->
      hybrid_pipeline_outcome target (HybridNative target orig_comps orig_args dropped step :: rest) entries final.

Definition serial_hybrid_stages target
  (comps : list (source_pipeline_component target))
  (vals : list (list runtime_binding)) : list (hybrid_stage target) :=
  map (fun '(c, a) => HybridSerial target c a) (combine comps vals).

Lemma serial_hybrid_stages_nil : forall target,
  serial_hybrid_stages target [] [] = [].
Proof. reflexivity. Qed.

Lemma serial_hybrid_stages_cons : forall target c rest a vs,
  serial_hybrid_stages target (c :: rest) (a :: vs) =
  HybridSerial target c a :: serial_hybrid_stages target rest vs.
Proof. reflexivity. Qed.

Lemma hybrid_serial_to_source : forall target comps vals entries final,
  length vals = length comps ->
  hybrid_pipeline_outcome target (serial_hybrid_stages target comps vals) entries final ->
  source_pipeline_outcome target false comps vals entries final.
Proof.
  intros target comps; induction comps as [|c rest IH]; intros [|a vs] entries final Hlen Hout;
    cbn in Hlen; try discriminate.
  - cbn in Hout; inversion Hout; subst; apply SourcePipelineEnd; assumption.
  - cbn in Hout; inversion Hout; subst.
    eapply SourcePipelineStep; [eassumption|].
    apply IH; [lia|eassumption].
Qed.

Lemma hybrid_pipeline_outcome_split : forall target prefix vp rest entries final,
  length vp = length prefix ->
  source_pipeline_callers target prefix vp entries ->
  hybrid_pipeline_outcome target (serial_hybrid_stages target prefix vp ++ rest) entries final ->
  exists mid_entries,
    entries_shape mid_entries entries /\
    memory_initialized_extension (listed_memory entries) (listed_memory mid_entries) /\
    source_pipeline_outcome target false prefix vp entries (listed_memory mid_entries) /\
    hybrid_pipeline_outcome target rest mid_entries final.
Proof.
  intros target prefix; induction prefix as [|c pre_rest IH]; intros [|a vp_rest] rest entries final Hlen Callers Hout;
    cbn in Hlen; try discriminate.
  - cbn in Hout; exists entries; split; [|split; [|split]].
    + apply entries_shape_refl.
    + apply initialized_extension_equiv, byte_memory_equiv_refl.
    + apply SourcePipelineEnd, byte_memory_equiv_refl.
    + exact Hout.
  - cbn in Callers, Hout; destruct Callers as [Cc Cpre].
    inversion Hout as [|? ? ? ? middle ? First Tail|]; subst.
    pose proof (pipeline_original_initialized_extension _ _ _ _ _ Cc First) as Hext1.
    pose proof (pipeline_callers_refresh _ _ _ _ _ Cpre Hext1) as Cpre'.
    destruct (IH vp_rest rest (refreshed_entries middle entries) final ltac:(lia) Cpre' Tail)
      as [mid [Hshape [Hext2 [OutPre OutRest]]]].
    exists mid; split; [|split; [|split]].
    + eapply entries_shape_trans; [exact Hshape|apply entries_shape_refresh].
    + eapply memory_initialized_extension_trans;
        [eapply memory_initialized_extension_trans;
           [exact Hext1|apply initialized_extension_equiv, byte_memory_equiv_sym, refreshed_memory_equiv; exact Hext1]
        |exact Hext2].
    + eapply SourcePipelineStep; [exact First|exact OutPre].
    + exact OutRest.
Qed.

Lemma source_pipeline_outcome_ext : forall target comps vals entries final,
  source_pipeline_callers target comps vals entries ->
  source_pipeline_outcome target false comps vals entries final ->
  memory_initialized_extension (listed_memory entries) final.
Proof.
  intros target comps vals entries final Callers Out; revert Callers.
  induction Out as [e m Heq | c rest a vs e mid m First Rest IH]; intros Callers.
  - apply initialized_extension_equiv; exact Heq.
  - destruct Callers as [Cc Crest].
    pose proof (pipeline_original_initialized_extension _ _ _ _ _ Cc First) as Hext1.
    pose proof (IH (pipeline_callers_refresh _ _ _ _ _ Crest Hext1)) as Hext2.
    eapply memory_initialized_extension_trans; [exact Hext1|].
    eapply memory_initialized_extension_trans;
      [apply initialized_extension_equiv, byte_memory_equiv_sym, refreshed_memory_equiv; exact Hext1|exact Hext2].
Qed.

Lemma entries_equiv_outside_of_mem_outside : forall hidden e m1 m2,
  memory_initialized_extension (listed_memory e) m1 ->
  memory_initialized_extension (listed_memory e) m2 ->
  byte_memory_equiv_outside_set hidden m1 m2 ->
  entries_equiv_outside (fun id => In id hidden) (refreshed_entries m1 e) (refreshed_entries m2 e).
Proof.
  intros hidden e m1 m2 Hext1 Hext2 Hout.
  split.
  - eapply entries_shape_trans; [apply entries_shape_refresh|apply entries_shape_sym, entries_shape_refresh].
  - pose proof (refreshed_memory_equiv _ _ Hext1) as Hr1.
    pose proof (refreshed_memory_equiv _ _ Hext2) as Hr2.
    split.
    + eapply memory_headers_match_trans; [apply memory_headers_match_of_equiv; exact Hr1|].
      eapply memory_headers_match_trans; [apply memory_headers_match_sym, memory_headers_match_of_extension; exact Hext1|].
      eapply memory_headers_match_trans; [apply memory_headers_match_of_extension; exact Hext2|].
      apply memory_headers_match_sym, memory_headers_match_of_equiv; exact Hr2.
    + intros id Hnot.
      eapply allocation_agree_trans; [exact (Hr1 id)|].
      eapply allocation_agree_trans; [exact (Hout id Hnot)|apply allocation_agree_sym; exact (Hr2 id)].
Qed.

(** ** 1. Exact [K -> M] native subgraph lowering refinement. *)
Theorem program_subgraph_replace_refines :
  forall target internal_allocs prefix K_orig suffix vp v_orig vs dropped native_step entries m_hybrid,
  length vp = length prefix ->
  length v_orig = length K_orig ->
  length vs = length suffix ->
  source_pipeline_callers target (prefix ++ K_orig ++ suffix) (vp ++ v_orig ++ vs) entries ->
  (forall id, In id dropped -> In id internal_allocs) ->
  pipeline_loads_avoid target suffix vs (fun id => In id dropped) ->
  (forall e m_nat,
    source_pipeline_callers target K_orig v_orig e ->
    native_step e m_nat ->
    memory_initialized_extension (listed_memory e) m_nat /\
    exists m_slice,
      source_pipeline_outcome target false K_orig v_orig e m_slice /\
      byte_memory_equiv_outside_set dropped m_slice m_nat) ->
  hybrid_pipeline_outcome target
    (serial_hybrid_stages target prefix vp ++
     [HybridNative target K_orig v_orig dropped native_step] ++
     serial_hybrid_stages target suffix vs)
    entries m_hybrid ->
  exists m_orig,
    source_pipeline_outcome target false (prefix ++ K_orig ++ suffix) (vp ++ v_orig ++ vs) entries m_orig /\
    byte_memory_equiv_outside_set internal_allocs m_orig m_hybrid.
Proof.
  intros target internal_allocs prefix K_orig suffix vp v_orig vs dropped native_step entries m_hybrid
    HlenP HlenK HlenS CallersOrig Hsub Hloads Hnat OutHybrid.
  destruct (source_pipeline_callers_app _ _ _ _ _ _ HlenP CallersOrig) as [CPre CKandS].
  destruct (source_pipeline_callers_app _ _ _ _ _ _ HlenK CKandS) as [CK CSuf].
  destruct (hybrid_pipeline_outcome_split _ _ _ _ _ _ HlenP CPre OutHybrid)
    as [mid [Hshape [HextPre [OutPre OutTail]]]].
  assert (CKMid : source_pipeline_callers target K_orig v_orig mid).
  { eapply source_pipeline_callers_equiv;
      [eapply pipeline_callers_refresh; [exact CK|exact HextPre]|
       apply entries_shape_ext_equiv; assumption]. }
  assert (CSufMid : source_pipeline_callers target suffix vs mid).
  { eapply source_pipeline_callers_equiv;
      [eapply pipeline_callers_refresh; [exact CSuf|exact HextPre]|
       apply entries_shape_ext_equiv; assumption]. }
  inversion OutTail as [| |? ? ? ? ? ? m_nat ? Hstep OutSufHyb]; subst.
  apply (hybrid_serial_to_source _ _ _ _ _ HlenS) in OutSufHyb.
  destruct (Hnat mid m_nat CKMid Hstep) as [HextNat [m_slice [OutSlice HeqSliceNat]]].
  pose proof (source_pipeline_outcome_ext _ _ _ _ _ CKMid OutSlice) as HextSlice.
  pose proof (pipeline_callers_refresh _ _ _ _ _ CSufMid HextNat) as CSufNat.
  pose proof (pipeline_callers_refresh _ _ _ _ _ CSufMid HextSlice) as CSufSlice.
  assert (HeqOut : entries_equiv_outside (fun id => In id dropped)
    (refreshed_entries m_nat mid) (refreshed_entries m_slice mid)).
  { apply entries_equiv_outside_of_mem_outside; [exact HextNat|exact HextSlice|apply byte_memory_equiv_outside_set_sym; exact HeqSliceNat]. }
  destruct (pipeline_outcome_transport_outside _ suffix vs (fun id => In id dropped)
    (refreshed_entries m_nat mid) m_hybrid OutSufHyb CSufNat Hloads (refreshed_entries m_slice mid) CSufSlice HeqOut)
    as [m_orig [OutSufOrig [_ HagFinal]]].
  eapply (pipeline_outcome_app _ prefix vp entries (listed_memory mid) OutPre (K_orig ++ suffix) (v_orig ++ vs)
    (fun m => byte_memory_equiv_outside_set internal_allocs m m_hybrid)).
  intros e HeShape HeMem.
  assert (HeEquiv : entries_equiv mid e).
  { split; [eapply entries_shape_trans; [exact Hshape|apply entries_shape_sym; exact HeShape]|apply byte_memory_equiv_sym; exact HeMem]. }
  destruct (pipeline_outcome_transport _ K_orig v_orig mid m_slice OutSlice CKMid e HeEquiv)
    as [m_slice' [OutSlice' EquivSlice']].
  apply (pipeline_outcome_app _ K_orig v_orig e m_slice' OutSlice' suffix vs
    (fun m => byte_memory_equiv_outside_set internal_allocs m m_hybrid)).
  intros e2 He2Shape He2Mem.
  assert (He2Equiv : entries_equiv (refreshed_entries m_slice mid) e2).
  { split.
    - eapply entries_shape_trans; [apply entries_shape_refresh|].
      eapply entries_shape_trans; [exact Hshape|].
      eapply entries_shape_trans; [apply entries_shape_sym; exact HeShape|apply entries_shape_sym; exact He2Shape].
    - eapply byte_memory_equiv_trans; [apply refreshed_memory_equiv; exact HextSlice|].
      eapply byte_memory_equiv_trans; [exact EquivSlice'|apply byte_memory_equiv_sym; exact He2Mem]. }
  destruct (pipeline_outcome_transport _ suffix vs (refreshed_entries m_slice mid) m_orig OutSufOrig CSufSlice e2 He2Equiv)
    as [m_orig' [OutSufOrig' EquivFinal]].
  exists m_orig'; split; [exact OutSufOrig'|].
  intros id HnotInt.
  assert (HnotDrop : ~ In id dropped) by (intro Hd; exact (HnotInt (Hsub id Hd))).
  eapply allocation_agree_trans; [apply allocation_agree_sym; exact (EquivFinal id)|apply allocation_agree_sym; exact (HagFinal id HnotDrop)].
Qed.

(** ** 2. Policy-gated / mixed-budget [K -> M] native subgraph lowering. *)
Theorem program_subgraph_mixed_refines :
  forall target internal_allocs prefix K_orig suffix vp v_orig vs dropped native_step
    (R_native : list allocation_entry -> byte_memory -> byte_memory -> Prop)
    entries m_hybrid,
  length vp = length prefix ->
  length v_orig = length K_orig ->
  length vs = length suffix ->
  source_pipeline_callers target (prefix ++ K_orig ++ suffix) (vp ++ v_orig ++ vs) entries ->
  (forall id, In id dropped -> In id internal_allocs) ->
  pipeline_loads_avoid target suffix vs (fun id => In id dropped) ->
  (forall e m_nat,
    source_pipeline_callers target K_orig v_orig e ->
    native_step e m_nat ->
    memory_initialized_extension (listed_memory e) m_nat /\
    exists m_slice,
      source_pipeline_outcome target false K_orig v_orig e m_slice /\
      R_native e m_slice m_nat) ->
  hybrid_pipeline_outcome target
    (serial_hybrid_stages target prefix vp ++
     [HybridNative target K_orig v_orig dropped native_step] ++
     serial_hybrid_stages target suffix vs)
    entries m_hybrid ->
  exists mid_entries m_slice m_nat,
    entries_shape mid_entries entries /\
    memory_initialized_extension (listed_memory entries) (listed_memory mid_entries) /\
    source_pipeline_outcome target false prefix vp entries (listed_memory mid_entries) /\
    source_pipeline_outcome target false K_orig v_orig mid_entries m_slice /\
    R_native mid_entries m_slice m_nat /\
    source_pipeline_outcome target false suffix vs (refreshed_entries m_nat mid_entries) m_hybrid /\
    ((byte_memory_equiv_outside_set dropped m_slice m_nat) ->
      exists m_orig,
        source_pipeline_outcome target false (prefix ++ K_orig ++ suffix) (vp ++ v_orig ++ vs) entries m_orig /\
        byte_memory_equiv_outside_set internal_allocs m_orig m_hybrid).
Proof.
  intros target internal_allocs prefix K_orig suffix vp v_orig vs dropped native_step R_native entries m_hybrid
    HlenP HlenK HlenS CallersOrig Hsub Hloads Hnat OutHybrid.
  destruct (source_pipeline_callers_app _ _ _ _ _ _ HlenP CallersOrig) as [CPre CKandS].
  destruct (source_pipeline_callers_app _ _ _ _ _ _ HlenK CKandS) as [CK CSuf].
  destruct (hybrid_pipeline_outcome_split _ _ _ _ _ _ HlenP CPre OutHybrid)
    as [mid [Hshape [HextPre [OutPre OutTail]]]].
  assert (CKMid : source_pipeline_callers target K_orig v_orig mid).
  { eapply source_pipeline_callers_equiv;
      [eapply pipeline_callers_refresh; [exact CK|exact HextPre]|
       apply entries_shape_ext_equiv; assumption]. }
  assert (CSufMid : source_pipeline_callers target suffix vs mid).
  { eapply source_pipeline_callers_equiv;
      [eapply pipeline_callers_refresh; [exact CSuf|exact HextPre]|
       apply entries_shape_ext_equiv; assumption]. }
  inversion OutTail as [| |? ? ? ? ? ? m_nat ? Hstep OutSufHyb]; subst.
  apply (hybrid_serial_to_source _ _ _ _ _ HlenS) in OutSufHyb.
  destruct (Hnat mid m_nat CKMid Hstep) as [HextNat [m_slice [OutSlice Hrel]]].
  exists mid, m_slice, m_nat; split; [exact Hshape|split; [exact HextPre|split; [exact OutPre|split; [exact OutSlice|split; [exact Hrel|split; [exact OutSufHyb|]]]]]].
  intro HeqSliceNat.
  pose proof (source_pipeline_outcome_ext _ _ _ _ _ CKMid OutSlice) as HextSlice.
  pose proof (pipeline_callers_refresh _ _ _ _ _ CSufMid HextNat) as CSufNat.
  pose proof (pipeline_callers_refresh _ _ _ _ _ CSufMid HextSlice) as CSufSlice.
  assert (HeqOut : entries_equiv_outside (fun id => In id dropped)
    (refreshed_entries m_nat mid) (refreshed_entries m_slice mid)).
  { apply entries_equiv_outside_of_mem_outside; [exact HextNat|exact HextSlice|apply byte_memory_equiv_outside_set_sym; exact HeqSliceNat]. }
  destruct (pipeline_outcome_transport_outside _ suffix vs (fun id => In id dropped)
    (refreshed_entries m_nat mid) m_hybrid OutSufHyb CSufNat Hloads (refreshed_entries m_slice mid) CSufSlice HeqOut)
    as [m_orig [OutSufOrig [_ HagFinal]]].
  eapply (pipeline_outcome_app _ prefix vp entries (listed_memory mid) OutPre (K_orig ++ suffix) (v_orig ++ vs)
    (fun m => byte_memory_equiv_outside_set internal_allocs m m_hybrid)).
  intros e HeShape HeMem.
  assert (HeEquiv : entries_equiv mid e).
  { split; [eapply entries_shape_trans; [exact Hshape|apply entries_shape_sym; exact HeShape]|apply byte_memory_equiv_sym; exact HeMem]. }
  destruct (pipeline_outcome_transport _ K_orig v_orig mid m_slice OutSlice CKMid e HeEquiv)
    as [m_slice' [OutSlice' EquivSlice']].
  apply (pipeline_outcome_app _ K_orig v_orig e m_slice' OutSlice' suffix vs
    (fun m => byte_memory_equiv_outside_set internal_allocs m m_hybrid)).
  intros e2 He2Shape He2Mem.
  assert (He2Equiv : entries_equiv (refreshed_entries m_slice mid) e2).
  { split.
    - eapply entries_shape_trans; [apply entries_shape_refresh|].
      eapply entries_shape_trans; [exact Hshape|].
      eapply entries_shape_trans; [apply entries_shape_sym; exact HeShape|apply entries_shape_sym; exact He2Shape].
    - eapply byte_memory_equiv_trans; [apply refreshed_memory_equiv; exact HextSlice|].
      eapply byte_memory_equiv_trans; [exact EquivSlice'|apply byte_memory_equiv_sym; exact He2Mem]. }
  destruct (pipeline_outcome_transport _ suffix vs (refreshed_entries m_slice mid) m_orig OutSufOrig CSufSlice e2 He2Equiv)
    as [m_orig' [OutSufOrig' EquivFinal]].
  exists m_orig'; split; [exact OutSufOrig'|].
  intros id HnotInt.
  assert (HnotDrop : ~ In id dropped) by (intro Hd; exact (HnotInt (Hsub id Hd))).
  eapply allocation_agree_trans; [apply allocation_agree_sym; exact (EquivFinal id)|apply allocation_agree_sym; exact (HagFinal id HnotDrop)].
Qed.

(** ** 3. Exact [1 -> K] source-to-source expansion with fresh internal allocations. *)
Theorem program_expand_step_refines :
  forall target internal_allocs new_internals prefix c expanded suffix vp a_c v_exp vs entries m_expanded,
  length vp = length prefix ->
  length v_exp = length expanded ->
  source_pipeline_callers target (prefix ++ [c] ++ suffix) (vp ++ [a_c] ++ vs) entries ->
  source_pipeline_callers target expanded v_exp entries ->
  pipeline_loads_avoid target suffix vs (fun id => In id new_internals) ->
  (forall e m_exp,
    pipeline_component_callers target c a_c e ->
    source_pipeline_callers target expanded v_exp e ->
    source_pipeline_outcome target false expanded v_exp e m_exp ->
    exists m_c,
      pipeline_component_outcome target false c a_c e m_c /\
      byte_memory_equiv_outside_set new_internals m_c m_exp) ->
  source_pipeline_outcome target false (prefix ++ expanded ++ suffix) (vp ++ v_exp ++ vs) entries m_expanded ->
  exists m_orig,
    source_pipeline_outcome target false (prefix ++ [c] ++ suffix) (vp ++ [a_c] ++ vs) entries m_orig /\
    byte_memory_equiv_outside_set (internal_allocs ++ new_internals) m_orig m_expanded.
Proof.
  intros target internal_allocs new_internals prefix c expanded suffix vp a_c v_exp vs entries m_expanded
    HlenP HlenE CallersOrig CExp Hloads Hlocal OutExp.
  destruct (source_pipeline_callers_app _ _ _ _ _ _ HlenP CallersOrig) as [CPre [Cc CSuf]].
  assert (CallersExp : source_pipeline_callers target (prefix ++ expanded ++ suffix) (vp ++ v_exp ++ vs) entries).
  { apply source_pipeline_callers_app_intro; [exact CPre|].
    apply source_pipeline_callers_app_intro; [exact CExp|exact CSuf]. }
  destruct (source_pipeline_outcome_split _ _ _ _ _ _ _ HlenP CallersExp OutExp)
    as [mid [Hshape [HextPre [CTailExp [OutPre OutTailExp]]]]].
  destruct (source_pipeline_outcome_split _ expanded suffix v_exp vs mid m_expanded HlenE CTailExp OutTailExp)
    as [mid2 [Hshape2 [HextExp [CSufMid2 [OutSubExp OutSufExp]]]]].
  assert (CcMid : pipeline_component_callers target c a_c mid).
  { pose proof (pipeline_callers_refresh target [c] [a_c] entries (listed_memory mid) (conj Cc I) HextPre) as [C' _].
    eapply component_callers_entries_equiv; [exact C'|apply entries_shape_ext_equiv; assumption]. }
  assert (CExpMid : source_pipeline_callers target expanded v_exp mid).
  { eapply source_pipeline_callers_equiv;
      [eapply pipeline_callers_refresh; [exact CExp|exact HextPre]|
       apply entries_shape_ext_equiv; assumption]. }
  assert (CSufMid : source_pipeline_callers target suffix vs mid).
  { eapply source_pipeline_callers_equiv;
      [eapply pipeline_callers_refresh; [exact CSuf|exact HextPre]|
       apply entries_shape_ext_equiv; assumption]. }
  destruct (Hlocal mid (listed_memory mid2) CcMid CExpMid OutSubExp) as [m_c [OutC HeqLocal]].
  pose proof (pipeline_original_initialized_extension _ _ _ _ _ CcMid OutC) as HextC.
  pose proof (pipeline_callers_refresh _ _ _ _ _ CSufMid HextC) as CSufC.
  assert (HeqOut : entries_equiv_outside (fun id => In id new_internals) mid2 (refreshed_entries m_c mid)).
  { split.
    - eapply entries_shape_trans; [exact Hshape2|apply entries_shape_sym, entries_shape_refresh].
    - pose proof (refreshed_memory_equiv _ _ HextC) as HrC.
      split.
      + eapply memory_headers_match_trans; [apply memory_headers_match_sym, memory_headers_match_of_extension; exact HextExp|].
        eapply memory_headers_match_trans; [apply memory_headers_match_of_extension; exact HextC|].
        apply memory_headers_match_sym, memory_headers_match_of_equiv; exact HrC.
      + intros id Hnot.
        eapply allocation_agree_trans; [apply allocation_agree_sym; exact (HeqLocal id Hnot)|apply allocation_agree_sym; exact (HrC id)]. }
  destruct (pipeline_outcome_transport_outside _ suffix vs (fun id => In id new_internals)
    mid2 m_expanded OutSufExp CSufMid2 Hloads (refreshed_entries m_c mid) CSufC HeqOut)
    as [m_orig [OutSufOrig [_ HagFinal]]].
  eapply (pipeline_outcome_app _ prefix vp entries (listed_memory mid) OutPre ([c] ++ suffix) ([a_c] ++ vs)
    (fun m => byte_memory_equiv_outside_set (internal_allocs ++ new_internals) m m_expanded)).
  intros e HeShape HeMem.
  assert (HeEquiv : entries_equiv mid e).
  { split; [eapply entries_shape_trans; [exact Hshape|apply entries_shape_sym; exact HeShape]|apply byte_memory_equiv_sym; exact HeMem]. }
  assert (OutTailOrig : source_pipeline_outcome target false (c :: suffix) (a_c :: vs) mid m_orig).
  { eapply SourcePipelineStep; [exact OutC|exact OutSufOrig]. }
  destruct (pipeline_outcome_transport _ (c :: suffix) (a_c :: vs) mid m_orig OutTailOrig (conj CcMid CSufMid) e HeEquiv)
    as [m_orig' [OutTailOrig' EquivFinal]].
  exists m_orig'; split; [exact OutTailOrig'|].
  eapply byte_memory_equiv_outside_set_weaken with (small := new_internals).
  - intros id Hin; apply in_or_app; right; exact Hin.
  - intros id HnotNew.
    eapply allocation_agree_trans; [apply allocation_agree_sym; exact (EquivFinal id)|apply allocation_agree_sym; exact (HagFinal id HnotNew)].
Qed.

(** ** 4. Policy-gated [1 -> K] source-to-source expansion. *)
Theorem program_expand_budget_refines :
  forall target internal_allocs new_internals written_allocs prefix c expanded suffix vp a_c v_exp vs
    (R_expand : list allocation_entry -> byte_memory -> byte_memory -> Prop)
    entries m_expanded,
  length vp = length prefix ->
  length v_exp = length expanded ->
  source_pipeline_callers target (prefix ++ [c] ++ suffix) (vp ++ [a_c] ++ vs) entries ->
  source_pipeline_callers target expanded v_exp entries ->
  (forall e m_exp,
    pipeline_component_callers target c a_c e ->
    source_pipeline_callers target expanded v_exp e ->
    source_pipeline_outcome target false expanded v_exp e m_exp ->
    exists m_c,
      pipeline_component_outcome target false c a_c e m_c /\
      R_expand e m_c m_exp /\
      byte_memory_equiv_outside_set (written_allocs ++ new_internals) m_c m_exp) ->
  source_pipeline_outcome target false (prefix ++ expanded ++ suffix) (vp ++ v_exp ++ vs) entries m_expanded ->
  exists mid_entries m_c m_exp,
    entries_shape mid_entries entries /\
    memory_initialized_extension (listed_memory entries) (listed_memory mid_entries) /\
    source_pipeline_outcome target false prefix vp entries (listed_memory mid_entries) /\
    pipeline_component_outcome target false c a_c mid_entries m_c /\
    source_pipeline_outcome target false expanded v_exp mid_entries m_exp /\
    R_expand mid_entries m_c m_exp /\
    byte_memory_equiv_outside_set (written_allocs ++ internal_allocs ++ new_internals) m_c m_exp /\
    source_pipeline_outcome target false suffix vs (refreshed_entries m_exp mid_entries) m_expanded.
Proof.
  intros target internal_allocs new_internals written_allocs prefix c expanded suffix vp a_c v_exp vs
    R_expand entries m_expanded HlenP HlenE CallersOrig CExp Hlocal OutExp.
  destruct (source_pipeline_callers_app _ _ _ _ _ _ HlenP CallersOrig) as [CPre [Cc CSuf]].
  assert (CallersExp : source_pipeline_callers target (prefix ++ expanded ++ suffix) (vp ++ v_exp ++ vs) entries).
  { apply source_pipeline_callers_app_intro; [exact CPre|].
    apply source_pipeline_callers_app_intro; [exact CExp|exact CSuf]. }
  destruct (source_pipeline_outcome_split _ _ _ _ _ _ _ HlenP CallersExp OutExp)
    as [mid [Hshape [HextPre [CTailExp [OutPre OutTailExp]]]]].
  destruct (source_pipeline_outcome_split _ expanded suffix v_exp vs mid m_expanded HlenE CTailExp OutTailExp)
    as [mid2 [Hshape2 [HextExp [CSufMid2 [OutSubExp OutSufExp]]]]].
  assert (CcMid : pipeline_component_callers target c a_c mid).
  { pose proof (pipeline_callers_refresh target [c] [a_c] entries (listed_memory mid) (conj Cc I) HextPre) as [C' _].
    eapply component_callers_entries_equiv; [exact C'|apply entries_shape_ext_equiv; assumption]. }
  assert (CExpMid : source_pipeline_callers target expanded v_exp mid).
  { eapply source_pipeline_callers_equiv;
      [eapply pipeline_callers_refresh; [exact CExp|exact HextPre]|
       apply entries_shape_ext_equiv; assumption]. }
  destruct (Hlocal mid (listed_memory mid2) CcMid CExpMid OutSubExp) as [m_c [OutC [Hrel Hframe]]].
  assert (HeqRef : entries_equiv mid2 (refreshed_entries (listed_memory mid2) mid)).
  { destruct (entries_shape_ext_equiv mid mid2 Hshape2 HextExp) as [Hs Hm].
    split; [apply entries_shape_sym; exact Hs | apply byte_memory_equiv_sym; exact Hm]. }
  destruct (pipeline_outcome_transport _ suffix vs mid2 m_expanded OutSufExp CSufMid2
    (refreshed_entries (listed_memory mid2) mid) HeqRef) as [m_exp_fin [OutSufRef HeqFin]].
  (* Note: OutSufExp already has exact outcome m_expanded; transport preserves exact equality up to equiv. *)
  assert (OutSufExact : source_pipeline_outcome target false suffix vs (refreshed_entries (listed_memory mid2) mid) m_expanded).
  { (* Apply End-step equivalence adjustment directly via pipeline_outcome_transport_equiv or induction *)
    revert m_exp_fin OutSufRef HeqFin.
    generalize (refreshed_entries (listed_memory mid2) mid) as e_ref.
    clear.
    intros e_ref m_exp_fin OutRef Heq.
    induction OutRef as [e m Heq0 | st rest a0 vs0 e middle m0 First Rest IH].
    - apply SourcePipelineEnd; eapply byte_memory_equiv_trans; [exact Heq0|apply byte_memory_equiv_sym; exact Heq].
    - eapply SourcePipelineStep; [exact First|apply IH; exact Heq]. }
  exists mid, m_c, (listed_memory mid2);
    split; [exact Hshape|split; [exact HextPre|split; [exact OutPre|split; [exact OutC|split; [exact OutSubExp|split; [exact Hrel|split; [|exact OutSufExact]]]]]]].
  eapply byte_memory_equiv_outside_set_weaken; [|exact Hframe].
  intros id Hin; apply in_app_or in Hin as [Hw|Hn]; apply in_or_app; [left; exact Hw|right; apply in_or_app; right; exact Hn].
Qed.
