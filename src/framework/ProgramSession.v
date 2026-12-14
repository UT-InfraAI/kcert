(** * Unified program session refinement over (public, internal) allocations.

    Generalizes [framework/SourcePipelineChain.v] and [framework/SourceMixedPipeline.v]
    to programs with explicit public observable allocations and unobservable persistent
    internal scratch allocations ([internal_allocs]).

    Proves operational memory locality ([region_outside_transport]), and proves
    that [byte_memory_equiv_outside_set internal_allocs] transports across:
    1. single-stage refinement (exact and mixed numerical budget),
    2. [reorder]: swapping two adjacent stages with no RAW/WAR/WAW footprint conflict,
    3. [prune_dead]: dropping a stage whose written allocations are all internal
       and unread by every later stage,
    4. [same_index] fusion (keep, inplace, and drop of an internal intermediate),
    5. any finite composition of checked session steps ([program_session_steps_refines]). *)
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
  SourceMixedPipeline.
Import ListNotations.

(** ** Memory equivalence outside a set of unobservable internal allocations. *)
Definition byte_memory_equiv_outside_set (internal_allocs : list nat) (m n : byte_memory) : Prop :=
  forall id, ~ In id internal_allocs -> allocation_agree m n id.

Lemma byte_memory_equiv_outside_set_refl : forall internal m,
  byte_memory_equiv_outside_set internal m m.
Proof. intros internal m id _; apply allocation_agree_refl. Qed.

Lemma byte_memory_equiv_outside_set_sym : forall internal m n,
  byte_memory_equiv_outside_set internal m n ->
  byte_memory_equiv_outside_set internal n m.
Proof. intros internal m n H id Hnot; apply allocation_agree_sym, H, Hnot. Qed.

Lemma byte_memory_equiv_outside_set_trans : forall internal m n p,
  byte_memory_equiv_outside_set internal m n ->
  byte_memory_equiv_outside_set internal n p ->
  byte_memory_equiv_outside_set internal m p.
Proof.
  intros internal m n p H1 H2 id Hnot.
  eapply allocation_agree_trans; [apply H1|apply H2]; exact Hnot.
Qed.

Lemma byte_memory_equiv_outside_set_of_equiv : forall internal m n,
  byte_memory_equiv m n ->
  byte_memory_equiv_outside_set internal m n.
Proof. intros internal m n H id _; exact (H id). Qed.

Lemma byte_memory_equiv_outside_set_of_single : forall internal dead m n,
  In dead internal ->
  byte_memory_equiv_outside dead m n ->
  byte_memory_equiv_outside_set internal m n.
Proof.
  intros internal dead m n Hin H id Hnot.
  apply H; intro Heq; subst; contradiction.
Qed.

Lemma byte_memory_equiv_outside_set_weaken : forall small big m n,
  (forall id, In id small -> In id big) ->
  byte_memory_equiv_outside_set small m n ->
  byte_memory_equiv_outside_set big m n.
Proof.
  intros small big m n Hsub H id Hnot.
  apply H; intro Hin; apply Hnot, Hsub, Hin.
Qed.

(** Same allocation headers on every allocation, and full cell agreement outside [hidden]. *)
Definition memory_headers_match (m n : byte_memory) : Prop :=
  forall id, match m id, n id with
  | None, None => True
  | Some a, Some b => allocation_header a = allocation_header b
  | _, _ => False
  end.

Definition memory_agree_outside (hidden : nat -> Prop) (m n : byte_memory) : Prop :=
  memory_headers_match m n /\
  forall id, ~ hidden id -> allocation_agree m n id.

Lemma memory_headers_match_refl : forall m, memory_headers_match m m.
Proof. intros m id; destruct (m id); [reflexivity|exact I]. Qed.

Lemma memory_headers_match_sym : forall m n,
  memory_headers_match m n -> memory_headers_match n m.
Proof.
  intros m n H id; specialize (H id); destruct (m id), (n id); try contradiction; auto.
Qed.

Lemma memory_headers_match_trans : forall m n p,
  memory_headers_match m n -> memory_headers_match n p -> memory_headers_match m p.
Proof.
  intros m n p H1 H2 id; specialize (H1 id); specialize (H2 id);
    destruct (m id), (n id), (p id); try contradiction; try exact I; congruence.
Qed.

Lemma memory_headers_match_of_equiv : forall m n,
  byte_memory_equiv m n -> memory_headers_match m n.
Proof.
  intros m n H id; specialize (H id); destruct (m id), (n id); try contradiction; [exact (proj1 H)|exact I].
Qed.

Lemma memory_headers_match_of_extension : forall m n,
  memory_initialized_extension m n -> memory_headers_match m n.
Proof.
  intros m n H id; specialize (H id); destruct (m id), (n id); try contradiction; [exact (proj1 H)|exact I].
Qed.

Lemma memory_agree_outside_refl : forall hidden m, memory_agree_outside hidden m m.
Proof.
  intros hidden m; split; [apply memory_headers_match_refl|intros; apply allocation_agree_refl].
Qed.

Lemma memory_agree_outside_sym : forall hidden m n,
  memory_agree_outside hidden m n -> memory_agree_outside hidden n m.
Proof.
  intros hidden m n [Hh Ha]; split;
    [apply memory_headers_match_sym; exact Hh|intros id Hnot; apply allocation_agree_sym, Ha, Hnot].
Qed.

Lemma memory_agree_outside_trans : forall hidden m n p,
  memory_agree_outside hidden m n -> memory_agree_outside hidden n p ->
  memory_agree_outside hidden m p.
Proof.
  intros hidden m n p [H1 A1] [H2 A2]; split;
    [eapply memory_headers_match_trans; eassumption|
     intros id Hnot; eapply allocation_agree_trans; [apply A1|apply A2]; exact Hnot].
Qed.

Lemma memory_agree_outside_weaken : forall (h1 h2 : nat -> Prop) m n,
  (forall id, h1 id -> h2 id) ->
  memory_agree_outside h1 m n -> memory_agree_outside h2 m n.
Proof.
  intros h1 h2 m n Hsub [Hh Ha]; split; [exact Hh|intros id Hnot; apply Ha; intro H; apply Hnot, Hsub, H].
Qed.

(** ** Region load-view analysis and operational locality outside hidden allocations. *)
Fixpoint region_load_views (region : structured_region) : list nat :=
  match region with
  | RegionEnd _ _ => []
  | RegionDo instruction next => instruction_load_views instruction ++ region_load_views next
  end
with instruction_load_views (instruction : structured_instruction) : list nat :=
  match instruction with
  | LoadInstruction _ view _ => [view]
  | IfInstruction _ _ _ yes no => region_load_views yes ++ region_load_views no
  | ForInstruction _ _ _ _ _ _ _ _ body => region_load_views body
  | _ => []
  end.

Definition load_views_avoid (env : runtime_environment) (views : list nat) (hidden : nat -> Prop) : Prop :=
  forall view, In view views ->
    exists binding descriptor, env view = Some binding /\
      runtime_view_layout binding = Some descriptor /\ ~ hidden (view_allocation descriptor).

Lemma load_views_avoid_keep : forall env env' views hidden,
  load_views_avoid env views hidden -> existing_bindings_preserved env env' ->
  load_views_avoid env' views hidden.
Proof.
  intros env env' views hidden Havoid Hkeep view Hin.
  destruct (Havoid view Hin) as [b [d [Eb [El Hnot]]]].
  exists b, d; split; [apply Hkeep, Eb|split; assumption].
Qed.

Lemma load_views_avoid_app : forall env first second hidden,
  load_views_avoid env (first ++ second) hidden ->
  load_views_avoid env first hidden /\ load_views_avoid env second hidden.
Proof.
  intros env first second hidden Havoid; split; intros view Hin; apply Havoid, in_or_app; [left|right]; exact Hin.
Qed.

Lemma memref_store_headers_step : forall iw cfg ctx m n view args value m',
  memory_headers_match m n ->
  eval_memref_store iw cfg ctx m view args value = Returned m' ->
  exists n', eval_memref_store iw cfg ctx n view args value = Returned n' /\
    memory_headers_match m' n' /\
    (forall other, other <> view_allocation view -> m' other = m other /\ n' other = n other).
Proof.
  intros iw cfg ctx m n view args value m' Hhdr Hstore.
  unfold eval_memref_store, admit_descriptor, eval_byte_store in *.
  destruct (descriptor_shape_check iw view) eqn:Hsh; cbn [bind_execution] in *; [|discriminate].
  pose proof (Hhdr (view_allocation view)) as Hh.
  destruct (m (view_allocation view)) as [a|] eqn:Em; [|discriminate].
  destruct (n (view_allocation view)) as [b|] eqn:En; [|contradiction].
  destruct (allocation_header_checks cfg ctx WriteAccess 0 Store8 a b Hh) as [Hval _].
  rewrite Hval in *.
  destruct (allocation_validb cfg b) eqn:Hv; cbn [bind_execution] in *; [|discriminate].
  rewrite (descriptor_allocation_header_check iw a b view Hh) in *.
  destruct (descriptor_allocation_check iw b view) eqn:Hda; cbn [bind_execution] in *; [|discriminate].
  destruct (resolve_memref_access iw view args) as [offset|r| |r|r] eqn:Hres;
    cbn [bind_execution] in *; try discriminate.
  destruct value as [ty bits|ty]; [|discriminate].
  destruct (scalar_type_eqb ty (storage_type (view_element view)) && value_wfb iw (Bits ty bits));
    [|discriminate].
  destruct (allocation_header_checks cfg ctx WriteAccess offset (view_element view) a b Hh) as [_ Hacc].
  rewrite Hacc in *.
  destruct (byte_access_check cfg ctx WriteAccess b offset (view_element view)); [|discriminate].
  inversion Hstore; subst m'.
  eexists; split; [reflexivity|]; split.
  - intros id; unfold replace_allocation; destruct (Nat.eqb id (view_allocation view)).
    + exact Hh.
    + exact (Hhdr id).
  - intros other Hneq; rewrite !replace_allocation_other by exact Hneq; split; reflexivity.
Qed.

Lemma runtime_store_agree_outside : forall iw cfg ctx hidden m n binding args value m',
  memory_agree_outside hidden m n ->
  eval_runtime_memref_store iw cfg ctx m binding args value = Returned m' ->
  exists n', eval_runtime_memref_store iw cfg ctx n binding args value = Returned n' /\
    memory_agree_outside hidden m' n'.
Proof.
  intros iw cfg ctx hidden m n binding args value m' [Hhdr Hagree] Hstore.
  rewrite runtime_store_erasure_equation in Hstore.
  destruct (runtime_view_check binding) eqn:Hvc; [|discriminate].
  destruct (runtime_view_layout binding) as [view|] eqn:Hlay; [|discriminate].
  destruct (runtime_store_value binding value) as [scalar|r| |r|r] eqn:Hsv;
    cbn [bind_execution] in Hstore; try discriminate.
  destruct (memref_store_headers_step _ _ _ _ _ _ _ _ _ Hhdr Hstore) as [n' [Hstore' [Hhdr' Hother]]].
  exists n'; split.
  - rewrite runtime_store_erasure_equation, Hvc, Hlay, Hsv; cbn [bind_execution]; exact Hstore'.
  - split; [exact Hhdr'|].
    intros id Hnot.
    destruct (Nat.eq_dec id (view_allocation view)) as [->|Hneq].
    + assert (HrtM : eval_runtime_memref_store iw cfg ctx m binding args value = Returned m').
      { rewrite runtime_store_erasure_equation, Hvc, Hlay, Hsv; cbn [bind_execution]; exact Hstore. }
      destruct (runtime_store_agree _ _ _ _ _ _ _ _ _ _ Hlay (Hagree _ Hnot) HrtM) as [n'' [HrtN Hag]].
      rewrite runtime_store_erasure_equation, Hvc, Hlay, Hsv in HrtN; cbn [bind_execution] in HrtN.
      rewrite Hstore' in HrtN; injection HrtN as <-; exact Hag.
    + destruct (Hother id Hneq) as [Hm Hn].
      unfold allocation_agree; rewrite Hm, Hn; exact (Hagree id Hnot).
Qed.

Lemma run_typed_for_agree_outside : forall fuel iw types hidden body1 body2 iv upper step carried m1 m2 out final1,
  (forall index vals c1 c2 res s1,
    memory_agree_outside hidden c1 c2 ->
    body1 index vals c1 = Returned (res, s1) ->
    exists s2, body2 index vals c2 = Returned (res, s2) /\ memory_agree_outside hidden s1 s2) ->
  memory_agree_outside hidden m1 m2 ->
  run_runtime_for fuel iw types body1 iv upper step carried m1 = Returned (out, final1) ->
  exists final2,
    run_runtime_for fuel iw types body2 iv upper step carried m2 = Returned (out, final2) /\
    memory_agree_outside hidden final1 final2.
Proof.
  induction fuel as [|fuel IH]; intros iw types hidden body1 body2 iv upper step carried m1 m2 out final1
    Hstep Hag Hrun; cbn [run_runtime_for run_typed_for] in Hrun |- *.
  - destruct (Z.ltb iv upper); [discriminate|inversion Hrun; subst; exists m2; auto].
  - destruct (Z.ltb iv upper).
    + destruct (signed_index_rangeb iw (iv + step)); [|discriminate].
      unfold check_typed_region_result in Hrun |- *.
      destruct (body1 iv carried m1) as [[res s1]|r| |r|r] eqn:Eb1; cbn [bind_execution] in Hrun; try discriminate.
      destruct (runtime_arguments_check iw types res) eqn:Hty; cbn [bind_execution] in Hrun; [|discriminate].
      destruct (Hstep iv carried m1 m2 res s1 Hag Eb1) as [s2 [Eb2 Hag']].
      rewrite Eb2; cbn [bind_execution]; rewrite Hty; cbn [bind_execution].
      eapply IH; eassumption.
    + inversion Hrun; subst; exists m2; auto.
Qed.

Theorem instruction_outside_transport : forall iw cfg context fuel run1 run2 instruction env hidden m1 m2 local final1,
  load_views_avoid env (instruction_load_views instruction) hidden ->
  memory_agree_outside hidden m1 m2 ->
  (forall expected types body env' c1 c2 values s1,
    load_views_avoid env' (region_load_views body) hidden ->
    memory_agree_outside hidden c1 c2 ->
    run1 expected types body env' c1 = Returned (values, s1) ->
    exists s2, run2 expected types body env' c2 = Returned (values, s2) /\ memory_agree_outside hidden s1 s2) ->
  eval_instruction_in_context iw cfg context fuel run1 instruction env m1 = Returned (local, final1) ->
  exists final2,
    eval_instruction_in_context iw cfg context fuel run2 instruction env m2 = Returned (local, final2) /\
    memory_agree_outside hidden final1 final2.
Proof.
  intros iw cfg context fuel run1 run2 instruction env hidden m1 m2 local final1 Havoid Hag Hrun E.
  destruct instruction; unfold eval_instruction_in_context in E |- *;
    destruct (check_execution_context iw context) as [[]|r| |r|r]; cbn [bind_execution] in E |- *; try discriminate.
  - (* ScalarInstruction *)
    destruct (lookup_scalars env operands) as [p|r| |r|r]; cbn [bind_execution] in E |- *; try discriminate.
    destruct (eval_scalar iw operation p) as [p0|r| |r|r]; cbn [bind_execution] in E |- *; try discriminate.
    destruct (bind_fresh env result (ScalarBinding p0)) as [p1|r| |r|r]; cbn [bind_execution] in E |- *; try discriminate.
    inversion E; subst; exists m2; auto.
  - (* LoadInstruction *)
    destruct (lookup_runtime_view env view) as [binding|r| |r|r] eqn:Hview; cbn [bind_execution] in E |- *; try discriminate.
    destruct (lookup_scalars env indices) as [args|r| |r|r]; cbn [bind_execution] in E |- *; try discriminate.
    destruct (Havoid view (or_introl eq_refl)) as [b [d [Eb [El Hnot]]]].
    assert (Hb : binding = b).
    { unfold lookup_runtime_view in Hview; rewrite Eb in Hview; destruct b; try discriminate; injection Hview; congruence. }
    subst b.
    rewrite (runtime_load_agree iw cfg (execution_access_context context) m1 m2 binding d args El (proj2 Hag _ Hnot)) in E.
    destruct (eval_runtime_memref_load iw cfg (execution_access_context context) m2 binding args) as [p|r| |r|r];
      cbn [bind_execution] in E |- *; try discriminate.
    destruct (bind_fresh env result p) as [p0|r| |r|r]; cbn [bind_execution] in E |- *; try discriminate.
    inversion E; subst; exists m2; auto.
  - (* StoreInstruction *)
    destruct (lookup_runtime_view env view) as [binding|r| |r|r]; cbn [bind_execution] in E |- *; try discriminate.
    destruct (lookup_binding env value) as [v|r| |r|r]; cbn [bind_execution] in E |- *; try discriminate.
    destruct (lookup_scalars env indices) as [args|r| |r|r]; cbn [bind_execution] in E |- *; try discriminate.
    destruct (eval_runtime_memref_store iw cfg (execution_access_context context) m1 binding args v)
      as [s1|r| |r|r] eqn:Hst; cbn [bind_execution] in E; try discriminate.
    inversion E; subst local final1.
    destruct (runtime_store_agree_outside _ _ _ _ _ _ _ _ _ _ Hag Hst) as [s2 [Hst2 Hag2]].
    rewrite Hst2; cbn [bind_execution]; exists s2; auto.
  - (* DimInstruction *)
    destruct (lookup_runtime_view env view) as [p|r| |r|r]; cbn [bind_execution] in E |- *; try discriminate.
    destruct (lookup_scalar env dimension) as [p0|r| |r|r]; cbn [bind_execution] in E |- *; try discriminate.
    destruct (eval_runtime_memref_dim iw p p0) as [p1|r| |r|r]; cbn [bind_execution] in E |- *; try discriminate.
    destruct (bind_fresh env result (ScalarBinding p1)) as [p2|r| |r|r]; cbn [bind_execution] in E |- *; try discriminate.
    inversion E; subst; exists m2; auto.
  - (* CastInstruction *)
    unfold bind_binding_result in E |- *.
    destruct (eval_runtime_view_cast iw env source ty) as [p|r| |r|r]; cbn [bind_execution] in E |- *; try discriminate.
    destruct (bind_fresh env result p) as [p0|r| |r|r]; cbn [bind_execution] in E |- *; try discriminate.
    inversion E; subst; exists m2; auto.
  - (* SubViewInstruction *)
    unfold bind_binding_result in E |- *.
    destruct (eval_runtime_view_subview iw env source offsets sizes steps ty) as [p|r| |r|r]; cbn [bind_execution] in E |- *; try discriminate.
    destruct (bind_fresh env result p) as [p0|r| |r|r]; cbn [bind_execution] in E |- *; try discriminate.
    inversion E; subst; exists m2; auto.
  - (* GpuIdentityInstruction *)
    destruct context as [|l c]; [discriminate|].
    destruct (lookup_scalars env operands) as [p|r| |r|r]; cbn [bind_execution] in E |- *; try discriminate.
    destruct (eval_gpu_identity iw l c operation p) as [p0|r| |r|r]; cbn [bind_execution] in E |- *; try discriminate.
    destruct (bind_fresh env result (ScalarBinding p0)) as [p1|r| |r|r]; cbn [bind_execution] in E |- *; try discriminate.
    inversion E; subst; exists m2; auto.
  - (* IfInstruction *)
    cbn [instruction_load_views] in Havoid; apply load_views_avoid_app in Havoid as [Hyes Hno].
    destruct (lookup_scalar env condition) as [val|r| |r|r]; cbn [bind_execution] in E |- *; try discriminate.
    unfold bind_instruction_results, eval_runtime_if, eval_typed_if in E |- *.
    destruct (scalar_arguments_check iw [Integer W1] [val]); [|discriminate].
    destruct val as [ty bits|ty]; [|discriminate].
    destruct (bits =? 0)%Z; unfold check_typed_region_result in E |- *.
    + destruct (run1 YieldExit types no env m1) as [[vals s1]|r| |r|r] eqn:Er1; cbn [bind_execution] in E; try discriminate.
      destruct (runtime_arguments_check iw types vals) eqn:Hty; cbn [bind_execution] in E; [|discriminate].
      destruct (bind_runtime_values env results vals) as [env'|r| |r|r] eqn:Ebind; cbn [bind_execution] in E; try discriminate.
      inversion E; subst local final1.
      destruct (Hrun _ _ _ _ _ _ _ _ Hno Hag Er1) as [s2 [Er2 Hag2]].
      rewrite Er2; cbn [bind_execution]; rewrite Hty; cbn [bind_execution]; rewrite Ebind; cbn [bind_execution].
      exists s2; auto.
    + destruct (run1 YieldExit types yes env m1) as [[vals s1]|r| |r|r] eqn:Er1; cbn [bind_execution] in E; try discriminate.
      destruct (runtime_arguments_check iw types vals) eqn:Hty; cbn [bind_execution] in E; [|discriminate].
      destruct (bind_runtime_values env results vals) as [env'|r| |r|r] eqn:Ebind; cbn [bind_execution] in E; try discriminate.
      inversion E; subst local final1.
      destruct (Hrun _ _ _ _ _ _ _ _ Hyes Hag Er1) as [s2 [Er2 Hag2]].
      rewrite Er2; cbn [bind_execution]; rewrite Hty; cbn [bind_execution]; rewrite Ebind; cbn [bind_execution].
      exists s2; auto.
  - (* ForInstruction *)
    cbn [instruction_load_views] in Havoid.
    destruct (lookup_scalar env lower) as [lo|r| |r|r]; cbn [bind_execution] in E |- *; try discriminate.
    destruct (lookup_scalar env upper) as [hi|r| |r|r]; cbn [bind_execution] in E |- *; try discriminate.
    destruct (lookup_scalar env step) as [delta|r| |r|r]; cbn [bind_execution] in E |- *; try discriminate.
    destruct (lookup_bindings env initial) as [vals|r| |r|r]; cbn [bind_execution] in E |- *; try discriminate.
    destruct (Nat.eqb (length arguments) (length types) && Nat.eqb (length results) (length types)); [|discriminate].
    unfold bind_instruction_results, eval_runtime_for, eval_typed_for in E |- *.
    destruct (scalar_arguments_check iw [Index; Index; Index] [lo; hi; delta] && runtime_arguments_check iw types vals);
      [|discriminate].
    destruct lo as [tlo blo|tlo], hi as [thi bhi|thi], delta as [td bdelta|td]; try discriminate.
    cbv zeta in E |- *; destruct (0 <? signed_bits iw Index bdelta)%Z; [|discriminate].
    match type of E with
    | context [run_typed_for ?f ?iw0 ?chk ?b1 ?iv0 ?u0 ?s0 ?v0 ?m0] =>
        destruct (run_typed_for f iw0 chk b1 iv0 u0 s0 v0 m0) as [[out s1]|r| |r|r] eqn:Efor;
          cbn [bind_execution] in E; try discriminate
    end.
    destruct (bind_runtime_values env results out) as [env'|r| |r|r] eqn:Ebind; cbn [bind_execution] in E; try discriminate.
    inversion E; subst local final1.
    change (run_typed_for fuel iw (runtime_arguments_check iw types)) with (run_runtime_for fuel iw types) in Efor.
    destruct (run_typed_for_agree_outside fuel iw types hidden
      (fun iv carried m => bind_execution (bind_runtime_values env (induction :: arguments) (ScalarBinding (make_bits iw Index iv) :: carried))
        (fun local => run1 YieldExit types body local m))
      (fun iv carried m => bind_execution (bind_runtime_values env (induction :: arguments) (ScalarBinding (make_bits iw Index iv) :: carried))
        (fun local => run2 YieldExit types body local m))
      (signed_bits iw Index blo) (signed_bits iw Index bhi) (signed_bits iw Index bdelta)
      vals m1 m2 out s1) as [s2 [Efor2 Hag2]].
    + intros index carried c1 c2 res st1 Hag_c Ebody.
      destruct (bind_runtime_values env (induction :: arguments) (ScalarBinding (make_bits iw Index index) :: carried))
        as [lenv|r| |r|r] eqn:Elb; cbn [bind_execution] in Ebody |- *; try discriminate.
      eapply Hrun; [|exact Hag_c|exact Ebody].
      eapply load_views_avoid_keep; [exact Havoid|eapply bind_runtime_values_preserves_existing; exact Elb].
    + exact Hag.
    + exact Efor.
    + exists s2; split; [|exact Hag2].
      transitivity (bind_execution (Returned (out, s2)) (fun '(values, memory) =>
        bind_execution (bind_runtime_values env results values) (fun next => Returned (next, memory)))).
      * f_equal; exact Efor2.
      * cbn [bind_execution]; rewrite Ebind; reflexivity.
  - (* FloatingInstruction *)
    destruct (lookup_bindings env operands) as [p|r| |r|r]; cbn [bind_execution] in E |- *; try discriminate.
    destruct (FloatingOps.eval_floating_in (config_hardware cfg) iw operation p) as [p0|r| |r|r]; cbn [bind_execution] in E |- *; try discriminate.
    destruct (bind_fresh env result p0) as [p1|r| |r|r]; cbn [bind_execution] in E |- *; try discriminate.
    inversion E; subst; exists m2; auto.
Qed.

Theorem region_outside_transport : forall fuel iw cfg context expected types body env hidden m1 m2 values final1,
  load_views_avoid env (region_load_views body) hidden ->
  memory_agree_outside hidden m1 m2 ->
  eval_region_in_context fuel iw cfg context expected types body env m1 = Returned (values, final1) ->
  exists final2,
    eval_region_in_context fuel iw cfg context expected types body env m2 = Returned (values, final2) /\
    memory_agree_outside hidden final1 final2.
Proof.
  induction fuel as [|fuel IH]; intros iw cfg context expected types body env hidden m1 m2 values final1 Havoid Hag E;
    cbn [eval_region_in_context] in E |- *;
    destruct (check_execution_context iw context) as [[]|r| |r|r]; cbn [bind_execution] in E |- *; try discriminate.
  destruct body as [kind ids|instruction following].
  - destruct (exit_eqb kind expected); [|discriminate].
    unfold check_runtime_region_result, check_typed_region_result in E |- *.
    destruct (lookup_bindings env ids) as [bindings|r| |r|r]; cbn [bind_execution] in E |- *; try discriminate.
    destruct (runtime_arguments_check iw types bindings); cbn [bind_execution] in E |- *; [|discriminate].
    inversion E; subst; exists m2; auto.
  - cbn [region_load_views] in Havoid; apply load_views_avoid_app in Havoid as [Hhere Hlater].
    destruct (eval_instruction_in_context iw cfg context fuel (eval_region_in_context fuel iw cfg context)
      instruction env m1) as [[local s1]|r| |r|r] eqn:Estep; cbn [bind_execution] in E; try discriminate.
    destruct (instruction_outside_transport iw cfg context fuel
      (eval_region_in_context fuel iw cfg context) (eval_region_in_context fuel iw cfg context)
      instruction env hidden m1 m2 local s1 Hhere Hag
      (fun exp tys bd e' c1 c2 vs st1 Ha Hg Er => IH iw cfg context exp tys bd e' hidden c1 c2 vs st1 Ha Hg Er)
      Estep) as [s2 [Estep2 Hag2]].
    rewrite Estep2; cbn [bind_execution].
    eapply IH; [|exact Hag2|exact E].
    eapply load_views_avoid_keep; [exact Hlater|eapply structured_instruction_preserves_existing; exact Estep].
Qed.

(** ** Stage-level footprint properties: write frame and load avoidance. *)
Definition stage_writes_within target (component : source_pipeline_component target)
  (args : list runtime_binding) (allowed : nat -> Prop) : Prop :=
  let kernel := pipeline_component_kernel target component in
  forall attached,
    attach_arguments (decoded_function_parameters kernel) args = Returned attached ->
    store_views_bound (argument_environment attached) (region_store_views (decoded_body (decoded_function_region kernel))) allowed.

Definition stage_loads_avoid target (component : source_pipeline_component target)
  (args : list runtime_binding) (hidden : nat -> Prop) : Prop :=
  let kernel := pipeline_component_kernel target component in
  forall attached,
    attach_arguments (decoded_function_parameters kernel) args = Returned attached ->
    load_views_avoid (argument_environment attached) (region_load_views (decoded_body (decoded_function_region kernel))) hidden.

Lemma caller_result_unchanged_outside : forall values entries final allowed,
  unchanged_outside allowed (listed_memory entries) final ->
  memory_initialized_extension (listed_memory entries) final ->
  forall id, ~ allowed id -> allocation_agree (listed_memory entries) (caller_result (serial_input values entries) final) id.
Proof.
  intros values entries final allowed Hunch Hext id Hnot.
  eapply allocation_agree_trans.
  - apply allocation_agree_eq; symmetry; apply Hunch; exact Hnot.
  - apply allocation_agree_sym; apply caller_result_extension; exact Hext.
Qed.

Theorem component_write_frame : forall target component args entries allowed memory,
  pipeline_component_callers target component args entries ->
  stage_writes_within target component args allowed ->
  pipeline_component_outcome target false component args entries memory ->
  memory_agree_outside allowed (listed_memory entries) memory.
Proof.
  intros target component args entries allowed memory Caller Hwrites Outcome.
  pose proof (pipeline_original_initialized_extension _ _ _ _ _ Caller Outcome) as Hext.
  split; [apply memory_headers_match_of_extension; exact Hext|].
  destruct (pipeline_component_run _ _ _ _ Caller) as [attached [fuel [final [_ [Hatt [_ [_ [Hrun [HextF Hout]]]]]]]]].
  pose proof (region_store_frame fuel _ _ _ _ _ _ _ allowed (listed_memory entries) (listed_memory entries)
    [] final (Hwrites attached Hatt) (fun _ _ => eq_refl) Hrun) as Hframe.
  intros id Hnot.
  eapply allocation_agree_trans; [eapply caller_result_unchanged_outside; eassumption|exact (Hout _ Outcome id)].
Qed.

Definition entries_equiv_outside (hidden : nat -> Prop) (e1 e2 : list allocation_entry) : Prop :=
  entries_shape e1 e2 /\ memory_agree_outside hidden (listed_memory e1) (listed_memory e2).

Lemma entries_equiv_outside_refresh : forall hidden e1 e2 m1 m2,
  entries_equiv_outside hidden e1 e2 ->
  memory_agree_outside hidden m1 m2 ->
  memory_initialized_extension (listed_memory e1) m1 ->
  memory_initialized_extension (listed_memory e2) m2 ->
  entries_equiv_outside hidden (refreshed_entries m1 e1) (refreshed_entries m2 e2).
Proof.
  intros hidden e1 e2 m1 m2 [Hshape _] Hag Hext1 Hext2.
  split.
  - eapply entries_shape_trans; [apply entries_shape_refresh|].
    eapply entries_shape_trans; [exact Hshape|apply entries_shape_sym, entries_shape_refresh].
  - pose proof (refreshed_memory_equiv _ _ Hext1) as Hr1.
    pose proof (refreshed_memory_equiv _ _ Hext2) as Hr2.
    split.
    + eapply memory_headers_match_trans; [apply memory_headers_match_of_equiv; exact Hr1|].
      eapply memory_headers_match_trans; [exact (proj1 Hag)|apply memory_headers_match_sym, memory_headers_match_of_equiv; exact Hr2].
    + intros id Hnot.
      eapply allocation_agree_trans; [exact (Hr1 id)|].
      eapply allocation_agree_trans; [exact (proj2 Hag id Hnot)|apply allocation_agree_sym; exact (Hr2 id)].
Qed.

Theorem component_outcome_transport_outside : forall target component args hidden e1 e2 m1,
  pipeline_component_callers target component args e1 ->
  pipeline_component_callers target component args e2 ->
  stage_loads_avoid target component args hidden ->
  entries_equiv_outside hidden e1 e2 ->
  pipeline_component_outcome target false component args e1 m1 ->
  exists m2,
    pipeline_component_outcome target false component args e2 m2 /\
    memory_agree_outside hidden m1 m2.
Proof.
  intros target component args hidden e1 e2 m1 Caller1 Caller2 Hloads [Hshape Hag] Out1.
  destruct (pipeline_component_run _ _ _ _ Caller1) as [att1 [fuel1 [fin1 [_ [Hatt1 [_ [_ [Hrun1 [Hext1 Hout1]]]]]]]]].
  destruct (pipeline_component_run _ _ _ _ Caller2) as [att2 [fuel2 [fin2 [_ [Hatt2 [_ [_ [Hrun2 [Hext2 Hout2]]]]]]]]].
  rewrite Hatt1 in Hatt2; injection Hatt2 as <-.
  destruct (source_stage_outcome_exists _ _ _ _ _ _ Caller2) as [m2 Out2].
  exists m2; split; [exact Out2|].
  destruct (region_outside_transport fuel1 _ _ _ _ _ _ _ hidden _ _ [] fin1 (Hloads att1 Hatt1) Hag Hrun1)
    as [fin2' [Hrun2' HagF]].
  pose proof (eval_region_thread_execution _ _ _ _ _ _ _ _ _ _ _ FinishThread ThreadFinished Hrun2' eq_refl) as Th1.
  pose proof (eval_region_thread_execution _ _ _ _ _ _ _ _ _ _ _ FinishThread ThreadFinished Hrun2 eq_refl) as Th2.
  pose proof (completed_thread_execution_unique _ _ _ _ _ _ _ Th1 Th2) as Heq; subst fin2'.
  assert (Hm1 : byte_memory_equiv m1 fin1).
  { eapply byte_memory_equiv_trans; [apply byte_memory_equiv_sym; exact (Hout1 _ Out1)|apply caller_result_extension; exact Hext1]. }
  assert (Hm2 : byte_memory_equiv fin2 m2).
  { eapply byte_memory_equiv_trans; [apply byte_memory_equiv_sym, caller_result_extension; exact Hext2|exact (Hout2 _ Out2)]. }
  split.
  - eapply memory_headers_match_trans; [apply memory_headers_match_of_equiv; exact Hm1|].
    eapply memory_headers_match_trans; [exact (proj1 HagF)|apply memory_headers_match_of_equiv; exact Hm2].
  - intros id Hnot.
    eapply allocation_agree_trans; [exact (Hm1 id)|].
    eapply allocation_agree_trans; [exact (proj2 HagF id Hnot)|exact (Hm2 id)].
Qed.

Fixpoint pipeline_loads_avoid target (components : list (source_pipeline_component target))
  (values : list (list runtime_binding)) (hidden : nat -> Prop) : Prop :=
  match components, values with
  | [], [] => True
  | c :: rest, args :: following =>
      stage_loads_avoid target c args hidden /\ pipeline_loads_avoid target rest following hidden
  | _, _ => False
  end.

Theorem pipeline_outcome_transport_outside : forall target components values hidden e1 m1,
  source_pipeline_outcome target false components values e1 m1 ->
  source_pipeline_callers target components values e1 ->
  pipeline_loads_avoid target components values hidden ->
  forall e2,
    source_pipeline_callers target components values e2 ->
    entries_equiv_outside hidden e1 e2 ->
    exists m2,
      source_pipeline_outcome target false components values e2 m2 /\
      memory_agree_outside hidden m1 m2.
Proof.
  intros target components values hidden e1 m1 Out1;
    induction Out1 as [entries memory End | c rest args following entries middle memory First Rest IH];
    intros Callers1 Hloads e2 Callers2 Heq.
  - exists (listed_memory e2); split; [apply SourcePipelineEnd, byte_memory_equiv_refl|].
    destruct Heq as [_ [Hhdr Hag]].
    split.
    + eapply memory_headers_match_trans; [apply memory_headers_match_sym, memory_headers_match_of_equiv; exact End|exact Hhdr].
    + intros id Hnot; eapply allocation_agree_trans; [apply allocation_agree_sym; exact (End id)|exact (Hag id Hnot)].
  - destruct Callers1 as [C1 RestC1]; destruct Callers2 as [C2 RestC2]; destruct Hloads as [L1 RestL].
    destruct (component_outcome_transport_outside _ _ _ _ _ _ _ C1 C2 L1 Heq First) as [mid2 [First2 HagM]].
    pose proof (pipeline_original_initialized_extension _ _ _ _ _ C1 First) as Hext1.
    pose proof (pipeline_original_initialized_extension _ _ _ _ _ C2 First2) as Hext2.
    destruct (IH (pipeline_callers_refresh _ _ _ _ _ RestC1 Hext1) RestL
      (refreshed_entries mid2 e2)
      (pipeline_callers_refresh _ _ _ _ _ RestC2 Hext2)
      (entries_equiv_outside_refresh _ _ _ _ _ Heq HagM Hext1 Hext2)) as [m2 [Rest2 HagF]].
    exists m2; split; [eapply SourcePipelineStep; eassumption|exact HagF].
Qed.

(** ** Prefix/suffix splicing helpers for local [K -> M] pipeline rewrites. *)
(** Clean caller-indexed split of a pipeline execution into prefix and suffix. *)
Lemma source_pipeline_outcome_split : forall target first second v1 v2 entries memory,
  length v1 = length first ->
  source_pipeline_callers target (first ++ second) (v1 ++ v2) entries ->
  source_pipeline_outcome target false (first ++ second) (v1 ++ v2) entries memory ->
  exists mid_entries,
    entries_shape mid_entries entries /\
    memory_initialized_extension (listed_memory entries) (listed_memory mid_entries) /\
    source_pipeline_callers target second v2 mid_entries /\
    source_pipeline_outcome target false first v1 entries (listed_memory mid_entries) /\
    source_pipeline_outcome target false second v2 mid_entries memory.
Proof.
  intros target first; induction first as [|c rest IH]; intros second [|a v1] v2 entries memory Hlen Callers Out;
    cbn in Hlen; try discriminate.
  - cbn in Callers, Out; exists entries; split; [|split; [|split; [|split]]].
    + apply entries_shape_refl.
    + apply initialized_extension_equiv, byte_memory_equiv_refl.
    + exact Callers.
    + apply SourcePipelineEnd, byte_memory_equiv_refl.
    + exact Out.
  - cbn in Callers, Out; destruct Callers as [C1 RestC].
    inversion Out as [|? ? ? ? ? middle ? First Rest]; subst.
    pose proof (pipeline_original_initialized_extension _ _ _ _ _ C1 First) as Hext1.
    pose proof (pipeline_callers_refresh _ _ _ _ _ RestC Hext1) as RestC'.
    destruct (IH second v1 v2 (refreshed_entries middle entries) memory ltac:(lia) RestC' Rest)
      as [mid [Hshape [Hext2 [CSec [OutPre OutSec]]]]].
    exists mid; split; [|split; [|split; [|split]]].
    + eapply entries_shape_trans; [exact Hshape|apply entries_shape_refresh].
    + eapply memory_initialized_extension_trans;
        [eapply memory_initialized_extension_trans; [exact Hext1|apply initialized_extension_equiv, byte_memory_equiv_sym, refreshed_memory_equiv; exact Hext1]|exact Hext2].
    + exact CSec.
    + eapply SourcePipelineStep; [exact First|exact OutPre].
    + exact OutSec.
Qed.

(** ** 1. Single-stage refinement (exact and mixed budget) outside [internal_allocs]. *)
Theorem program_stage_exact_refines : forall target internal_allocs components values entries memory,
  source_pipeline_callers target components values entries ->
  source_pipeline_outcome target true components values entries memory ->
  exists original,
    source_pipeline_outcome target false components values entries original /\
    byte_memory_equiv_outside_set internal_allocs original memory.
Proof.
  intros target internal_allocs components values entries memory Callers Out.
  exists memory; split.
  - eapply source_pipeline_preserves_complete_memory; eassumption.
  - apply byte_memory_equiv_outside_set_refl.
Qed.

(** Mixed-budget pipeline transport outside [internal_allocs]: each mixed stage
    chains its declared relation, and any exact prefix transports bitwise. *)
Theorem program_mixed_pipeline_chained : forall target internal_allocs stages values entries memory,
  Forall (mixed_stage_sound target) stages ->
  source_pipeline_callers target (mixed_components target stages) values entries ->
  mixed_pipeline_conditions target stages values entries ->
  mixed_pipeline_outcome target stages values entries memory ->
  mixed_pipeline_chain target stages values entries memory /\
  (forall exact_stages,
    stages = map (exact_mixed_stage target) exact_stages ->
    exists original,
      source_pipeline_outcome target false exact_stages values entries original /\
      byte_memory_equiv_outside_set internal_allocs original memory).
Proof.
  intros target internal_allocs stages values entries memory Sound Callers Conds Out.
  pose proof (mixed_pipeline_chained _ _ _ _ _ Sound Callers Conds Out) as Chain.
  split; [exact Chain|].
  intros exact_stages ->.
  exists memory; split; [apply exact_mixed_chain_source; exact Chain|apply byte_memory_equiv_outside_set_refl].
Qed.

(** ** 2. [reorder]: swapping two adjacent stages with no RAW/WAR/WAW conflict. *)
(** Decidable-list formulation of [reorder] (100% constructive, zero axioms!). *)
Theorem adjacent_reorder_exact : forall target c1 c2 a1 a2 (w1 w2 r1 r2 : list nat) entries m21,
  source_pipeline_callers target [c1; c2] [a1; a2] entries ->
  stage_writes_within target c1 a1 (fun id => In id w1) ->
  stage_loads_avoid target c1 a1 (fun id => ~ In id r1) ->
  stage_writes_within target c2 a2 (fun id => In id w2) ->
  stage_loads_avoid target c2 a2 (fun id => ~ In id r2) ->
  (forall id, In id w1 -> ~ In id r2) ->
  (forall id, In id r1 -> ~ In id w2) ->
  (forall id, In id w1 -> ~ In id w2) ->
  source_pipeline_outcome target false [c2; c1] [a2; a1] entries m21 ->
  exists m12,
    source_pipeline_outcome target false [c1; c2] [a1; a2] entries m12 /\
    byte_memory_equiv m12 m21.
Proof.
  intros target c1 c2 a1 a2 w1 w2 r1 r2 entries m21 [C1 [C2 _]] W1 L1 W2 L2 NoRAW NoWAR NoWAW Out21.
  inversion Out21 as [|? ? ? ? ? mid2 ? OutC2 Rest1]; subst.
  inversion Rest1 as [|? ? ? ? ? mid21 ? OutC1_after2 End21]; subst.
  inversion End21 as [? ? Equiv21|]; subst.
  destruct (source_stage_outcome_exists _ _ _ _ _ _ C1) as [mid1 OutC1].
  pose proof (pipeline_original_initialized_extension _ _ _ _ _ C1 OutC1) as Ext1.
  pose proof (pipeline_original_initialized_extension _ _ _ _ _ C2 OutC2) as Ext2.
  pose proof (pipeline_callers_refresh target [c2] [a2] entries mid1 (conj C2 I) Ext1) as [C2_after1 _].
  pose proof (pipeline_callers_refresh target [c1] [a1] entries mid2 (conj C1 I) Ext2) as [C1_after2 _].
  pose proof (component_write_frame _ _ _ _ _ _ C1 W1 OutC1) as Frame1.
  pose proof (component_write_frame _ _ _ _ _ _ C2 W2 OutC2) as Frame2.
  assert (L2_w1 : stage_loads_avoid target c2 a2 (fun id => In id w1)).
  { intros att Hatt view Hin; destruct (L2 att Hatt view Hin) as [b [d [Eb [El Hnr]]]].
    exists b, d; split; [exact Eb|split; [exact El|intro Hw; apply Hnr; intro Hr; exact (NoRAW _ Hw Hr)]]. }
  assert (Eq1 : entries_equiv_outside (fun id => In id w1) entries (refreshed_entries mid1 entries)).
  { split; [apply entries_shape_sym, entries_shape_refresh|].
    pose proof (refreshed_memory_equiv _ _ Ext1) as Hr1.
    split.
    - eapply memory_headers_match_trans; [exact (proj1 Frame1)|apply memory_headers_match_sym, memory_headers_match_of_equiv; exact Hr1].
    - intros id Hnot; eapply allocation_agree_trans; [exact (proj2 Frame1 id Hnot)|apply allocation_agree_sym; exact (Hr1 id)]. }
  destruct (component_outcome_transport_outside _ _ _ (fun id => In id w1) _ _ _ C2 C2_after1 L2_w1 Eq1 OutC2)
    as [mid12 [OutC2_after1 Agree_w1]].
  pose proof (pipeline_original_initialized_extension _ _ _ _ _ C2_after1 OutC2_after1) as Ext12.
  pose proof (pipeline_original_initialized_extension _ _ _ _ _ C1_after2 OutC1_after2) as Ext21.
  pose proof (component_write_frame _ _ _ _ _ _ C2_after1 W2 OutC2_after1) as Frame2_after1.
  pose proof (component_write_frame _ _ _ _ _ _ C1_after2 W1 OutC1_after2) as Frame1_after2.
  assert (L1_w2 : stage_loads_avoid target c1 a1 (fun id => In id w2)).
  { intros att Hatt view Hin; destruct (L1 att Hatt view Hin) as [b [d [Eb [El Hnr]]]].
    exists b, d; split; [exact Eb|split; [exact El|intro Hw; apply Hnr; intro Hr; exact (NoWAR _ Hr Hw)]]. }
  assert (Eq2 : entries_equiv_outside (fun id => In id w2) entries (refreshed_entries mid2 entries)).
  { split; [apply entries_shape_sym, entries_shape_refresh|].
    pose proof (refreshed_memory_equiv _ _ Ext2) as Hr2.
    split.
    - eapply memory_headers_match_trans; [exact (proj1 Frame2)|apply memory_headers_match_sym, memory_headers_match_of_equiv; exact Hr2].
    - intros id Hnot; eapply allocation_agree_trans; [exact (proj2 Frame2 id Hnot)|apply allocation_agree_sym; exact (Hr2 id)]. }
  destruct (component_outcome_transport_outside _ _ _ (fun id => In id w2) _ _ _ C1 C1_after2 L1_w2 Eq2 OutC1)
    as [mid21' [OutC1_after2' Agree_w2]].
  assert (Same21 : byte_memory_equiv mid21' mid21).
  { destruct (pipeline_component_run _ _ _ _ C1_after2) as [att [fuel [fin [_ [_ [_ [_ [_ [_ Hout]]]]]]]]].
    eapply byte_memory_equiv_trans; [apply byte_memory_equiv_sym; exact (Hout _ OutC1_after2')|exact (Hout _ OutC1_after2)]. }
  exists (listed_memory (refreshed_entries mid12 (refreshed_entries mid1 entries))).
  split.
  - eapply SourcePipelineStep; [exact OutC1|].
    eapply SourcePipelineStep; [exact OutC2_after1|apply SourcePipelineEnd, byte_memory_equiv_refl].
  - assert (Hm12 : byte_memory_equiv (listed_memory (refreshed_entries mid12 (refreshed_entries mid1 entries))) mid12).
    { apply refreshed_memory_equiv; exact Ext12. }
    assert (Hm21 : byte_memory_equiv mid21 m21).
    { eapply byte_memory_equiv_trans; [apply byte_memory_equiv_sym, refreshed_memory_equiv; exact Ext21|exact Equiv21]. }
    eapply byte_memory_equiv_trans; [exact Hm12|].
    eapply byte_memory_equiv_trans; [|exact Hm21].
    intro id; destruct (in_dec Nat.eq_dec id w1) as [Hin1|Hnot1].
    + assert (Hnot2 : ~ In id w2) by (exact (NoWAW id Hin1)).
      (* mid12(id) == mid1(id) == mid21'(id) == mid21(id) *)
      eapply allocation_agree_trans; [apply allocation_agree_sym; exact (proj2 Frame2_after1 id Hnot2)|].
      eapply allocation_agree_trans; [exact (refreshed_memory_equiv _ _ Ext1 id)|].
      eapply allocation_agree_trans; [exact (proj2 Agree_w2 id Hnot2)|exact (Same21 id)].
    + (* mid12(id) == mid2(id) == mid21(id) *)
      eapply allocation_agree_trans; [apply allocation_agree_sym; exact (proj2 Agree_w1 id Hnot1)|].
      eapply allocation_agree_trans; [apply allocation_agree_sym; exact (refreshed_memory_equiv _ _ Ext2 id)|].
      exact (proj2 Frame1_after2 id Hnot1).
Qed.

(** Helper: transport [source_pipeline_callers] across [entries_equiv]. *)
Lemma source_pipeline_callers_equiv : forall target components values e1 e2,
  source_pipeline_callers target components values e1 ->
  entries_equiv e1 e2 ->
  source_pipeline_callers target components values e2.
Proof.
  intros target components; induction components as [|c rest IH]; intros [|a vs] e1 e2 Callers Heq;
    try contradiction; [exact I|].
  destruct Callers as [C1 CRest]; split; [eapply component_callers_entries_equiv; eassumption|eapply IH; eassumption].
Qed.

Lemma source_pipeline_callers_app_intro : forall target first second v1 v2 entries,
  source_pipeline_callers target first v1 entries ->
  source_pipeline_callers target second v2 entries ->
  source_pipeline_callers target (first ++ second) (v1 ++ v2) entries.
Proof.
  intros target first; induction first as [|c rest IH]; intros second [|a v1] v2 entries C1 C2;
    try contradiction; [exact C2|].
  destruct C1 as [Cc Crest]; split; [exact Cc|apply IH; assumption].
Qed.

Lemma entries_shape_ext_equiv : forall e1 e2,
  entries_shape e2 e1 ->
  memory_initialized_extension (listed_memory e1) (listed_memory e2) ->
  entries_equiv (refreshed_entries (listed_memory e2) e1) e2.
Proof.
  intros e1 e2 Hshape Hext; split.
  - eapply entries_shape_trans; [apply entries_shape_refresh|apply entries_shape_sym; exact Hshape].
  - apply refreshed_memory_equiv; exact Hext.
Qed.

Theorem program_reorder_refines : forall target internal_allocs prefix c1 c2 suffix vp a1 a2 vs
  (w1 w2 r1 r2 : list nat) entries m_reordered,
  length vp = length prefix ->
  source_pipeline_callers target (prefix ++ [c1; c2] ++ suffix) (vp ++ [a1; a2] ++ vs) entries ->
  stage_writes_within target c1 a1 (fun id => In id w1) ->
  stage_loads_avoid target c1 a1 (fun id => ~ In id r1) ->
  stage_writes_within target c2 a2 (fun id => In id w2) ->
  stage_loads_avoid target c2 a2 (fun id => ~ In id r2) ->
  (forall id, In id w1 -> ~ In id r2) ->
  (forall id, In id r1 -> ~ In id w2) ->
  (forall id, In id w1 -> ~ In id w2) ->
  source_pipeline_outcome target false (prefix ++ [c2; c1] ++ suffix) (vp ++ [a2; a1] ++ vs) entries m_reordered ->
  exists m_orig,
    source_pipeline_outcome target false (prefix ++ [c1; c2] ++ suffix) (vp ++ [a1; a2] ++ vs) entries m_orig /\
    byte_memory_equiv_outside_set internal_allocs m_orig m_reordered.
Proof.
  intros target internal_allocs prefix c1 c2 suffix vp a1 a2 vs w1 w2 r1 r2 entries m_reordered
    Hlen CallersOrig W1 L1 W2 L2 NoRAW NoWAR NoWAW OutReord.
  destruct (source_pipeline_callers_app _ _ _ _ _ _ Hlen CallersOrig) as [CPre CPostOrig].
  assert (CallersReord : source_pipeline_callers target (prefix ++ [c2; c1] ++ suffix) (vp ++ [a2; a1] ++ vs) entries).
  { apply source_pipeline_callers_app_intro; [exact CPre|].
    cbn in CPostOrig |- *; destruct CPostOrig as [C1 [C2 CSuf]]; repeat split; assumption. }
  destruct (source_pipeline_outcome_split _ _ _ _ _ _ _ Hlen CallersReord OutReord)
    as [mid [Hshape [HextPre [CPostReord [OutPre OutTailReord]]]]].
  assert (CPostOrigMid : source_pipeline_callers target ([c1; c2] ++ suffix) ([a1; a2] ++ vs) mid).
  { eapply source_pipeline_callers_equiv;
      [eapply pipeline_callers_refresh; [exact CPostOrig|exact HextPre]|
       apply entries_shape_ext_equiv; assumption]. }
  assert (Hlen2 : length [a2; a1] = length [c2; c1]) by reflexivity.
  destruct (source_pipeline_outcome_split _ [c2; c1] suffix [a2; a1] vs mid m_reordered Hlen2 CPostReord OutTailReord)
    as [mid2 [Hshape2 [Hext2 [CSufMid2 [Out21 OutSufReord]]]]].
  destruct CPostOrigMid as [C1mid [C2mid CSufMid]].
  destruct (adjacent_reorder_exact _ _ _ _ _ _ _ _ _ _ _ (conj C1mid (conj C2mid I)) W1 L1 W2 L2 NoRAW NoWAR NoWAW Out21)
    as [m12 [Out12 Equiv12]].
  eapply (pipeline_outcome_app _ prefix vp entries (listed_memory mid) OutPre ([c1; c2] ++ suffix) ([a1; a2] ++ vs)
    (fun m => byte_memory_equiv_outside_set internal_allocs m m_reordered)).
  intros e HeShape HeMem.
  assert (HeEquiv : entries_equiv mid e).
  { split; [eapply entries_shape_trans; [exact Hshape|apply entries_shape_sym; exact HeShape]|apply byte_memory_equiv_sym; exact HeMem]. }
  destruct (pipeline_outcome_transport _ [c1; c2] [a1; a2] mid m12 Out12 (conj C1mid (conj C2mid I)) e HeEquiv)
    as [m12' [Out12' Equiv12']].
  apply (pipeline_outcome_app _ [c1; c2] [a1; a2] e m12' Out12' suffix vs
    (fun m => byte_memory_equiv_outside_set internal_allocs m m_reordered)).
  intros e2 He2Shape He2Mem.
  assert (He2Equiv : entries_equiv mid2 e2).
  { split.
    - eapply entries_shape_trans; [exact Hshape2|].
      eapply entries_shape_trans; [exact Hshape|].
      eapply entries_shape_trans; [apply entries_shape_sym; exact HeShape|apply entries_shape_sym; exact He2Shape].
    - eapply byte_memory_equiv_trans; [apply byte_memory_equiv_sym; exact Equiv12|].
      eapply byte_memory_equiv_trans; [exact Equiv12'|apply byte_memory_equiv_sym; exact He2Mem]. }
  destruct (pipeline_outcome_transport _ suffix vs mid2 m_reordered OutSufReord CSufMid2 e2 He2Equiv)
    as [m_orig [OutSufOrig EquivFinal]].
  exists m_orig; split; [exact OutSufOrig|apply byte_memory_equiv_outside_set_of_equiv, byte_memory_equiv_sym; exact EquivFinal].
Qed.

(** ** 3. [prune_dead]: dropping a stage whose written allocations are all internal
    and unread by every later stage. *)
Theorem program_prune_dead_refines : forall target internal_allocs prefix c suffix vp a vs
  (writes : list nat) entries m_pruned,
  length vp = length prefix ->
  source_pipeline_callers target (prefix ++ c :: suffix) (vp ++ a :: vs) entries ->
  stage_writes_within target c a (fun id => In id writes) ->
  (forall id, In id writes -> In id internal_allocs) ->
  pipeline_loads_avoid target suffix vs (fun id => In id writes) ->
  source_pipeline_outcome target false (prefix ++ suffix) (vp ++ vs) entries m_pruned ->
  exists m_orig,
    source_pipeline_outcome target false (prefix ++ c :: suffix) (vp ++ a :: vs) entries m_orig /\
    byte_memory_equiv_outside_set internal_allocs m_orig m_pruned.
Proof.
  intros target internal_allocs prefix c suffix vp a vs writes entries m_pruned
    Hlen CallersOrig Hwrites Hsub Hloads OutPruned.
  destruct (source_pipeline_callers_app _ _ _ _ _ _ Hlen CallersOrig) as [CPre [Cc CSuf]].
  assert (CallersPruned : source_pipeline_callers target (prefix ++ suffix) (vp ++ vs) entries).
  { apply source_pipeline_callers_app_intro; assumption. }
  destruct (source_pipeline_outcome_split _ _ _ _ _ _ _ Hlen CallersPruned OutPruned)
    as [mid [Hshape [HextPre [CSufMid [OutPre OutSufPruned]]]]].
  assert (CcMid : pipeline_component_callers target c a mid).
  { pose proof (pipeline_callers_refresh target [c] [a] entries (listed_memory mid) (conj Cc I) HextPre) as [CcRef _].
    eapply component_callers_entries_equiv; [exact CcRef|apply entries_shape_ext_equiv; assumption]. }
  destruct (source_stage_outcome_exists _ _ _ _ _ _ CcMid) as [m_c OutC].
  pose proof (pipeline_original_initialized_extension _ _ _ _ _ CcMid OutC) as HextC.
  pose proof (component_write_frame _ _ _ _ _ _ CcMid Hwrites OutC) as HframeC.
  pose proof (pipeline_callers_refresh target suffix vs mid m_c CSufMid HextC) as CSufAfterC.
  assert (HeqOut : entries_equiv_outside (fun id => In id writes) mid (refreshed_entries m_c mid)).
  { split; [apply entries_shape_sym, entries_shape_refresh|].
    pose proof (refreshed_memory_equiv _ _ HextC) as Href.
    split.
    - eapply memory_headers_match_trans; [exact (proj1 HframeC)|apply memory_headers_match_sym, memory_headers_match_of_equiv; exact Href].
    - intros id Hnot; eapply allocation_agree_trans; [exact (proj2 HframeC id Hnot)|apply allocation_agree_sym; exact (Href id)]. }
  destruct (pipeline_outcome_transport_outside _ suffix vs (fun id => In id writes) mid m_pruned
    OutSufPruned CSufMid Hloads (refreshed_entries m_c mid) CSufAfterC HeqOut)
    as [m_orig [OutSufOrig [_ HagFinal]]].
  eapply (pipeline_outcome_app _ prefix vp entries (listed_memory mid) OutPre (c :: suffix) (a :: vs)
    (fun m => byte_memory_equiv_outside_set internal_allocs m m_pruned)).
  intros e HeShape HeMem.
  assert (HeEquiv : entries_equiv mid e).
  { split; [eapply entries_shape_trans; [exact Hshape|apply entries_shape_sym; exact HeShape]|apply byte_memory_equiv_sym; exact HeMem]. }
  assert (OutTailOrig : source_pipeline_outcome target false (c :: suffix) (a :: vs) mid m_orig).
  { eapply SourcePipelineStep; [exact OutC|exact OutSufOrig]. }
  destruct (pipeline_outcome_transport _ (c :: suffix) (a :: vs) mid m_orig OutTailOrig (conj CcMid CSufMid) e HeEquiv)
    as [m_orig' [OutTailOrig' Hequiv']].
  exists m_orig'; split; [exact OutTailOrig'|].
  intros id HnotInt.
  assert (HnotW : ~ In id writes) by (intro Hw; exact (HnotInt (Hsub id Hw))).
  eapply allocation_agree_trans; [apply allocation_agree_sym; exact (Hequiv' id)|apply allocation_agree_sym; exact (HagFinal id HnotW)].
Qed.

(** ** 4. [same_index] fusion (keep/inplace and internal-intermediate drop)
    inside an arbitrary [prefix ++ [cA; cB] ++ suffix] pipeline. *)
Theorem program_fuse_step_refines : forall target internal_allocs prefix cA cB cF suffix
  vp aA aB aF vs (dead : option nat) entries m_fused,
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
      match dead with
      | None => byte_memory_equiv mAB mF
      | Some d => In d internal_allocs /\ byte_memory_equiv_outside d mAB mF
      end) ->
  match dead with
  | None => True
  | Some d => pipeline_loads_avoid target suffix vs (fun id => id = d)
  end ->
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
  destruct dead as [d|].
  - destruct Hrel as [HdInt Hout_d].
    assert (HeqOut : entries_equiv_outside (fun id => id = d) (refreshed_entries mF mid) (refreshed_entries mAB mid)).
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
    destruct (pipeline_outcome_transport_outside _ suffix vs (fun id => id = d) (refreshed_entries mF mid) m_fused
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
    assert (Hneq : id <> d) by (intro Heq; subst; contradiction).
    eapply allocation_agree_trans; [apply allocation_agree_sym; exact (EquivFinal id)|apply allocation_agree_sym; exact (HagFinal id Hneq)].
  - assert (HeqF : entries_equiv (refreshed_entries mF mid) (refreshed_entries mAB mid)).
    { split.
      - eapply entries_shape_trans; [apply entries_shape_refresh|apply entries_shape_sym, entries_shape_refresh].
      - eapply byte_memory_equiv_trans; [apply refreshed_memory_equiv; exact HextF|].
        eapply byte_memory_equiv_trans; [apply byte_memory_equiv_sym; exact Hrel|apply byte_memory_equiv_sym, refreshed_memory_equiv; exact HextAB]. }
    destruct (pipeline_outcome_transport _ suffix vs (refreshed_entries mF mid) m_fused OutSufFused CSufF (refreshed_entries mAB mid) HeqF)
      as [m_orig [OutSufOrig EquivOrig]].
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
    apply byte_memory_equiv_outside_set_of_equiv.
    eapply byte_memory_equiv_trans; [apply byte_memory_equiv_sym; exact EquivFinal|apply byte_memory_equiv_sym; exact EquivOrig].
Qed.

(** ** 5. End-to-end session composition over finite sequences of checked steps. *)
Record session_program target := {
  sp_components : list (source_pipeline_component target);
  sp_values : list (list runtime_binding);
}.

Definition program_refines_outside target (internal_allocs : list nat)
  (orig next : session_program target) (entries : list allocation_entry) : Prop :=
  forall m_next,
    source_pipeline_outcome target false (sp_components target next) (sp_values target next) entries m_next ->
    exists m_orig,
      source_pipeline_outcome target false (sp_components target orig) (sp_values target orig) entries m_orig /\
      byte_memory_equiv_outside_set internal_allocs m_orig m_next.

Inductive program_session_steps target (internal_allocs : list nat) (entries : list allocation_entry)
  : session_program target -> session_program target -> Prop :=
  | SessionStepsRefl : forall P,
      program_session_steps target internal_allocs entries P P
  | SessionStepsTrans : forall P Q R,
      program_session_steps target internal_allocs entries P Q ->
      program_refines_outside target internal_allocs Q R entries ->
      program_session_steps target internal_allocs entries P R.

Theorem program_session_steps_refines : forall target internal_allocs entries P0 Pn,
  program_session_steps target internal_allocs entries P0 Pn ->
  program_refines_outside target internal_allocs P0 Pn entries.
Proof.
  intros target internal_allocs entries P0 Pn Hsteps; induction Hsteps as [P|P Q R Hpq IH Hqr].
  - intros m Out; exists m; split; [exact Out|apply byte_memory_equiv_outside_set_refl].
  - intros mR OutR.
    destruct (Hqr mR OutR) as [mQ [OutQ HeqQR]].
    destruct (IH mQ OutQ) as [mP [OutP HeqPQ]].
    exists mP; split; [exact OutP|eapply byte_memory_equiv_outside_set_trans; eassumption].
Qed.

(** End-to-end candidate execution theorem: running the final session's lowered/candidate
    stages refines the generation-0 serial program on all public allocations (outside
    [internal_allocs]), for any valid caller memory with arbitrary defined initial bytes
    on [internal_allocs]. *)
Theorem program_session_candidate_refines : forall target internal_allocs entries P0 Pn m_cand,
  program_session_steps target internal_allocs entries P0 Pn ->
  source_pipeline_callers target (sp_components target Pn) (sp_values target Pn) entries ->
  source_pipeline_outcome target true (sp_components target Pn) (sp_values target Pn) entries m_cand ->
  exists m_orig,
    source_pipeline_outcome target false (sp_components target P0) (sp_values target P0) entries m_orig /\
    byte_memory_equiv_outside_set internal_allocs m_orig m_cand.
Proof.
  intros target internal_allocs entries P0 Pn m_cand Hsteps CallersN OutCand.
  pose proof (source_pipeline_preserves_complete_memory _ _ _ _ _ CallersN OutCand) as OutSerialN.
  exact (program_session_steps_refines _ _ _ _ _ Hsteps m_cand OutSerialN).
Qed.
