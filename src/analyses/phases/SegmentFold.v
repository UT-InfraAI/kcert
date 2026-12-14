(** * Segment runs of generated instruction lists.
    When each item's code runs from any state satisfying an invariant of the
    items already done, the concatenated code runs and keeps the invariant. *)
From Stdlib Require Import Lists.List Arith.Arith Lia.
From Kcert.Spec.ir Require Import ExecutionOutcome RuntimeTypes StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext AccessEvents.
From Kcert.Analyses.phases Require Import PhaseRun SegmentRun.
Import ListNotations.

Definition code_run iw cfg context expected types code env memory steps local final_memory :=
  forall rest,segment_run iw cfg context expected types (fold_right RegionDo rest code) env memory steps rest local final_memory.

Lemma code_run_nil : forall iw cfg context expected types env memory,
  code_run iw cfg context expected types [] env memory [] env memory.
Proof. intros;intros rest;apply segment_refl. Qed.
Lemma code_run_app : forall iw cfg context expected types first second env memory steps middle middle_memory more local final_memory,
  code_run iw cfg context expected types first env memory steps middle middle_memory ->
  code_run iw cfg context expected types second middle middle_memory more local final_memory ->
  code_run iw cfg context expected types (first++second) env memory (steps++more) local final_memory.
Proof.
  intros iw cfg context expected types first second env memory steps middle middle_memory more local final_memory First Second rest.
  rewrite fold_right_app;eapply segment_trans;[apply First|apply Second].
Qed.
Lemma code_run_single : forall iw cfg context expected types instruction env memory steps local final_memory,
  (forall rest,segment_run iw cfg context expected types (RegionDo instruction rest) env memory steps rest local final_memory) ->
  code_run iw cfg context expected types [instruction] env memory steps local final_memory.
Proof. intros;intros rest;apply H. Qed.

Lemma code_run_cons : forall iw cfg context expected types instruction code env memory steps middle middle_memory more local final_memory,
  (forall rest,segment_run iw cfg context expected types (RegionDo instruction rest) env memory steps rest middle middle_memory) ->
  code_run iw cfg context expected types code middle middle_memory more local final_memory ->
  code_run iw cfg context expected types (instruction::code) env memory (steps++more) local final_memory.
Proof. intros;eapply (code_run_app _ _ _ _ _ [instruction] code);[apply code_run_single;exact H|exact H0]. Qed.

Theorem code_run_items : forall (A:Type) iw cfg context expected types (code:A->list structured_instruction)
    (invariant:list A->runtime_environment->byte_memory->Prop) (events:A->list byte_access_event) items,
  (forall done item after env memory,items=done++item::after -> invariant done env memory ->
    exists steps local final_memory,code_run iw cfg context expected types (code item) env memory steps local final_memory /\
      run_events steps=events item /\ invariant (done++[item]) local final_memory) ->
  forall env memory,invariant [] env memory -> exists steps local final_memory,
    code_run iw cfg context expected types (flat_map code items) env memory steps local final_memory /\
    run_events steps=flat_map events items /\ invariant items local final_memory.
Proof.
  intros A iw cfg context expected types code invariant events items Step.
  assert (General:forall after done env memory,items=done++after -> invariant done env memory ->
    exists steps local final_memory,code_run iw cfg context expected types (flat_map code after) env memory steps local final_memory /\
      run_events steps=flat_map events after /\ invariant items local final_memory).
  { induction after as [|item after IH];intros done env memory Split Holds.
    - exists [],env,memory;split;[apply code_run_nil|];split;[reflexivity|rewrite Split,app_nil_r;exact Holds].
    - destruct (Step done item after env memory Split Holds) as [steps [local [final_memory [Run [Events Next]]]]].
      destruct (IH (done++[item]) local final_memory ltac:(rewrite Split,<-app_assoc;reflexivity) Next)
        as [more [last [last_memory [Rest [More Final]]]]].
      exists (steps++more),last,last_memory;split;[cbn [flat_map];eapply code_run_app;eassumption|].
      split;[rewrite run_events_app,Events,More;reflexivity|exact Final]. }
  intros env memory Holds;exact (General items [] env memory eq_refl Holds).
Qed.

(** The same combinator with a per-item bound on the number of steps. *)
Theorem code_run_items_bounded : forall (A:Type) iw cfg context expected types (code:A->list structured_instruction)
    (invariant:list A->runtime_environment->byte_memory->Prop) (events:A->list byte_access_event) bound items,
  (forall done item after env memory,items=done++item::after -> invariant done env memory ->
    exists steps local final_memory,code_run iw cfg context expected types (code item) env memory steps local final_memory /\
      run_events steps=events item /\ invariant (done++[item]) local final_memory /\ (length steps<=bound)%nat) ->
  forall env memory,invariant [] env memory -> exists steps local final_memory,
    code_run iw cfg context expected types (flat_map code items) env memory steps local final_memory /\
    run_events steps=flat_map events items /\ invariant items local final_memory /\ (length steps<=bound*length items)%nat.
Proof.
  intros A iw cfg context expected types code invariant events bound items Step.
  assert (General:forall after done env memory,items=done++after -> invariant done env memory ->
    exists steps local final_memory,code_run iw cfg context expected types (flat_map code after) env memory steps local final_memory /\
      run_events steps=flat_map events after /\ invariant items local final_memory /\ (length steps<=bound*length after)%nat).
  { induction after as [|item after IH];intros done env memory Split Holds.
    - exists [],env,memory;split;[apply code_run_nil|];split;[reflexivity|split;[rewrite Split,app_nil_r;exact Holds|cbn;lia]].
    - destruct (Step done item after env memory Split Holds) as [steps [local [final_memory [Run [Events [Next Length]]]]]].
      destruct (IH (done++[item]) local final_memory ltac:(rewrite Split,<-app_assoc;reflexivity) Next)
        as [more [last [last_memory [Rest [More [Final Bound]]]]]].
      exists (steps++more),last,last_memory;split;[cbn [flat_map];eapply code_run_app;eassumption|].
      split;[rewrite run_events_app,Events,More;reflexivity|split;[exact Final|rewrite length_app;cbn [length];nia]]. }
  intros env memory Holds;exact (General items [] env memory eq_refl Holds).
Qed.
