(** * Complete-execution preservation for shared store scheduling.
    A stable caller property supplies allocation separation at each site.
    The rule composes through instruction suffixes and typed loop bodies. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeMemory RuntimeTypes RuntimeStructured Structured StructuredIR RegionEquivalence.
From Kcert.Spec.machine Require Import ByteMemory Memref LaunchContext ThreadStep.
From Kcert.Analyses Require Import execution.IterationFootprints prefix.PurePrefix execution.StructuredBindingFrame execution.StructuredControlFrame memory.StoreScheduling memory.MemoryInstructionScheduling.
Import ListNotations.

Lemma scheduling_primitive_budget_independent : forall instruction iw cfg context first_fuel second_fuel first_run second_run env memory,
  primitive_instruction instruction=true ->
  eval_instruction_in_context iw cfg context first_fuel first_run instruction env memory=
    eval_instruction_in_context iw cfg context second_fuel second_run instruction env memory.
Proof. intros instruction;destruct instruction;intros;cbn [primitive_instruction] in H;try discriminate;reflexivity. Qed.

Definition store_crossing_safe (P:runtime_environment->Prop) view value indices instruction :=
  primitive_instruction instruction=true /\ forall iw cfg context fuel run env memory stored local final,
    P env ->
    eval_instruction_in_context iw cfg context fuel run (StoreInstruction view value indices) env memory=Returned (env,stored) ->
    eval_instruction_in_context iw cfg context fuel run instruction env stored=Returned (local,final) ->
    final=stored /\
    eval_instruction_in_context iw cfg context fuel run instruction env memory=Returned (local,memory) /\
    eval_instruction_in_context iw cfg context fuel run (StoreInstruction view value indices) local memory=Returned (local,stored).

Theorem pure_store_crossing_safe : forall P view value indices instruction,
  pure_prefix_instruction instruction=true -> store_crossing_safe P view value indices instruction.
Proof.
  intros P view value indices instruction Hpure;split.
  - destruct instruction;cbn [pure_prefix_instruction] in Hpure;discriminate || reflexivity.
  - intros;eapply store_pure_instruction_movement;eassumption.
Qed.
Theorem separated_load_store_crossing_safe : forall P view value indices result read read_indices,
  (forall env,P env -> exists write_binding write_descriptor read_binding read_descriptor,
    lookup_runtime_view env view=Returned write_binding /\ runtime_view_layout write_binding=Some write_descriptor /\
    lookup_runtime_view env read=Returned read_binding /\ runtime_view_layout read_binding=Some read_descriptor /\
    view_allocation read_descriptor<>view_allocation write_descriptor) ->
  store_crossing_safe P view value indices (LoadInstruction result read read_indices).
Proof.
  intros P view value indices result read read_indices Hviews;split;[reflexivity|].
  intros iw cfg context fuel run env memory stored local final Henv Estore Eload.
  destruct (Hviews env Henv) as [wb [wd [rb [rd [Ew [Hw [Er [Hr Hd]]]]]]]].
  eapply store_load_instruction_movement;eassumption.
Qed.

Inductive regions_scheduled (P:runtime_environment->Prop) : structured_region->structured_region->Prop :=
  | ScheduledTrans : forall first middle last,regions_scheduled P first middle -> regions_scheduled P middle last -> regions_scheduled P first last
  | ScheduledIdentity : forall region,regions_scheduled P region region
  | ScheduledPrefix : forall instruction first second,
      regions_scheduled P first second -> regions_scheduled P (RegionDo instruction first) (RegionDo instruction second)
  | ScheduledPrimitive : forall first second following next,
      (forall iw cfg context fuel run env memory,eval_instruction_in_context iw cfg context fuel run first env memory=
        eval_instruction_in_context iw cfg context fuel run second env memory) ->
      regions_scheduled P following next -> regions_scheduled P (RegionDo first following) (RegionDo second next)
  | ScheduledStore : forall view value indices instruction following next,
      store_crossing_safe P view value indices instruction -> regions_scheduled P following next ->
      regions_scheduled P (RegionDo (StoreInstruction view value indices) (RegionDo instruction following))
        (RegionDo instruction (RegionDo (StoreInstruction view value indices) next))
  | ScheduledFor : forall lower upper step induction arguments initial results looptypes first_body second_body following next,
      regions_scheduled P first_body second_body -> regions_scheduled P following next ->
      regions_scheduled P (RegionDo (ForInstruction lower upper step induction arguments initial results looptypes first_body) following)
        (RegionDo (ForInstruction lower upper step induction arguments initial results looptypes second_body) next).

Lemma scheduling_run_typed_for_complete : forall A fuel iw check (first second:typed_loop_body A),
  (forall index values memory out final,first index values memory=Returned (out,final) -> second index values memory=Returned (out,final)) ->
  forall index upper step values memory out final,
    run_typed_for fuel iw check first index upper step values memory=Returned (out,final) ->
    run_typed_for fuel iw check second index upper step values memory=Returned (out,final).
Proof.
  intros A fuel;induction fuel as [|fuel IH];intros iw check first second Hbody index upper step values memory out final E;
    cbn [run_typed_for] in E |- *;destruct (index <? upper)%Z;try exact E;try discriminate.
  destruct (signed_index_rangeb iw (index+step));[|discriminate].
  unfold check_typed_region_result in E |- *.
  destruct (first index values memory) as [[next state]|reason| |reason|reason] eqn:Ebody;cbn [bind_execution] in E;try discriminate.
  rewrite (Hbody _ _ _ _ _ Ebody);cbn [bind_execution].
  destruct (check next);cbn [bind_execution] in E |- *;[eapply IH;eassumption|discriminate].
Qed.

Lemma scheduling_for_complete : forall P iw cfg context fuel first second lower upper step induction arguments initial results types
    first_body second_body env memory local final,
  environment_frame_property P -> P env ->
  (forall local state out final,P local -> first YieldExit types first_body local state=Returned (out,final) ->
    second YieldExit types second_body local state=Returned (out,final)) ->
  eval_instruction_in_context iw cfg context fuel first
    (ForInstruction lower upper step induction arguments initial results types first_body) env memory=Returned (local,final) ->
  eval_instruction_in_context iw cfg context fuel second
    (ForInstruction lower upper step induction arguments initial results types second_body) env memory=Returned (local,final).
Proof.
  intros P iw cfg context fuel first second lower upper step induction arguments initial results types first_body second_body env memory local final Hstable Henv Hbody E.
  unfold eval_instruction_in_context in E |- *.
  destruct (check_execution_context iw context) as [[]|reason| |reason|reason];cbn [bind_execution] in E |- *;try discriminate.
  destruct (lookup_scalar env lower) as [lo|reason| |reason|reason];cbn [bind_execution] in E |- *;try discriminate.
  destruct (lookup_scalar env upper) as [hi|reason| |reason|reason];cbn [bind_execution] in E |- *;try discriminate.
  destruct (lookup_scalar env step) as [delta|reason| |reason|reason];cbn [bind_execution] in E |- *;try discriminate.
  destruct (lookup_bindings env initial) as [values|reason| |reason|reason];cbn [bind_execution] in E |- *;try discriminate.
  destruct (Nat.eqb (length arguments) (length types) && Nat.eqb (length results) (length types));[|discriminate].
  unfold eval_runtime_for,eval_typed_for in E |- *.
  destruct (scalar_arguments_check iw [Index;Index;Index] [lo;hi;delta] && runtime_arguments_check iw types values);[|discriminate].
  destruct lo,hi,delta;try discriminate.
  destruct (0 <? signed_bits iw Index bits1)%Z;[|discriminate].
  destruct (run_typed_for fuel iw (runtime_arguments_check iw types) _ _ _ _ _ memory) as [[out state]|reason| |reason|reason] eqn:Eloop;
    cbn [bind_instruction_results bind_execution] in E;try discriminate.
  assert (Enext:run_typed_for fuel iw (runtime_arguments_check iw types)
    (fun index carried state=>bind_execution (bind_runtime_values env (induction::arguments) (ScalarBinding (make_bits iw Index index)::carried))
      (fun after=>second YieldExit types second_body after state))
    (signed_bits iw Index bits) (signed_bits iw Index bits0) (signed_bits iw Index bits1) values memory=Returned (out,state)).
  { eapply scheduling_run_typed_for_complete with (first:=fun index carried before=>
      bind_execution (bind_runtime_values env (induction::arguments) (ScalarBinding (make_bits iw Index index)::carried))
        (fun bound=>first YieldExit types first_body bound before));[|exact Eloop].
    intros index carried before returned after Ebody.
    destruct (bind_runtime_values env (induction::arguments) (ScalarBinding (make_bits iw Index index)::carried))
      as [bound|reason| |reason|reason] eqn:Ebind;try rewrite Ebind in Ebody;cbn [bind_execution] in Ebody |- *;try discriminate.
    eapply Hbody;[eapply Hstable;[eapply bind_runtime_values_preserves_existing;exact Ebind|exact Henv]|exact Ebody]. }
  eapply eq_trans;[exact (f_equal (bind_instruction_results env results) Enext)|exact E].
Qed.

Theorem scheduled_regions_complete : forall P first second,
  environment_frame_property P -> regions_scheduled P first second ->
  forall fuel iw cfg context expected types env memory out final,P env ->
    eval_region_in_context fuel iw cfg context expected types first env memory=Returned (out,final) ->
    eval_region_in_context fuel iw cfg context expected types second env memory=Returned (out,final).
Proof.
  intros P first second Hstable Hschedule;induction Hschedule;
    intros fuel iw cfg context expected types env memory out final Henv E.
  - eapply IHHschedule2;[exact Henv|eapply IHHschedule1;eassumption].
  - exact E.
  - destruct fuel as [|fuel];cbn [eval_region_in_context] in E |- *;
      destruct (check_execution_context iw context) as [[]|reason| |reason|reason] eqn:Econtext;
      cbn [bind_execution] in E |- *;try discriminate.
    destruct (eval_instruction_in_context iw cfg context fuel _ instruction env memory)
      as [[local state]|reason| |reason|reason] eqn:Estep;cbn [bind_execution] in E |- *;try discriminate.
    eapply IHHschedule;[eapply Hstable;[eapply structured_instruction_preserves_existing;exact Estep|exact Henv]|exact E].
  - destruct fuel as [|fuel];cbn [eval_region_in_context] in E |- *;
      destruct (check_execution_context iw context) as [[]|reason| |reason|reason] eqn:Econtext;
      cbn [bind_execution] in E |- *;try discriminate.
    rewrite <-H.
    destruct (eval_instruction_in_context iw cfg context fuel _ first env memory)
      as [[local state]|reason| |reason|reason] eqn:Estep;cbn [bind_execution] in E |- *;try discriminate.
    eapply IHHschedule;[eapply Hstable;[eapply structured_instruction_preserves_existing;exact Estep|exact Henv]|exact E].
  - destruct H as [Hprimitive Hmove].
    destruct fuel as [|fuel];cbn [eval_region_in_context] in E |- *;
      destruct (check_execution_context iw context) as [[]|reason| |reason|reason] eqn:Econtext;
      cbn [bind_execution] in E |- *;try discriminate.
    destruct (eval_instruction_in_context iw cfg context fuel _ (StoreInstruction view value indices) env memory)
      as [[stored_env stored]|reason| |reason|reason] eqn:Estore;cbn [bind_execution] in E;try discriminate.
    pose proof (completed_store_environment _ _ _ _ _ _ _ _ _ _ _ _ Estore) as Eenv;subst stored_env.
    destruct fuel as [|fuel];cbn [eval_region_in_context] in E;rewrite Econtext in E;cbn [bind_execution] in E;try discriminate.
    destruct (eval_instruction_in_context iw cfg context fuel _ instruction env stored)
      as [[local state]|reason| |reason|reason] eqn:Estep;cbn [bind_execution] in E;try discriminate.
    assert (Estore':eval_instruction_in_context iw cfg context fuel (eval_region_in_context fuel iw cfg context)
      (StoreInstruction view value indices) env memory=Returned (env,stored)) by exact Estore.
    destruct (Hmove _ _ _ _ _ _ _ _ _ _ Henv Estore' Estep) as [Estate [Emove Ewrite]];subst state.
    rewrite (scheduling_primitive_budget_independent instruction iw cfg context (S fuel) fuel
      (eval_region_in_context (S fuel) iw cfg context) (eval_region_in_context fuel iw cfg context) env memory Hprimitive),Emove;cbn [bind_execution].
    cbn [eval_region_in_context];rewrite Econtext;cbn [bind_execution];rewrite Ewrite;cbn [bind_execution].
    eapply IHHschedule;[eapply Hstable;[eapply structured_instruction_preserves_existing;exact Estep|exact Henv]|exact E].
  - destruct fuel as [|fuel];cbn [eval_region_in_context] in E |- *;
      destruct (check_execution_context iw context) as [[]|reason| |reason|reason] eqn:Econtext;
      cbn [bind_execution] in E |- *;try discriminate.
    destruct (eval_instruction_in_context iw cfg context fuel _
      (ForInstruction lower upper step induction arguments initial results looptypes first_body) env memory)
      as [[local state]|reason| |reason|reason] eqn:Estep;cbn [bind_execution] in E;try discriminate.
    assert (Enext:eval_instruction_in_context iw cfg context fuel (eval_region_in_context fuel iw cfg context)
      (ForInstruction lower upper step induction arguments initial results looptypes second_body) env memory=Returned (local,state)).
    { eapply scheduling_for_complete;[exact Hstable|exact Henv| |exact Estep].
      intros;eapply IHHschedule1;eassumption. }
    rewrite Enext;cbn [bind_execution].
    eapply IHHschedule2;[eapply Hstable;[eapply structured_instruction_preserves_existing;exact Estep|exact Henv]|exact E].
Qed.

Theorem equivalent_regions_scheduled : forall P first second,regions_equivalent first second -> regions_scheduled P first second.
Proof.
  intros P first second H;induction H.
  - constructor.
  - eapply ScheduledPrimitive;eassumption.
  - eapply ScheduledFor;eassumption.
Qed.
