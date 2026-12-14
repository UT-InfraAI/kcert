(** * Sequential source iterations execute in the existing logical lane pool.
    The schedule stops at each source yield and retains its final environment.
    No yield transition or other source lane executes implicitly. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep Interleaving Barrier FixedViews SingleThread Trace OperationalCommutation.
From Kcert.Analyses Require Import rewrite.BodyCorrespondence admission.MappedCollectiveAdmission vector.VectorLanePlan vector.VectorLaneSchedule vector.VectorLaneEmbedding vector.VectorOperationPlan.
Import ListNotations.

Lemma vector_primitive_runner_independent : forall instruction iw cfg context first_fuel second_fuel first_run second_run env memory,
  primitive_instruction instruction=true ->
  eval_instruction_in_context iw cfg context first_fuel first_run instruction env memory=
    eval_instruction_in_context iw cfg context second_fuel second_run instruction env memory.
Proof.
  intros instruction iw cfg context first_fuel second_fuel first_run second_run env memory Hprimitive.
  destruct instruction;cbn [primitive_instruction] in Hprimitive;try discriminate;reflexivity.
Qed.

Theorem vector_source_pool_primitive_step : forall settings capabilities context sources memory lane instruction following environment local final,
  nth_error sources lane=Some {|vector_source_body:=RegionDo instruction following;vector_source_environment:=environment|} ->
  check_bound_launch_context (settings_limits settings) (settings_shape settings) context=Returned tt ->
  (exists bound,bounded_elementwise_instruction bound instruction) ->
  fixed_views_region (RegionDo instruction following)=true ->
  eval_instruction_in_context (launch_index_width (settings_limits settings)) (settings_memory settings)
    (PhysicalContext (settings_limits settings) context) 0 no_nested_runner instruction environment memory=Returned (local,final) ->
  exists events,
    traced_action (AdvanceThread lane) (vector_source_pool settings capabilities context sources memory)=
      Returned (vector_source_pool settings capabilities context
        (vector_replace_lane lane {|vector_source_body:=following;vector_source_environment:=local|} sources) final,events).
Proof.
  intros settings capabilities context sources memory lane instruction following environment local final Esource Hcontext Hbounded Hfixed Estep.
  assert (Hcontrol:control_views (fun _=>True)
    (ThreadRunning YieldExit [] (RegionDo instruction following) environment FinishThread)).
  { split;[exact Hfixed|];split;[unfold environment_views;intros id binding Ebind;destruct binding;exact I|exact I]. }
  pose proof (vector_lane_plan_primitive_thread_step
    (launch_index_width (settings_limits settings)) (settings_memory settings)
    (PhysicalContext (settings_limits settings) context) instruction following environment local memory final
    (bound_context_execution _ _ _ Hcontext) Hbounded Estep) as Eraw.
  destruct (step_thread_access_exists _ _ _ _ _ _ _ Eraw) as [observation Eobservation].
  assert (Ecollective:step_collective_thread settings capabilities
    (single_thread context (ThreadRunning YieldExit [] (RegionDo instruction following) environment FinishThread)) memory=
      Returned (single_thread context (ThreadRunning YieldExit [] following local FinishThread),final)).
  { rewrite (fixed_views_collective_step (fun _=>True) _ _ _ _ _ Hcontext Hcontrol),Eraw;reflexivity. }
  assert (Elookup:nth_error (collective_threads (vector_source_pool settings capabilities context sources memory)) lane=
    Some (single_thread context (ThreadRunning YieldExit [] (RegionDo instruction following) environment FinishThread))).
  { cbn [vector_source_pool collective_threads];rewrite nth_error_map,Esource;reflexivity. }
  pose proof (traced_advance_construct _ _ _ _ _ _ Elookup Ecollective Eobservation) as Econstruct.
  assert (Epool:with_collective (vector_source_pool settings capabilities context sources memory)
      (replace_collective lane (single_thread context (ThreadRunning YieldExit [] following local FinishThread))
        (collective_threads (vector_source_pool settings capabilities context sources memory))) final
        (collective_publications (vector_source_pool settings capabilities context sources memory))=
    vector_source_pool settings capabilities context
      (vector_replace_lane lane {|vector_source_body:=following;vector_source_environment:=local|} sources) final).
  { unfold vector_source_pool;cbn [with_collective];f_equal;rewrite vector_replace_lane_collective;reflexivity. }
  exists (observation_events observation);rewrite Epool in Econstruct;exact Econstruct.
Qed.

Theorem vector_source_lane_reference_execution : forall body bound settings capabilities context fuel sources lane environment memory final,
  bounded_elementwise_region bound body -> fixed_views_region body=true ->
  check_bound_launch_context (settings_limits settings) (settings_shape settings) context=Returned tt ->
  nth_error sources lane=Some {|vector_source_body:=body;vector_source_environment:=environment|} ->
  eval_region_in_context fuel (launch_index_width (settings_limits settings)) (settings_memory settings)
    (PhysicalContext (settings_limits settings) context) YieldExit [] body environment memory=Returned ([],final) ->
  exists local events,
    run_trace (vector_lane_actions (repeat lane (vector_element_instruction_count body)))
      (vector_source_pool settings capabilities context sources memory)=
    Returned (vector_source_pool settings capabilities context
      (vector_replace_lane lane {|vector_source_body:=RegionEnd YieldExit [];vector_source_environment:=local|} sources) final,events).
Proof.
  induction body as [kind ids|instruction following IH];intros bound settings capabilities context fuel sources lane environment memory final
    Hbounded Hfixed Hcontext Esource Ebody.
  - destruct kind,ids;cbn [bounded_elementwise_region] in Hbounded;try contradiction.
    destruct fuel;cbn [eval_region_in_context] in Ebody;
      rewrite (bound_context_execution _ _ _ Hcontext) in Ebody;cbn [bind_execution] in Ebody;[discriminate|].
    cbn in Ebody;inversion Ebody;subst final.
    exists environment,[];cbn [vector_element_instruction_count repeat vector_lane_actions map run_trace].
    assert (Ereplace:vector_replace_lane lane {|vector_source_body:=RegionEnd YieldExit [];vector_source_environment:=environment|} sources=sources).
    { revert lane Esource;induction sources as [|head rest IHsources];intros [|lane] Esource;cbn in Esource|-*;try discriminate.
      - inversion Esource;reflexivity.
      - f_equal;apply IHsources;exact Esource. }
    rewrite Ereplace;reflexivity.
  - destruct Hbounded as [Hhead Htail].
    assert (Hprimitive:primitive_instruction instruction=true).
    { destruct Hhead as [ids [Eids Hids]];destruct instruction;cbn [elementwise_instruction_ids] in Eids;try discriminate;reflexivity. }
    destruct fuel as [|fuel];cbn [eval_region_in_context] in Ebody;
      rewrite (bound_context_execution _ _ _ Hcontext) in Ebody;cbn [bind_execution] in Ebody;[discriminate|].
    destruct (eval_instruction_in_context (launch_index_width (settings_limits settings)) (settings_memory settings)
      (PhysicalContext (settings_limits settings) context) fuel
      (eval_region_in_context fuel (launch_index_width (settings_limits settings)) (settings_memory settings)
        (PhysicalContext (settings_limits settings) context)) instruction environment memory)
      as [[local middle]|r| |r|r] eqn:Ehead;cbn [bind_execution] in Ebody;try discriminate.
    rewrite (vector_primitive_runner_independent instruction _ _ _ fuel 0 _ no_nested_runner _ _ Hprimitive) in Ehead.
    destruct (vector_source_pool_primitive_step settings capabilities context sources memory lane instruction following environment local middle
      Esource Hcontext (ex_intro _ bound Hhead) Hfixed Ehead)
      as [first_events Efirst].
    cbn [fixed_views_region] in Hfixed;apply Bool.andb_true_iff in Hfixed as [_ Hfollowing].
    pose (changed:=vector_replace_lane lane {|vector_source_body:=following;vector_source_environment:=local|} sources).
    destruct (IH bound settings capabilities context fuel changed lane local middle final Htail Hfollowing Hcontext
      (vector_replace_lane_selected _ _ _ _ _ Esource) Ebody) as [after [events Eafter]].
    assert (Ereplace:vector_replace_lane lane {|vector_source_body:=RegionEnd YieldExit [];vector_source_environment:=after|} changed=
      vector_replace_lane lane {|vector_source_body:=RegionEnd YieldExit [];vector_source_environment:=after|} sources).
    { unfold changed;clear -sources lane after local following;revert lane;
      induction sources as [|head rest IHsources];intros [|lane];cbn;try reflexivity;rewrite IHsources;reflexivity. }
    exists after,(first_events++events).
    change (bind_execution (traced_action (AdvanceThread lane)
      (vector_source_pool settings capabilities context sources memory))
      (fun '(next,head_events)=>bind_execution
        (run_trace (vector_lane_actions (repeat lane (vector_element_instruction_count following))) next)
        (fun '(last,tail_events)=>Returned (last,head_events++tail_events)))=
      Returned (vector_source_pool settings capabilities context
        (vector_replace_lane lane {|vector_source_body:=RegionEnd YieldExit [];vector_source_environment:=after|} sources) final,
        first_events++events)).
    rewrite Efirst.
    change (bind_execution (run_trace (vector_lane_actions (repeat lane (vector_element_instruction_count following)))
      (vector_source_pool settings capabilities context changed middle))
      (fun '(last,tail_events)=>Returned (last,first_events++tail_events))=
      Returned (vector_source_pool settings capabilities context
        (vector_replace_lane lane {|vector_source_body:=RegionEnd YieldExit [];vector_source_environment:=after|} sources) final,
        first_events++events)).
    rewrite Eafter;cbn [bind_execution];rewrite Ereplace;reflexivity.
Qed.

Lemma vector_source_trace_append_returned : forall first second initial middle final first_events second_events,
  run_trace first initial=Returned (middle,first_events) ->
  run_trace second middle=Returned (final,second_events) ->
  run_trace (first++second) initial=Returned (final,first_events++second_events).
Proof.
  intros first second initial middle final first_events second_events Efirst Esecond.
  rewrite run_trace_append,Efirst.
  change (bind_execution (run_trace second middle)
    (fun '(last,later)=>Returned (last,first_events++later))=Returned (final,first_events++second_events)).
  rewrite Esecond;reflexivity.
Qed.

Fixpoint vector_reference_chain fuel iw cfg context body (environments:list runtime_environment) memory final : Prop :=
  match environments with
  | []=>final=memory
  | environment::rest=>exists middle,
      eval_region_in_context fuel iw cfg context YieldExit [] body environment memory=Returned ([],middle) /\
      vector_reference_chain fuel iw cfg context body rest middle final
  end.
Definition vector_reference_sources body (environments:list runtime_environment) :=
  map (fun environment=>{|vector_source_body:=body;vector_source_environment:=environment|}) environments.

Lemma vector_done_nth_error : forall A (done:list A) value rest,
  nth_error (done++value::rest) (List.length done)=Some value.
Proof. intros A done value rest;induction done;cbn;[reflexivity|assumption]. Qed.
Lemma vector_done_replace : forall A (done:list A) old value rest,
  vector_replace_lane (List.length done) value (done++old::rest)=(done++[value])++rest.
Proof. intros A done old value rest;induction done as [|head tail IH];cbn;[reflexivity|f_equal;exact IH]. Qed.

Lemma vector_sources_reference_suffix : forall body bound settings capabilities context fuel environments done memory final,
  bounded_elementwise_region bound body -> fixed_views_region body=true ->
  check_bound_launch_context (settings_limits settings) (settings_shape settings) context=Returned tt ->
  vector_reference_chain fuel (launch_index_width (settings_limits settings)) (settings_memory settings)
    (PhysicalContext (settings_limits settings) context) body environments memory final ->
  Forall (fun source=>vector_source_body source=RegionEnd YieldExit []) done ->
  exists final_sources events,
    Forall (fun source=>vector_source_body source=RegionEnd YieldExit []) final_sources /\
    List.length final_sources=(List.length done+List.length environments)%nat /\
    run_trace (vector_lane_actions (flat_map (fun lane=>repeat lane (vector_element_instruction_count body))
      (seq (List.length done) (List.length environments))))
      (vector_source_pool settings capabilities context (done++vector_reference_sources body environments) memory)=
      Returned (vector_source_pool settings capabilities context final_sources final,events).
Proof.
  intros body bound settings capabilities context fuel environments;induction environments as [|environment rest IH];
    intros done memory final Hbounded Hfixed Hcontext Hchain Hdone;cbn [vector_reference_chain] in Hchain.
  - subst final;exists done,[];split;[exact Hdone|];split;[cbn;lia|].
    cbn [seq flat_map vector_lane_actions map run_trace vector_reference_sources];rewrite app_nil_r;reflexivity.
  - destruct Hchain as [middle [Ehead Hrest]].
    destruct (vector_source_lane_reference_execution body bound settings capabilities context fuel
      (done++vector_reference_sources body (environment::rest)) (List.length done) environment memory middle
      Hbounded Hfixed Hcontext ltac:(cbn [vector_reference_sources map];apply vector_done_nth_error) Ehead)
      as [after [events Eafter]].
    cbn [vector_reference_sources map] in Eafter;rewrite vector_done_replace in Eafter.
    destruct (IH (done++[{|vector_source_body:=RegionEnd YieldExit [];vector_source_environment:=after|}]) middle final
      Hbounded Hfixed Hcontext Hrest ltac:(apply Forall_app;split;[exact Hdone|repeat constructor]))
      as [final_sources [later [Hfinished [Hlength Erest]]]].
    rewrite length_app in Hlength,Erest;cbn [List.length] in Hlength,Erest.
    exists final_sources,(events++later);split;[exact Hfinished|];split;[cbn [List.length];lia|].
    cbn [List.length seq flat_map];unfold vector_lane_actions;rewrite map_app.
    eapply vector_source_trace_append_returned;[exact Eafter|].
    replace (S (List.length done)) with (List.length done+1)%nat by lia.
    exact Erest.
Qed.

Theorem vector_sources_reference_execution : forall body bound settings capabilities context fuel environments memory final,
  bounded_elementwise_region bound body -> fixed_views_region body=true ->
  check_bound_launch_context (settings_limits settings) (settings_shape settings) context=Returned tt ->
  vector_reference_chain fuel (launch_index_width (settings_limits settings)) (settings_memory settings)
    (PhysicalContext (settings_limits settings) context) body environments memory final ->
  exists final_sources events,
    vector_source_bodies final_sources=repeat (RegionEnd YieldExit []) (List.length environments) /\
    run_trace (vector_lane_actions (vector_iteration_major (List.length environments) (vector_element_instruction_count body)))
      (vector_source_pool settings capabilities context (vector_reference_sources body environments) memory)=
      Returned (vector_source_pool settings capabilities context final_sources final,events).
Proof.
  intros body bound settings capabilities context fuel environments memory final Hbounded Hfixed Hcontext Hchain.
  destruct (vector_sources_reference_suffix body bound settings capabilities context fuel environments [] memory final
    Hbounded Hfixed Hcontext Hchain (Forall_nil _)) as [final_sources [events [Hfinished [Hlength Erun]]]].
  exists final_sources,events;split;[|exact Erun].
  replace (List.length environments) with (List.length final_sources) by (cbn [List.length] in Hlength;lia);clear -Hfinished.
  induction final_sources as [|source rest IH];[reflexivity|].
  inversion Hfinished;subst;cbn [vector_source_bodies map repeat List.length];f_equal;[assumption|apply IH;assumption].
Qed.
