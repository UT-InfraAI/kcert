(** * Lane computation plans embed in the existing traced machine.
    The embedding retains actual source environments and memory effects.
    Its logical pool is proof data, not an admitted physical launch. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR StaticStructured.
From Kcert.Spec.target Require Import Launch Barrier.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep Interleaving Barrier FixedViews SingleThread
  Trace OperationalCommutation.
From Kcert.Analyses Require Import rewrite.BodyCorrespondence admission.MappedCollectiveAdmission vector.VectorScalarRenaming vector.VectorLanePlan vector.VectorLaneSchedule.
Import ListNotations.

Inductive vector_lane_body_plan bound fresh local_ids : list structured_region -> list nat -> structured_region -> list structured_region -> Prop :=
| VectorBodyPlanEnd : forall bodies,
    Forall (fun body=>body=RegionEnd YieldExit []) bodies ->
    vector_lane_body_plan bound fresh local_ids bodies [] (RegionEnd YieldExit []) bodies
| VectorBodyPlanStep : forall bodies lane instruction following candidate tail lanes final,
    nth_error bodies lane=Some (RegionDo instruction following) ->
    bounded_elementwise_instruction bound instruction ->
    (forall result,In result (instruction_result_ids instruction) -> In result local_ids) ->
    vector_rename_instruction (vector_lane_rename bound fresh lane local_ids) instruction=Some candidate ->
    vector_lane_body_plan bound fresh local_ids (vector_replace_lane lane following bodies) lanes tail final ->
    vector_lane_body_plan bound fresh local_ids bodies (lane::lanes) (RegionDo candidate tail) final.

Definition vector_source_control source := ThreadRunning YieldExit []
  (vector_source_body source) (vector_source_environment source) FinishThread.
Definition vector_source_pool settings capabilities context sources memory : barrier_state :=
  {|collective_settings:=settings;collective_capabilities:=capabilities;
    collective_threads:=map (fun source=>single_thread context (vector_source_control source)) sources;
    collective_memory:=memory;collective_publications:=[]|}.
Definition vector_source_bodies sources := map vector_source_body sources.

Lemma vector_replace_lane_map : forall A B (f:A->B) values position value,
  map f (vector_replace_lane position value values)=vector_replace_lane position (f value) (map f values).
Proof. intros A B f values;induction values as [|head rest IH];intros [|position] value;cbn;try reflexivity;rewrite IH;reflexivity. Qed.
Lemma vector_replace_lane_collective : forall A (f:A->barrier_thread) values position value,
  map f (vector_replace_lane position value values)=replace_collective position (f value) (map f values).
Proof. intros A f values;induction values as [|head rest IH];intros [|position] value;cbn;try reflexivity;rewrite IH;reflexivity. Qed.

Theorem vector_lane_plan_traced_execution : forall bound fresh local_ids settings capabilities context
    sources memory candidate steps final_sources final,
  vector_scalar_lane_plan bound fresh local_ids (launch_index_width (settings_limits settings)) (settings_memory settings)
    (PhysicalContext (settings_limits settings) context) sources memory candidate steps final_sources final ->
  check_bound_launch_context (settings_limits settings) (settings_shape settings) context=Returned tt ->
  (forall source,In source sources -> fixed_views_region (vector_source_body source)=true) ->
  exists lanes events,
    List.length lanes=steps /\
    vector_lane_body_plan bound fresh local_ids (vector_source_bodies sources) lanes candidate (vector_source_bodies final_sources) /\
    run_trace (vector_lane_actions lanes) (vector_source_pool settings capabilities context sources memory)=
      Returned (vector_source_pool settings capabilities context final_sources final,events).
Proof.
  intros bound fresh local_ids settings capabilities context sources memory candidate steps final_sources final Hplan.
  induction Hplan as [sources memory Hfinished|sources lane instruction following environment local memory middle candidate tail steps
    final_sources final Esource Hbounded Hlocals Erename Estep Htail IH];intros Hcontext Hviews.
  - exists [],[];split;[reflexivity|];split;[|reflexivity].
    constructor;unfold vector_source_bodies;apply Forall_map;exact Hfinished.
  - pose (changed:=vector_replace_lane lane {|vector_source_body:=following;vector_source_environment:=local|} sources).
    assert (Hfollowing:fixed_views_region following=true).
    { pose proof (Hviews _ (nth_error_In _ _ Esource)) as Hcurrent;cbn [vector_source_body fixed_views_region] in Hcurrent.
      apply Bool.andb_true_iff in Hcurrent;exact (proj2 Hcurrent). }
    assert (Hchanged:forall source,In source changed -> fixed_views_region (vector_source_body source)=true).
    { intros source Hin;apply In_nth_error in Hin as [position Eposition];unfold changed in Eposition.
      destruct (Nat.eq_dec position lane) as [->|Hdifferent].
      - rewrite (vector_replace_lane_selected _ _ _ _ _ Esource) in Eposition;inversion Eposition;subst source;exact Hfollowing.
      - rewrite vector_replace_lane_other in Eposition by exact Hdifferent;apply Hviews;eapply nth_error_In;exact Eposition. }
    destruct (IH Hcontext Hchanged) as [lanes [events [Elength [Hbody Erun]]]].
    assert (Hcontrol:control_views (fun _=>True)
      (ThreadRunning YieldExit [] (RegionDo instruction following) environment FinishThread)).
    { split;[exact (Hviews _ (nth_error_In _ _ Esource))|];split;[unfold environment_views;intros id binding Ebind;destruct binding;exact I|exact I]. }
    pose proof (vector_lane_plan_primitive_thread_step
      (launch_index_width (settings_limits settings)) (settings_memory settings)
      (PhysicalContext (settings_limits settings) context) instruction following environment local memory middle
      (bound_context_execution _ _ _ Hcontext) (ex_intro _ bound Hbounded) Estep) as Eraw.
    destruct (step_thread_access_exists _ _ _ _ _ _ _ Eraw) as [observation Eobservation].
    assert (Ecollective:step_collective_thread settings capabilities
        (single_thread context (ThreadRunning YieldExit [] (RegionDo instruction following) environment FinishThread)) memory=
      Returned (single_thread context (ThreadRunning YieldExit [] following local FinishThread),middle)).
    { rewrite (fixed_views_collective_step (fun _=>True) _ _ _ _ _ Hcontext Hcontrol),Eraw;reflexivity. }
    assert (Ehead:traced_action (AdvanceThread lane) (vector_source_pool settings capabilities context sources memory)=
      Returned (vector_source_pool settings capabilities context changed middle,observation_events observation)).
    { assert (Elookup:nth_error (collective_threads (vector_source_pool settings capabilities context sources memory)) lane=
        Some (single_thread context (ThreadRunning YieldExit [] (RegionDo instruction following) environment FinishThread))).
      { cbn [vector_source_pool collective_threads];rewrite nth_error_map,Esource;reflexivity. }
      pose proof (traced_advance_construct _ _ _ _ _ _ Elookup Ecollective Eobservation) as Econstruct.
      assert (Epool:with_collective (vector_source_pool settings capabilities context sources memory)
        (replace_collective lane (single_thread context (ThreadRunning YieldExit [] following local FinishThread))
          (collective_threads (vector_source_pool settings capabilities context sources memory))) middle
          (collective_publications (vector_source_pool settings capabilities context sources memory))=
        vector_source_pool settings capabilities context changed middle).
      { unfold vector_source_pool,changed;cbn [with_collective];f_equal;rewrite vector_replace_lane_collective;reflexivity. }
      rewrite Epool in Econstruct.
      exact Econstruct. }
    exists (lane::lanes),(observation_events observation++events);split;[cbn;rewrite Elength;reflexivity|];split.
    + eapply VectorBodyPlanStep with (instruction:=instruction) (following:=following);
        [unfold vector_source_bodies;rewrite nth_error_map,Esource;reflexivity|exact Hbounded|exact Hlocals|exact Erename|].
      unfold vector_source_bodies in Hbody|-*;unfold changed in Hbody;rewrite vector_replace_lane_map in Hbody;exact Hbody.
    + change (bind_execution
        (traced_action (AdvanceThread lane) (vector_source_pool settings capabilities context sources memory))
        (fun '(next,head_events)=>bind_execution (run_trace (vector_lane_actions lanes) next)
          (fun '(last,tail_events)=>Returned (last,head_events++tail_events)))=
        Returned (vector_source_pool settings capabilities context final_sources final,observation_events observation++events)).
      rewrite Ehead.
      change (bind_execution (run_trace (vector_lane_actions lanes)
        (vector_source_pool settings capabilities context changed middle))
        (fun '(last,tail_events)=>Returned (last,observation_events observation++tail_events))=
        Returned (vector_source_pool settings capabilities context final_sources final,observation_events observation++events)).
      unfold changed;rewrite Erun;reflexivity.
Qed.

Theorem vector_source_pool_primitive_origin : forall settings capabilities context sources memory lane instruction following environment next events,
  nth_error sources lane=Some {|vector_source_body:=RegionDo instruction following;vector_source_environment:=environment|} ->
  check_bound_launch_context (settings_limits settings) (settings_shape settings) context=Returned tt ->
  primitive_instruction instruction=true -> fixed_views_region (RegionDo instruction following)=true ->
  traced_action (AdvanceThread lane) (vector_source_pool settings capabilities context sources memory)=Returned (next,events) ->
  exists local final,
    eval_instruction_in_context (launch_index_width (settings_limits settings)) (settings_memory settings)
      (PhysicalContext (settings_limits settings) context) 0 no_nested_runner instruction environment memory=Returned (local,final) /\
    next=vector_source_pool settings capabilities context
      (vector_replace_lane lane {|vector_source_body:=following;vector_source_environment:=local|} sources) final.
Proof.
  intros settings capabilities context sources memory lane instruction following environment next events Esource Hcontext Hprimitive Hfixed E.
  destruct (traced_advance_origin _ _ _ _ E) as [thread [after [final [observation [Et [Estep [Eobservation [En Eevents]]]]]]]].
  cbn [vector_source_pool collective_threads] in Et;rewrite nth_error_map,Esource in Et;inversion Et;subst thread.
  change (step_collective_thread settings capabilities
    (single_thread context (ThreadRunning YieldExit [] (RegionDo instruction following) environment FinishThread))
    memory=Returned (after,final)) in Estep.
  assert (Hcontrol:control_views (fun _=>True)
    (ThreadRunning YieldExit [] (RegionDo instruction following) environment FinishThread)).
  { split;[exact Hfixed|];split;[unfold environment_views;intros id binding Ebind;destruct binding;exact I|exact I]. }
  rewrite (fixed_views_collective_step (fun _=>True) settings capabilities context _ memory Hcontext Hcontrol),
    (step_thread_primitive_correspondence _ _ _ _ _ _ _ _ _ _ 0 no_nested_runner Hprimitive
      (bound_context_execution _ _ _ Hcontext)) in Estep.
  destruct (eval_instruction_in_context (launch_index_width (settings_limits settings)) (settings_memory settings)
    (PhysicalContext (settings_limits settings) context) 0 no_nested_runner instruction environment memory)
    as [[local middle]|r| |r|r] eqn:Eprimitive;cbn [bind_execution] in Estep;try discriminate.
  inversion Estep;subst after final;exists local,middle;split;[reflexivity|].
  rewrite En;unfold vector_source_pool;cbn [with_collective];f_equal;rewrite vector_replace_lane_collective;reflexivity.
Qed.

Theorem vector_lane_body_plan_actual_execution : forall bound fresh local_ids bodies lanes candidate final_bodies,
  vector_lane_body_plan bound fresh local_ids bodies lanes candidate final_bodies ->
  forall settings capabilities context sources memory next events,
  vector_source_bodies sources=bodies ->
  check_bound_launch_context (settings_limits settings) (settings_shape settings) context=Returned tt ->
  (forall source,In source sources -> fixed_views_region (vector_source_body source)=true) ->
  run_trace (vector_lane_actions lanes) (vector_source_pool settings capabilities context sources memory)=Returned (next,events) ->
  exists final_sources final,
    vector_scalar_lane_plan bound fresh local_ids (launch_index_width (settings_limits settings)) (settings_memory settings)
      (PhysicalContext (settings_limits settings) context) sources memory candidate (List.length lanes) final_sources final /\
    vector_source_bodies final_sources=final_bodies /\ next=vector_source_pool settings capabilities context final_sources final.
Proof.
  intros bound fresh local_ids bodies lanes candidate final_bodies Hplan.
  induction Hplan as [bodies Hfinished|bodies lane instruction following candidate tail lanes final_bodies
    Ebody Hbounded Hlocals Erename Htail IH];intros settings capabilities context sources memory next events Ebodies Hcontext Hviews Erun.
  - cbn [vector_lane_actions run_trace] in Erun;inversion Erun;subst next events.
    exists sources,memory;split;[|auto].
    constructor;unfold vector_lane_sources_finished.
    rewrite <-Ebodies in Hfinished;unfold vector_source_bodies in Hfinished;apply Forall_map in Hfinished;exact Hfinished.
  - assert (Ehead_body:nth_error (vector_source_bodies sources) lane=Some (RegionDo instruction following)) by (rewrite Ebodies;exact Ebody).
    unfold vector_source_bodies in Ehead_body;rewrite nth_error_map in Ehead_body.
    destruct (nth_error sources lane) as [[source_body environment]|] eqn:Esource;[|discriminate].
    inversion Ehead_body;subst source_body.
    change (bind_execution
      (traced_action (AdvanceThread lane) (vector_source_pool settings capabilities context sources memory))
      (fun '(middle,first_events)=>bind_execution (run_trace (vector_lane_actions lanes) middle)
        (fun '(actual,later_events)=>Returned (actual,first_events++later_events)))=Returned (next,events)) in Erun.
    destruct (traced_action (AdvanceThread lane) (vector_source_pool settings capabilities context sources memory))
      as [[middle first_events]|r| |r|r] eqn:Eadvance;cbn [bind_execution] in Erun;try discriminate.
    assert (Hprimitive:primitive_instruction instruction=true).
    { destruct Hbounded as [ids [Eids Hids]];destruct instruction;cbn [elementwise_instruction_ids] in Eids;try discriminate;reflexivity. }
    pose proof (Hviews _ (nth_error_In _ _ Esource)) as Hfixed;cbn [vector_source_body] in Hfixed.
    destruct (vector_source_pool_primitive_origin _ _ _ _ _ _ _ _ _ _ _ Esource Hcontext Hprimitive Hfixed Eadvance)
      as [local [after [Estep Emiddle]]];subst middle.
    set (changed:=vector_replace_lane lane {|vector_source_body:=following;vector_source_environment:=local|} sources).
    assert (Ebodies_changed:vector_source_bodies changed=vector_replace_lane lane following bodies).
    { unfold vector_source_bodies,changed;rewrite vector_replace_lane_map;cbn [vector_source_body];rewrite <-Ebodies;reflexivity. }
    assert (Hviews_changed:forall source,In source changed -> fixed_views_region (vector_source_body source)=true).
    { intros source Hin;apply In_nth_error in Hin as [position Eposition];unfold changed in Eposition.
      destruct (Nat.eq_dec position lane) as [->|Hdifferent].
      - rewrite (vector_replace_lane_selected _ _ _ _ _ Esource) in Eposition;inversion Eposition;subst source.
        cbn [fixed_views_region] in Hfixed;apply Bool.andb_true_iff in Hfixed;exact (proj2 Hfixed).
      - rewrite vector_replace_lane_other in Eposition by exact Hdifferent;apply Hviews;eapply nth_error_In;exact Eposition. }
    change (bind_execution (run_trace (vector_lane_actions lanes)
      (vector_source_pool settings capabilities context changed after))
      (fun '(actual,later_events)=>Returned (actual,first_events++later_events))=Returned (next,events)) in Erun.
    destruct (run_trace (vector_lane_actions lanes) (vector_source_pool settings capabilities context changed after))
      as [[actual later_events]|r| |r|r] eqn:Esuffix;cbn [bind_execution] in Erun;try discriminate.
    inversion Erun;subst actual events.
    destruct (IH settings capabilities context changed after next later_events Ebodies_changed Hcontext Hviews_changed Esuffix)
      as [final_sources [final [Hactual [Efinal_bodies Efinal]]]].
    exists final_sources,final;split;[|auto].
    cbn [length];econstructor;eassumption.
Qed.
