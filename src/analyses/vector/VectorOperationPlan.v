(** * Checked scalar-operation transposition for a group of source lanes.
    The constructed region uses the existing scalar instruction syntax.
    Its plan preserves each source lane's instruction order. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool Lia.
From Kcert.Spec.ir Require Import StructuredIR StaticStructured ExecutionOutcome.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext Interleaving Barrier Trace FixedViews OperationalMemory MemoryEquivalence.
From Kcert.Analyses Require Import rewrite.BodyCorrespondence memory.GlobalMemoryContext admission.MappedCollectiveAdmission vector.VectorScalarRenaming vector.VectorLanePlan vector.VectorLaneSchedule vector.VectorLaneEmbedding.
Import ListNotations.

Fixpoint vector_element_instruction_count body := match body with
  | RegionEnd _ _=>0%nat
  | RegionDo _ following=>S (vector_element_instruction_count following) end.
Fixpoint vector_element_result_ids body := match body with
  | RegionEnd _ _=>[]
  | RegionDo instruction following=>instruction_result_ids instruction++vector_element_result_ids following end.

Fixpoint vector_renamed_lanes bound fresh local_ids lanes instruction : option (list structured_instruction) :=
  match lanes with
  | []=>Some []
  | lane::rest=>match vector_rename_instruction (vector_lane_rename bound fresh lane local_ids) instruction,
      vector_renamed_lanes bound fresh local_ids rest instruction with
    | Some head,Some tail=>Some (head::tail)
    | _,_=>None end end.
Definition vector_lane_instructions (instructions:list structured_instruction) following := fold_right RegionDo following instructions.
Definition vector_renamed_instruction bound fresh local_ids width instruction tail :=
  match vector_renamed_lanes bound fresh local_ids (seq 0 width) instruction with
  | Some copies=>Some (vector_lane_instructions copies tail)
  | None=>None end.
Fixpoint vector_operation_region bound fresh local_ids width body := match body with
  | RegionEnd YieldExit []=>Some (RegionEnd YieldExit [])
  | RegionDo instruction following=>match vector_operation_region bound fresh local_ids width following with
    | Some tail=>vector_renamed_instruction bound fresh local_ids width instruction tail
    | None=>None end
  | _=>None end.

Lemma vector_renamed_lanes_length : forall bound fresh local_ids lanes instruction copies,
  vector_renamed_lanes bound fresh local_ids lanes instruction=Some copies -> List.length copies=List.length lanes.
Proof.
  intros bound fresh local_ids lanes;induction lanes as [|lane rest IH];intros instruction copies E;cbn in E.
  - inversion E;reflexivity.
  - destruct (vector_rename_instruction _ instruction) as [head|];[|discriminate].
    destruct (vector_renamed_lanes bound fresh local_ids rest instruction) as [tail|] eqn:Etail;[|discriminate].
    inversion E;subst;cbn;rewrite (IH _ _ Etail);reflexivity.
Qed.

Lemma vector_repeat_app_cons : forall A (value:A) count rest,
  repeat value count++value::rest=repeat value (S count)++rest.
Proof. intros A value count rest;induction count as [|count IH];cbn;[reflexivity|f_equal;exact IH]. Qed.
Lemma vector_repeat_nth_error : forall A (value other:A) count rest,
  nth_error (repeat value count++other::rest) count=Some other.
Proof. intros A value other count rest;induction count;cbn;[reflexivity|assumption]. Qed.
Lemma vector_repeat_replace : forall A (value other:A) count rest,
  vector_replace_lane count value (repeat value count++other::rest)=repeat value (S count)++rest.
Proof. intros A value other count rest;induction count as [|count IH];cbn;[reflexivity|f_equal;exact IH]. Qed.

Lemma vector_round_body_plan : forall bound fresh local_ids instruction following count start copies rest lanes tail final,
  bounded_elementwise_instruction bound instruction ->
  (forall result,In result (instruction_result_ids instruction) -> In result local_ids) ->
  vector_renamed_lanes bound fresh local_ids (seq start count) instruction=Some copies ->
  vector_lane_body_plan bound fresh local_ids (repeat following (start+count)++rest) lanes tail final ->
  vector_lane_body_plan bound fresh local_ids
    (repeat following start++repeat (RegionDo instruction following) count++rest)
    (seq start count++lanes) (vector_lane_instructions copies tail) final.
Proof.
  intros bound fresh local_ids instruction following count;induction count as [|count IH];
    intros start copies rest lanes tail final Hbounded Hlocals E Hplan.
  - cbn in E;inversion E;subst copies;cbn;rewrite Nat.add_0_r in Hplan;exact Hplan.
  - cbn [seq vector_renamed_lanes] in E.
    destruct (vector_rename_instruction (vector_lane_rename bound fresh start local_ids) instruction) as [head|] eqn:Ehead;[|discriminate].
    destruct (vector_renamed_lanes bound fresh local_ids (seq (S start) count) instruction) as [others|] eqn:Eothers;[|discriminate].
    inversion E;subst copies;cbn [repeat app vector_lane_instructions fold_right].
    eapply VectorBodyPlanStep with (lane:=start);
      [apply vector_repeat_nth_error|exact Hbounded|exact Hlocals|exact Ehead|].
    rewrite vector_repeat_replace.
    apply (IH (S start));[exact Hbounded|exact Hlocals|exact Eothers|replace (S start+count)%nat with (start+S count)%nat by lia;exact Hplan].
Qed.

Theorem vector_operation_region_plan : forall body bound fresh local_ids width candidate,
  bounded_elementwise_region bound body ->
  (forall result,In result (vector_element_result_ids body) -> In result local_ids) ->
  vector_operation_region bound fresh local_ids width body=Some candidate ->
  vector_lane_body_plan bound fresh local_ids (repeat body width)
    (vector_operation_major width (vector_element_instruction_count body)) candidate
    (repeat (RegionEnd YieldExit []) width).
Proof.
  induction body as [kind ids|instruction following IH];intros bound fresh local_ids width candidate Hbounded Hlocals E.
  - destruct kind,ids;cbn [bounded_elementwise_region] in Hbounded;try contradiction.
    cbn [vector_operation_region] in E;inversion E;subst candidate.
    constructor;apply Forall_forall;intros body Hin;apply repeat_spec in Hin;exact Hin.
  - cbn [bounded_elementwise_region] in Hbounded;destruct Hbounded as [Hhead Htail].
    change (match vector_operation_region bound fresh local_ids width following with
      | Some tail=>vector_renamed_instruction bound fresh local_ids width instruction tail
      | None=>None end=Some candidate) in E.
    destruct (vector_operation_region bound fresh local_ids width following) as [tail|] eqn:Etail;[|discriminate].
    unfold vector_renamed_instruction in E.
    destruct (vector_renamed_lanes bound fresh local_ids (seq 0 width) instruction) as [copies|] eqn:Ecopies;[|discriminate].
    inversion E;subst candidate.
    assert (Hresults:forall result,In result (instruction_result_ids instruction) -> In result local_ids).
    { intros result Hin;apply Hlocals;cbn [vector_element_result_ids];apply in_or_app;left;exact Hin. }
    assert (Hfollowing:forall result,In result (vector_element_result_ids following) -> In result local_ids).
    { intros result Hin;apply Hlocals;cbn [vector_element_result_ids];apply in_or_app;right;exact Hin. }
    unfold vector_operation_major;cbn [vector_element_instruction_count vector_lane_rounds].
    pose proof (vector_round_body_plan bound fresh local_ids instruction following width 0 copies []
      (vector_lane_rounds (seq 0 width) (vector_element_instruction_count following)) tail (repeat (RegionEnd YieldExit []) width)
      Hhead Hresults Ecopies)
      as Hround;cbn [repeat app] in Hround;rewrite !app_nil_r in Hround;apply Hround.
    pose proof (IH bound fresh local_ids width tail Htail Hfollowing Etail) as Hnext.
    unfold vector_operation_major in Hnext;exact Hnext.
Qed.

Theorem vector_lane_schedule_symmetric : forall first last,
  vector_lane_schedule_reordering first last -> vector_lane_schedule_reordering last first.
Proof.
  intros first last H;induction H.
  - constructor.
  - apply VectorScheduleSwap;congruence.
  - eapply VectorScheduleTrans;eassumption.
Qed.

Lemma vector_operation_major_length : forall width count,
  List.length (vector_operation_major width count)=(width*count)%nat.
Proof.
  intros width count;unfold vector_operation_major;induction count;cbn [vector_lane_rounds];[cbn;lia|].
  rewrite length_app,IHcount,length_seq;lia.
Qed.

(** This internal bridge consumes actual source executions and the checked
    independence law. It introduces no target or caller correctness premise. *)
Theorem vector_operation_region_actual_execution : forall body bound fresh local_ids width candidate
    settings capabilities context sources memory reference_final events merged fuel,
  bounded_elementwise_region bound body ->
  (forall result,In result (vector_element_result_ids body) -> In result local_ids) ->
  vector_operation_region bound fresh local_ids width body=Some candidate ->
  vector_source_bodies sources=repeat body width ->
  check_bound_launch_context (settings_limits settings) (settings_shape settings) context=Returned tt ->
  (forall source,In source sources -> fixed_views_region (vector_source_body source)=true) ->
  vector_lane_schedule_nonconflicting (vector_source_pool settings capabilities context sources memory) ->
  run_trace (vector_lane_actions (vector_iteration_major width (vector_element_instruction_count body)))
    (vector_source_pool settings capabilities context sources memory)=Returned (reference_final,events) ->
  (bound<=fresh)%nat -> memory_global_domains memory ->
  vector_lane_projections bound fresh local_ids sources merged ->
  (width*vector_element_instruction_count body<fuel)%nat ->
  exists final,
    eval_region_in_context fuel (launch_index_width (settings_limits settings)) (settings_memory settings)
      (PhysicalContext (settings_limits settings) context) YieldExit [] candidate merged memory=Returned ([],final) /\
    byte_memory_equiv final (collective_memory reference_final) /\ memory_global_domains final.
Proof.
  intros body bound fresh local_ids width candidate settings capabilities context sources memory reference_final events merged fuel
    Hbounded Hlocals Ecandidate Ebodies Hcontext Hviews Hindependent Ereference Hfresh Hglobal Hprojection Hfuel.
  pose proof (vector_operation_region_plan body bound fresh local_ids width candidate Hbounded Hlocals Ecandidate) as Hplan.
  destruct (vector_lane_schedule_actual_reordering _ _
    (vector_lane_schedule_symmetric _ _ (vector_operation_iteration_reordering width (vector_element_instruction_count body)))
    _ _ _ Hindependent Ereference) as [after [observations [Eafter Hequivalent]]].
  destruct (vector_lane_body_plan_actual_execution _ _ _ _ _ _ _ Hplan
    settings capabilities context sources memory after observations Ebodies Hcontext Hviews Eafter)
    as [final_sources [final [Hactual [Efinal_bodies Efinal]]]].
  destruct (vector_lane_plan_actual_execution _ _ _ _ _ _ _ _ _ _ _ _ Hactual Hfresh
    (bound_context_execution _ _ _ Hcontext) Hglobal merged fuel Hprojection
    ltac:(rewrite vector_operation_major_length;exact Hfuel)) as [Eexecute Hfinal].
  exists final;split;[exact Eexecute|];split;[|exact Hfinal].
  destruct Hequivalent as [_ [_ [_ [Hmemory _]]]];rewrite Efinal in Hmemory;apply byte_memory_equiv_sym;exact Hmemory.
Qed.
