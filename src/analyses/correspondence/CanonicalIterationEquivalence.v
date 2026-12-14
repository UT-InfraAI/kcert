(** * Canonical loop execution preserves exact byte observations.
    Store exchanges can change the representation of memory functions.
    The source body and actual machine steps use pointwise byte equivalence. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeStructured StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory Memref LaunchContext ThreadStep ThreadCorrespondence Interleaving Barrier Trace
  FixedViews SingleThread Progress OperationalMemory MemoryEquivalence.
From Kcert.Spec.target Require Import Launch.
From Kcert.Analyses Require Import base.BoundedEnvironment memory.GlobalMemoryContext rewrite.BodyCorrespondence execution.IterationControl execution.IterationFrontier correspondence.SerialIterationContinuation correspondence.CanonicalIterationSchedule correspondence.CanonicalIterationContinuation correspondence.CanonicalIterationExecutor collective.CollectiveThreadExecution collective.CollectivePoolExecution admission.MappedCollectiveAdmission memory.RankOneAccess.
Import ListNotations.
Open Scope Z_scope.

Definition runtime_empty_body_memory_transport (body:runtime_loop_body) :=
  forall index memory other final,
    byte_memory_equiv memory other -> body index [] memory=Returned ([],final) ->
    exists after,body index [] other=Returned ([],after) /\ byte_memory_equiv final after.

Theorem bounded_elementwise_region_memory_transport : forall fuel bound iw cfg context body env memory other final,
  check_execution_context iw context=Returned tt -> bounded_elementwise_region bound body ->
  byte_memory_equiv memory other ->
  eval_region_in_context fuel iw cfg context YieldExit [] body env memory=Returned ([],final) ->
  exists after,eval_region_in_context fuel iw cfg context YieldExit [] body env other=Returned ([],after) /\
    byte_memory_equiv final after.
Proof.
  induction fuel as [|fuel IH];intros bound iw cfg context body env memory other final Hcontext Hbody Hequiv E;
    cbn [eval_region_in_context] in E|-*;rewrite Hcontext in E|-*;cbn [bind_execution] in E|-*;[discriminate|].
  destruct body as [kind ids|instruction following].
  - destruct kind,ids;cbn in Hbody;try contradiction;cbn in E|-*;inversion E;subst;exists other;auto.
  - destruct Hbody as [Hinstruction Hfollowing].
    assert (Hprimitive:primitive_instruction instruction=true).
    { destruct Hinstruction as [ids [Eids Hids]];destruct instruction;
        cbn [elementwise_instruction_ids] in Eids;try discriminate;reflexivity. }
    destruct (eval_instruction_in_context iw cfg context fuel (eval_region_in_context fuel iw cfg context) instruction env memory)
      as [[local middle]|r| |r|r] eqn:Ehead;cbn [bind_execution] in E;try discriminate.
    destruct (primitive_instruction_equiv iw cfg context fuel (eval_region_in_context fuel iw cfg context)
      instruction env memory other local middle Hprimitive Hequiv Ehead) as [written [Ewritten Hwritten]].
    rewrite Ewritten;cbn [bind_execution];eapply IH;eassumption.
Qed.

Theorem scalar_loop_body_memory_transport : forall bound fuel iw cfg context parent induction body,
  check_execution_context iw context=Returned tt -> bounded_elementwise_region bound body ->
  runtime_empty_body_memory_transport
    (loop_region_body iw parent induction [] [] body (eval_region_in_context fuel iw cfg context)).
Proof.
  intros bound fuel iw cfg context parent induction body Hcontext Hbody index memory other final Hequiv E.
  unfold loop_region_body in E|-*;cbn [bind_runtime_values] in E|-*.
  destruct (bind_fresh (resume_environment parent) induction (ScalarBinding (make_bits iw Index index)))
    as [local|r| |r|r] eqn:Ebind;cbn [bind_execution bind_runtime_values] in E|-*;try discriminate.
  eapply bounded_elementwise_region_memory_transport;eassumption.
Qed.

Theorem run_runtime_for_empty_memory_transport : forall iterations iw body index upper stride memory other final,
  runtime_empty_body_memory_transport body -> byte_memory_equiv memory other ->
  run_runtime_for iterations iw [] body index upper stride [] memory=Returned ([],final) ->
  exists after,run_runtime_for iterations iw [] body index upper stride [] other=Returned ([],after) /\
    byte_memory_equiv final after.
Proof.
  induction iterations as [|iterations IH];intros iw body index upper stride memory other final Hbody Hequiv E;
    cbn [run_runtime_for run_typed_for] in E|-*;destruct (index <? upper) eqn:Eactive.
  - discriminate.
  - inversion E;subst final;exists other;auto.
  - destruct (signed_index_rangeb iw (index+stride));[|discriminate].
    unfold check_typed_region_result in E|-*.
    destruct (body index [] memory) as [[values middle]|r| |r|r] eqn:Ebody;
      cbn [bind_execution] in E;try discriminate.
    destruct values as [|value values];[|discriminate];cbn [runtime_arguments_check bind_execution] in E.
    destruct (Hbody index memory other middle Hequiv Ebody) as [written [Ewritten Hwritten]].
    rewrite Ewritten;cbn [runtime_arguments_check bind_execution];eapply IH;eassumption.
  - inversion E;subst final;exists other;auto.
Qed.

Theorem runtime_for_body_memory_transport : forall iterations iw body lower upper stride,
  runtime_empty_body_memory_transport body ->
  runtime_empty_body_memory_transport (fun index values memory=>
    run_runtime_for iterations iw [] body (lower index) (upper index) stride values memory).
Proof.
  intros iterations iw body lower upper stride Hbody index memory other final Hequiv E.
  eapply run_runtime_for_empty_memory_transport;eassumption.
Qed.

Definition canonical_iteration_executor_equiv bound settings (P:memref_descriptor->Prop) first following rest
    induction body owner upper stride (reference_body:runtime_loop_body) :=
  forall context parent control memory index final,
    0<stride -> upper+stride<=scalar_half (launch_index_width (settings_limits settings)) Index ->
    0<=index<upper ->
    check_bound_launch_context (settings_limits settings) (settings_shape settings) context=Returned tt ->
    0<=owner context<stride -> environments_agree_below bound first parent ->
    control_views P control -> memory_global_domains memory ->
    enter_loop (launch_index_width (settings_limits settings)) (iteration_parent_continuation parent following)
      induction [] [] body index upper stride [] rest=Returned control ->
    reference_body index [] memory=Returned ([],final) ->
    exists active actual,
      enter_loop (launch_index_width (settings_limits settings)) (iteration_parent_continuation parent following)
        induction [] [] body (index+stride) upper stride [] rest=Returned active /\
      thread_execution (launch_index_width (settings_limits settings)) (settings_memory settings)
        (PhysicalContext (settings_limits settings) context) control memory active actual /\
      byte_memory_equiv final actual /\ memory_global_domains actual.

Theorem canonical_exact_executor_equiv : forall bound settings P first following rest induction body owner upper stride reference_body,
  canonical_iteration_executor bound settings P first following rest induction body owner upper stride reference_body ->
  canonical_iteration_executor_equiv bound settings P first following rest induction body owner upper stride reference_body.
Proof.
  intros bound settings P first following rest induction body owner upper stride reference_body Hexecute
    context parent control memory index final Hstride Hlast Hindex Hcontext Howner Hparent Hviews Hglobal Eenter Ebody.
  destruct (Hexecute context parent control memory index final Hstride Hlast Hindex Hcontext Howner Hparent Hviews Hglobal Eenter Ebody)
    as [active [Eactive [Hrun Hfinal]]].
  exists active,final;split;[exact Eactive|];split;[exact Hrun|];split;[apply byte_memory_equiv_refl|exact Hfinal].
Qed.

Theorem canonical_equiv_executor_transport : forall bound settings P first following rest induction body owner upper stride reference_body
    context parent control reference actual index final,
  canonical_iteration_executor_equiv bound settings P first following rest induction body owner upper stride reference_body ->
  0<stride -> upper+stride<=scalar_half (launch_index_width (settings_limits settings)) Index -> 0<=index<upper ->
  check_bound_launch_context (settings_limits settings) (settings_shape settings) context=Returned tt ->
  0<=owner context<stride -> environments_agree_below bound first parent -> control_views P control ->
  memory_global_domains actual -> byte_memory_equiv reference actual ->
  enter_loop (launch_index_width (settings_limits settings)) (iteration_parent_continuation parent following)
    induction [] [] body index upper stride [] rest=Returned control ->
  reference_body index [] reference=Returned ([],final) ->
  exists active written,
    enter_loop (launch_index_width (settings_limits settings)) (iteration_parent_continuation parent following)
      induction [] [] body (index+stride) upper stride [] rest=Returned active /\
    thread_execution (launch_index_width (settings_limits settings)) (settings_memory settings)
      (PhysicalContext (settings_limits settings) context) control actual active written /\
    byte_memory_equiv final written /\ memory_global_domains written.
Proof.
  intros bound settings P first following rest induction body owner upper stride reference_body context parent control reference actual
    index final Hexecute Hstride Hlast Hindex Hcontext Howner Hparent Hviews Hglobal Hequiv Eenter Ebody.
  assert (Hreference:memory_global_domains reference).
  { eapply headers_preserve_global_domains;[apply byte_memory_equiv_headers;apply byte_memory_equiv_sym;exact Hequiv|exact Hglobal]. }
  destruct (Hexecute context parent control reference index final Hstride Hlast Hindex Hcontext Howner Hparent Hviews Hreference Eenter Ebody)
    as [active [middle [Eactive [Hrun [Hmiddle Hdomains]]]]].
  destruct (thread_execution_equiv _ _ _ _ _ _ _ _ Hrun Hequiv) as [written [Hwritten Hafter]].
  exists active,written;split;[exact Eactive|];split;[exact Hwritten|];split.
  - eapply byte_memory_equiv_trans;eassumption.
  - eapply headers_preserve_global_domains;[apply byte_memory_equiv_headers;exact Hafter|exact Hdomains].
Qed.

Theorem canonical_continuation_advance_with_equiv_executor : forall bound settings P first following rest induction body owner owners upper stride
    cutoff state reference_body reference final,
  0<stride -> 0<=cutoff<upper -> upper+stride<=scalar_half (launch_index_width (settings_limits settings)) Index ->
  NoDup owners -> (forall value,0<=value<stride -> In value owners) ->
  canonical_iteration_executor_equiv bound settings P first following rest induction body owner upper stride reference_body ->
  canonical_continuation_frontier bound settings P first following rest induction body owner owners upper stride cutoff state ->
  byte_memory_equiv reference (collective_memory state) -> reference_body cutoff [] reference=Returned ([],final) ->
  exists schedule events next,run_trace schedule state=Returned (next,events) /\ byte_memory_equiv final (collective_memory next) /\
    canonical_continuation_frontier bound settings P first following rest induction body owner owners upper stride (cutoff+1) next.
Proof.
  intros bound settings P first following rest induction body owner owners upper stride cutoff state reference_body reference final
    Hstride Hcutoff Hlast Hunique Hcomplete Hexecute [Es [Hglobal [Eowners Hfrontier]]] Hequiv Ebody.
  assert (Hresidue:0<=cutoff mod stride<stride) by (apply Z.mod_pos_bound;exact Hstride).
  pose proof (Hcomplete _ Hresidue) as Hin;rewrite <-Eowners in Hin.
  apply in_map_iff in Hin as [thread [Eowner Hin]];apply In_nth_error in Hin as [index Et].
  assert (Hthread:canonical_continuation_participant bound settings P first following rest induction body owner upper stride cutoff thread).
  { apply (proj1 (Forall_forall _ _) Hfrontier);eapply nth_error_In;exact Et. }
  destruct Hthread as [context [parent [control [Ethread [Hcontext [Howner [Hparent [Hviews Eenter]]]]]]]].
  subst thread;change (owner context=cutoff mod stride) in Eowner.
  rewrite (iteration_frontier_selected cutoff (owner context) stride Hstride Howner (eq_sym Eowner)) in Eenter.
  destruct (canonical_equiv_executor_transport bound settings P first following rest induction body owner upper stride reference_body
    context parent control reference (collective_memory state) cutoff final Hexecute
    Hstride Hlast Hcutoff Hcontext Howner Hparent Hviews Hglobal Hequiv Eenter Ebody)
    as [active [written [Eactive [Hrun [Hfinal Hdomains]]]]].
  destruct (thread_execution_collective_embed settings (collective_capabilities state) context control (collective_memory state) active written
    Hrun P Hcontext Hviews state index Es (eq_refl _) (eq_refl _) Et) as [schedule [events Erun]].
  set (next:=with_collective state (replace_collective index (single_thread context active) (collective_threads state))
    written (collective_publications state)).
  exists schedule,events,next;split;[exact Erun|];split;[exact Hfinal|];unfold canonical_continuation_frontier,next;
    cbn [with_collective collective_settings collective_memory collective_threads];split;[exact Es|];split;[exact Hdomains|];split.
  - rewrite (replace_collective_map_same Z (participant_iteration_owner owner) (collective_threads state) index
      (single_thread context control) (single_thread context active) Et ltac:(reflexivity));exact Eowners.
  - apply replace_collective_Forall_except.
    + exists context,parent,active;split;[reflexivity|];split;[exact Hcontext|];split;[exact Howner|];
        split;[exact Hparent|];split.
      * eapply thread_execution_views;[exact Hrun|exact Hviews].
      * rewrite (iteration_frontier_advance cutoff (owner context) stride Hstride Howner (eq_sym Eowner));exact Eactive.
    + intros position other Hdifferent Eother;apply canonical_continuation_waiting;[exact Hstride| |].
      * apply (proj1 (Forall_forall _ _) Hfrontier);eapply nth_error_In;exact Eother.
      * intros Eequal;apply Hdifferent.
        apply (nodup_nth_error_unique Z owners position index (cutoff mod stride) Hunique).
        -- rewrite <-Eowners,nth_error_map,Eother;cbn;rewrite Eequal;reflexivity.
        -- rewrite <-Eowners,nth_error_map,Et;change (Some (owner context)=Some (cutoff mod stride));rewrite Eowner;reflexivity.
Qed.

Theorem reference_loop_canonical_equiv_continuation : forall iterations bound settings P first following rest induction body owner owners upper stride
    reference_body cutoff state reference final,
  0<stride -> 0<=cutoff -> upper+stride<=scalar_half (launch_index_width (settings_limits settings)) Index ->
  NoDup owners -> (forall value,0<=value<stride -> In value owners) ->
  canonical_iteration_executor_equiv bound settings P first following rest induction body owner upper stride reference_body ->
  canonical_continuation_frontier bound settings P first following rest induction body owner owners upper stride cutoff state ->
  byte_memory_equiv reference (collective_memory state) ->
  run_runtime_for iterations (launch_index_width (settings_limits settings)) [] reference_body
    cutoff upper 1 [] reference=Returned ([],final) ->
  exists schedule events finished,run_trace schedule state=Returned (finished,events) /\
    canonical_continuation_resumed bound settings P first following rest owner owners stride finished /\
    byte_memory_equiv final (collective_memory finished).
Proof.
  induction iterations as [|iterations IH];intros bound settings P first following rest induction body owner owners upper stride reference_body cutoff state reference final
    Hstride Hcutoff Hlast Hunique Hcomplete Hexecute Hfrontier Hequiv E;
    cbn [run_runtime_for run_typed_for] in E;destruct (cutoff <? upper) eqn:Eactive.
  - discriminate.
  - apply Z.ltb_ge in Eactive;inversion E;subst final.
    destruct (canonical_continuation_finish bound settings P first following rest induction body owner owners upper stride cutoff state
      Hstride Eactive Hfrontier) as [schedule [events [finished [Erun [Hfinished Hmemory]]]]].
    exists schedule,events,finished;split;[exact Erun|];split;[exact Hfinished|];rewrite Hmemory;exact Hequiv.
  - apply Z.ltb_lt in Eactive;destruct (signed_index_rangeb (launch_index_width (settings_limits settings)) (cutoff+1));[|discriminate].
    unfold check_typed_region_result in E.
    destruct (reference_body cutoff [] reference) as [[values middle]|r| |r|r] eqn:Ebody;cbn [bind_execution] in E;try discriminate.
    destruct values as [|value values];[|discriminate];cbn [runtime_arguments_check bind_execution] in E.
    destruct (canonical_continuation_advance_with_equiv_executor bound settings P first following rest induction body owner owners upper stride cutoff state reference_body reference middle
      Hstride ltac:(lia) Hlast Hunique Hcomplete Hexecute Hfrontier Hequiv Ebody) as [prefix [first_events [next [Eprefix [Hmemory Hnext]]]]].
    destruct (IH bound settings P first following rest induction body owner owners upper stride reference_body (cutoff+1) next middle final
      Hstride ltac:(lia) Hlast Hunique Hcomplete Hexecute Hnext Hmemory E) as [suffix [last_events [finished [Esuffix [Hfinished Hfinal]]]]].
    exists (prefix++suffix),(first_events++last_events),finished;split;[|auto].
    rewrite run_trace_append,Eprefix;cbn [bind_execution];rewrite Esuffix;reflexivity.
  - apply Z.ltb_ge in Eactive;inversion E;subst final.
    destruct (canonical_continuation_finish bound settings P first following rest induction body owner owners upper stride cutoff state
      Hstride Eactive Hfrontier) as [schedule [events [finished [Erun [Hfinished Hmemory]]]]].
    exists schedule,events,finished;split;[exact Erun|];split;[exact Hfinished|];rewrite Hmemory;exact Hequiv.
Qed.
