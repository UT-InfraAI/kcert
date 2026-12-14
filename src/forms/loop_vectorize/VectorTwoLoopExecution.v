(** * Actual grouped and scalar-tail schedules match the original loop.
    Four-iteration chunks come from a successful original scalar execution.
    Shared schedulers retain saved parents and allocation headers. *)
From Stdlib Require Import Lists.List ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeStructured StructuredIR.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteMemory Memref AddressBinding LaunchContext ThreadStep ThreadCorrespondence Interleaving Barrier Trace
  FixedViews MemoryEquivalence Progress.
From Kcert.Analyses Require Import base.BoundedEnvironment rewrite.BodyCorrespondence execution.IterationControl execution.RuntimeLoopPartition correspondence.CanonicalIterationSchedule correspondence.CanonicalIterationParent correspondence.CanonicalScalarParent correspondence.CanonicalShiftedParent execution.ShiftedIterationFrontier.
From Kcert.Forms.loop_vectorize Require Import VectorCanonicalFinish.
Import ListNotations.
Open Scope Z_scope.

Theorem vector_groups_tail_complete_execution : forall width iterations bound settings P Q first group group_body lower upper step induction body
    owner owners groups count stride reference_context fuel original state memory final,
  (0<width)%nat ->
  0<stride<scalar_half (launch_index_width (settings_limits settings)) Index ->
  0<=count<scalar_half (launch_index_width (settings_limits settings)) Index ->
  0<=groups -> Z.of_nat width*groups<=count -> count+stride<=scalar_half (launch_index_width (settings_limits settings)) Index ->
  NoDup owners -> Forall (fun value=>0<=value<stride) owners ->
  (forall value,0<=value<stride -> In value owners) ->
  check_execution_context (launch_index_width (settings_limits settings)) reference_context=Returned tt ->
  (induction<bound)%nat -> bounded_elementwise_region bound body ->
  canonical_parent_executor_equiv bound settings P Q (memory_headers_equal original) first
    (RegionDo (ForInstruction lower upper step induction [] [] [] [] body) (RegionEnd ReturnExit [])) FinishThread
    group group_body owner groups stride
    (runtime_group_iteration_body width (launch_index_width (settings_limits settings))
      (loop_region_body (launch_index_width (settings_limits settings)) (iteration_parent first) induction [] [] body
        (eval_region_in_context fuel (launch_index_width (settings_limits settings)) (settings_memory settings) reference_context))) ->
  canonical_parent_frontier bound settings P Q (memory_headers_equal original) first
    (RegionDo (ForInstruction lower upper step induction [] [] [] [] body) (RegionEnd ReturnExit [])) FinishThread
    group group_body owner owners groups stride 0 state ->
  (forall context parent,check_bound_launch_context (settings_limits settings) (settings_shape settings) context=Returned tt ->
    0<=owner context<stride -> environments_agree_below bound first parent -> Q context parent ->
    parent lower=Some (ScalarBinding (Bits Index (Z.of_nat width*groups+owner context))) /\
    parent upper=Some (ScalarBinding (Bits Index count)) /\ parent step=Some (ScalarBinding (Bits Index stride)) /\
    parent induction=None /\ 0<=Z.of_nat width*groups+owner context<scalar_half (launch_index_width (settings_limits settings)) Index) ->
  byte_memory_equiv memory (collective_memory state) ->
  run_runtime_for iterations (launch_index_width (settings_limits settings)) []
    (loop_region_body (launch_index_width (settings_limits settings)) (iteration_parent first) induction [] [] body
      (eval_region_in_context fuel (launch_index_width (settings_limits settings)) (settings_memory settings) reference_context))
    0 count 1 [] memory=Returned ([],final) ->
  exists schedule events finished,run_trace schedule state=Returned (finished,events) /\ collective_finished finished /\
    byte_memory_equiv final (collective_memory finished).
Proof.
  intros width iterations bound settings P Q first group group_body lower upper step induction body owner owners groups count stride reference_context fuel
    original state memory final Hwidth Hstride Hcount Hgroups Hfull Hlast Hunique Hownerbounds Hcomplete Hreference Hinduction Hbody
    Hexecute Hfrontier Htail Hequiv Eoriginal.
  set (callback:=loop_region_body (launch_index_width (settings_limits settings)) (iteration_parent first) induction [] [] body
    (eval_region_in_context fuel (launch_index_width (settings_limits settings)) (settings_memory settings) reference_context)).
  fold callback in Hexecute,Eoriginal.
  destruct (runtime_empty_loop_grouped_prefix width (Z.to_nat groups) iterations (launch_index_width (settings_limits settings)) callback 0 count memory final
    Hwidth ltac:(lia) ltac:(rewrite Z2Nat.id by lia;lia) (proj2 Hcount) ltac:(rewrite Z.mul_0_r;exact Eoriginal)) as [suffix [middle [Egroups Etail]]].
  rewrite Z2Nat.id in Egroups,Etail by lia;rewrite Z.add_0_l in Egroups,Etail.
  destruct (reference_loop_canonical_parent_continuation (Z.to_nat groups) bound settings P Q (memory_headers_equal original) first
    (RegionDo (ForInstruction lower upper step induction [] [] [] [] body) (RegionEnd ReturnExit [])) FinishThread
    group group_body owner owners groups stride (runtime_group_iteration_body width (launch_index_width (settings_limits settings)) callback)
    0 state memory middle (proj1 Hstride) ltac:(nia) ltac:(nia) Hunique Hcomplete (memory_headers_predicate_equiv original)
    Hexecute Hfrontier Hequiv Egroups) as [group_schedule [group_events [group_finished [Egroup [Hresumed Hmiddle]]]]].
  destruct (canonical_parent_resumed_shifted_entry bound settings P Q (memory_headers_equal original) first lower upper step induction body
    (RegionEnd ReturnExit []) FinishThread owner owners (Z.of_nat width*groups) count stride group_finished
    ltac:(lia) Hcount Hstride Hlast Hresumed ltac:(intros context parent Hin Hcontext Howner Hagree HQ;apply Htail;assumption))
    as [entry_schedule [entry_events [tail_state [Eentry [Eentry_memory Htail_frontier]]]]].
  destruct (reference_loop_canonical_parent_continuation suffix bound settings P Q (memory_headers_equal original) first
    (RegionEnd ReturnExit []) FinishThread induction body (fun context=>shifted_iteration_owner (Z.of_nat width*groups) stride (owner context))
    (map (shifted_iteration_owner (Z.of_nat width*groups) stride) owners) count stride callback (Z.of_nat width*groups) tail_state middle final
    (proj1 Hstride) ltac:(lia) Hlast
    (shifted_iteration_owners_nodup (Z.of_nat width*groups) stride owners (proj1 Hstride) Hunique Hownerbounds)
    (shifted_iteration_owners_complete (Z.of_nat width*groups) stride owners (proj1 Hstride) Hcomplete)
    (memory_headers_predicate_equiv original)
    (canonical_scalar_parent_executor bound settings P Q first (RegionEnd ReturnExit []) FinishThread induction body
      (fun context=>shifted_iteration_owner (Z.of_nat width*groups) stride (owner context)) count stride reference_context fuel original Hreference Hinduction Hbody)
    Htail_frontier ltac:(rewrite Eentry_memory;exact Hmiddle) Etail)
    as [tail_schedule [tail_events [tail_finished [Etail_run [Htail_resumed Hfinal]]]]].
  destruct (vector_canonical_return_finished _ _ _ _ _ _ _ _ _ _ Htail_resumed)
    as [return_schedule [return_events [finished [Ereturn [Hfinished Ememory]]]]].
  exists (group_schedule++entry_schedule++tail_schedule++return_schedule),
    (group_events++entry_events++tail_events++return_events),finished;split;[|split;[exact Hfinished|rewrite Ememory;exact Hfinal]].
  rewrite !run_trace_append,Egroup;cbn [bind_execution];rewrite !run_trace_append,Eentry;cbn [bind_execution];
    rewrite run_trace_append,Etail_run;cbn [bind_execution];rewrite Ereturn;reflexivity.
Qed.
