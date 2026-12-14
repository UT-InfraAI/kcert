(** * Independence of the actual nested collective frontier.
    Source-derived access plans and caller facts cover setup and element events.
    The participant pool supplies checked contexts and distinct physical owners. *)
From Stdlib Require Import Lists.List ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteMemory Memref FiniteMemory LaunchContext ThreadStep Interleaving Barrier FixedViews AccessEvents Trace
  Ordering MemoryTotality Progress CollectiveRank OperationalConfluence PhaseAdmission OperationalCommutation OperationalFork BlockCommutation SingleThread AddressBinding.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import prefix.PurePrefix execution.IterationControl collective.IterationCollective admission.ArgumentAdmission mapping.NestedOwnership mapping.NestedIndexOwnership contextual.ContextualCollectiveAdmission collective.NestedCollectiveOwnership collective.CollectiveControlInvariant collective.NestedCollectiveIndices mapping.RectangularAccessPlan mapping.NestedAccessEvents mapping.RectangularIndependence.
Import ListNotations.
Open Scope Z_scope.

Theorem nested_collective_frontier : forall P parameters schema values entries facts ids prefix initial setup body plan
    row_owner row_stride column_owner column_stride state,
  input_contract_valid (launch_index_width (settings_limits (collective_settings state))) (settings_memory (collective_settings state))
    (map snd parameters) schema values entries ->
  derive_parameter_facts (launch_index_width (settings_limits (collective_settings state))) (settings_memory (collective_settings state))
    schema 0 parameters=Some facts ->
  check_rectangular_access_plan (launch_index_width (settings_limits (collective_settings state))) parameters ids prefix setup body=Some plan ->
  rectangular_index_capacity_check (launch_index_width (settings_limits (collective_settings state))) facts (nested_row_upper ids) plan=true ->
  rectangular_independence_check schema plan=true -> forallb pure_prefix_instruction prefix=true -> 0<row_stride -> 0<column_stride ->
  (forall context,check_bound_launch_context (settings_limits (collective_settings state)) (settings_shape (collective_settings state)) context=Returned tt ->
    0<=row_owner context<row_stride /\ 0<=column_owner context<column_stride) ->
  (forall first second,check_bound_launch_context (settings_limits (collective_settings state)) (settings_shape (collective_settings state)) first=Returned tt ->
    check_bound_launch_context (settings_limits (collective_settings state)) (settings_shape (collective_settings state)) second=Returned tt ->
    row_owner first=row_owner second -> column_owner first=column_owner second -> physical_access_context first=physical_access_context second) ->
  memory_headers_equal (listed_memory entries) (collective_memory state) -> collective_valid state ->
  nested_collective_owned P parameters values ids prefix initial setup body row_owner row_stride column_owner column_stride state ->
  nested_collective_indices P ids prefix initial setup body state -> frontier_nonconflicting state.
Proof.
  intros P parameters schema values entries facts ids prefix initial setup body plan row_owner row_stride column_owner column_stride state
    Hi Ederive Hplan Hcapacity Hcheck Hprefix Hrs Hcs Hrange Hinjective Hmemory Hvalid Howned Hindices
    first second left right first_events second_events Hdistinct Efirst Esecond a b Ha Hb.
  destruct (traced_advance_memory_origin _ _ _ _ _ Efirst Ha) as [ta [Eta Eaa]].
  destruct (traced_advance_memory_origin _ _ _ _ _ Esecond Hb) as [tb [Etb Eab]].
  assert (Hta:nested_participant_owned P (collective_settings state) parameters values ids prefix initial setup body
    row_owner row_stride column_owner column_stride ta).
  { apply (proj1 (Forall_forall _ _) Howned);eapply nth_error_In;exact Eta. }
  assert (Htb:nested_participant_owned P (collective_settings state) parameters values ids prefix initial setup body
    row_owner row_stride column_owner column_stride tb).
  { apply (proj1 (Forall_forall _ _) Howned);eapply nth_error_In;exact Etb. }
  assert (Htia:participant_control_invariant P (nested_index_invariant ids prefix initial setup body) (collective_settings state) ta).
  { apply (proj1 (Forall_forall _ _) Hindices);eapply nth_error_In;exact Eta. }
  assert (Htib:participant_control_invariant P (nested_index_invariant ids prefix initial setup body) (collective_settings state) tb).
  { apply (proj1 (Forall_forall _ _) Hindices);eapply nth_error_In;exact Etb. }
  destruct Hta as [ca [ka [Eta_single [Hca [Hviews_a Hcontrol_a]]]]].
  destruct Htb as [cb [kb [Etb_single [Hcb [Hviews_b Hcontrol_b]]]]].
  destruct Htia as [cia [kia [Eta_indices [Hcia [Hviews_ia Hcontrol_ia]]]]].
  destruct Htib as [cib [kib [Etb_indices [Hcib [Hviews_ib Hcontrol_ib]]]]].
  rewrite Eta_single in Eta_indices;inversion Eta_indices;subst cia kia.
  rewrite Etb_single in Etb_indices;inversion Etb_indices;subst cib kib.
  unfold nested_index_invariant in Hcontrol_ia,Hcontrol_ib.
  assert (Howners:physical_access_context ca<>physical_access_context cb).
  { pose proof (collective_distinct_nth_owners (collective_threads state) first second ta tb
      (proj2 (proj2 (proj2 (proj1 Hvalid)))) Eta Etb Hdistinct) as Hphysical.
    rewrite Eta_single,Etb_single in Hphysical;exact Hphysical. }
  assert (Hcoordinates:row_owner ca<>row_owner cb \/ column_owner ca<>column_owner cb).
  { destruct (Z.eq_dec (row_owner ca) (row_owner cb));[|auto].
    destruct (Z.eq_dec (column_owner ca) (column_owner cb));[|auto].
    exfalso;apply Howners;apply Hinjective;assumption. }
  rewrite Eta_single in Eaa;rewrite Etb_single in Eab.
  cbn [collective_access single_thread collective_thread thread_context thread_state] in Eaa,Eab.
  destruct (Hrange ca Hca) as [Hra Hcola];destruct (Hrange cb Hcb) as [Hrb Hcolb].
  eapply rectangular_actual_accesses_nonconflicting with
    (first_context:=PhysicalContext (settings_limits (collective_settings state)) ca)
    (second_context:=PhysicalContext (settings_limits (collective_settings state)) cb)
    (first_control:=ka) (second_control:=kb) (plan:=plan);
    [exact Hi|exact Hplan|exact Hcheck|exact Hprefix|exact Hra|exact Hrb|exact Hcola|exact Hcolb|exact Hrs|exact Hcs|exact Hcoordinates|
      exact Hcontrol_a|exact Hcontrol_ia| |exact Hcontrol_b|exact Hcontrol_ib| |exact Hmemory|exact Hmemory|exact Eaa|exact Eab].
  all:eapply nested_access_capacity_from_caller;[exact Hi|exact Ederive|exact Hplan|exact Hcapacity|eassumption|eassumption].
Qed.


Lemma initialized_extension_headers : forall base memory,
  memory_initialized_extension base memory -> memory_headers_equal base memory.
Proof.
  intros base memory H id;specialize (H id);unfold memory_headers_equal.
  destruct (base id), (memory id);cbn in H |- *;try contradiction;[f_equal;exact (proj1 H)|reflexivity].
Qed.

(** Shared evidence producers establish ownership and source indices on reachable
    states. Residual admission establishes safe steps, headers, and termination.
    This constructor combines those results with the checked access plan. *)
Definition nested_collective_operational_certificate P scope parameters schema values entries facts ids prefix initial setup body plan
    row_owner row_stride column_owner column_stride launch
  (Hi:input_contract_valid (launch_index_width (settings_limits (collective_settings launch))) (settings_memory (collective_settings launch))
    (map snd parameters) schema values entries)
  (Ederive:derive_parameter_facts (launch_index_width (settings_limits (collective_settings launch))) (settings_memory (collective_settings launch))
    schema 0 parameters=Some facts)
  (Hplan:check_rectangular_access_plan (launch_index_width (settings_limits (collective_settings launch))) parameters ids prefix setup body=Some plan)
  (Hcapacity:rectangular_index_capacity_check (launch_index_width (settings_limits (collective_settings launch))) facts (nested_row_upper ids) plan=true)
  (Hcheck:rectangular_independence_check schema plan=true)
  (Hprefix:forallb pure_prefix_instruction prefix=true) (Hrs:0<row_stride) (Hcs:0<column_stride)
  (Hrange:forall context,check_bound_launch_context (settings_limits (collective_settings launch)) (settings_shape (collective_settings launch)) context=Returned tt ->
    0<=row_owner context<row_stride /\ 0<=column_owner context<column_stride)
  (Hinjective:forall first second,check_bound_launch_context (settings_limits (collective_settings launch)) (settings_shape (collective_settings launch)) first=Returned tt ->
    check_bound_launch_context (settings_limits (collective_settings launch)) (settings_shape (collective_settings launch)) second=Returned tt ->
    row_owner first=row_owner second -> column_owner first=column_owner second -> physical_access_context first=physical_access_context second)
  (Hvalid:collective_valid launch)
  (Hadmitted:contextual_collective_admitted scope (listed_memory entries) launch)
  (Howned:forall state,reachable_collective launch state ->
    nested_collective_owned P parameters values ids prefix initial setup body row_owner row_stride column_owner column_stride state)
  (Hindices:forall state,reachable_collective launch state -> nested_collective_indices P ids prefix initial setup body state)
    : operational_source_certificate launch.
Proof.
  refine {|source_positive:=contextual_collective_positive _ _ _ Hadmitted;source_valid:=Hvalid|}.
  - intros state Hr;eapply contextual_collective_local_safety;eapply contextual_collective_reachable;eassumption.
  - intros state Hr;eapply contextual_collective_uniform;eapply contextual_collective_reachable;eassumption.
  - intros state Hr.
    pose proof (reachable_collective_settings _ _ Hr) as Es.
    eapply nested_collective_frontier with (facts:=facts) (plan:=plan) (P:=P);
      [rewrite Es;exact Hi|rewrite Es;exact Ederive|rewrite Es;exact Hplan|rewrite Es;exact Hcapacity|exact Hcheck|exact Hprefix|
        exact Hrs|exact Hcs|rewrite Es;exact Hrange|rewrite Es;exact Hinjective| | |apply Howned;exact Hr|apply Hindices;exact Hr].
    + apply initialized_extension_headers;exact (proj1 (contextual_collective_reachable _ _ _ _ Hadmitted Hr)).
    + eapply reachable_collective_valid;eassumption.
Defined.


(** Events from different participants remain independent across reachable
    states. Events from one participant have the existing program-order edge. *)
Definition nested_collective_phase_order P scope parameters schema values entries facts ids prefix initial setup body plan
    row_owner row_stride column_owner column_stride launch
  (Hi:input_contract_valid (launch_index_width (settings_limits (collective_settings launch))) (settings_memory (collective_settings launch))
    (map snd parameters) schema values entries)
  (Ederive:derive_parameter_facts (launch_index_width (settings_limits (collective_settings launch))) (settings_memory (collective_settings launch))
    schema 0 parameters=Some facts)
  (Hplan:check_rectangular_access_plan (launch_index_width (settings_limits (collective_settings launch))) parameters ids prefix setup body=Some plan)
  (Hcapacity:rectangular_index_capacity_check (launch_index_width (settings_limits (collective_settings launch))) facts (nested_row_upper ids) plan=true)
  (Hcheck:rectangular_independence_check schema plan=true)
  (Hprefix:forallb pure_prefix_instruction prefix=true) (Hrs:0<row_stride) (Hcs:0<column_stride)
  (Hrange:forall context,check_bound_launch_context (settings_limits (collective_settings launch)) (settings_shape (collective_settings launch)) context=Returned tt ->
    0<=row_owner context<row_stride /\ 0<=column_owner context<column_stride)
  (Hinjective:forall first second,check_bound_launch_context (settings_limits (collective_settings launch)) (settings_shape (collective_settings launch)) first=Returned tt ->
    check_bound_launch_context (settings_limits (collective_settings launch)) (settings_shape (collective_settings launch)) second=Returned tt ->
    row_owner first=row_owner second -> column_owner first=column_owner second -> physical_access_context first=physical_access_context second)
  (Hvalid:collective_valid launch)
  (Hadmitted:contextual_collective_admitted scope (listed_memory entries) launch)
  (Howned:forall state,reachable_collective launch state ->
    nested_collective_owned P parameters values ids prefix initial setup body row_owner row_stride column_owner column_stride state)
  (Hindices:forall state,reachable_collective launch state -> nested_collective_indices P ids prefix initial setup body state)
    : forall schedule final events,run_trace schedule launch=Returned (final,events) -> phase_ordered_trace events.
Proof.
  intros schedule final events E i j a b Hlt Ea Eb Hconflict.
  destruct (run_trace_memory_origin _ _ _ _ _ _ (ReachInitial launch) E (nth_error_In _ _ Ea))
    as [sa [ia [ta [Hra [Eta Eaa]]]]].
  destruct (run_trace_memory_origin _ _ _ _ _ _ (ReachInitial launch) E (nth_error_In _ _ Eb))
    as [sb [ib [tb [Hrb [Etb Eab]]]]].
  destruct (owner_eqb (event_owner a) (event_owner b)) eqn:Eowners.
  - apply owner_eqb_spec in Eowners;eapply ProgramOrder;eassumption.
  - assert (Hta:nested_participant_owned P (collective_settings sa) parameters values ids prefix initial setup body
      row_owner row_stride column_owner column_stride ta).
    { apply (proj1 (Forall_forall _ _) (Howned sa Hra));eapply nth_error_In;exact Eta. }
    assert (Htb:nested_participant_owned P (collective_settings sb) parameters values ids prefix initial setup body
      row_owner row_stride column_owner column_stride tb).
    { apply (proj1 (Forall_forall _ _) (Howned sb Hrb));eapply nth_error_In;exact Etb. }
    assert (Htia:participant_control_invariant P (nested_index_invariant ids prefix initial setup body) (collective_settings sa) ta).
    { apply (proj1 (Forall_forall _ _) (Hindices sa Hra));eapply nth_error_In;exact Eta. }
    assert (Htib:participant_control_invariant P (nested_index_invariant ids prefix initial setup body) (collective_settings sb) tb).
    { apply (proj1 (Forall_forall _ _) (Hindices sb Hrb));eapply nth_error_In;exact Etb. }
    pose proof (reachable_collective_settings _ _ Hra) as Esa;pose proof (reachable_collective_settings _ _ Hrb) as Esb.
    rewrite Esa in Hta,Htia,Eaa;rewrite Esb in Htb,Htib,Eab.
    destruct Hta as [ca [ka [Eta_single [Hca [Hviews_a Hcontrol_a]]]]].
    destruct Htb as [cb [kb [Etb_single [Hcb [Hviews_b Hcontrol_b]]]]].
    destruct Htia as [cia [kia [Eta_indices [Hcia [Hviews_ia Hcontrol_ia]]]]].
    destruct Htib as [cib [kib [Etb_indices [Hcib [Hviews_ib Hcontrol_ib]]]]].
    rewrite Eta_single in Eta_indices;inversion Eta_indices;subst cia kia.
    rewrite Etb_single in Etb_indices;inversion Etb_indices;subst cib kib.
    unfold nested_index_invariant in Hcontrol_ia,Hcontrol_ib.
    rewrite Eta_single in Eaa;rewrite Etb_single in Eab.
    cbn [collective_access single_thread collective_thread thread_context thread_state] in Eaa,Eab.
    pose proof (proj2 (thread_access_valid _ _ _ _ _ _ Eaa)) as Eoa.
    pose proof (proj2 (thread_access_valid _ _ _ _ _ _ Eab)) as Eob.
    cbn [execution_access_context] in Eoa,Eob.
    assert (Hcoordinates:row_owner ca<>row_owner cb \/ column_owner ca<>column_owner cb).
    { destruct (Z.eq_dec (row_owner ca) (row_owner cb));[|auto].
      destruct (Z.eq_dec (column_owner ca) (column_owner cb));[|auto].
      assert (Ephysical:physical_access_context ca=physical_access_context cb) by (apply Hinjective;assumption).
      assert (Eevent:event_owner a=event_owner b) by (rewrite Eoa,Eob;exact Ephysical).
      rewrite (proj2 (owner_eqb_spec _ _) Eevent) in Eowners;discriminate. }
    destruct (Hrange ca Hca) as [Hrowa Hcola];destruct (Hrange cb Hcb) as [Hrowb Hcolb].
    exfalso;apply (rectangular_actual_accesses_nonconflicting
      (launch_index_width (settings_limits (collective_settings launch))) (settings_memory (collective_settings launch))
      parameters schema values entries ids prefix initial setup body plan
      (PhysicalContext (settings_limits (collective_settings launch)) ca)
      (PhysicalContext (settings_limits (collective_settings launch)) cb)
      (row_owner ca) (column_owner ca) (row_owner cb) (column_owner cb) row_stride column_stride ka kb
      (collective_memory sa) (collective_memory sb) a b Hi Hplan Hcheck Hprefix Hrowa Hrowb Hcola Hcolb Hrs Hcs Hcoordinates
      Hcontrol_a Hcontrol_ia
      ltac:(eapply nested_access_capacity_from_caller;[exact Hi|exact Ederive|exact Hplan|exact Hcapacity|exact Hcontrol_a|exact Hcontrol_ia])
      Hcontrol_b Hcontrol_ib
      ltac:(eapply nested_access_capacity_from_caller;[exact Hi|exact Ederive|exact Hplan|exact Hcapacity|exact Hcontrol_b|exact Hcontrol_ib])
      (initialized_extension_headers _ _ (proj1 (contextual_collective_reachable _ _ _ _ Hadmitted Hra)))
      (initialized_extension_headers _ _ (proj1 (contextual_collective_reachable _ _ _ _ Hadmitted Hrb))) Eaa Eab);exact Hconflict.
Qed.
Definition nested_collective_phase_certificate P scope parameters schema values entries facts ids prefix initial setup body plan
    row_owner row_stride column_owner column_stride launch
  (Hi:input_contract_valid (launch_index_width (settings_limits (collective_settings launch))) (settings_memory (collective_settings launch))
    (map snd parameters) schema values entries)
  (Ederive:derive_parameter_facts (launch_index_width (settings_limits (collective_settings launch))) (settings_memory (collective_settings launch))
    schema 0 parameters=Some facts)
  (Hplan:check_rectangular_access_plan (launch_index_width (settings_limits (collective_settings launch))) parameters ids prefix setup body=Some plan)
  (Hcapacity:rectangular_index_capacity_check (launch_index_width (settings_limits (collective_settings launch))) facts (nested_row_upper ids) plan=true)
  (Hcheck:rectangular_independence_check schema plan=true)
  (Hprefix:forallb pure_prefix_instruction prefix=true) (Hrs:0<row_stride) (Hcs:0<column_stride)
  (Hrange:forall context,check_bound_launch_context (settings_limits (collective_settings launch)) (settings_shape (collective_settings launch)) context=Returned tt ->
    0<=row_owner context<row_stride /\ 0<=column_owner context<column_stride)
  (Hinjective:forall first second,check_bound_launch_context (settings_limits (collective_settings launch)) (settings_shape (collective_settings launch)) first=Returned tt ->
    check_bound_launch_context (settings_limits (collective_settings launch)) (settings_shape (collective_settings launch)) second=Returned tt ->
    row_owner first=row_owner second -> column_owner first=column_owner second -> physical_access_context first=physical_access_context second)
  (Hvalid:collective_valid launch)
  (Hadmitted:contextual_collective_admitted scope (listed_memory entries) launch)
  (Howned:forall state,reachable_collective launch state ->
    nested_collective_owned P parameters values ids prefix initial setup body row_owner row_stride column_owner column_stride state)
  (Hindices:forall state,reachable_collective launch state -> nested_collective_indices P ids prefix initial setup body state)
    : phase_source_certificate launch.
Proof.
  refine {|phase_operational:=nested_collective_operational_certificate P scope parameters schema values entries facts ids prefix initial setup body plan
    row_owner row_stride column_owner column_stride launch Hi Ederive Hplan Hcapacity Hcheck Hprefix Hrs Hcs Hrange Hinjective
    Hvalid Hadmitted Howned Hindices|}.
  - intros state Hr;eapply contextual_collective_layouts;eapply contextual_collective_reachable;eassumption.
  - exact (nested_collective_phase_order P scope parameters schema values entries facts ids prefix initial setup body plan
      row_owner row_stride column_owner column_stride launch Hi Ederive Hplan Hcapacity Hcheck Hprefix Hrs Hcs Hrange Hinjective
      Hvalid Hadmitted Howned Hindices).
Defined.
