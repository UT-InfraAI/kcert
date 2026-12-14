(** * Collective ownership and actual-access independence.
    Residual admission and ownership are separate preserved invariants. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteMemory FiniteMemory MemoryTotality AddressBinding LaunchContext ThreadStep Interleaving Barrier
  FixedViews AccessEvents Trace Ordering OperationalCommutation BlockCommutation Progress CollectiveRank OperationalFork PhaseAdmission SingleThread.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import execution.IterationFootprints execution.IterationIndependence execution.IterationControl collective.IterationCollective prefix.PurePrefix affine.GridStride admission.MappedCollectiveAdmission base.LaunchInitialization memory.GroupedAccessPlan execution.GroupedAccessEvents collective.GroupedCollectiveOwnership admission.ArgumentAdmission execution.FoldAccessIndependence.
Import ListNotations.
Open Scope Z_scope.

Theorem grouped_owned_events_nonconflicting : forall settings parameters schema values entries facts prefix initial lower upper step induction body
    owner stride plan first second first_memory second_memory a b,
  input_contract_valid (launch_index_width (settings_limits settings)) (settings_memory settings)
    (map snd parameters) schema values entries ->
  derive_parameter_facts (launch_index_width (settings_limits settings)) (settings_memory settings) schema 0 parameters=Some facts ->
  forallb pure_prefix_instruction prefix=true -> check_grouped_access_plan parameters induction prefix body=Some plan ->
  grouped_capacity_check (launch_index_width (settings_limits settings)) facts upper plan=true ->
  grouped_independence_check schema plan=true -> 0<stride ->
  (forall context,check_bound_launch_context (settings_limits settings) (settings_shape settings) context=Returned tt ->
    0<=owner context<stride) ->
  (forall first second,check_bound_launch_context (settings_limits settings) (settings_shape settings) first=Returned tt ->
    check_bound_launch_context (settings_limits settings) (settings_shape settings) second=Returned tt ->
    owner first=owner second -> physical_access_context first=physical_access_context second) ->
  grouped_participant_owned settings parameters values prefix initial lower upper step induction body owner stride first ->
  grouped_participant_owned settings parameters values prefix initial lower upper step induction body owner stride second ->
  collective_access settings first first_memory=Returned (Some a) -> collective_access settings second second_memory=Returned (Some b) ->
  memory_headers_equal (listed_memory entries) first_memory -> memory_headers_equal (listed_memory entries) second_memory ->
  event_owner a<>event_owner b -> ~byte_conflict a b.
Proof.
  intros settings parameters schema values entries facts prefix initial lower upper step induction body owner stride plan first second
    first_memory second_memory a b Hi Ederive Hprefix Hplan Hcapacity Hindependent Hstride Hrange Hinjective Hfirst Hsecond Ea Eb Hma Hmb Howners.
  destruct (grouped_participant_access_origins settings parameters schema values entries facts prefix initial lower upper step induction body owner stride plan
    first first_memory a Hi Ederive Hprefix Hplan Hcapacity Hfirst Ea) as [ca [ra [Eca [Hca [Hra [Hcallera Hwritea]]]]]].
  destruct (grouped_participant_access_origins settings parameters schema values entries facts prefix initial lower upper step induction body owner stride plan
    second second_memory b Hi Ederive Hprefix Hplan Hcapacity Hsecond Eb) as [cb [rb [Ecb [Hcb [Hrb [Hcallerb Hwriteb]]]]]].
  assert (Eoa:event_owner a=physical_access_context ca).
  { pose proof (proj2 (thread_access_valid _ _ _ _ _ _ Ea)) as E;rewrite Eca in E;exact E. }
  assert (Eob:event_owner b=physical_access_context cb).
  { pose proof (proj2 (thread_access_valid _ _ _ _ _ _ Eb)) as E;rewrite Ecb in E;exact E. }
  assert (Howner:owner ca<>owner cb).
  { intros E;apply Howners;rewrite Eoa,Eob;apply Hinjective;assumption. }
  assert (Hindices:owner ca+ra*stride<>owner cb+rb*stride).
  { apply (grid_stride_distinct_owners stride (owner ca) ra (owner cb) rb (owner ca+ra*stride) (owner cb+rb*stride));[exact Hstride| | |exact Howner].
    - unfold grid_stride_iteration;split;[apply Hrange;exact Hca|];split;[exact Hra|reflexivity].
    - unfold grid_stride_iteration;split;[apply Hrange;exact Hcb|];split;[exact Hrb|reflexivity]. }
  pose proof (iteration_access_within_caller _ _ _ _ _ _ _ Hma Ea) as Hwithin_a.
  pose proof (iteration_access_within_caller _ _ _ _ _ _ _ Hmb Eb) as Hwithin_b.
  pose proof Hindependent as Hpairs;unfold grouped_independence_check in Hpairs;apply Bool.andb_true_iff in Hpairs as [Hreadpairs Hwritepairs].
  destruct (event_mode a) eqn:Hmodea;destruct (event_mode b) eqn:Hmodeb.
  1,2,3:destruct Hcallera as [fa [Hfa Ha]];destruct Hcallerb as [fb [Hfb Hb]];
    eapply fold_caller_pairs_sound;[exact Hi|exact Hreadpairs|exact Hfa|exact Hfb|exact Ha|exact Hb|auto|exact Hwithin_a|exact Hwithin_b].
  destruct (Hwritea eq_refl) as [fa [Hfa Ha]];destruct (Hwriteb eq_refl) as [fb [Hfb Hb]].
  eapply grouped_write_events_nonconflicting;[exact Hi|exact Hplan|exact Hindependent|exact Hfa|exact Hfb|exact Hindices|
    exact Ha|exact Hb|exact Hwithin_a|exact Hwithin_b].
Qed.

Theorem grouped_collective_frontier : forall parameters schema values entries facts prefix initial lower upper step induction body owner stride
    plan state,
  input_contract_valid (launch_index_width (settings_limits (collective_settings state))) (settings_memory (collective_settings state))
    (map snd parameters) schema values entries ->
  derive_parameter_facts (launch_index_width (settings_limits (collective_settings state)))
    (settings_memory (collective_settings state)) schema 0 parameters=Some facts ->
  forallb pure_prefix_instruction prefix=true -> check_grouped_access_plan parameters induction prefix body=Some plan ->
  grouped_capacity_check (launch_index_width (settings_limits (collective_settings state))) facts upper plan=true ->
  grouped_independence_check schema plan=true -> 0<stride ->
  (forall context,check_bound_launch_context (settings_limits (collective_settings state))
    (settings_shape (collective_settings state)) context=Returned tt -> 0<=owner context<stride) ->
  (forall first second,check_bound_launch_context (settings_limits (collective_settings state))
    (settings_shape (collective_settings state)) first=Returned tt ->
    check_bound_launch_context (settings_limits (collective_settings state)) (settings_shape (collective_settings state)) second=Returned tt ->
    owner first=owner second -> physical_access_context first=physical_access_context second) ->
  memory_headers_equal (listed_memory entries) (collective_memory state) -> collective_valid state ->
  grouped_collective_owned parameters values prefix initial lower upper step induction body owner stride state ->
  frontier_nonconflicting state.
Proof.
  intros parameters schema values entries facts prefix initial lower upper step induction body owner stride plan state
    Hi Ederive Hprefix Hplan Hcapacity Hindependent Hstride Hrange Hinjective Hmemory Hvalid Howned first second left right first_events second_events
    Hindices Efirst Esecond a b Ha Hb.
  destruct (traced_advance_memory_origin _ _ _ _ _ Efirst Ha) as [ta [Eta Eaa]].
  destruct (traced_advance_memory_origin _ _ _ _ _ Esecond Hb) as [tb [Etb Eab]].
  assert (Hta:grouped_participant_owned (collective_settings state) parameters values prefix initial lower upper step induction body owner stride ta).
  { apply (proj1 (Forall_forall _ _) Howned);eapply nth_error_In;exact Eta. }
  assert (Htb:grouped_participant_owned (collective_settings state) parameters values prefix initial lower upper step induction body owner stride tb).
  { apply (proj1 (Forall_forall _ _) Howned);eapply nth_error_In;exact Etb. }
  eapply grouped_owned_events_nonconflicting;[exact Hi|exact Ederive|exact Hprefix|exact Hplan|exact Hcapacity|exact Hindependent|exact Hstride|exact Hrange|
    exact Hinjective|exact Hta|exact Htb|exact Eaa|exact Eab|exact Hmemory|exact Hmemory|].
  pose proof (proj2 (thread_access_valid _ _ _ _ _ _ Eaa)) as Eoa.
  pose proof (proj2 (thread_access_valid _ _ _ _ _ _ Eab)) as Eob.
  rewrite Eoa,Eob;cbn [execution_access_context].
  eapply collective_distinct_nth_owners;[exact (proj2 (proj2 (proj2 (proj1 Hvalid))))|exact Eta|exact Etb|exact Hindices].
Qed.

Theorem grouped_collective_phase_order : forall parameters schema values entries facts prefix initial lower upper step induction body owner stride
    plan launch schedule final events,
  input_contract_valid (launch_index_width (settings_limits (collective_settings launch))) (settings_memory (collective_settings launch))
    (map snd parameters) schema values entries ->
  derive_parameter_facts (launch_index_width (settings_limits (collective_settings launch)))
    (settings_memory (collective_settings launch)) schema 0 parameters=Some facts ->
  forallb pure_prefix_instruction prefix=true -> check_grouped_access_plan parameters induction prefix body=Some plan ->
  grouped_capacity_check (launch_index_width (settings_limits (collective_settings launch))) facts upper plan=true ->
  grouped_independence_check schema plan=true -> 0<stride ->
  (forall context,check_bound_launch_context (settings_limits (collective_settings launch))
    (settings_shape (collective_settings launch)) context=Returned tt -> 0<=owner context<stride) ->
  (forall first second,check_bound_launch_context (settings_limits (collective_settings launch))
    (settings_shape (collective_settings launch)) first=Returned tt ->
    check_bound_launch_context (settings_limits (collective_settings launch)) (settings_shape (collective_settings launch)) second=Returned tt ->
    owner first=owner second -> physical_access_context first=physical_access_context second) ->
  (forall state,reachable_collective launch state -> memory_headers_equal (listed_memory entries) (collective_memory state) /\
    grouped_collective_owned parameters values prefix initial lower upper step induction body owner stride state) ->
  run_trace schedule launch=Returned (final,events) -> phase_ordered_trace events.
Proof.
  intros parameters schema values entries facts prefix initial lower upper step induction body owner stride plan launch schedule final events
    Hi Ederive Hprefix Hplan Hcapacity Hindependent Hstride Hrange Hinjective Hinvariant E i j a b Hlt Ea Eb Hconflict.
  destruct (run_trace_memory_origin _ _ _ _ _ _ (ReachInitial launch) E (nth_error_In _ _ Ea))
    as [sa [ia [ta [Hra [Eta Eaa]]]]].
  destruct (run_trace_memory_origin _ _ _ _ _ _ (ReachInitial launch) E (nth_error_In _ _ Eb))
    as [sb [ib [tb [Hrb [Etb Eab]]]]].
  destruct (Hinvariant sa Hra) as [Hma Hoa];destruct (Hinvariant sb Hrb) as [Hmb Hob].
  assert (Hta:grouped_participant_owned (collective_settings sa) parameters values prefix initial lower upper step induction body owner stride ta).
  { apply (proj1 (Forall_forall _ _) Hoa);eapply nth_error_In;exact Eta. }
  assert (Htb:grouped_participant_owned (collective_settings sb) parameters values prefix initial lower upper step induction body owner stride tb).
  { apply (proj1 (Forall_forall _ _) Hob);eapply nth_error_In;exact Etb. }
  pose proof (reachable_collective_settings _ _ Hra) as Esa;pose proof (reachable_collective_settings _ _ Hrb) as Esb.
  rewrite Esa in Hta,Eaa;rewrite Esb in Htb,Eab.
  destruct (owner_eqb (event_owner a) (event_owner b)) eqn:Eowners.
  - apply owner_eqb_spec in Eowners;eapply ProgramOrder;eassumption.
  - exfalso;apply (grouped_owned_events_nonconflicting (collective_settings launch) parameters schema values entries facts prefix initial
      lower upper step induction body owner stride plan ta tb (collective_memory sa) (collective_memory sb) a b
      Hi Ederive Hprefix Hplan Hcapacity Hindependent Hstride Hrange Hinjective Hta Htb Eaa Eab Hma Hmb);[|exact Hconflict].
    intros Eeq;apply owner_eqb_spec in Eeq;rewrite Eeq in Eowners;discriminate.
Qed.
