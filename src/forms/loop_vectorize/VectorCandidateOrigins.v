(** * Group and tail events retain disjoint source element ownership.
    Distinct physical owners cannot access the same original element.
    Checked source footprints then establish actual event independence. *)
From Stdlib Require Import Lists.List ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Spec.machine Require Import ByteMemory FiniteMemory LaunchContext ThreadStep Interleaving Barrier AccessEvents Trace AddressBinding Ordering.
From Kcert.Analyses Require Import base.AnalysisInterface affine.GridStride affine.GroupedGridStride execution.IterationFootprints execution.IterationControl execution.IterationIndependence.
Import ListNotations.
Open Scope Z_scope.

Definition vector_element_owned width stride owner groups index : Prop :=
  (exists round lane,0<=round /\ 0<=lane<Z.of_nat width /\ owner+round*stride<groups /\
    index=Z.of_nat width*(owner+round*stride)+lane) \/
  (exists round,0<=round /\ index=Z.of_nat width*groups+owner+round*stride).

Theorem vector_element_owner_unique : forall width stride groups first second index,
  (0<width)%nat -> 0<stride -> 0<=groups -> 0<=first<stride -> 0<=second<stride ->
  vector_element_owned width stride first groups index -> vector_element_owned width stride second groups index -> first=second.
Proof.
  intros width stride groups first second index Hwidth Hstride Hgroups Hfirst Hsecond Howned Hother.
  destruct Howned as [[r [a [Hr [Ha [Hactive Ei]]]]]|[r [Hr Ei]]];
    destruct Hother as [[s [b [Hs [Hb [Hother Ej]]]]]|[s [Hs Ej]]].
  - destruct (group_lane_unique (Z.of_nat width) (first+r*stride) a (second+s*stride) b ltac:(lia) Ha Hb
      ltac:(unfold group_lane_index,group_base;congruence))
      as [Egroup Elane].
    destruct (grid_stride_iteration_unique stride first r second s (first+r*stride) Hstride)
      as [Eowner Eround];[unfold grid_stride_iteration;auto|unfold grid_stride_iteration;repeat split;try lia|exact Eowner].
  - nia.
  - nia.
  - assert (Eiteration:first+r*stride=second+s*stride) by lia.
    destruct (grid_stride_iteration_unique stride first r second s (first+r*stride) Hstride)
      as [Eowner Eround];[unfold grid_stride_iteration;auto|unfold grid_stride_iteration;repeat split;try lia|exact Eowner].
Qed.

Theorem vector_element_distinct_owners : forall width stride groups first second i j,
  (0<width)%nat -> 0<stride -> 0<=groups -> 0<=first<stride -> 0<=second<stride -> first<>second ->
  vector_element_owned width stride first groups i -> vector_element_owned width stride second groups j -> i<>j.
Proof. intros;intros E;subst j;apply H4;eapply vector_element_owner_unique;eassumption. Qed.

Theorem vector_element_group_bounds : forall width stride owner groups index,
  0<stride -> 0<=owner<stride -> 0<=groups -> vector_element_owned width stride owner groups index ->
  0<=index /\ (index<Z.of_nat width*groups \/ Z.of_nat width*groups<=index).
Proof.
  intros width stride owner groups index Hstride Howner Hgroups H;
    destruct H as [[round [lane [Hround [Hlane [Hactive E]]]]]|[round [Hround E]]];split;nia.
Qed.

Definition vector_candidate_access_origin width settings parameters values induction body owner stride groups thread memory event :=
  exists context index instruction following env continuation,
    thread_context (collective_thread thread)=context /\
    check_bound_launch_context (settings_limits settings) (settings_shape settings) context=Returned tt /\
    vector_element_owned width stride (owner context) groups index /\
    iteration_instruction_in instruction body /\ iteration_environment parameters values induction index env /\
    thread_access (launch_index_width (settings_limits settings)) (settings_memory settings)
      (PhysicalContext (settings_limits settings) context)
      (ThreadRunning YieldExit [] (RegionDo instruction following) env continuation) memory=Returned (Some event).

Theorem vector_candidate_events_nonconflicting : forall width settings parameters schema values entries lower upper step induction body
    owner stride groups first second first_memory second_memory a b,
  (0<width)%nat ->
  input_contract_valid (launch_index_width (settings_limits settings)) (settings_memory settings)
    (map snd parameters) schema values entries ->
  iteration_independence_check {|iteration_parameters:=parameters;iteration_schema:=schema;
    iteration_instruction:=ForInstruction lower upper step induction [] [] [] [] body|} tt tt=WitnessProved ->
  0<stride -> 0<=groups ->
  (forall context,check_bound_launch_context (settings_limits settings) (settings_shape settings) context=Returned tt ->
    0<=owner context<stride) ->
  (forall first second,check_bound_launch_context (settings_limits settings) (settings_shape settings) first=Returned tt ->
    check_bound_launch_context (settings_limits settings) (settings_shape settings) second=Returned tt ->
    owner first=owner second -> physical_access_context first=physical_access_context second) ->
  vector_candidate_access_origin width settings parameters values induction body owner stride groups first first_memory a ->
  vector_candidate_access_origin width settings parameters values induction body owner stride groups second second_memory b ->
  memory_headers_equal (listed_memory entries) first_memory -> memory_headers_equal (listed_memory entries) second_memory ->
  event_owner a<>event_owner b -> ~byte_conflict a b.
Proof.
  intros width settings parameters schema values entries lower upper step induction body owner stride groups first second first_memory second_memory
    a b Hwidth Hinput Hindependent Hstride Hgroups Hrange Hinjective
    [ca [i [ia [fa [ea [ka [Eca [Hca [Hoa [Hia [Hea Ea]]]]]]]]]]]
    [cb [j [ib [fb [eb [kb [Ecb [Hcb [Hob [Hib [Heb Eb]]]]]]]]]]] Hma Hmb Howners.
  assert (Eoa:event_owner a=physical_access_context ca) by (exact (proj2 (thread_access_valid _ _ _ _ _ _ Ea))).
  assert (Eob:event_owner b=physical_access_context cb) by (exact (proj2 (thread_access_valid _ _ _ _ _ _ Eb))).
  assert (Hdifferent:owner ca<>owner cb).
  { intros E;apply Howners;rewrite Eoa,Eob;apply Hinjective;assumption. }
  assert (Hindices:i<>j) by (eapply vector_element_distinct_owners;
    [exact Hwidth|exact Hstride|exact Hgroups|apply Hrange;exact Hca|apply Hrange;exact Hcb|exact Hdifferent|exact Hoa|exact Hob]).
  eapply checked_loop_iteration_accesses_nonconflicting;
    [exact Hindependent|exact Hinput|exact Hindices|exact Hia|exact Hib|exact Hea|exact Heb|exact Ea|exact Eb|exact Hma|exact Hmb].
Qed.
