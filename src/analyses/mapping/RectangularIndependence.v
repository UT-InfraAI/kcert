(** * Checked independence between row setup and element accesses.
    Row setup can read an input used by each column. These reads can overlap
    other reads. A pair that contains a write requires caller separation;
    different iteration coordinates alone do not separate a row from an element. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory FiniteMemory LaunchContext ThreadStep AccessEvents Trace Ordering MemoryTotality AddressBinding.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import execution.IterationFootprints execution.IterationIndependence affine.AffineAccessFootprints mapping.RectangularAccessPlan base.InputFacts memory.RankOneAccess admission.ArgumentAdmission execution.ParameterFactFrame publication.NestedCapacity prefix.PurePrefix execution.IterationControl mapping.NestedOwnership mapping.NestedIndexOwnership mapping.NestedAccessEvents mapping.RectangularOwnership.
Import ListNotations.
Open Scope Z_scope.

Definition iteration_separated_pair_check schema first second :=
  match iteration_mode first,iteration_mode second with
  | ReadAccess,ReadAccess=>true
  | _,_=>iteration_separation_check schema (iteration_argument first) (iteration_argument second)
  end.
Theorem iteration_separated_pair_check_sound : forall iw cfg signature schema values entries first second i j a b,
  input_contract_valid iw cfg signature schema values entries -> iteration_separated_pair_check schema first second=true ->
  iteration_event_matches values i first a -> iteration_event_matches values j second b ->
  event_within_memory (listed_memory entries) a -> event_within_memory (listed_memory entries) b -> ~byte_conflict a b.
Proof.
  intros iw cfg signature schema values entries first second i j a b Hi Hcheck Ha Hb Hma Hmb.
  unfold iteration_separated_pair_check in Hcheck;destruct (iteration_mode first) eqn:Efirst;destruct (iteration_mode second) eqn:Esecond.
  1:{ eapply reads_do_not_conflict;[destruct Ha as [view [_ [_ [Hmode _]]]]|destruct Hb as [view [_ [_ [Hmode _]]]]];congruence. }
  all:apply iteration_separation_check_sound in Hcheck;destruct Hcheck as [Hsep|Hsep].
  all:destruct Ha as [va [Hva [Hida Hresta]]];destruct Hb as [vb [Hvb [Hidb Hrestb]]].
  all:try (eapply input_contract_events_do_not_conflict with (pair:=(iteration_argument first,iteration_argument second));
    [exact Hi|exact Hsep|exists va;auto|exists vb;auto|exact Hma|exact Hmb]).
  all:intros Hbad;apply (input_contract_events_do_not_conflict _ _ _ _ _ _
    (iteration_argument second,iteration_argument first) b a Hi Hsep
    (ex_intro _ vb (conj Hvb Hidb)) (ex_intro _ va (conj Hva Hida)) Hmb Hma);
    apply byte_conflict_symmetric;exact Hbad.
Qed.
Definition rectangular_row_element_pairs_check schema plan :=
  forallb (fun row=>forallb (fun element=>iteration_separated_pair_check schema (affine_access_slot row) (affine_access_slot element))
    (rectangular_plan_element_accesses plan)) (rectangular_plan_row_accesses plan).
Definition rectangular_independence_check schema plan :=
  iteration_footprints_check schema (map affine_access_slot (rectangular_plan_element_accesses plan)) &&
  rectangular_row_element_pairs_check schema plan.
Theorem rectangular_row_element_pairs_check_sound : forall iw cfg signature schema values entries plan first second i j a b,
  input_contract_valid iw cfg signature schema values entries -> rectangular_row_element_pairs_check schema plan=true ->
  In first (rectangular_plan_row_accesses plan) -> In second (rectangular_plan_element_accesses plan) ->
  iteration_event_matches values i (affine_access_slot first) a -> iteration_event_matches values j (affine_access_slot second) b ->
  event_within_memory (listed_memory entries) a -> event_within_memory (listed_memory entries) b -> ~byte_conflict a b.
Proof.
  intros iw cfg signature schema values entries plan first second i j a b Hi Hcheck Hfirst Hsecond Ha Hb Hma Hmb.
  unfold rectangular_row_element_pairs_check in Hcheck.
  apply forallb_forall with (x:=first) in Hcheck;[|exact Hfirst].
  apply forallb_forall with (x:=second) in Hcheck;[|exact Hsecond].
  eapply iteration_separated_pair_check_sound;eassumption.
Qed.


(** This theorem covers every actual access position in the two-level program:
    row/row, row/element, element/row, and element/element. *)
Theorem rectangular_actual_accesses_nonconflicting : forall iw cfg parameters schema values entries ids prefix initial setup body plan
    first_context second_context ro co other_ro other_co rs cs first_control second_control first_memory second_memory a b,
  input_contract_valid iw cfg (map snd parameters) schema values entries ->
  check_rectangular_access_plan iw parameters ids prefix setup body=Some plan -> rectangular_independence_check schema plan=true ->
  forallb pure_prefix_instruction prefix=true ->
  0<=ro<rs -> 0<=other_ro<rs -> 0<=co<cs -> 0<=other_co<cs -> 0<rs -> 0<cs -> (ro<>other_ro \/ co<>other_co) ->
  nested_control_owned iw first_context parameters values ids prefix initial setup body ro rs co cs first_control ->
  nested_index_owned iw first_context ids prefix initial setup body first_control -> nested_access_capacity iw plan first_control ->
  nested_control_owned iw second_context parameters values ids prefix initial setup body other_ro rs other_co cs second_control ->
  nested_index_owned iw second_context ids prefix initial setup body second_control -> nested_access_capacity iw plan second_control ->
  memory_headers_equal (listed_memory entries) first_memory -> memory_headers_equal (listed_memory entries) second_memory ->
  thread_access iw cfg first_context first_control first_memory=Returned (Some a) ->
  thread_access iw cfg second_context second_control second_memory=Returned (Some b) -> ~byte_conflict a b.
Proof.
  intros iw cfg parameters schema values entries ids prefix initial setup body plan first_context second_context ro co other_ro other_co rs cs
    first_control second_control first_memory second_memory a b Hi Hplan Hcheck Hprefix Hro Hotherro Hco Hotherco Hrs Hcs Howners
    Hfirst Hfirstindices Hfirstcapacity Hsecond Hsecondindices Hsecondcapacity Hfirstheaders Hsecondheaders Efirst Esecond.
  unfold rectangular_independence_check in Hcheck;apply Bool.andb_true_iff in Hcheck as [Helementpairs Hrowpairs].
  pose proof (rectangular_actual_event_origin iw cfg first_context parameters schema values entries ids prefix initial setup body ro rs co cs
    first_control first_memory a plan Hi Hplan Hprefix (proj1 Hro) Hrs (proj1 Hco) Hcs Hfirst Hfirstindices Hfirstcapacity Efirst) as Hfirstorigin.
  pose proof (rectangular_actual_event_origin iw cfg second_context parameters schema values entries ids prefix initial setup body other_ro rs other_co cs
    second_control second_memory b plan Hi Hplan Hprefix (proj1 Hotherro) Hrs (proj1 Hotherco) Hcs Hsecond Hsecondindices Hsecondcapacity Esecond)
    as Hsecondorigin.
  pose proof (iteration_access_within_caller iw cfg _ first_memory first_context first_control a Hfirstheaders Efirst) as Hfirstwithin.
  pose proof (iteration_access_within_caller iw cfg _ second_memory second_context second_control b Hsecondheaders Esecond) as Hsecondwithin.
  destruct Hfirstorigin as [rr first Hrr Hfirstfoot Hfirstmatch Hfirstread|rr cr first Hrr Hcr Hcolumn Hfirstfoot Hfirstmatch];
    destruct Hsecondorigin as [other_rr second Hother_rr Hsecondfoot Hsecondmatch Hsecondread|
      other_rr other_cr second Hother_rr Hother_cr Hother_column Hsecondfoot Hsecondmatch].
  - eapply reads_do_not_conflict;eassumption.
  - eapply rectangular_row_element_pairs_check_sound;eassumption.
  - intros Hbad;apply (rectangular_row_element_pairs_check_sound _ _ _ _ _ _ _ _ _ _ _ _ _ Hi Hrowpairs
      Hsecondfoot Hfirstfoot Hsecondmatch Hfirstmatch Hsecondwithin Hfirstwithin);apply byte_conflict_symmetric;exact Hbad.
  - pose proof (iteration_footprints_check_sound parameters schema _ Helementpairs) as Hsound.
    eapply Hsound;[exact Hi|apply in_map;exact Hfirstfoot|apply in_map;exact Hsecondfoot| |exact Hfirstmatch|exact Hsecondmatch|
      exact Hfirstwithin|exact Hsecondwithin].
    destruct (checked_rectangular_access_plan _ _ _ _ _ _ _ Hplan) as [Hpitch Hrest].
    eapply rectangular_slots_of_distinct_owners;try eassumption;lia.
Qed.


Theorem nested_access_capacity_from_caller : forall iw cfg context parameters schema values entries facts ids prefix initial setup body plan
    ro rs co cs control,
  input_contract_valid iw cfg (map snd parameters) schema values entries ->
  derive_parameter_facts iw cfg schema 0 parameters=Some facts ->
  check_rectangular_access_plan iw parameters ids prefix setup body=Some plan ->
  rectangular_index_capacity_check iw facts (nested_row_upper ids) plan=true ->
  nested_control_owned iw context parameters values ids prefix initial setup body ro rs co cs control ->
  nested_index_owned iw context ids prefix initial setup body control -> nested_access_capacity iw plan control.
Proof.
  intros iw cfg context parameters schema values entries facts ids prefix initial setup body plan ro rs co cs control
    Hi Ederive Hplan Hcapacity Howned Hindices.
  pose proof (nested_owned_outer_parameters iw context parameters values ids prefix initial setup body ro rs co cs _ Howned) as Hparameters.
  pose proof (nested_index_outer_cache iw context ids prefix initial setup body _ Hindices) as Hcache.
  destruct Howned;
    cbn [nested_access_capacity nested_outer_parameter_frame nested_outer_cache nested_outer_frame iteration_resume
      loop_parent loop_upper resume_environment] in *;try exact I.
  all:eapply rectangular_cached_outer_capacity with (cfg:=cfg) (ctx:=execution_access_context context)
    (base:=listed_memory entries) (facts:=facts) (env:=parent);
    [exact Hcapacity| |exact Hcache|].
  all:try (eapply caller_parameter_facts_frame;[exact Hi|exact Ederive|exact Hparameters]).
  all:destruct (checked_rectangular_access_plan _ _ _ _ _ _ _ Hplan) as [Hpitch Hrest];lia.
Qed.
