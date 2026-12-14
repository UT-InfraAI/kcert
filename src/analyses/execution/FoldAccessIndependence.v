(** * Independence for output iterations with readonly serial folds.
    Caller separation covers every read/write pair. Derived output slots
    separate writes from different mapped owners. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory FiniteMemory LaunchContext ThreadStep AccessEvents Trace Ordering MemoryTotality AddressBinding.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import memory.RankOneAccess base.InputFacts execution.IterationFootprints execution.IterationIndependence execution.IterationControl prefix.PurePrefix readonly.ReadonlySetup admission.ArgumentAdmission memory.IndexProvenance affine.AffineAccessFootprints mapping.RectangularAccessPlan mapping.RectangularOwnership mapping.NestedOwnership mapping.NestedIndexOwnership execution.StructuredControlFrame execution.StructuredFootprints mapping.OutputFoldAccess execution.FoldControlOwnership execution.FoldIndexOwnership execution.FoldAccessEvents.
Import ListNotations.
Open Scope Z_scope.

Definition fold_caller_pair_check schema first second := match iteration_mode first,iteration_mode second with
  | WriteAccess,WriteAccess=>true
  | _,_=>caller_pair_check schema first second end.
Definition fold_caller_pairs_check schema footprints := forallb (fun first=>forallb (fold_caller_pair_check schema first) footprints) footprints.
Definition fold_write_pairs_check schema writes := iteration_footprints_check schema (map affine_access_slot writes).
Lemma caller_event_mode : forall values footprint event,
  caller_event_matches values footprint event -> event_mode event=iteration_mode footprint.
Proof. intros values footprint event [view [Hview [Hallocation [Hmode Hwidth]]]];exact Hmode. Qed.
Theorem fold_caller_pairs_sound : forall iw cfg signature schema values entries footprints first second a b,
  input_contract_valid iw cfg signature schema values entries -> fold_caller_pairs_check schema footprints=true ->
  In first footprints -> In second footprints -> caller_event_matches values first a -> caller_event_matches values second b ->
  (event_mode a=ReadAccess \/ event_mode b=ReadAccess) ->
  event_within_memory (listed_memory entries) a -> event_within_memory (listed_memory entries) b -> ~byte_conflict a b.
Proof.
  intros iw cfg signature schema values entries footprints first second a b Hi Hcheck Hfirst Hsecond Ha Hb Hread Hma Hmb.
  unfold fold_caller_pairs_check in Hcheck;apply forallb_forall with (x:=first) in Hcheck;[|exact Hfirst].
  apply forallb_forall with (x:=second) in Hcheck;[|exact Hsecond].
  pose proof (caller_event_mode _ _ _ Ha) as Efirst;pose proof (caller_event_mode _ _ _ Hb) as Esecond.
  unfold fold_caller_pair_check in Hcheck;destruct (iteration_mode first) eqn:Hmodefirst;destruct (iteration_mode second) eqn:Hmodesecond.
  4:{ destruct Hread;congruence. }
  all:eapply caller_pair_check_sound;eassumption.
Qed.

Theorem output_fold_actual_accesses_nonconflicting : forall iw cfg parameters schema values entries facts ids prefix initial setup body
    pitch_plan writes root footprints first_context second_context ro co other_ro other_co rs cs
    first_control second_control first_memory second_memory a b,
  input_contract_valid iw cfg (map snd parameters) schema values entries ->
  derive_parameter_facts iw cfg schema 0 parameters=Some facts ->
  check_rectangular_access_plan iw parameters ids prefix setup (RegionEnd YieldExit [])=Some pitch_plan ->
  rectangular_index_capacity_check iw facts (nested_row_upper ids) pitch_plan=true ->
  check_output_fold_writes parameters (nested_column_seed ids prefix setup) (rectangular_plan_pitch pitch_plan) body=Some writes ->
  caller_region_footprints parameters root=Some footprints -> fold_caller_pairs_check schema footprints=true -> fold_write_pairs_check schema writes=true ->
  forallb pure_prefix_instruction prefix=true -> forallb readonly_setup_instructionb setup=true ->
  0<=ro<rs -> 0<=other_ro<rs -> 0<=co<cs -> 0<=other_co<cs -> 0<rs -> 0<cs -> (ro<>other_ro \/ co<>other_co) ->
  nested_fold_owned iw first_context parameters values ids prefix initial setup body ro rs co cs first_control ->
  nested_fold_indices iw first_context ids prefix initial setup body first_control ->
  structured_control_frame root (parameter_environment parameters values) first_control ->
  nested_fold_owned iw second_context parameters values ids prefix initial setup body other_ro rs other_co cs second_control ->
  nested_fold_indices iw second_context ids prefix initial setup body second_control ->
  structured_control_frame root (parameter_environment parameters values) second_control ->
  memory_headers_equal (listed_memory entries) first_memory -> memory_headers_equal (listed_memory entries) second_memory ->
  thread_access iw cfg first_context first_control first_memory=Returned (Some a) ->
  thread_access iw cfg second_context second_control second_memory=Returned (Some b) -> ~byte_conflict a b.
Proof.
  intros iw cfg parameters schema values entries facts ids prefix initial setup body pitch_plan writes root footprints first_context second_context
    ro co other_ro other_co rs cs first_control second_control first_memory second_memory a b
    Hi Ederive Hplan Hcapacity Hwrites Hquery Hreadpairs Hwritepairs Hprefix Hsetup Hro Hotherro Hco Hotherco Hrs Hcs Howners
    Hfirst Hfirstindices Hfirstframe Hsecond Hsecondindices Hsecondframe Hfirstheaders Hsecondheaders Efirst Esecond.
  pose proof (iteration_access_within_caller iw cfg _ first_memory first_context first_control a Hfirstheaders Efirst) as Hfirstwithin.
  pose proof (iteration_access_within_caller iw cfg _ second_memory second_context second_control b Hsecondheaders Esecond) as Hsecondwithin.
  destruct (event_mode a) eqn:Hmodea;destruct (event_mode b) eqn:Hmodeb.
  1,2,3:destruct (structured_control_caller_event _ _ _ _ _ _ _ _ _ _ _ _ Hi Hquery Hfirstframe Efirst) as [first [Hfirstfoot Hfirstmatch]];
    destruct (structured_control_caller_event _ _ _ _ _ _ _ _ _ _ _ _ Hi Hquery Hsecondframe Esecond) as [second [Hsecondfoot Hsecondmatch]];
    eapply fold_caller_pairs_sound;[exact Hi|exact Hreadpairs|exact Hfirstfoot|exact Hsecondfoot|exact Hfirstmatch|exact Hsecondmatch|auto|exact Hfirstwithin|exact Hsecondwithin].
  destruct (output_fold_actual_write_event iw cfg first_context parameters schema values entries facts ids prefix initial setup body
    ro rs co cs first_control first_memory a pitch_plan writes Hi Ederive Hplan Hcapacity Hwrites Hprefix Hsetup
    (proj1 Hro) Hrs (proj1 Hco) Hcs Hfirst Hfirstindices Hmodea Efirst)
    as [rr [cr [first [Hrr [Hcr [Hcol [Hfirstfoot Hfirstmatch]]]]]]].
  destruct (output_fold_actual_write_event iw cfg second_context parameters schema values entries facts ids prefix initial setup body
    other_ro rs other_co cs second_control second_memory b pitch_plan writes Hi Ederive Hplan Hcapacity Hwrites Hprefix Hsetup
    (proj1 Hotherro) Hrs (proj1 Hotherco) Hcs Hsecond Hsecondindices Hmodeb Esecond)
    as [other_rr [other_cr [second [Hother_rr [Hother_cr [Hothercol [Hsecondfoot Hsecondmatch]]]]]]].
  destruct (checked_output_fold_writes _ _ _ _ _ Hwrites) as [Hpitch [Ewrites Hexpressions]].
  rewrite (Hexpressions first Hfirstfoot),row_major_affine_value in Hfirstmatch.
  rewrite (Hexpressions second Hsecondfoot),row_major_affine_value in Hsecondmatch.
  pose proof (iteration_footprints_check_sound parameters schema _ Hwritepairs) as Hsound.
  eapply Hsound;[exact Hi|apply in_map;exact Hfirstfoot|apply in_map;exact Hsecondfoot| |exact Hfirstmatch|exact Hsecondmatch|
    exact Hfirstwithin|exact Hsecondwithin].
  eapply rectangular_slots_of_distinct_owners;eassumption.
Qed.
