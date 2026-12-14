(** * Independence for output iterations with strided multi-element stores.
    Caller separation covers every read/write pair. The strided address
    decomposes into a unique owner, store slot and column, so writes from
    different mapped owners never overlap. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory FiniteMemory LaunchContext ThreadStep AccessEvents Trace Ordering MemoryTotality AddressBinding.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import memory.RankOneAccess base.InputFacts execution.IterationFootprints execution.IterationIndependence execution.IterationControl prefix.PurePrefix readonly.ReadonlySetup admission.ArgumentAdmission memory.IndexProvenance affine.AffineAccessFootprints mapping.RectangularAccessPlan mapping.RectangularOwnership mapping.NestedOwnership mapping.NestedIndexOwnership execution.StructuredControlFrame execution.StructuredFootprints mapping.OutputFoldAccess mapping.OutputFoldStridedAccess execution.FoldControlOwnership execution.FoldIndexOwnership execution.FoldAccessEvents execution.FoldStridedAccessEvents execution.FoldAccessIndependence mapping.OutputFoldEpilogue execution.FoldEpilogueEvents.
Import ListNotations.
Open Scope Z_scope.

Theorem output_fold_strided_accesses_nonconflicting : forall iw cfg parameters schema values entries facts ids prefix initial setup body
    pitch_plan stride writes root footprints first_context second_context ro co other_ro other_co rs cs
    first_control second_control first_memory second_memory a b,
  input_contract_valid iw cfg (map snd parameters) schema values entries ->
  derive_parameter_facts iw cfg schema 0 parameters=Some facts ->
  check_rectangular_access_plan iw parameters ids prefix setup (RegionEnd YieldExit [])=Some pitch_plan ->
  rectangular_index_capacity_check iw facts (nested_row_upper ids) (strided_output_capacity_plan pitch_plan stride)=true ->
  check_output_fold_strided_writes parameters (nested_column_seed ids prefix setup) (rectangular_plan_pitch pitch_plan) body=Some (stride,writes) ->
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
  intros iw cfg parameters schema values entries facts ids prefix initial setup body pitch_plan stride writes root footprints first_context second_context
    ro co other_ro other_co rs cs first_control second_control first_memory second_memory a b
    Hi Ederive Hplan Hcapacity Hwrites Hquery Hreadpairs Hwritepairs Hprefix Hsetup Hro Hotherro Hco Hotherco Hrs Hcs Howners
    Hfirst Hfirstindices Hfirstframe Hsecond Hsecondindices Hsecondframe Hfirstheaders Hsecondheaders Efirst Esecond.
  pose proof (iteration_access_within_caller iw cfg _ first_memory first_context first_control a Hfirstheaders Efirst) as Hfirstwithin.
  pose proof (iteration_access_within_caller iw cfg _ second_memory second_context second_control b Hsecondheaders Esecond) as Hsecondwithin.
  destruct (event_mode a) eqn:Hmodea;destruct (event_mode b) eqn:Hmodeb.
  1,2,3:destruct (structured_control_caller_event _ _ _ _ _ _ _ _ _ _ _ _ Hi Hquery Hfirstframe Efirst) as [first [Hfirstfoot Hfirstmatch]];
    destruct (structured_control_caller_event _ _ _ _ _ _ _ _ _ _ _ _ Hi Hquery Hsecondframe Esecond) as [second [Hsecondfoot Hsecondmatch]];
    eapply fold_caller_pairs_sound;[exact Hi|exact Hreadpairs|exact Hfirstfoot|exact Hsecondfoot|exact Hfirstmatch|exact Hsecondmatch|auto|exact Hfirstwithin|exact Hsecondwithin].
  destruct (output_fold_strided_actual_write_event iw cfg first_context parameters schema values entries facts ids prefix initial setup body
    ro rs co cs first_control first_memory a pitch_plan stride writes Hi Ederive Hplan Hcapacity Hwrites Hprefix Hsetup
    (proj1 Hro) Hrs (proj1 Hco) Hcs Hfirst Hfirstindices Hmodea Efirst)
    as [rr [cr [first [Hrr [Hcr [Hcol [Hfirstfoot Hfirstmatch]]]]]]].
  destruct (output_fold_strided_actual_write_event iw cfg second_context parameters schema values entries facts ids prefix initial setup body
    other_ro rs other_co cs second_control second_memory b pitch_plan stride writes Hi Ederive Hplan Hcapacity Hwrites Hprefix Hsetup
    (proj1 Hotherro) Hrs (proj1 Hotherco) Hcs Hsecond Hsecondindices Hmodeb Esecond)
    as [other_rr [other_cr [second [Hother_rr [Hother_cr [Hothercol [Hsecondfoot Hsecondmatch]]]]]]].
  destruct (checked_output_fold_strided_writes _ _ _ _ _ _ Hwrites) as [Hpitch [Hstride [Ewrites Hexpressions]]].
  destruct (Hexpressions first Hfirstfoot) as [first_slot [Hfirstslot Efirstexpression]].
  destruct (Hexpressions second Hsecondfoot) as [second_slot [Hsecondslot Esecondexpression]].
  rewrite Efirstexpression,strided_output_affine_value in Hfirstmatch.
  rewrite Esecondexpression,strided_output_affine_value in Hsecondmatch.
  pose proof (iteration_footprints_check_sound parameters schema _ Hwritepairs) as Hsound.
  eapply Hsound;[exact Hi|apply in_map;exact Hfirstfoot|apply in_map;exact Hsecondfoot| |exact Hfirstmatch|exact Hsecondmatch|
    exact Hfirstwithin|exact Hsecondwithin].
  intros E;destruct (strided_output_index_injective _ _ _ _ _ _ _ _ Hpitch Hstride Hcol Hothercol Hfirstslot Hsecondslot E) as [Er Ec].
  destruct (rectangular_owner_coordinates_injective rs cs ro rr co cr other_ro other_rr other_co other_cr Hrs Hcs Hro Hotherro Hco Hotherco Er Ec)
    as [Erow Ecolumn].
  destruct Howners;contradiction.
Qed.

(** Across distinct arguments the caller still supplies the separation clause.
    Between views of the same argument a write may pair with an indexed
    epilogue read, whose address is checked separately. *)
Definition fold_owned_caller_pair schema writes first second :=
  (Nat.eqb (iteration_argument first) (iteration_argument second) &&
    fold_output_argument writes (iteration_argument first)) ||
  fold_caller_pair_check schema first second.

Definition fold_access_pairs_check parameters schema setup facts body writes footprints :=
  if fold_caller_pairs_check schema footprints then fold_write_pairs_check schema writes
  else
    fold_no_output_reads parameters writes setup &&
    forallb (fun first=>forallb (fold_owned_caller_pair schema writes first) footprints) footprints &&
    match fold_epilogue_reads parameters writes footprints facts body with
    | Some reads=>fold_write_pairs_check schema (writes++reads)
    | None=>false
    end.

Lemma fold_access_pairs_refuses_setup_reads : forall parameters schema setup facts body writes footprints,
  fold_caller_pairs_check schema footprints=false ->
  fold_no_output_reads parameters writes setup=false ->
  fold_access_pairs_check parameters schema setup facts body writes footprints=false.
Proof. intros;unfold fold_access_pairs_check;rewrite H,H0;reflexivity. Qed.

Lemma fold_access_pairs_refuses_unseparated_arguments : forall schema writes first second,
  iteration_argument first<>iteration_argument second ->
  fold_caller_pair_check schema first second=false ->
  fold_owned_caller_pair schema writes first second=false.
Proof.
  intros;unfold fold_owned_caller_pair;apply Nat.eqb_neq in H;rewrite H,H0;reflexivity.
Qed.

Lemma fold_other_caller_pair : forall schema writes footprints first second,
  forallb (fun first=>forallb (fold_owned_caller_pair schema writes first) footprints) footprints=true ->
  In first footprints -> In second footprints ->
  iteration_mode first<>iteration_mode second ->
  (fold_output_argument writes (iteration_argument first)=false \/
   fold_output_argument writes (iteration_argument second)=false) ->
  caller_pair_check schema first second=true.
Proof.
  intros schema writes footprints first second Hcheck Ha Hb Hm Hother.
  apply forallb_forall with (x:=first) in Hcheck;[|exact Ha].
  apply forallb_forall with (x:=second) in Hcheck;[|exact Hb].
  apply orb_true_iff in Hcheck as [Howned|Hcaller].
  - apply andb_true_iff in Howned as [Hargument Houtput];apply Nat.eqb_eq in Hargument.
    destruct Hother;congruence.
  - unfold fold_caller_pair_check in Hcaller.
    destruct (iteration_mode first), (iteration_mode second);try congruence.
Qed.

Theorem output_fold_epilogue_accesses_nonconflicting : forall iw cfg parameters schema values entries facts ids prefix initial setup body
    pitch_plan stride writes root footprints first_context second_context ro co other_ro other_co rs cs
    first_control second_control first_memory second_memory a b,
  input_contract_valid iw cfg (map snd parameters) schema values entries ->
  derive_parameter_facts iw cfg schema 0 parameters=Some facts ->
  check_rectangular_access_plan iw parameters ids prefix setup (RegionEnd YieldExit [])=Some pitch_plan ->
  rectangular_index_capacity_check iw facts (nested_row_upper ids) (strided_output_capacity_plan pitch_plan stride)=true ->
  check_output_fold_strided_writes parameters (nested_column_seed ids prefix setup) (rectangular_plan_pitch pitch_plan) body=Some (stride,writes) ->
  caller_region_footprints parameters root=Some footprints ->
  fold_access_pairs_check parameters schema setup (nested_column_seed ids prefix setup) body writes footprints=true ->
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
  intros iw cfg parameters schema values entries facts ids prefix initial setup body pitch_plan stride writes root footprints first_context second_context
    ro co other_ro other_co rs cs first_control second_control first_memory second_memory a b
    Hi Ederive Hplan Hcapacity Hwrites Hquery Hcheck Hprefix Hsetup Hro Hotherro Hco Hotherco Hrs Hcs Howners
    Hfirst Hfirstindices Hfirstframe Hsecond Hsecondindices Hsecondframe Hfirstheaders Hsecondheaders Efirst Esecond.
  unfold fold_access_pairs_check in Hcheck.
  destruct (fold_caller_pairs_check schema footprints) eqn:Hlegacy.
  { exact (output_fold_strided_accesses_nonconflicting iw cfg parameters schema values entries facts ids prefix initial setup body
      pitch_plan stride writes root footprints first_context second_context ro co other_ro other_co rs cs
      first_control second_control first_memory second_memory a b Hi Ederive Hplan Hcapacity Hwrites Hquery Hlegacy Hcheck
      Hprefix Hsetup Hro Hotherro Hco Hotherco Hrs Hcs Howners Hfirst Hfirstindices Hfirstframe Hsecond Hsecondindices
      Hsecondframe Hfirstheaders Hsecondheaders Efirst Esecond). }
  apply andb_true_iff in Hcheck as [Houtside Hcheck];apply andb_true_iff in Houtside as [Hsetupreads Hcaller].
  destruct (fold_epilogue_reads parameters writes footprints (nested_column_seed ids prefix setup) body)
    as [reads|] eqn:Hreads;[|discriminate].
  pose proof (iteration_access_within_caller iw cfg _ first_memory first_context first_control a Hfirstheaders Efirst) as Hfirstwithin.
  pose proof (iteration_access_within_caller iw cfg _ second_memory second_context second_control b Hsecondheaders Esecond) as Hsecondwithin.
  destruct (fold_current_caller_event _ _ _ _ _ _ _ _ _ _ _ _ Hi Hquery Hfirstframe Efirst) as [first [Ecaller_a [Hfirstfoot Ha]]].
  destruct (fold_current_caller_event _ _ _ _ _ _ _ _ _ _ _ _ Hi Hquery Hsecondframe Esecond) as [second [Ecaller_b [Hsecondfoot Hb]]].
  pose proof (caller_event_mode _ _ _ Ha) as Hmodea.
  pose proof (caller_event_mode _ _ _ Hb) as Hmodeb.
  destruct (checked_output_fold_strided_writes _ _ _ _ _ _ Hwrites) as [Hpitch [Hstride [Ewrites Hexpressions]]].
  assert (Haffine:forall call_context call_ro call_co control memory event caller,
    0<=call_ro -> 0<=call_co ->
    nested_fold_owned iw call_context parameters values ids prefix initial setup body call_ro rs call_co cs control ->
    nested_fold_indices iw call_context ids prefix initial setup body control ->
    fold_current_footprints parameters control=Some [caller] ->
    event_mode event=iteration_mode caller ->
    thread_access iw cfg call_context control memory=Returned (Some event) ->
    event_mode event=WriteAccess \/ fold_output_argument writes (iteration_argument caller)=true ->
    exists rr cr slot access, 0<=rr /\ 0<=cr /\ 0<=call_co+cr*cs<rectangular_plan_pitch pitch_plan /\ 0<=slot<stride /\
      In access (writes++reads) /\
      iteration_event_matches values (( (call_ro+rr*rs)*stride+slot)*rectangular_plan_pitch pitch_plan+(call_co+cr*cs))
        (affine_access_slot access) event).
  { intros ctx row col control memory event caller Hr Hc Howned Hindices Ecaller Hmode Eevent Hselected.
    assert (Haccess:exists rr cr access, 0<=rr /\ 0<=cr /\ 0<=col+cr*cs<rectangular_plan_pitch pitch_plan /\
      In access (writes++reads) /\
      iteration_event_matches values (affine_value (affine_access_expression access) (row+rr*rs) (col+cr*cs))
        (affine_access_slot access) event).
    { destruct (event_mode event) eqn:Emode.
      - destruct Hselected as [Hselected|Hselected];[discriminate|].
        destruct (fold_epilogue_actual_read iw cfg ctx parameters schema values entries facts ids prefix initial setup body
          row rs col cs control memory event pitch_plan stride writes footprints reads caller
          Hi Ederive Hplan Hcapacity Hwrites Hprefix Hsetupreads Hreads Hr Hrs Hc Hcs Howned Hindices Ecaller
          (eq_sym Hmode) Hselected Eevent) as [rr [cr [access [Hrr [Hcr [Hcolumn [Hin Hmatch]]]]]]].
        exists rr,cr,access;split;[exact Hrr|];split;[exact Hcr|];split;[exact Hcolumn|];split;[apply in_or_app;right;exact Hin|exact Hmatch].
      - destruct (output_fold_strided_actual_write_event iw cfg ctx parameters schema values entries facts ids prefix initial setup body
          row rs col cs control memory event pitch_plan stride writes Hi Ederive Hplan Hcapacity Hwrites Hprefix Hsetup
          Hr Hrs Hc Hcs Howned Hindices Emode Eevent) as [rr [cr [access [Hrr [Hcr [Hcolumn [Hin Hmatch]]]]]]].
        exists rr,cr,access;split;[exact Hrr|];split;[exact Hcr|];split;[exact Hcolumn|];split;[apply in_or_app;left;exact Hin|exact Hmatch]. }
    destruct Haccess as [rr [cr [access [Hrr [Hcr [Hcolumn [Hin Hmatch]]]]]]].
    assert (Hexpression:exists slot,0<=slot<stride /\ affine_access_expression access=strided_output_affine (rectangular_plan_pitch pitch_plan) stride slot).
    { apply in_app_or in Hin as [Hin|Hin];[apply Hexpressions;exact Hin|].
      destruct (fold_epilogue_reads_match_writes _ _ _ _ _ _ Ewrites Hreads access Hin) as [write [Hwrite ->]].
      apply Hexpressions;exact Hwrite. }
    destruct Hexpression as [slot [Hslot Hexpression]].
    rewrite Hexpression,strided_output_affine_value in Hmatch.
    exists rr,cr,slot,access;split;[exact Hrr|];split;[exact Hcr|];split;[exact Hcolumn|];split;[exact Hslot|];split;assumption. }
  assert (Hindexed: (event_mode a=WriteAccess \/ fold_output_argument writes (iteration_argument first)=true) ->
    (event_mode b=WriteAccess \/ fold_output_argument writes (iteration_argument second)=true) -> ~byte_conflict a b).
  { intros Hselected_a Hselected_b.
    destruct (Haffine _ _ _ _ _ _ _ (proj1 Hro) (proj1 Hco) Hfirst Hfirstindices Ecaller_a Hmodea Efirst Hselected_a)
      as [rr [cr [slot [access [Hrr [Hcr [Hcolumn [Hslot [Hin Hmatch]]]]]]]]].
    destruct (Haffine _ _ _ _ _ _ _ (proj1 Hotherro) (proj1 Hotherco) Hsecond Hsecondindices Ecaller_b Hmodeb Esecond Hselected_b)
      as [rr' [cr' [slot' [access' [Hrr' [Hcr' [Hcolumn' [Hslot' [Hin' Hmatch']]]]]]]]].
    pose proof (iteration_footprints_check_sound parameters schema _ Hcheck) as Hsound.
    eapply Hsound;[exact Hi|apply in_map;exact Hin|apply in_map;exact Hin'| |exact Hmatch|exact Hmatch'|exact Hfirstwithin|exact Hsecondwithin].
    intros E;destruct (strided_output_index_injective _ _ _ _ _ _ _ _ Hpitch Hstride Hcolumn Hcolumn' Hslot Hslot' E) as [Er Ec].
    destruct (rectangular_owner_coordinates_injective rs cs ro rr co cr other_ro rr' other_co cr' Hrs Hcs Hro Hotherro Hco Hotherco Er Ec)
      as [Erow Ecolumn].
    destruct Howners;contradiction. }
  assert (Hseparated: event_mode a<>event_mode b ->
    (fold_output_argument writes (iteration_argument first)=false \/
     fold_output_argument writes (iteration_argument second)=false) -> ~byte_conflict a b).
  { intros Hm Hother.
    eapply caller_pair_check_sound;[exact Hi| |exact Ha|exact Hb|exact Hfirstwithin|exact Hsecondwithin].
    eapply fold_other_caller_pair;[exact Hcaller|exact Hfirstfoot|exact Hsecondfoot|congruence|exact Hother]. }
  destruct (event_mode a) eqn:Ea;destruct (event_mode b) eqn:Eb.
  - eapply reads_do_not_conflict;eassumption.
  - destruct (fold_output_argument writes (iteration_argument first)) eqn:E.
    + apply Hindexed;auto.
    + apply Hseparated;[discriminate|auto].
  - destruct (fold_output_argument writes (iteration_argument second)) eqn:E.
    + apply Hindexed;auto.
    + apply Hseparated;[discriminate|auto].
  - apply Hindexed;auto.
Qed.
