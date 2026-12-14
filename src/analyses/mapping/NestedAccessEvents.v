(** * Actual row and element events from a source-derived rectangular plan.
    Ownership identifies the active row and column. Affine facts identify the
    executed access expression. The cached source bound supplies the pitch.
    A checked row-capacity premise excludes index-width wrapping. *)
From Stdlib Require Import Lists.List ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep AccessEvents Trace.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import prefix.PurePrefix execution.IterationControl execution.IterationFootprints mapping.NestedOwnership memory.IndexProvenance mapping.NestedIndexOwnership affine.AffineAccessFootprints mapping.RectangularAccessPlan mapping.RectangularOwnership.
Import ListNotations.
Open Scope Z_scope.
Theorem rectangular_active_element_event : forall iw cfg context parameters schema values entries ids prefix initial setup body
    ro rs co cs instruction following local inner outer memory event plan,
  input_contract_valid iw cfg (map snd parameters) schema values entries ->
  check_rectangular_access_plan iw parameters ids prefix setup body=Some plan ->
  0<=ro -> 0<rs -> 0<=co -> 0<cs ->
  nested_control_owned iw context parameters values ids prefix initial setup body ro rs co cs
    (ThreadRunning YieldExit [] (RegionDo instruction following) local (ResumeLoop inner (ResumeLoop outer FinishThread))) ->
  nested_index_owned iw context ids prefix initial setup body
    (ThreadRunning YieldExit [] (RegionDo instruction following) local (ResumeLoop inner (ResumeLoop outer FinishThread))) ->
  loop_upper outer*rectangular_plan_pitch plan<=scalar_modulus iw Index ->
  thread_access iw cfg context
    (ThreadRunning YieldExit [] (RegionDo instruction following) local (ResumeLoop inner (ResumeLoop outer FinishThread))) memory=
    Returned (Some event) ->
  exists rr cr footprint,0<=rr /\ 0<=cr /\
    0<=ro+rr*rs<loop_upper outer /\ 0<=co+cr*cs<rectangular_plan_pitch plan /\
    In footprint (rectangular_plan_element_accesses plan) /\
    iteration_event_matches values ((ro+rr*rs)*rectangular_plan_pitch plan+(co+cr*cs)) (affine_access_slot footprint) event.
Proof.
  intros iw cfg context parameters schema values entries ids prefix initial setup body ro rs co cs instruction following local inner outer
    memory event plan Hi Hplan Hro Hrs Hco Hcs Howned Hindices Hcapacity Eevent.
  destruct (nested_active_owner_coordinates iw context parameters values ids prefix initial setup body ro rs co cs
    (RegionDo instruction following) local inner outer Hro Hrs Hco Hcs Howned)
    as [rr [cr [Hrr [Hcr [Hrowbound [Hcolumnbound [Erow [Ecolumn Hparameters]]]]]]]].
  rewrite (rectangular_plan_cached_inner_bound iw context parameters ids prefix initial setup body plan
    (RegionDo instruction following) local inner outer Hplan Hindices) in Hcolumnbound.
  destruct (nested_active_element_affine_facts iw context ids prefix initial setup body
    (RegionDo instruction following) local inner outer Hindices)
    as [done [row [column [parent [Hbody [Erowindex [Ecolumnindex [Hrow [Hcached Hlocal]]]]]]]]].
  assert (Er:row=ro+rr*rs) by lia;assert (Ec:column=co+cr*cs) by lia;rewrite Er,Ec in Hlocal.
  destruct (checked_rectangular_access_plan _ _ _ _ _ _ _ Hplan)
    as [Hpitch [Hliteral [Hrows [Helements [Hrowexpressions Helementexpressions]]]]].
  assert (Hrange:forall footprint,In footprint (rectangular_plan_element_accesses plan) ->
    0<=affine_value (affine_access_expression footprint) (ro+rr*rs) (co+cr*cs)<scalar_modulus iw Index).
  { intros footprint Hin;rewrite (Helementexpressions footprint Hin).
    rewrite row_major_affine_value.
    pose proof (rectangular_linear_index_range (rectangular_plan_pitch plan) (loop_upper outer)
      (ro+rr*rs) (co+cr*cs) (proj1 Hpitch) Hrowbound Hcolumnbound) as Hslot;lia. }
  destruct (region_affine_event_at_prefix done iw cfg parameters schema values entries (ro+rr*rs) (co+cr*cs)
    (nested_column_seed ids prefix setup) body (rectangular_plan_element_accesses plan) instruction following context YieldExit [] local
    (ResumeLoop inner (ResumeLoop outer FinishThread)) memory event Hi Hbody Helements Hparameters Hlocal Hrange Eevent)
    as [footprint [Hin Hmatches]].
  rewrite (Helementexpressions footprint Hin) in Hmatches.
  rewrite row_major_affine_value in Hmatches.
  exists rr,cr,footprint;split;[exact Hrr|];split;[exact Hcr|];split;[exact Hrowbound|];
    split;[exact Hcolumnbound|];split;[exact Hin|exact Hmatches].
Qed.


Lemma affine_row_index_value : forall row column,affine_value affine_row_index row column=row.
Proof. intros;change (1*row+0*column+0=row);ring. Qed.

Theorem rectangular_active_row_event : forall iw cfg context parameters schema values entries ids prefix initial setup body
    ro rs co cs instruction following local outer memory event plan,
  input_contract_valid iw cfg (map snd parameters) schema values entries ->
  check_rectangular_access_plan iw parameters ids prefix setup body=Some plan -> 0<=ro -> 0<rs ->
  nested_control_owned iw context parameters values ids prefix initial setup body ro rs co cs
    (ThreadRunning YieldExit [] (RegionDo instruction following) local (ResumeLoop outer FinishThread)) ->
  nested_index_owned iw context ids prefix initial setup body
    (ThreadRunning YieldExit [] (RegionDo instruction following) local (ResumeLoop outer FinishThread)) ->
  loop_upper outer*rectangular_plan_pitch plan<=scalar_modulus iw Index ->
  thread_access iw cfg context
    (ThreadRunning YieldExit [] (RegionDo instruction following) local (ResumeLoop outer FinishThread)) memory=Returned (Some event) ->
  exists rr footprint,0<=rr /\ 0<=ro+rr*rs<loop_upper outer /\
    In footprint (rectangular_plan_row_accesses plan) /\
    iteration_event_matches values (ro+rr*rs) (affine_access_slot footprint) event /\ event_mode event=ReadAccess.
Proof.
  intros iw cfg context parameters schema values entries ids prefix initial setup body ro rs co cs instruction following local outer
    memory event plan Hi Hplan Hro Hrs Howned Hindices Hcapacity Eevent.
  destruct (nested_active_row_owner_coordinate iw context parameters values ids prefix initial setup body ro rs co cs
    (RegionDo instruction following) local outer Hro Hrs Howned) as [rr [Hrr [Hrowbound [Erow Hparameters]]]].
  destruct (nested_active_row_affine_facts iw cfg context ids prefix initial setup body instruction following local outer memory event
    Hindices Eevent) as [done [remaining [row [Hsetup [Erowindex Hlocal]]]]].
  assert (Er:row=ro+rr*rs) by lia;rewrite Er in Hlocal.
  destruct (checked_rectangular_access_plan _ _ _ _ _ _ _ Hplan)
    as [Hpitch [Hliteral [Hrows [Helements [Hrowexpressions Helementexpressions]]]]].
  assert (Hrange:forall footprint,In footprint (rectangular_plan_row_accesses plan) ->
    0<=affine_value (affine_access_expression footprint) (ro+rr*rs) 0<scalar_modulus iw Index).
  { intros footprint Hin;rewrite (proj2 (Hrowexpressions footprint Hin)).
    change (0<=1*(ro+rr*rs)+0*0+0<scalar_modulus iw Index).
    assert (Hhigh:loop_upper outer<=loop_upper outer*rectangular_plan_pitch plan) by nia;lia. }
  destruct (list_affine_event_at_prefix done remaining iw cfg parameters schema values entries (ro+rr*rs) 0
    (nested_row_seed ids prefix) setup (rectangular_plan_row_accesses plan) instruction following context YieldExit [] local
    (ResumeLoop outer FinishThread) memory event Hi Hsetup Hrows Hparameters Hlocal Hrange Eevent) as [footprint [Hin Hmatches]].
  rewrite (proj2 (Hrowexpressions footprint Hin)) in Hmatches.
  rewrite affine_row_index_value in Hmatches.
  exists rr,footprint;split;[exact Hrr|];split;[exact Hrowbound|];split;[exact Hin|];split;[exact Hmatches|].
  destruct Hmatches as [view [_ [_ [Hmode _]]]];rewrite Hmode;apply (proj1 (Hrowexpressions footprint Hin)).
Qed.


Definition nested_access_capacity iw plan control := match control with
  | ThreadRunning _ _ _ _ (ResumeLoop outer FinishThread)
  | ThreadRunning _ _ _ _ (ResumeLoop _ (ResumeLoop outer FinishThread))=>
      loop_upper outer*rectangular_plan_pitch plan<=scalar_modulus iw Index
  | _=>True end.
Inductive rectangular_event_origin values plan ro rs co cs event : Prop :=
  | RectangularRowEvent : forall rr footprint,
      0<=rr -> In footprint (rectangular_plan_row_accesses plan) ->
      iteration_event_matches values (ro+rr*rs) (affine_access_slot footprint) event -> event_mode event=ReadAccess ->
      rectangular_event_origin values plan ro rs co cs event
  | RectangularElementEvent : forall rr cr footprint,
      0<=rr -> 0<=cr -> 0<=co+cr*cs<rectangular_plan_pitch plan -> In footprint (rectangular_plan_element_accesses plan) ->
      iteration_event_matches values ((ro+rr*rs)*rectangular_plan_pitch plan+(co+cr*cs)) (affine_access_slot footprint) event ->
      rectangular_event_origin values plan ro rs co cs event.
Theorem rectangular_actual_event_origin : forall iw cfg context parameters schema values entries ids prefix initial setup body
    ro rs co cs control memory event plan,
  input_contract_valid iw cfg (map snd parameters) schema values entries ->
  check_rectangular_access_plan iw parameters ids prefix setup body=Some plan -> forallb pure_prefix_instruction prefix=true ->
  0<=ro -> 0<rs -> 0<=co -> 0<cs ->
  nested_control_owned iw context parameters values ids prefix initial setup body ro rs co cs control ->
  nested_index_owned iw context ids prefix initial setup body control -> nested_access_capacity iw plan control ->
  thread_access iw cfg context control memory=Returned (Some event) -> rectangular_event_origin values plan ro rs co cs event.
Proof.
  intros iw cfg context parameters schema values entries ids prefix initial setup body ro rs co cs control memory event plan
    Hi Hplan Hprefix Hro Hrs Hco Hcs Howned Hindices Hcapacity Eevent.
  pose proof Howned as Hkeep.
  destruct Howned as [done remaining env Ep Eenv|
    remaining parent local rr high [done Esetup] Hrr Hrbound Hp Hm Hrow|
    parent row_parent suffix local rr high cr column_high Hrr Hcr Hrbound Hcbound Hp Hm Hsuffix Hrow Hlocal|
    parent local rr high Hrr Hrbound Hp Hm Hrow|env|].
  - destruct remaining as [|instruction rest].
    + unfold nested_top_region,iteration_loop_region in Eevent;cbn [fold_right thread_access] in Eevent;discriminate.
    + assert (Hpure:pure_prefix_instruction instruction=true).
      { rewrite Ep,forallb_app in Hprefix;apply Bool.andb_true_iff in Hprefix as [_ Hr];cbn in Hr;
        apply Bool.andb_true_iff in Hr;exact (proj1 Hr). }
      unfold nested_top_region in Eevent;cbn [fold_right thread_access] in Eevent.
      destruct instruction;cbn in Hpure,Eevent;try discriminate.
  - destruct remaining as [|instruction rest].
    + unfold nested_row_region,nested_inner_region in Eevent;cbn [fold_right thread_access] in Eevent;discriminate.
    + cbn [nested_row_region fold_right] in Hkeep,Hindices,Eevent.
      cbn [nested_access_capacity] in Hcapacity.
      destruct (rectangular_active_row_event iw cfg context parameters schema values entries ids prefix initial setup body
        ro rs co cs instruction (nested_row_region ids rest body) local
        (nested_outer_frame ids setup body parent (ro+rr*rs) high rs) memory event plan
        Hi Hplan Hro Hrs Hkeep Hindices Hcapacity Eevent) as [round [footprint [Hround [Hbound [Hin [Hmatch Hread]]]]]].
      eapply RectangularRowEvent with (rr:=round) (footprint:=footprint);eassumption.
  - destruct suffix as [kind names|instruction following];[cbn [thread_access] in Eevent;discriminate|].
    cbn [nested_access_capacity] in Hcapacity.
    destruct (rectangular_active_element_event iw cfg context parameters schema values entries ids prefix initial setup body
      ro rs co cs instruction following local (nested_inner_frame ids body row_parent (co+cr*cs) column_high cs)
      (nested_outer_frame ids setup body parent (ro+rr*rs) high rs) memory event plan
      Hi Hplan Hro Hrs Hco Hcs Hkeep Hindices Hcapacity Eevent)
      as [round [column_round [footprint [Hround [Hcolumnround [Hrowbound [Hcolumnbound [Hin Hmatch]]]]]]]].
    eapply RectangularElementEvent with (rr:=round) (cr:=column_round) (footprint:=footprint);eassumption.
  - cbn [thread_access] in Eevent;discriminate.
  - cbn [thread_access] in Eevent;discriminate.
  - cbn [thread_access] in Eevent;discriminate.
Qed.
