(** * Typed admission under an execution-context premise.
    Generated GPU indices and scalar carried values compose in one scoped
    certificate. Each carried value stays defined. This module establishes
    local completion; access independence requires separate evidence. *)
From Stdlib Require Import Lists.List ZArith.ZArith NArith.NArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeTypes RuntimeStructured
  StructuredIR SequenceAdmission FloatingTransportTotality LoopTotality.
From Kcert.Spec.machine Require Import ByteMemory MemoryTotality LaunchContext.
From Kcert.Analyses Require Import admission.ExactExportFacts memory.RankOneAccess admission.LoopAdmission admission.MappedLoopAdmission admission.AdmissionCertificate admission.ValueRegionAdmission contextual.ContextualAdmission admission.ConditionalAdmission.
Import ListNotations.
Open Scope Z_scope.

Record contextual_value_region_admission iw (scope:thread_execution_context->Prop) expected facts types region := {
  contextual_value_region_admission_budget:N;
  contextual_value_region_admission_total:forall cfg context base env memory fuel,
    scope context -> check_execution_context iw context=Returned tt ->
    admission_environment_models iw cfg (execution_access_context context) base facts env ->
    memory_initialized_extension base memory -> (N.to_nat contextual_value_region_admission_budget<=fuel)%nat ->
    exists values final,eval_region_in_context fuel iw cfg context expected types region env memory=Returned (values,final) /\
      Forall2 (defined_runtime_value iw) types values /\ memory_initialized_extension base final;
}.

Definition lift_value_region_admission iw scope expected facts types region
  (checked:value_region_admission iw expected facts types region) :
  contextual_value_region_admission iw scope expected facts types region.
Proof.
  refine {|contextual_value_region_admission_budget:=value_region_admission_budget _ _ _ _ _ checked|}.
  intros;eapply value_region_admission_total;eassumption.
Defined.
Definition contextual_value_terminator iw scope expected facts types kind ids
  (E:exit_eqb kind expected=true) (Hids:admission_runtime_operands_check facts ids types=true) :
  contextual_value_region_admission iw scope expected facts types (RegionEnd kind ids) :=
  lift_value_region_admission iw scope expected facts types _ (admit_value_terminator iw expected facts types kind ids E Hids).

Definition contextual_value_sequence iw scope expected facts types instruction following
  (first:contextual_instruction_admission iw scope facts instruction)
  (rest:contextual_value_region_admission iw scope expected (contextual_instruction_next _ _ _ _ first) types following) :
  contextual_value_region_admission iw scope expected facts types (RegionDo instruction following).
Proof.
  refine {|contextual_value_region_admission_budget:=N.succ (N.max (contextual_instruction_budget _ _ _ _ first)
    (contextual_value_region_admission_budget _ _ _ _ _ _ rest))|}.
  intros cfg context base env memory fuel Hscope Hcontext Henv Hmemory Hfuel.
  rewrite N2Nat.inj_succ,N2Nat.inj_max in Hfuel;destruct fuel;[lia|].
  destruct (contextual_instruction_total _ _ _ _ first cfg context base env memory fuel Hscope Hcontext Henv Hmemory
    ltac:(pose proof (Nat.le_max_l (N.to_nat (contextual_instruction_budget _ _ _ _ first))
      (N.to_nat (contextual_value_region_admission_budget _ _ _ _ _ _ rest)));lia)) as [local [state [Estep [Hlocal Hstate]]]].
  destruct (contextual_value_region_admission_total _ _ _ _ _ _ rest cfg context base local state fuel Hscope Hcontext Hlocal Hstate
    ltac:(pose proof (Nat.le_max_r (N.to_nat (contextual_instruction_budget _ _ _ _ first))
      (N.to_nat (contextual_value_region_admission_budget _ _ _ _ _ _ rest)));lia)) as [values [final [Efinal [Htypes Hfinal]]]].
  exists values,final;split;[|auto].
  cbn [eval_region_in_context];rewrite Hcontext;cbn [bind_execution];rewrite Estep;cbn [bind_execution];exact Efinal.
Defined.

Definition empty_contextual_value_region iw scope expected facts region
  (checked:contextual_value_region_admission iw scope expected facts [] region) :
  contextual_region_admission iw scope expected facts region.
Proof.
  refine {|contextual_region_budget:=contextual_value_region_admission_budget _ _ _ _ _ _ checked|}.
  intros cfg context base env memory fuel Hscope Hcontext Henv Hmemory Hfuel.
  destruct (contextual_value_region_admission_total _ _ _ _ _ _ checked cfg context base env memory fuel
    Hscope Hcontext Henv Hmemory Hfuel) as [values [final [Efinal [Htypes Hfinal]]]].
  destruct values;[exists final;auto|inversion Htypes].
Defined.

Definition contextual_typed_bounded_loop iw scope facts lower upper step induction arguments initial results types body geometry
  inductionfacts localfacts resultfacts
  (Hgeometry:check_mapped_loop_geometry iw facts lower upper step geometry=true)
  (Einduction:admission_bind facts induction
    (AdmissionIndex (geometry_lower geometry) (geometry_upper_bound geometry))=Some inductionfacts)
  (Earguments:admission_bind_typed inductionfacts arguments types=Some localfacts)
  (Eresults:admission_bind_typed facts results types=Some resultfacts)
  (Hinitial:admission_runtime_operands_check facts initial types=true)
  (checked:contextual_value_region_admission iw scope YieldExit localfacts types body) :
  contextual_instruction_admission iw scope facts (ForInstruction lower upper step induction arguments initial results types body).
Proof.
  refine {|contextual_instruction_budget:=N.max (contextual_value_region_admission_budget _ _ _ _ _ _ checked)
    (Z.to_N (Z.max 0 (geometry_upper_bound geometry-geometry_lower geometry)));
    contextual_instruction_next:=resultfacts|}.
  intros cfg context base env memory fuel Hscope Hcontext Henv Hmemory Hfuel.
  rewrite N2Nat.inj_max,Z_N_nat in Hfuel.
  assert (Hbodyfuel:(N.to_nat (contextual_value_region_admission_budget _ _ _ _ _ _ checked)<=fuel)%nat).
  { pose proof (Nat.le_max_l (N.to_nat (contextual_value_region_admission_budget _ _ _ _ _ _ checked))
      (Z.to_nat (Z.max 0 (geometry_upper_bound geometry-geometry_lower geometry))));lia. }
  destruct (checked_mapped_loop_geometry _ _ _ _ _ _ _ _ _ _ Hgeometry Henv)
    as [actual_lower [actual_upper [Elower [Eupper [Estep [Hlowerbits [Hupperbits [Hstepbits [Hlower [Hlowerbound [Hupper [Hstep Hlast]]]]]]]]]]]].
  destruct (admission_runtime_operands_sound _ _ _ _ _ _ _ _ Hinitial Henv) as [values [Evalues Hvalues]].
  pose proof (defined_runtime_arguments_checked _ _ _ Hvalues) as Htypes.
  pose (runner:=fun index carried state=>
    bind_execution (bind_runtime_values env (induction::arguments) (ScalarBinding (make_bits iw Index index)::carried))
      (fun local=>eval_region_in_context fuel iw cfg context YieldExit types body local state)).
  assert (Hiteration:forall current carried state,
    geometry_lower geometry<=current<actual_upper -> runtime_arguments_check iw types carried=true ->
    (Forall2 (defined_runtime_value iw) types carried /\ memory_initialized_extension base state) ->
    exists next final,runner current carried state=Returned (next,final) /\
      runtime_arguments_check iw types next=true /\
      (Forall2 (defined_runtime_value iw) types next /\ memory_initialized_extension base final)).
  { intros current carried state Hcurrent Hcarried [Hdefined Hstate].
    assert (Hindexvalid:value_well_formed iw (Bits Index current)).
    { unfold value_well_formed;pose proof (index_half_modulus iw);lia. }
    assert (Hindex:admission_binding_models iw cfg (execution_access_context context) base
      (AdmissionIndex (geometry_lower geometry) (geometry_upper_bound geometry))
      (ScalarBinding (make_bits iw Index current))).
    { exists current;unfold make_bits;rewrite (normalize_bits_small _ _ _ Hindexvalid);split;[reflexivity|split;[exact Hindexvalid|lia]]. }
    destruct (admission_bind_sound _ _ _ _ _ _ _ _ _ _ Einduction Henv Hindex) as [withindex [Eindex Hwithindex]].
    destruct (admission_bind_typed_sound _ _ _ _ _ _ _ _ _ _ Earguments Hdefined Hwithindex) as [local [Elocal Hlocal]].
    destruct (contextual_value_region_admission_total _ _ _ _ _ _ checked cfg context base local state fuel
      Hscope Hcontext Hlocal Hstate Hbodyfuel) as [next [final [Efinal [Hnext Hfinal]]]].
    exists next,final;split;[|split;[apply defined_runtime_arguments_checked;exact Hnext|auto]].
    unfold runner;cbn [bind_runtime_values];rewrite Eindex;cbn [bind_execution];rewrite Elocal;cbn [bind_execution];exact Efinal. }
  assert (Hbudget:(loop_budget actual_lower actual_upper<=fuel)%nat).
  { unfold loop_budget;pose proof (Nat.le_max_r (N.to_nat (contextual_value_region_admission_budget _ _ _ _ _ _ checked))
      (Z.to_nat (Z.max 0 (geometry_upper_bound geometry-geometry_lower geometry))));lia. }
  destruct (run_typed_for_total runtime_binding fuel iw (runtime_arguments_check iw types) runner
    (fun carried state=>Forall2 (defined_runtime_value iw) types carried /\ memory_initialized_extension base state)
    (geometry_lower geometry) actual_upper (geometry_step geometry) actual_lower values memory
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Hbudget Htypes ltac:(split;[exact Hvalues|exact Hmemory]) Hiteration)
    as [out [final [Erun [Hout [Hdefined Hfinal]]]]].
  destruct (admission_bind_typed_sound _ _ _ _ _ _ _ _ _ _ Eresults Hdefined Henv) as [local [Elocal Hlocal]].
  exists local,final;split;[|auto].
  unfold eval_instruction_in_context;rewrite Hcontext;cbn [bind_execution];unfold lookup_scalar;rewrite Elower;
    cbn [bind_execution];rewrite Eupper;cbn [bind_execution];rewrite Estep;cbn [bind_execution];rewrite Evalues;cbn [bind_execution].
  rewrite (admission_bind_typed_length _ _ _ _ Earguments),(admission_bind_typed_length _ _ _ _ Eresults),Nat.eqb_refl.
  cbn [andb].
  unfold eval_runtime_for,eval_typed_for.
  assert (Hbounds:scalar_arguments_check iw [Index;Index;Index]
    [Bits Index actual_lower;Bits Index actual_upper;Bits Index (geometry_step geometry)]=true).
  { cbn [scalar_arguments_check value_type];rewrite (proj2 (scalar_type_eqb_spec _ _) eq_refl),
      (proj2 (value_wfb_spec _ _) Hlowerbits),(proj2 (value_wfb_spec _ _) Hupperbits),
      (proj2 (value_wfb_spec _ _) Hstepbits);reflexivity. }
  rewrite Hbounds,Htypes;cbn [andb].
  rewrite (signed_nonnegative_index iw actual_lower ltac:(lia)),(signed_nonnegative_index iw actual_upper ltac:(lia)),
    (signed_nonnegative_index iw (geometry_step geometry) ltac:(lia)).
  rewrite (proj2 (Z.ltb_lt 0 (geometry_step geometry)) ltac:(lia)).
  change (bind_instruction_results env results (run_typed_for fuel iw (runtime_arguments_check iw types) runner
    actual_lower actual_upper (geometry_step geometry) values memory)=Returned (local,final)).
  rewrite Erun;unfold bind_instruction_results;cbn [bind_execution];rewrite Elocal;reflexivity.
Defined.

(** Tight exclusive upper bound on induction values reached by a stepped loop
    starting at exact constant [lo] with step [step > 0] and upper bound [<= hi]:
    every visited value has the form [lo + k * step < hi], so
    [lo + k * step <= lo + ((hi - 1 - lo) / step) * step < lo + ((hi - 1 - lo) / step) * step + 1]. *)
Definition stepped_induction_upper (lo hi step : Z) : Z :=
  if (lo <? hi) && (0 <? step) then
    lo + ((hi - 1 - lo) / step) * step + 1
  else hi.

Lemma stepped_induction_upper_le : forall lo hi step,
  stepped_induction_upper lo hi step <= hi.
Proof.
  intros lo hi step; unfold stepped_induction_upper.
  destruct ((lo <? hi) && (0 <? step)) eqn:E; [|lia].
  apply Bool.andb_true_iff in E as [Hlt Hst]; apply Z.ltb_lt in Hlt, Hst.
  pose proof (Z.div_mod (hi - 1 - lo) step ltac:(lia)) as Hdm.
  pose proof (Z.mod_pos_bound (hi - 1 - lo) step ltac:(lia)) as Hmod.
  nia.
Qed.

Lemma stepped_induction_upper_hit : forall lo hi step k,
  0 < step -> 0 <= k -> lo + k * step < hi ->
  lo + k * step < stepped_induction_upper lo hi step.
Proof.
  intros lo hi step k Hst Hk Hlt; unfold stepped_induction_upper.
  assert (Hlo : lo < hi) by nia.
  rewrite (proj2 (Z.ltb_lt _ _) Hlo), (proj2 (Z.ltb_lt _ _) Hst); cbn [andb].
  pose proof (Z.div_mod (hi - 1 - lo) step ltac:(lia)) as Hdm.
  pose proof (Z.mod_pos_bound (hi - 1 - lo) step ltac:(lia)) as Hmod.
  assert (Hkle : k <= (hi - 1 - lo) / step) by nia.
  nia.
Qed.

Definition loop_induction_upper_bound (facts : admission_facts) (lower : nat) (geometry : loop_geometry) : Z :=
  match admission_lookup facts lower with
  | Some (AdmissionIndex lo lo_end) =>
      if (lo =? geometry_lower geometry) && (lo_end =? lo + 1) then
        stepped_induction_upper lo (geometry_upper_bound geometry) (geometry_step geometry)
      else geometry_upper_bound geometry
  | _ => geometry_upper_bound geometry
  end.

Lemma loop_induction_upper_bound_le : forall facts lower geometry,
  loop_induction_upper_bound facts lower geometry <= geometry_upper_bound geometry.
Proof.
  intros facts lower geometry; unfold loop_induction_upper_bound.
  destruct (admission_lookup facts lower) as [[|lo lo_end| | | | |]|]; try lia.
  destruct ((lo =? geometry_lower geometry) && (lo_end =? lo + 1)); [apply stepped_induction_upper_le | lia].
Qed.

Lemma loop_induction_upper_bound_stepped :
  forall iw cfg ctx base facts env lower upper step geometry actual_lower actual_upper current,
    check_mapped_loop_geometry iw facts lower upper step geometry = true ->
    admission_environment_models iw cfg ctx base facts env ->
    env lower = Some (ScalarBinding (Bits Index actual_lower)) ->
    actual_upper <= geometry_upper_bound geometry ->
    actual_lower <= current < actual_upper ->
    (exists k, 0 <= k /\ current = actual_lower + k * geometry_step geometry) ->
    geometry_lower geometry <= current < loop_induction_upper_bound facts lower geometry.
Proof.
  intros iw cfg ctx base facts env lower upper step geometry actual_lower actual_upper current
    Hgeom Henv Elower Hhi Hcur [k [Hk Hstep_eq]].
  destruct (checked_mapped_loop_geometry _ _ _ _ _ _ _ _ _ _ Hgeom Henv)
    as [al [au [Elo' [_ [_ [_ [_ [_ [Hlob [_ [_ [Hst _]]]]]]]]]]]].
  rewrite Elower in Elo'; injection Elo' as <-.
  unfold loop_induction_upper_bound.
  destruct (admission_lookup facts lower) as [[|lo lo_end| | | | |]|] eqn:Elook; try lia.
  destruct ((lo =? geometry_lower geometry) && (lo_end =? lo + 1)) eqn:Econst; [|lia].
  apply Bool.andb_true_iff in Econst as [Hlo_eq Hlo_end]; apply Z.eqb_eq in Hlo_eq, Hlo_end.
  pose proof (Henv lower) as Hmlo; rewrite Elook in Hmlo.
  destruct Hmlo as [b [Eb [z [Ez [_ Hz]]]]]; rewrite Elower in Eb; injection Eb as <-; injection Ez as <-.
  assert (Hal_eq : actual_lower = lo) by lia.
  split; [lia|].
  rewrite Hstep_eq, Hal_eq in *; apply stepped_induction_upper_hit; lia.
Qed.

Theorem run_typed_for_stepped_total : forall A fuel iw check (body : typed_loop_body A)
  (invariant : list A -> byte_memory -> Prop) lower upper step iv values memory,
  0 < step -> -scalar_half iw Index <= lower -> upper + step <= scalar_half iw Index ->
  (exists k, 0 <= k /\ iv = lower + k * step) ->
  (loop_budget iv upper <= fuel)%nat ->
  check values = true -> invariant values memory ->
  (forall current carried state,
    lower <= current < upper ->
    (exists k, 0 <= k /\ current = lower + k * step) ->
    check carried = true -> invariant carried state ->
    exists next final,
      body current carried state = Returned (next, final) /\
      check next = true /\ invariant next final) ->
  exists out final,
    run_typed_for fuel iw check body iv upper step values memory = Returned (out, final) /\
    check out = true /\ invariant out final.
Proof.
  intros A fuel; induction fuel as [|fuel IH];
    intros iw check body invariant lower upper step iv values memory
      Hstep Hlower Hupper [k [Hk Hiv]] Hfuel Htypes Hinv Hbody.
  all: destruct (Z.ltb iv upper) eqn:Eactive.
  - apply Z.ltb_lt in Eactive; unfold loop_budget in Hfuel; lia.
  - exists values, memory; cbn [run_typed_for]; rewrite Eactive; auto.
  - apply Z.ltb_lt in Eactive.
    assert (Hrange : signed_index_rangeb iw (iv + step) = true).
    { apply signed_index_rangeb_spec; unfold signed_index_range; nia. }
    destruct (Hbody iv values memory ltac:(nia) ltac:(exists k; split; assumption) Htypes Hinv)
      as [next [state [Ebody [Hnext Hstate]]]].
    assert (Hremaining : (loop_budget (iv + step) upper <= fuel)%nat).
    { unfold loop_budget in *; lia. }
    destruct (IH iw check body invariant lower upper step (iv + step) next state Hstep Hlower Hupper
      ltac:(exists (k + 1); nia) Hremaining Hnext Hstate Hbody)
      as [out [final [Eout [Hout Hfinal]]]].
    exists out, final; split; [|auto].
    cbn [run_typed_for]; rewrite (proj2 (Z.ltb_lt _ _) Eactive), Hrange.
    unfold check_typed_region_result; rewrite Ebody; cbn [bind_execution]; rewrite Hnext; exact Eout.
  - exists values, memory; cbn [run_typed_for]; rewrite Eactive; auto.
Qed.

Definition contextual_stepped_typed_bounded_loop iw scope facts lower upper step induction arguments initial results types body geometry
  inductionfacts localfacts resultfacts
  (Hgeometry : check_mapped_loop_geometry iw facts lower upper step geometry = true)
  (Einduction : admission_bind facts induction
    (AdmissionIndex (geometry_lower geometry) (loop_induction_upper_bound facts lower geometry)) = Some inductionfacts)
  (Earguments : admission_bind_typed inductionfacts arguments types = Some localfacts)
  (Eresults : admission_bind_typed facts results types = Some resultfacts)
  (Hinitial : admission_runtime_operands_check facts initial types = true)
  (checked : contextual_value_region_admission iw scope YieldExit localfacts types body) :
  contextual_instruction_admission iw scope facts (ForInstruction lower upper step induction arguments initial results types body).
Proof.
  refine {|contextual_instruction_budget := N.max (contextual_value_region_admission_budget _ _ _ _ _ _ checked)
    (Z.to_N (Z.max 0 (geometry_upper_bound geometry - geometry_lower geometry)));
    contextual_instruction_next := resultfacts|}.
  intros cfg context base env memory fuel Hscope Hcontext Henv Hmemory Hfuel.
  rewrite N2Nat.inj_max, Z_N_nat in Hfuel.
  assert (Hbodyfuel : (N.to_nat (contextual_value_region_admission_budget _ _ _ _ _ _ checked) <= fuel)%nat).
  { pose proof (Nat.le_max_l (N.to_nat (contextual_value_region_admission_budget _ _ _ _ _ _ checked))
      (Z.to_nat (Z.max 0 (geometry_upper_bound geometry - geometry_lower geometry)))); lia. }
  destruct (checked_mapped_loop_geometry _ _ _ _ _ _ _ _ _ _ Hgeometry Henv)
    as [actual_lower [actual_upper [Elower [Eupper [Estep [Hlowerbits [Hupperbits [Hstepbits [Hlower [Hlowerbound [Hupper [Hstep Hlast]]]]]]]]]]]].
  destruct (admission_runtime_operands_sound _ _ _ _ _ _ _ _ Hinitial Henv) as [values [Evalues Hvalues]].
  pose proof (defined_runtime_arguments_checked _ _ _ Hvalues) as Htypes.
  pose (runner := fun index carried state =>
    bind_execution (bind_runtime_values env (induction :: arguments) (ScalarBinding (make_bits iw Index index) :: carried))
      (fun local => eval_region_in_context fuel iw cfg context YieldExit types body local state)).
  assert (Hiteration : forall current carried state,
    actual_lower <= current < actual_upper ->
    (exists k, 0 <= k /\ current = actual_lower + k * geometry_step geometry) ->
    runtime_arguments_check iw types carried = true ->
    (Forall2 (defined_runtime_value iw) types carried /\ memory_initialized_extension base state) ->
    exists next final, runner current carried state = Returned (next, final) /\
      runtime_arguments_check iw types next = true /\
      (Forall2 (defined_runtime_value iw) types next /\ memory_initialized_extension base final)).
  { intros current carried state Hcurrent Hstep_k Hcarried [Hdefined Hstate].
    pose proof (loop_induction_upper_bound_stepped _ _ _ _ _ _ _ _ _ _ actual_lower actual_upper current Hgeometry Henv Elower (proj2 Hupper) Hcurrent Hstep_k) as Htight.
    pose proof (loop_induction_upper_bound_le facts lower geometry) as Hle_ub.
    assert (Hindexvalid : value_well_formed iw (Bits Index current)).
    { unfold value_well_formed; pose proof (index_half_modulus iw); lia. }
    assert (Hindex : admission_binding_models iw cfg (execution_access_context context) base
      (AdmissionIndex (geometry_lower geometry) (loop_induction_upper_bound facts lower geometry))
      (ScalarBinding (make_bits iw Index current))).
    { exists current; unfold make_bits; rewrite (normalize_bits_small _ _ _ Hindexvalid); split; [reflexivity | split; [exact Hindexvalid | exact Htight]]. }
    destruct (admission_bind_sound _ _ _ _ _ _ _ _ _ _ Einduction Henv Hindex) as [withindex [Eindex Hwithindex]].
    destruct (admission_bind_typed_sound _ _ _ _ _ _ _ _ _ _ Earguments Hdefined Hwithindex) as [local [Elocal Hlocal]].
    destruct (contextual_value_region_admission_total _ _ _ _ _ _ checked cfg context base local state fuel
      Hscope Hcontext Hlocal Hstate Hbodyfuel) as [next [final [Efinal [Hnext Hfinal]]]].
    exists next, final; split; [|split; [apply defined_runtime_arguments_checked; exact Hnext | auto]].
    unfold runner; cbn [bind_runtime_values]; rewrite Eindex; cbn [bind_execution]; rewrite Elocal; cbn [bind_execution]; exact Efinal. }
  assert (Hbudget : (loop_budget actual_lower actual_upper <= fuel)%nat).
  { unfold loop_budget; pose proof (Nat.le_max_r (N.to_nat (contextual_value_region_admission_budget _ _ _ _ _ _ checked))
      (Z.to_nat (Z.max 0 (geometry_upper_bound geometry - geometry_lower geometry)))); lia. }
  destruct (run_typed_for_stepped_total runtime_binding fuel iw (runtime_arguments_check iw types) runner
    (fun carried state => Forall2 (defined_runtime_value iw) types carried /\ memory_initialized_extension base state)
    actual_lower actual_upper (geometry_step geometry) actual_lower values memory
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(exists 0; lia) Hbudget Htypes ltac:(split; [exact Hvalues | exact Hmemory]) Hiteration)
    as [out [final [Erun [Hout [Hdefined Hfinal]]]]].
  destruct (admission_bind_typed_sound _ _ _ _ _ _ _ _ _ _ Eresults Hdefined Henv) as [local [Elocal Hlocal]].
  exists local, final; split; [|auto].
  unfold eval_instruction_in_context; rewrite Hcontext; cbn [bind_execution]; unfold lookup_scalar; rewrite Elower;
    cbn [bind_execution]; rewrite Eupper; cbn [bind_execution]; rewrite Estep; cbn [bind_execution]; rewrite Evalues; cbn [bind_execution].
  rewrite (admission_bind_typed_length _ _ _ _ Earguments), (admission_bind_typed_length _ _ _ _ Eresults), Nat.eqb_refl.
  cbn [andb].
  unfold eval_runtime_for, eval_typed_for.
  assert (Hbounds : scalar_arguments_check iw [Index; Index; Index]
    [Bits Index actual_lower; Bits Index actual_upper; Bits Index (geometry_step geometry)] = true).
  { cbn [scalar_arguments_check value_type]; rewrite (proj2 (scalar_type_eqb_spec _ _) eq_refl),
      (proj2 (value_wfb_spec _ _) Hlowerbits), (proj2 (value_wfb_spec _ _) Hupperbits),
      (proj2 (value_wfb_spec _ _) Hstepbits); reflexivity. }
  rewrite Hbounds, Htypes; cbn [andb].
  rewrite (signed_nonnegative_index iw actual_lower ltac:(lia)), (signed_nonnegative_index iw actual_upper ltac:(lia)),
    (signed_nonnegative_index iw (geometry_step geometry) ltac:(lia)).
  rewrite (proj2 (Z.ltb_lt 0 (geometry_step geometry)) ltac:(lia)).
  change (bind_instruction_results env results (run_typed_for fuel iw (runtime_arguments_check iw types) runner
    actual_lower actual_upper (geometry_step geometry) values memory) = Returned (local, final)).
  rewrite Erun; unfold bind_instruction_results; cbn [bind_execution]; rewrite Elocal; reflexivity.
Defined.

Definition contextual_empty_typed_loop iw scope facts lower upper step induction arguments initial results types body geometry resultfacts
  (Hgeometry:check_mapped_loop_geometry iw facts lower upper step geometry=true)
  (Hempty:geometry_upper_bound geometry<=geometry_lower geometry)
  (Harity:length arguments=length types)
  (Eresults:admission_bind_typed facts results types=Some resultfacts)
  (Hinitial:admission_runtime_operands_check facts initial types=true) :
  contextual_instruction_admission iw scope facts (ForInstruction lower upper step induction arguments initial results types body).
Proof.
  refine {|contextual_instruction_budget:=0%N;contextual_instruction_next:=resultfacts|}.
  intros cfg context base env memory fuel Hscope Hcontext Henv Hmemory Hfuel.
  destruct (checked_mapped_loop_geometry _ _ _ _ _ _ _ _ _ _ Hgeometry Henv)
    as [actual_lower [actual_upper [Elower [Eupper [Estep [Hlowerbits [Hupperbits [Hstepbits [Hlower [Hlowerbound [Hupper [Hstep Hlast]]]]]]]]]]]].
  destruct (admission_runtime_operands_sound _ _ _ _ _ _ _ _ Hinitial Henv) as [values [Evalues Hvalues]].
  pose proof (defined_runtime_arguments_checked _ _ _ Hvalues) as Htypes.
  destruct (admission_bind_typed_sound _ _ _ _ _ _ _ _ _ _ Eresults Hvalues Henv) as [local [Elocal Hlocal]].
  exists local,memory;split;[|auto].
  unfold eval_instruction_in_context;rewrite Hcontext;cbn [bind_execution];unfold lookup_scalar;rewrite Elower;
    cbn [bind_execution];rewrite Eupper;cbn [bind_execution];rewrite Estep;cbn [bind_execution];rewrite Evalues;cbn [bind_execution].
  rewrite Harity,(admission_bind_typed_length _ _ _ _ Eresults),Nat.eqb_refl;cbn [andb].
  unfold eval_runtime_for,eval_typed_for.
  assert (Hbounds:scalar_arguments_check iw [Index;Index;Index]
    [Bits Index actual_lower;Bits Index actual_upper;Bits Index (geometry_step geometry)]=true).
  { cbn [scalar_arguments_check value_type];rewrite (proj2 (scalar_type_eqb_spec _ _) eq_refl),
      (proj2 (value_wfb_spec _ _) Hlowerbits),(proj2 (value_wfb_spec _ _) Hupperbits),
      (proj2 (value_wfb_spec _ _) Hstepbits);reflexivity. }
  rewrite Hbounds,Htypes;cbn [andb].
  rewrite (signed_nonnegative_index iw actual_lower ltac:(lia)),(signed_nonnegative_index iw actual_upper ltac:(lia)),
    (signed_nonnegative_index iw (geometry_step geometry) ltac:(lia)).
  rewrite (proj2 (Z.ltb_lt 0 (geometry_step geometry)) ltac:(lia)).
  unfold bind_instruction_results;destruct fuel;cbn [run_typed_for];
    rewrite (proj2 (Z.ltb_ge actual_lower actual_upper) ltac:(lia));cbn [bind_execution];rewrite Elocal;reflexivity.
Defined.

(** Branch completion and fresh result facts suffice for local admission.
    Memory effects retain each branch's initialized-extension guarantee.
    Readonly behavior and collective independence remain separate checks. *)
Definition contextual_typed_if iw scope facts condition results types yes no resultfacts
  (Hcondition:admission_runtime_operands_check facts [condition] [ScalarType (Integer W1)]=true)
  (Eresults:admission_bind_typed facts results types=Some resultfacts)
  (yes_checked:contextual_value_region_admission iw scope YieldExit facts types yes)
  (no_checked:contextual_value_region_admission iw scope YieldExit facts types no) :
  contextual_instruction_admission iw scope facts (IfInstruction condition results types yes no).
Proof.
  refine {|contextual_instruction_budget:=N.max (contextual_value_region_admission_budget _ _ _ _ _ _ yes_checked)
    (contextual_value_region_admission_budget _ _ _ _ _ _ no_checked);contextual_instruction_next:=resultfacts|}.
  intros cfg context base env memory fuel Hscope Hcontext Henv Hmemory Hfuel.
  rewrite N2Nat.inj_max in Hfuel.
  destruct (admitted_boolean_lookup iw cfg (execution_access_context context) base facts env condition
    Hcondition Henv) as [bits [Econdition Hbits]].
  assert (Hbranch:exists values final,
    (if bits=?0 then eval_region_in_context fuel iw cfg context YieldExit types no env memory
       else eval_region_in_context fuel iw cfg context YieldExit types yes env memory)=Returned (values,final) /\
    Forall2 (defined_runtime_value iw) types values /\ memory_initialized_extension base final).
  { destruct (bits=?0).
    - eapply (contextual_value_region_admission_total _ _ _ _ _ _ no_checked);[exact Hscope|exact Hcontext|exact Henv|exact Hmemory|].
      pose proof (Nat.le_max_r (N.to_nat (contextual_value_region_admission_budget _ _ _ _ _ _ yes_checked))
        (N.to_nat (contextual_value_region_admission_budget _ _ _ _ _ _ no_checked)));lia.
    - eapply (contextual_value_region_admission_total _ _ _ _ _ _ yes_checked);[exact Hscope|exact Hcontext|exact Henv|exact Hmemory|].
      pose proof (Nat.le_max_l (N.to_nat (contextual_value_region_admission_budget _ _ _ _ _ _ yes_checked))
        (N.to_nat (contextual_value_region_admission_budget _ _ _ _ _ _ no_checked)));lia. }
  destruct Hbranch as [values [final [Ebranch [Hvalues Hfinal]]]].
  destruct (admission_bind_typed_sound _ _ _ _ _ _ _ _ _ _ Eresults Hvalues Henv)
    as [local [Elocal Hlocal]].
  exists local,final;split;[|auto].
  unfold eval_instruction_in_context;rewrite Hcontext;cbn [bind_execution];rewrite Econdition.
  cbn [bind_execution];unfold bind_instruction_results,eval_runtime_if,eval_typed_if.
  rewrite Hbits.
  destruct (bits=?0) eqn:Eselected in Ebranch|-*;rewrite Ebranch;
    unfold check_typed_region_result;cbn [bind_execution];
    rewrite (defined_runtime_arguments_checked _ _ _ Hvalues);cbn [bind_execution];rewrite Elocal;reflexivity.
Defined.

Definition contextual_readonly_typed_if iw scope facts condition results types yes no resultfacts
  (Heligible:readonly_typed_ifb types yes no=true)
  (Hcondition:admission_runtime_operands_check facts [condition] [ScalarType (Integer W1)]=true)
  (Eresults:admission_bind_typed facts results types=Some resultfacts)
  (yes_checked:contextual_value_region_admission iw scope YieldExit facts types yes)
  (no_checked:contextual_value_region_admission iw scope YieldExit facts types no) :
  contextual_instruction_admission iw scope facts (IfInstruction condition results types yes no).
Proof.
 exact(contextual_typed_if iw scope facts condition results types yes no resultfacts
  Hcondition Eresults yes_checked no_checked).
Defined.

(** A same-yield alias preserves the actual source operand facts. In
    particular a copied K index retains its admitted range, including the
    binding's raw value, rather than receiving a type-only approximation. *)
Definition contextual_exact_alias iw scope facts condition results types operands resultfacts
 (Boolean:admission_runtime_operands_check facts[condition][ScalarType(Integer W1)]=true)
 (Typed:admission_runtime_operands_check facts operands types=true)
 (Copy:admission_copy_exports facts results facts operands=Some resultfacts):
 contextual_instruction_admission iw scope facts
 (IfInstruction condition results types(RegionEnd YieldExit operands)(RegionEnd YieldExit operands)).
Proof.
 refine{|contextual_instruction_budget:=1%N;contextual_instruction_next:=resultfacts|}.
 intros cfg context base env memory fuel Scope Context Models Initialized Budget.
 destruct fuel as[|fuel];[cbn in Budget;lia|].
 destruct(admitted_boolean_lookup _ _ _ _ _ _ _ Boolean Models)as[bits[Condition Bits]].
 destruct(admission_runtime_operands_sound _ _ _ _ _ _ _ _ Typed Models)as[values[Values Defined]].
 destruct(admission_copy_exports_sound _ _ _ _ _ _ _ _ _ _ _ _ Copy Models Models Values)
  as[local[Bind Local]].
 assert(Body:eval_region_in_context(S fuel)iw cfg context YieldExit types(RegionEnd YieldExit operands)env memory=
  Returned(values,memory)).
 { cbn[eval_region_in_context];rewrite Context;cbn[bind_execution exit_eqb];rewrite Values.
   unfold check_runtime_region_result,check_typed_region_result;cbn[bind_execution];
   rewrite(defined_runtime_arguments_checked _ _ _ Defined);reflexivity. }
 exists local,memory;split;[|auto].
 unfold eval_instruction_in_context;rewrite Context;cbn[bind_execution];rewrite Condition;cbn[bind_execution].
 unfold bind_instruction_results,eval_runtime_if,eval_typed_if;rewrite Bits.
 destruct(bits=?0)%Z;rewrite Body;unfold check_typed_region_result;cbn[bind_execution];
 rewrite(defined_runtime_arguments_checked _ _ _ Defined);cbn[bind_execution];rewrite Bind;reflexivity.
Defined.
