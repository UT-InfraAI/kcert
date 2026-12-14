(** * Typed results and loop-carried values in source admission.
    The invariant checks each carried value's type and representation. The
    body can contain dependent iterations. This certificate does not establish
    independence or permit a change in reduction order. *)
From Stdlib Require Import Lists.List ZArith.ZArith NArith.NArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeTypes RuntimeStructured
  StructuredIR SequenceAdmission FloatingTransportTotality LoopTotality.
From Kcert.Spec.machine Require Import ByteMemory MemoryTotality LaunchContext.
From Kcert.Analyses Require Import memory.RankOneAccess admission.LoopAdmission admission.AdmissionCertificate execution.LoopComposition.
Import ListNotations.
Open Scope Z_scope.

Fixpoint admission_bind_typed facts ids types : option admission_facts :=
  match ids,types with
  | [],[]=>Some facts
  | id::ids,ty::types=>match admission_type_fact ty with
      | Some fact=>match admission_bind facts id fact with
          | Some local=>admission_bind_typed local ids types | None=>None end
      | None=>None end
  | _,_=>None end.

Theorem admission_bind_typed_sound : forall ids types facts next iw cfg ctx base env values,
  admission_bind_typed facts ids types=Some next -> Forall2 (defined_runtime_value iw) types values ->
  admission_environment_models iw cfg ctx base facts env ->
  exists local,bind_runtime_values env ids values=Returned local /\
    admission_environment_models iw cfg ctx base next local.
Proof.
  induction ids as [|id ids IH];intros [|ty types] facts next iw cfg ctx base env [|value values] E Htypes Henv;
    cbn in E;try discriminate;try (inversion Htypes).
  - inversion E;subst next;exists env;auto.
  - destruct (admission_type_fact ty) as [fact|] eqn:Efact;[|discriminate].
    destruct (admission_bind facts id fact) as [first|] eqn:Efirst;[|discriminate].
    inversion Htypes as [|ty' value' types' values' Hvalue Hrest];subst.
    pose proof (admission_type_fact_models iw cfg ctx base _ _ _ Efact Hvalue) as Hmodel.
    destruct (admission_bind_sound _ _ _ _ _ _ _ _ _ _ Efirst Henv Hmodel) as [local [Elocal Hlocal]].
    destruct (IH types first next iw cfg ctx base local values E Hrest Hlocal) as [out [Eout Hout]].
    exists out;split;[cbn [bind_runtime_values];rewrite Elocal;cbn [bind_execution];exact Eout|exact Hout].
Qed.
Lemma admission_bind_typed_length : forall ids types facts next,
  admission_bind_typed facts ids types=Some next -> length ids=length types.
Proof.
  induction ids;intros [|ty types] facts next E;cbn in E;try discriminate;auto.
  destruct (admission_type_fact ty);[|discriminate].
  destruct (admission_bind facts a a0);[|discriminate].
  cbn;f_equal;eapply IHids;eassumption.
Qed.

Record value_region_admission iw expected facts types region := {
  value_region_admission_budget:N;
  value_region_admission_total:forall cfg context base env memory fuel,
    check_execution_context iw context=Returned tt ->
    admission_environment_models iw cfg (execution_access_context context) base facts env ->
    memory_initialized_extension base memory -> (N.to_nat value_region_admission_budget<=fuel)%nat ->
    exists values final,eval_region_in_context fuel iw cfg context expected types region env memory=Returned (values,final) /\
      Forall2 (defined_runtime_value iw) types values /\ memory_initialized_extension base final;
}.

Definition admit_value_terminator iw expected facts types kind ids
  (E:exit_eqb kind expected=true)
  (Hids:admission_runtime_operands_check facts ids types=true) :
  value_region_admission iw expected facts types (RegionEnd kind ids).
Proof.
  refine {|value_region_admission_budget:=1%N|}.
  intros cfg context base env memory fuel Hcontext Henv Hmemory Hfuel.
  destruct fuel;[cbn in Hfuel;lia|].
  destruct (admission_runtime_operands_sound _ _ _ _ _ _ _ _ Hids Henv) as [values [Evalues Hvalues]].
  pose proof (defined_runtime_arguments_checked _ _ _ Hvalues) as Htypes.
  exists values,memory;split;[|auto].
  cbn [eval_region_in_context];rewrite Hcontext;cbn [bind_execution];rewrite E.
  unfold check_runtime_region_result,check_typed_region_result.
  rewrite Evalues;cbn [bind_execution];rewrite Htypes;reflexivity.
Defined.

Definition admit_value_sequence iw expected facts types instruction following
  (first:instruction_admission iw facts instruction)
  (rest:value_region_admission iw expected (instruction_admission_next _ _ _ first) types following) :
  value_region_admission iw expected facts types (RegionDo instruction following).
Proof.
  refine {|value_region_admission_budget:=N.succ (N.max (instruction_admission_budget _ _ _ first)
    (value_region_admission_budget _ _ _ _ _ rest))|}.
  intros cfg context base env memory fuel Hcontext Henv Hmemory Hfuel.
  rewrite N2Nat.inj_succ,N2Nat.inj_max in Hfuel;destruct fuel;[lia|].
  destruct (instruction_admission_total _ _ _ first cfg context base env memory fuel Hcontext Henv Hmemory
    ltac:(pose proof (Nat.le_max_l (N.to_nat (instruction_admission_budget _ _ _ first))
      (N.to_nat (value_region_admission_budget _ _ _ _ _ rest)));lia)) as [local [state [Estep [Hlocal Hstate]]]].
  destruct (value_region_admission_total _ _ _ _ _ rest cfg context base local state fuel Hcontext Hlocal Hstate
    ltac:(pose proof (Nat.le_max_r (N.to_nat (instruction_admission_budget _ _ _ first))
      (N.to_nat (value_region_admission_budget _ _ _ _ _ rest)));lia)) as [values [final [Efinal [Htypes Hfinal]]]].
  exists values,final;split;[|auto].
  cbn [eval_region_in_context];rewrite Hcontext;cbn [bind_execution];rewrite Estep;cbn [bind_execution];exact Efinal.
Defined.

Definition empty_value_region_admission iw expected facts region
  (checked:value_region_admission iw expected facts [] region) : region_admission iw expected facts region.
Proof.
  refine {|region_admission_budget:=value_region_admission_budget _ _ _ _ _ checked|}.
  intros cfg context base env memory fuel Hcontext Henv Hmemory Hfuel.
  destruct (value_region_admission_total _ _ _ _ _ checked cfg context base env memory fuel
    Hcontext Henv Hmemory Hfuel) as [values [final [Efinal [Htypes Hfinal]]]].
  destruct values;[exists final;auto|inversion Htypes].
Defined.

Definition admit_typed_bounded_loop iw facts lower upper step induction arguments initial results types body geometry
  inductionfacts localfacts resultfacts
  (Hgeometry:check_loop_geometry iw facts lower upper step geometry=true)
  (Einduction:admission_bind facts induction
    (AdmissionIndex (geometry_lower geometry) (geometry_upper_bound geometry))=Some inductionfacts)
  (Earguments:admission_bind_typed inductionfacts arguments types=Some localfacts)
  (Eresults:admission_bind_typed facts results types=Some resultfacts)
  (Hinitial:admission_runtime_operands_check facts initial types=true)
  (checked:value_region_admission iw YieldExit localfacts types body) :
  instruction_admission iw facts (ForInstruction lower upper step induction arguments initial results types body).
Proof.
  refine {|instruction_admission_budget:=N.max (value_region_admission_budget _ _ _ _ _ checked)
    (Z.to_N (Z.max 0 (geometry_upper_bound geometry-geometry_lower geometry)));
    instruction_admission_next:=resultfacts|}.
  intros cfg context base env memory fuel Hcontext Henv Hmemory Hfuel.
  rewrite N2Nat.inj_max,Z_N_nat in Hfuel.
  assert (Hbodyfuel:(N.to_nat (value_region_admission_budget _ _ _ _ _ checked)<=fuel)%nat).
  { pose proof (Nat.le_max_l (N.to_nat (value_region_admission_budget _ _ _ _ _ checked))
      (Z.to_nat (Z.max 0 (geometry_upper_bound geometry-geometry_lower geometry))));lia. }
  destruct (checked_loop_geometry _ _ _ _ _ _ _ _ _ _ Hgeometry Henv)
    as [actual_upper [Elower [Eupper [Estep [Hlowerbits [Hupperbits [Hstepbits [Hlower [Hupper [Hstep Hlast]]]]]]]]]].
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
    destruct (value_region_admission_total _ _ _ _ _ checked cfg context base local state fuel
      Hcontext Hlocal Hstate Hbodyfuel) as [next [final [Efinal [Hnext Hfinal]]]].
    exists next,final;split;[|split;[apply defined_runtime_arguments_checked;exact Hnext|auto]].
    unfold runner;cbn [bind_runtime_values];rewrite Eindex;cbn [bind_execution];rewrite Elocal;cbn [bind_execution];exact Efinal. }
  assert (Hbudget:(loop_budget (geometry_lower geometry) actual_upper<=fuel)%nat).
  { unfold loop_budget;pose proof (Nat.le_max_r (N.to_nat (value_region_admission_budget _ _ _ _ _ checked))
      (Z.to_nat (Z.max 0 (geometry_upper_bound geometry-geometry_lower geometry))));lia. }
  destruct (run_typed_for_total runtime_binding fuel iw (runtime_arguments_check iw types) runner
    (fun carried state=>Forall2 (defined_runtime_value iw) types carried /\ memory_initialized_extension base state)
    (geometry_lower geometry) actual_upper (geometry_step geometry) (geometry_lower geometry) values memory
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
    [Bits Index (geometry_lower geometry);Bits Index actual_upper;Bits Index (geometry_step geometry)]=true).
  { cbn [scalar_arguments_check value_type];rewrite (proj2 (scalar_type_eqb_spec _ _) eq_refl),
      (proj2 (value_wfb_spec _ _) Hlowerbits),(proj2 (value_wfb_spec _ _) Hupperbits),
      (proj2 (value_wfb_spec _ _) Hstepbits);reflexivity. }
  rewrite Hbounds,Htypes;cbn [andb].
  rewrite (signed_nonnegative_index _ _ Hlower),(signed_nonnegative_index iw actual_upper ltac:(lia)),
    (signed_nonnegative_index iw (geometry_step geometry) ltac:(lia)).
  rewrite (proj2 (Z.ltb_lt 0 (geometry_step geometry)) ltac:(lia)).
  change (bind_instruction_results env results (run_typed_for fuel iw (runtime_arguments_check iw types) runner
    (geometry_lower geometry) actual_upper (geometry_step geometry) values memory)=Returned (local,final)).
  rewrite Erun;unfold bind_instruction_results;cbn [bind_execution];rewrite Elocal;reflexivity.
Defined.

(** An empty checked iteration range returns its initial values. The body has
    no executions and therefore needs no body admission certificate. *)
Definition admit_empty_typed_loop iw facts lower upper step induction arguments initial results types body geometry resultfacts
  (Hgeometry:check_loop_geometry iw facts lower upper step geometry=true)
  (Hempty:geometry_upper_bound geometry<=geometry_lower geometry)
  (Harity:length arguments=length types)
  (Eresults:admission_bind_typed facts results types=Some resultfacts)
  (Hinitial:admission_runtime_operands_check facts initial types=true) :
  instruction_admission iw facts (ForInstruction lower upper step induction arguments initial results types body).
Proof.
  refine {|instruction_admission_budget:=0%N;instruction_admission_next:=resultfacts|}.
  intros cfg context base env memory fuel Hcontext Henv Hmemory Hfuel.
  destruct (checked_loop_geometry _ _ _ _ _ _ _ _ _ _ Hgeometry Henv)
    as [actual_upper [Elower [Eupper [Estep [Hlowerbits [Hupperbits [Hstepbits [Hlower [Hupper [Hstep Hlast]]]]]]]]]].
  destruct (admission_runtime_operands_sound _ _ _ _ _ _ _ _ Hinitial Henv) as [values [Evalues Hvalues]].
  pose proof (defined_runtime_arguments_checked _ _ _ Hvalues) as Htypes.
  destruct (admission_bind_typed_sound _ _ _ _ _ _ _ _ _ _ Eresults Hvalues Henv) as [local [Elocal Hlocal]].
  exists local,memory;split;[|auto].
  unfold eval_instruction_in_context;rewrite Hcontext;cbn [bind_execution];unfold lookup_scalar;rewrite Elower;
    cbn [bind_execution];rewrite Eupper;cbn [bind_execution];rewrite Estep;cbn [bind_execution];rewrite Evalues;cbn [bind_execution].
  rewrite Harity,(admission_bind_typed_length _ _ _ _ Eresults),Nat.eqb_refl;cbn [andb].
  unfold eval_runtime_for,eval_typed_for.
  assert (Hbounds:scalar_arguments_check iw [Index;Index;Index]
    [Bits Index (geometry_lower geometry);Bits Index actual_upper;Bits Index (geometry_step geometry)]=true).
  { cbn [scalar_arguments_check value_type];rewrite (proj2 (scalar_type_eqb_spec _ _) eq_refl),
      (proj2 (value_wfb_spec _ _) Hlowerbits),(proj2 (value_wfb_spec _ _) Hupperbits),
      (proj2 (value_wfb_spec _ _) Hstepbits);reflexivity. }
  rewrite Hbounds,Htypes;cbn [andb].
  rewrite (signed_nonnegative_index _ _ Hlower),(signed_nonnegative_index iw actual_upper ltac:(lia)),
    (signed_nonnegative_index iw (geometry_step geometry) ltac:(lia)).
  rewrite (proj2 (Z.ltb_lt 0 (geometry_step geometry)) ltac:(lia)).
  unfold bind_instruction_results;destruct fuel;cbn [run_typed_for];
    rewrite (proj2 (Z.ltb_ge (geometry_lower geometry) actual_upper) ltac:(lia));cbn [bind_execution];rewrite Elocal;reflexivity.
Defined.
