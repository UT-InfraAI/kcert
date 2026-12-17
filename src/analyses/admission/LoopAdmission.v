(** * Checked loop geometry over the shared admission facts.
    A witness is numeric data. Acceptance derives its bounds and overflow facts
    from the actual SSA facts, rather than trusting a supplied invariant. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeTypes RuntimeStructured
  StructuredIR SequenceAdmission LoopTotality.
From Kcert.Spec.machine Require Import ByteMemory MemoryTotality LaunchContext.
From Kcert.Analyses Require Import memory.RankOneAccess admission.IndexSequenceAdmission admission.FloatToIntegerAdmission.
Import ListNotations.
Open Scope Z_scope.

Record loop_geometry := {
  geometry_lower:Z;
  geometry_upper_bound:Z;
  geometry_step:Z;
}.
Definition check_loop_geometry iw facts lower upper step geometry :=
  match admission_lookup facts lower,admission_lookup facts upper,admission_lookup facts step with
  | Some (AdmissionIndex lo lo_end),Some (AdmissionIndex hi_start hi_end),Some (AdmissionIndex delta delta_end)=>
      (lo=?geometry_lower geometry) && (lo_end=?lo+1) &&
      (hi_end-1=?geometry_upper_bound geometry) && (delta=?geometry_step geometry) && (delta_end=?delta+1) &&
      (0<=?lo) && (lo<?scalar_half iw Index) && (0<=?hi_start) && (0<?delta) &&
      (delta<?scalar_half iw Index) && (hi_end-1+delta<=?scalar_half iw Index)
  | _,_,_=>false end.
(** A loop whose upper bound never exceeds its lower bound executes no body. *)
Definition check_loop_body iw facts induction body geometry :=
  if geometry_upper_bound geometry <=? geometry_lower geometry then true else
  match admission_bind facts induction (AdmissionIndex (geometry_lower geometry) (geometry_upper_bound geometry)) with
  | Some local=>match check_index_admission_sequence iw YieldExit local body with Some _=>true | None=>false end
  | None=>false end.

Theorem checked_loop_geometry : forall iw cfg ctx base facts env lower upper step geometry,
  check_loop_geometry iw facts lower upper step geometry=true ->
  admission_environment_models iw cfg ctx base facts env ->
  exists actual_upper,
    env lower=Some (ScalarBinding (Bits Index (geometry_lower geometry))) /\
    env upper=Some (ScalarBinding (Bits Index actual_upper)) /\
    env step=Some (ScalarBinding (Bits Index (geometry_step geometry))) /\
    value_well_formed iw (Bits Index (geometry_lower geometry)) /\
    value_well_formed iw (Bits Index actual_upper) /\
    value_well_formed iw (Bits Index (geometry_step geometry)) /\
    0<=geometry_lower geometry<scalar_half iw Index /\
    0<=actual_upper<=geometry_upper_bound geometry /\
    0<geometry_step geometry<scalar_half iw Index /\
    geometry_upper_bound geometry+geometry_step geometry<=scalar_half iw Index.
Proof.
  intros iw cfg ctx base facts env lower upper step geometry Hcheck Henv;unfold check_loop_geometry in Hcheck.
  destruct (admission_lookup facts lower) as [[ty|lo lo_end|width extent readable writable|format|format extent readable writable|constant_width constant_literal|range_width range_lower range_upper]|] eqn:Elo;try discriminate.
  destruct (admission_lookup facts upper) as [[ty|hi_start hi_end|width extent readable writable|format|format extent readable writable|constant_width constant_literal|range_width range_lower range_upper]|] eqn:Ehi;try discriminate.
  destruct (admission_lookup facts step) as [[ty|delta delta_end|width extent readable writable|format|format extent readable writable|constant_width constant_literal|range_width range_lower range_upper]|] eqn:Edelta;try discriminate.
  repeat rewrite Bool.andb_true_iff in Hcheck.
  destruct Hcheck as [[[[[[[[[[Hlo Hlo_end] Hhi] Hdelta] Hdelta_end] Hnonnegative] Hlorange] Hhistart] Hpositive] Hdeltarange] Hlast].
  apply Z.eqb_eq in Hlo,Hlo_end,Hhi,Hdelta,Hdelta_end.
  apply Z.leb_le in Hnonnegative,Hhistart,Hlast;apply Z.ltb_lt in Hlorange,Hpositive,Hdeltarange.
  pose proof (Henv lower) as Hlower;rewrite Elo in Hlower.
  pose proof (Henv upper) as Hupper;rewrite Ehi in Hupper.
  pose proof (Henv step) as Hstep;rewrite Edelta in Hstep.
  destruct Hlower as [lowerbinding [Elower [lowerbits [Elo_bits [Hlo_valid Hlo_bounds]]]]].
  destruct Hupper as [upperbinding [Eupper [upperbits [Ehi_bits [Hhi_valid Hhi_bounds]]]]].
  destruct Hstep as [stepbinding [Estep [stepbits [Edelta_bits [Hdelta_valid Hdelta_bounds]]]]].
  assert (Elo_value:lowerbits=geometry_lower geometry) by lia.
  assert (Edelta_value:stepbits=geometry_step geometry) by lia.
  subst lowerbinding upperbinding stepbinding lowerbits stepbits.
  exists upperbits;split;[exact Elower|];split;[exact Eupper|];split;[exact Estep|];
    split;[exact Hlo_valid|];split;[exact Hhi_valid|];split;[exact Hdelta_valid|];repeat split;lia.
Qed.

Theorem checked_loop_body_certificate : forall iw facts induction body geometry,
  check_loop_body iw facts induction body geometry=true ->
  geometry_lower geometry < geometry_upper_bound geometry ->
  exists local final,
    admission_bind facts induction (AdmissionIndex (geometry_lower geometry) (geometry_upper_bound geometry))=Some local /\
    check_index_admission_sequence iw YieldExit local body=Some final.
Proof.
  intros iw facts induction body geometry Hcheck Hactive.
  unfold check_loop_body in Hcheck;rewrite (proj2 (Z.leb_gt _ _) Hactive) in Hcheck.
  destruct (admission_bind _ _ _) as [local|] eqn:Elocal;[|discriminate].
  destruct (check_index_admission_sequence _ _ _ _) as [final|] eqn:Efinal;[|discriminate].
  exists local,final;auto.
Qed.

Theorem checked_loop_iteration_total : forall iw cfg context base facts env memory induction body geometry index fuel,
  check_execution_context iw context=Returned tt ->
  check_loop_body iw facts induction body geometry=true ->
  admission_environment_models iw cfg (execution_access_context context) base facts env ->
  memory_initialized_extension base memory ->
  geometry_lower geometry<=index<geometry_upper_bound geometry ->
  0<=index<scalar_half iw Index -> (admission_sequence_size body<=fuel)%nat ->
  exists final,
    bind_execution (bind_runtime_values env [induction] [ScalarBinding (make_bits iw Index index)])
      (fun local=>eval_region_in_context fuel iw cfg context YieldExit [] body local memory)=Returned ([],final) /\
    memory_initialized_extension base final.
Proof.
  intros iw cfg context base facts env memory induction body geometry index fuel Hcontext Hcheck Henv Hmemory Hbounds Hindex Hfuel.
  destruct (checked_loop_body_certificate _ _ _ _ _ Hcheck ltac:(lia)) as [localfacts [outfacts [Ebindfacts Ebody]]].
  assert (Hindexvalid:value_well_formed iw (Bits Index index)).
  { unfold value_well_formed;pose proof (index_half_modulus iw);lia. }
  assert (Hvalue:admission_binding_models iw cfg (execution_access_context context) base
    (AdmissionIndex (geometry_lower geometry) (geometry_upper_bound geometry))
    (ScalarBinding (make_bits iw Index index))).
  { exists index;unfold make_bits;rewrite (normalize_bits_small _ _ _ Hindexvalid);auto. }
  destruct (admission_bind_sound _ _ _ _ _ _ _ _ _ _ Ebindfacts Henv Hvalue) as [local [Ebind Hlocal]].
  destruct (index_admission_sequence_total body iw cfg context YieldExit localfacts outfacts base local memory fuel
    Ebody Hcontext Hlocal Hmemory Hfuel) as [final [Efinal Hfinal]].
  exists final;split;[|exact Hfinal].
  cbn [bind_runtime_values];rewrite Ebind;cbn [bind_execution];exact Efinal.
Qed.

Definition admitted_loop_runner iw cfg context fuel env induction body : runtime_loop_body :=
  fun index carried memory=>
    bind_execution (bind_runtime_values env [induction] (ScalarBinding (make_bits iw Index index)::carried))
      (fun local=>eval_region_in_context fuel iw cfg context YieldExit [] body local memory).

Theorem checked_loop_execution_total : forall iw cfg context base facts env memory lower upper step induction body geometry fuel,
  check_execution_context iw context=Returned tt ->
  check_loop_geometry iw facts lower upper step geometry=true ->
  check_loop_body iw facts induction body geometry=true ->
  admission_environment_models iw cfg (execution_access_context context) base facts env ->
  memory_initialized_extension base memory ->
  (admission_sequence_size body<=fuel)%nat ->
  (loop_budget (geometry_lower geometry) (geometry_upper_bound geometry)<=fuel)%nat ->
  exists final,
    eval_instruction_in_context iw cfg context fuel (eval_region_in_context fuel iw cfg context)
      (ForInstruction lower upper step induction [] [] [] [] body) env memory=Returned (env,final) /\
    memory_initialized_extension base final.
Proof.
  intros iw cfg context base facts env memory lower upper step induction body geometry fuel
    Hcontext Hgeometry Hbody Henv Hmemory Hbodyfuel Hloopfuel.
  destruct (checked_loop_geometry _ _ _ _ _ _ _ _ _ _ Hgeometry Henv)
    as [actual_upper [Elower [Eupper [Estep [Hlowerbits [Hupperbits [Hstepbits [Hlower [Hupper [Hstep Hlast]]]]]]]]]].
  pose (runner:=admitted_loop_runner iw cfg context fuel env induction body).
  pose (invariant:=fun (values:list runtime_binding) (state:byte_memory)=>values=[] /\ memory_initialized_extension base state).
  assert (Hiteration:forall current carried state,
    geometry_lower geometry<=current<actual_upper -> runtime_arguments_check iw [] carried=true -> invariant carried state ->
    exists next final,runner current carried state=Returned (next,final) /\ runtime_arguments_check iw [] next=true /\ invariant next final).
  { intros current carried state Hcurrent Htypes [Ecarried Hstate];subst carried.
    destruct (checked_loop_iteration_total iw cfg context base facts env state induction body geometry current fuel
      Hcontext Hbody Henv Hstate ltac:(lia) ltac:(lia) Hbodyfuel) as [final [Efinal Hfinal]].
    exists [],final;split;[exact Efinal|];split;[reflexivity|split;[reflexivity|exact Hfinal]]. }
  assert (Hbudget:(loop_budget (geometry_lower geometry) actual_upper<=fuel)%nat).
  { unfold loop_budget in *;lia. }
  pose proof (index_half_modulus iw) as Hwidth.
  destruct (run_typed_for_total runtime_binding fuel iw (runtime_arguments_check iw []) runner invariant
    (geometry_lower geometry) actual_upper (geometry_step geometry) (geometry_lower geometry) [] memory
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Hbudget eq_refl ltac:(split;[reflexivity|exact Hmemory]) Hiteration)
    as [out [final [Erun [Htypes [Eout Hfinal]]]]];subst out.
  exists final;split;[|exact Hfinal].
  unfold eval_instruction_in_context;rewrite Hcontext;cbn [bind_execution];unfold lookup_scalar;rewrite Elower;
    cbn [bind_execution];rewrite Eupper;cbn [bind_execution];rewrite Estep;cbn [bind_execution lookup_bindings].
  unfold eval_runtime_for,eval_typed_for.
  assert (Harguments:scalar_arguments_check iw [Index;Index;Index]
    [Bits Index (geometry_lower geometry);Bits Index actual_upper;Bits Index (geometry_step geometry)]=true).
  { cbn [scalar_arguments_check value_type];rewrite (proj2 (scalar_type_eqb_spec _ _) eq_refl),
      (proj2 (value_wfb_spec _ _) Hlowerbits),(proj2 (value_wfb_spec _ _) Hupperbits),
      (proj2 (value_wfb_spec _ _) Hstepbits);reflexivity. }
  rewrite Harguments;cbn [runtime_arguments_check andb].
  rewrite (signed_nonnegative_index _ _ Hlower),(signed_nonnegative_index iw actual_upper ltac:(lia)),
    (signed_nonnegative_index iw (geometry_step geometry) ltac:(lia)).
  rewrite (proj2 (Z.ltb_lt 0 (geometry_step geometry)) ltac:(lia)).
  change (bind_instruction_results env [] (run_typed_for fuel iw (runtime_arguments_check iw []) runner
    (geometry_lower geometry) actual_upper (geometry_step geometry) [] memory)=Returned (env,final)).
  rewrite Erun;reflexivity.
Qed.

Definition check_loop_body_with_floats iw facts ffacts induction body geometry :=
  if geometry_upper_bound geometry <=? geometry_lower geometry then true else
  match admission_bind facts induction (AdmissionIndex (geometry_lower geometry) (geometry_upper_bound geometry)) with
  | Some local =>
      match check_index_admission_sequence_with_floats iw YieldExit local ffacts body with
      | Some _ => true
      | None => false
      end
  | None => false
  end.

Theorem checked_loop_iteration_with_floats_total : forall iw cfg context base facts ffacts env memory induction body geometry index fuel,
  check_execution_context iw context = Returned tt ->
  check_loop_body_with_floats iw facts ffacts induction body geometry = true ->
  admission_environment_models iw cfg (execution_access_context context) base facts env ->
  float_env_models env ffacts ->
  memory_initialized_extension base memory ->
  geometry_lower geometry <= index < geometry_upper_bound geometry ->
  0 <= index < scalar_half iw Index -> (admission_sequence_size body <= fuel)%nat ->
  exists final,
    bind_execution (bind_runtime_values env [induction] [ScalarBinding (make_bits iw Index index)])
      (fun local => eval_region_in_context fuel iw cfg context YieldExit [] body local memory) = Returned ([], final) /\
    memory_initialized_extension base final.
Proof.
  intros iw cfg context base facts ffacts env memory induction body geometry index fuel
    Hcontext Hcheck Henv Hff Hmemory Hbounds Hindex Hfuel.
  unfold check_loop_body_with_floats in Hcheck.
  rewrite (proj2 (Z.leb_gt (geometry_upper_bound geometry) (geometry_lower geometry)) ltac:(lia)) in Hcheck.
  destruct (admission_bind facts induction (AdmissionIndex (geometry_lower geometry) (geometry_upper_bound geometry)))
    as [localfacts|] eqn:Ebindfacts; [|discriminate].
  destruct (check_index_admission_sequence_with_floats iw YieldExit localfacts ffacts body)
    as [outfacts|] eqn:Ebody; [|discriminate].
  assert (Hindexvalid : value_well_formed iw (Bits Index index)).
  { unfold value_well_formed; pose proof (index_half_modulus iw); lia. }
  assert (Hvalue : admission_binding_models iw cfg (execution_access_context context) base
    (AdmissionIndex (geometry_lower geometry) (geometry_upper_bound geometry))
    (ScalarBinding (make_bits iw Index index))).
  { exists index; unfold make_bits; rewrite (normalize_bits_small _ _ _ Hindexvalid); auto. }
  destruct (admission_bind_sound _ _ _ _ _ _ _ _ _ _ Ebindfacts Henv Hvalue) as [local [Ebind Hlocal]].
  assert (Hff' : float_env_models local ffacts).
  { eapply float_env_models_extends; [eapply bind_fresh_extends; exact Ebind | exact Hff]. }
  destruct (index_admission_sequence_with_floats_total body iw cfg context YieldExit localfacts ffacts outfacts
    base local memory fuel Ebody Hcontext Hlocal Hff' Hmemory Hfuel) as [final [Efinal Hfinal]].
  exists final; split; [|exact Hfinal].
  cbn [bind_runtime_values]; rewrite Ebind; cbn [bind_execution]; exact Efinal.
Qed.
