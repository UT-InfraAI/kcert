(** * Shared admission for loops with a bounded, context-generated lower index.
    The lower value can vary across physical threads. The same body and
    initialization invariant apply to every admitted iteration. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeTypes RuntimeStructured
  StructuredIR SequenceAdmission LoopTotality.
From Kcert.Spec.machine Require Import ByteMemory MemoryTotality LaunchContext.
From Kcert.Analyses Require Import memory.RankOneAccess admission.LoopAdmission admission.FloatToIntegerAdmission.
Import ListNotations.
Open Scope Z_scope.

Definition check_mapped_loop_geometry iw facts lower upper step geometry :=
  match admission_lookup facts lower,admission_lookup facts upper,admission_lookup facts step with
  | Some (AdmissionIndex lo lo_end),Some (AdmissionIndex hi_start hi_end),Some (AdmissionIndex delta delta_end)=>
      (lo=?geometry_lower geometry) && (lo_end<=?scalar_half iw Index) &&
      (hi_end-1=?geometry_upper_bound geometry) && (delta=?geometry_step geometry) && (delta_end=?delta+1) &&
      (0<=?lo) && (lo<?scalar_half iw Index) && (0<=?hi_start) && (0<?delta) &&
      (delta<?scalar_half iw Index) && (hi_end-1+delta<=?scalar_half iw Index)
  | _,_,_=>false end.

Theorem checked_mapped_loop_geometry : forall iw cfg ctx base facts env lower upper step geometry,
  check_mapped_loop_geometry iw facts lower upper step geometry=true ->
  admission_environment_models iw cfg ctx base facts env ->
  exists actual_lower actual_upper,
    env lower=Some (ScalarBinding (Bits Index actual_lower)) /\
    env upper=Some (ScalarBinding (Bits Index actual_upper)) /\
    env step=Some (ScalarBinding (Bits Index (geometry_step geometry))) /\
    value_well_formed iw (Bits Index actual_lower) /\
    value_well_formed iw (Bits Index actual_upper) /\
    value_well_formed iw (Bits Index (geometry_step geometry)) /\
    0<=geometry_lower geometry<=actual_lower /\
    actual_lower<scalar_half iw Index /\
    0<=actual_upper<=geometry_upper_bound geometry /\
    0<geometry_step geometry<scalar_half iw Index /\
    geometry_upper_bound geometry+geometry_step geometry<=scalar_half iw Index.
Proof.
  intros iw cfg ctx base facts env lower upper step geometry Hcheck Henv;unfold check_mapped_loop_geometry in Hcheck.
  destruct (admission_lookup facts lower) as [[ty|lo lo_end|width extent readable writable|format|format extent readable writable|constant_width constant_literal|range_width range_lower range_upper]|] eqn:Elo;try discriminate.
  destruct (admission_lookup facts upper) as [[ty|hi_start hi_end|width extent readable writable|format|format extent readable writable|constant_width constant_literal|range_width range_lower range_upper]|] eqn:Ehi;try discriminate.
  destruct (admission_lookup facts step) as [[ty|delta delta_end|width extent readable writable|format|format extent readable writable|constant_width constant_literal|range_width range_lower range_upper]|] eqn:Edelta;try discriminate.
  repeat rewrite Bool.andb_true_iff in Hcheck.
  destruct Hcheck as [[[[[[[[[[Hlo Hlo_end] Hhi] Hdelta] Hdelta_end] Hnonnegative] Hlorange] Hhistart] Hpositive] Hdeltarange] Hlast].
  apply Z.eqb_eq in Hlo,Hhi,Hdelta,Hdelta_end.
  apply Z.leb_le in Hlo_end.
  apply Z.leb_le in Hnonnegative,Hhistart,Hlast;apply Z.ltb_lt in Hlorange,Hpositive,Hdeltarange.
  pose proof (Henv lower) as Hlower;rewrite Elo in Hlower.
  pose proof (Henv upper) as Hupper;rewrite Ehi in Hupper.
  pose proof (Henv step) as Hstep;rewrite Edelta in Hstep.
  destruct Hlower as [lowerbinding [Elower [lowerbits [Elo_bits [Hlo_valid Hlo_bounds]]]]].
  destruct Hupper as [upperbinding [Eupper [upperbits [Ehi_bits [Hhi_valid Hhi_bounds]]]]].
  destruct Hstep as [stepbinding [Estep [stepbits [Edelta_bits [Hdelta_valid Hdelta_bounds]]]]].
  assert (Edelta_value:stepbits=geometry_step geometry) by lia.
  subst lowerbinding upperbinding stepbinding stepbits.
  exists lowerbits,upperbits;split;[exact Elower|];split;[exact Eupper|];split;[exact Estep|];
    split;[exact Hlo_valid|];split;[exact Hhi_valid|];split;[exact Hdelta_valid|];repeat split;lia.
Qed.


Theorem checked_mapped_loop_execution_total : forall iw cfg context base facts env memory lower upper step induction body geometry fuel,
  check_execution_context iw context=Returned tt ->
  check_mapped_loop_geometry iw facts lower upper step geometry=true ->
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
  destruct (checked_mapped_loop_geometry _ _ _ _ _ _ _ _ _ _ Hgeometry Henv)
    as [actual_lower [actual_upper [Elower [Eupper [Estep [Hlowerbits [Hupperbits [Hstepbits [Hlower [Hlowerbound [Hupper [Hstep Hlast]]]]]]]]]]]].
  pose (runner:=admitted_loop_runner iw cfg context fuel env induction body).
  pose (invariant:=fun (values:list runtime_binding) (state:byte_memory)=>values=[] /\ memory_initialized_extension base state).
  assert (Hiteration:forall current carried state,
    geometry_lower geometry<=current<actual_upper -> runtime_arguments_check iw [] carried=true -> invariant carried state ->
    exists next final,runner current carried state=Returned (next,final) /\ runtime_arguments_check iw [] next=true /\ invariant next final).
  { intros current carried state Hcurrent Htypes [Ecarried Hstate];subst carried.
    destruct (checked_loop_iteration_total iw cfg context base facts env state induction body geometry current fuel
      Hcontext Hbody Henv Hstate ltac:(lia) ltac:(lia) Hbodyfuel) as [final [Efinal Hfinal]].
    exists [],final;split;[exact Efinal|];split;[reflexivity|split;[reflexivity|exact Hfinal]]. }
  assert (Hbudget:(loop_budget actual_lower actual_upper<=fuel)%nat).
  { unfold loop_budget in *;lia. }
  pose proof (index_half_modulus iw) as Hwidth.
  destruct (run_typed_for_total runtime_binding fuel iw (runtime_arguments_check iw []) runner invariant
    (geometry_lower geometry) actual_upper (geometry_step geometry) actual_lower [] memory
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Hbudget eq_refl ltac:(split;[reflexivity|exact Hmemory]) Hiteration)
    as [out [final [Erun [Htypes [Eout Hfinal]]]]];subst out.
  exists final;split;[|exact Hfinal].
  unfold eval_instruction_in_context;rewrite Hcontext;cbn [bind_execution];unfold lookup_scalar;rewrite Elower;
    cbn [bind_execution];rewrite Eupper;cbn [bind_execution];rewrite Estep;cbn [bind_execution lookup_bindings].
  unfold eval_runtime_for,eval_typed_for.
  assert (Harguments:scalar_arguments_check iw [Index;Index;Index]
    [Bits Index actual_lower;Bits Index actual_upper;Bits Index (geometry_step geometry)]=true).
  { cbn [scalar_arguments_check value_type];rewrite (proj2 (scalar_type_eqb_spec _ _) eq_refl),
      (proj2 (value_wfb_spec _ _) Hlowerbits),(proj2 (value_wfb_spec _ _) Hupperbits),
      (proj2 (value_wfb_spec _ _) Hstepbits);reflexivity. }
  rewrite Harguments;cbn [runtime_arguments_check andb].
  rewrite (signed_nonnegative_index iw actual_lower ltac:(lia)),(signed_nonnegative_index iw actual_upper ltac:(lia)),
    (signed_nonnegative_index iw (geometry_step geometry) ltac:(lia)).
  rewrite (proj2 (Z.ltb_lt 0 (geometry_step geometry)) ltac:(lia)).
  change (bind_instruction_results env [] (run_typed_for fuel iw (runtime_arguments_check iw []) runner
    actual_lower actual_upper (geometry_step geometry) [] memory)=Returned (env,final)).
  rewrite Erun;reflexivity.
Qed.

Theorem checked_mapped_loop_execution_with_floats_total : forall iw cfg context base facts ffacts env memory lower upper step induction body geometry fuel,
  check_execution_context iw context = Returned tt ->
  check_mapped_loop_geometry iw facts lower upper step geometry = true ->
  check_loop_body_with_floats iw facts ffacts induction body geometry = true ->
  admission_environment_models iw cfg (execution_access_context context) base facts env ->
  float_env_models env ffacts ->
  memory_initialized_extension base memory ->
  (admission_sequence_size body <= fuel)%nat ->
  (loop_budget (geometry_lower geometry) (geometry_upper_bound geometry) <= fuel)%nat ->
  exists final,
    eval_instruction_in_context iw cfg context fuel (eval_region_in_context fuel iw cfg context)
      (ForInstruction lower upper step induction [] [] [] [] body) env memory = Returned (env, final) /\
    memory_initialized_extension base final.
Proof.
  intros iw cfg context base facts ffacts env memory lower upper step induction body geometry fuel
    Hcontext Hgeometry Hbody Henv Hff Hmemory Hbodyfuel Hloopfuel.
  destruct (checked_mapped_loop_geometry _ _ _ _ _ _ _ _ _ _ Hgeometry Henv)
    as [actual_lower [actual_upper [Elower [Eupper [Estep [Hlowerbits [Hupperbits [Hstepbits [Hlower [Hlowerbound [Hupper [Hstep Hlast]]]]]]]]]]]].
  pose (runner := admitted_loop_runner iw cfg context fuel env induction body).
  pose (invariant := fun (values : list runtime_binding) (state : byte_memory) => values = [] /\ memory_initialized_extension base state).
  assert (Hiteration : forall current carried state,
    geometry_lower geometry <= current < actual_upper -> runtime_arguments_check iw [] carried = true -> invariant carried state ->
    exists next final, runner current carried state = Returned (next, final) /\ runtime_arguments_check iw [] next = true /\ invariant next final).
  { intros current carried state Hcurrent Htypes [Ecarried Hstate]; subst carried.
    destruct (checked_loop_iteration_with_floats_total iw cfg context base facts ffacts env state induction body geometry current fuel
      Hcontext Hbody Henv Hff Hstate ltac:(lia) ltac:(lia) Hbodyfuel) as [final [Efinal Hfinal]].
    exists [], final; split; [exact Efinal|]; split; [reflexivity|split; [reflexivity | exact Hfinal]]. }
  assert (Hbudget : (loop_budget actual_lower actual_upper <= fuel)%nat) by (unfold loop_budget in *; lia).
  pose proof (index_half_modulus iw) as Hwidth.
  destruct (run_typed_for_total runtime_binding fuel iw (runtime_arguments_check iw []) runner invariant
    (geometry_lower geometry) actual_upper (geometry_step geometry) actual_lower [] memory
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Hbudget eq_refl ltac:(split; [reflexivity | exact Hmemory]) Hiteration)
    as [out [final [Erun [Htypes [Eout Hfinal]]]]]; subst out.
  exists final; split; [|exact Hfinal].
  unfold eval_instruction_in_context; rewrite Hcontext; cbn [bind_execution]; unfold lookup_scalar; rewrite Elower;
    cbn [bind_execution]; rewrite Eupper; cbn [bind_execution]; rewrite Estep; cbn [bind_execution lookup_bindings].
  unfold eval_runtime_for, eval_typed_for.
  assert (Harguments : scalar_arguments_check iw [Index; Index; Index]
    [Bits Index actual_lower; Bits Index actual_upper; Bits Index (geometry_step geometry)] = true).
  { cbn [scalar_arguments_check value_type]; rewrite (proj2 (scalar_type_eqb_spec _ _) eq_refl),
      (proj2 (value_wfb_spec _ _) Hlowerbits), (proj2 (value_wfb_spec _ _) Hupperbits),
      (proj2 (value_wfb_spec _ _) Hstepbits); reflexivity. }
  rewrite Harguments; cbn [runtime_arguments_check andb].
  rewrite (signed_nonnegative_index iw actual_lower ltac:(lia)), (signed_nonnegative_index iw actual_upper ltac:(lia)),
    (signed_nonnegative_index iw (geometry_step geometry) ltac:(lia)).
  rewrite (proj2 (Z.ltb_lt 0 (geometry_step geometry)) ltac:(lia)).
  change (bind_instruction_results env [] (run_typed_for fuel iw (runtime_arguments_check iw []) runner
    actual_lower actual_upper (geometry_step geometry) [] memory) = Returned (env, final)).
  rewrite Erun; reflexivity.
Qed.
