(** * Compose a bounded serial loop with an arbitrary admitted body.
    Nested bodies use the same semantic certificate as the source region. *)
From Stdlib Require Import Lists.List ZArith.ZArith NArith.NArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeTypes RuntimeStructured
  StructuredIR SequenceAdmission LoopTotality.
From Kcert.Spec.machine Require Import ByteMemory MemoryTotality LaunchContext.
From Kcert.Analyses Require Import memory.RankOneAccess admission.LoopAdmission admission.AdmissionCertificate.
Import ListNotations.
Open Scope Z_scope.

Theorem composed_loop_iteration_total : forall iw cfg context base facts env memory induction body geometry index fuel localfacts
  (checked:region_admission iw YieldExit localfacts body),
  check_execution_context iw context=Returned tt ->
  admission_bind facts induction (AdmissionIndex (geometry_lower geometry) (geometry_upper_bound geometry))=Some localfacts ->
  admission_environment_models iw cfg (execution_access_context context) base facts env ->
  memory_initialized_extension base memory ->
  geometry_lower geometry<=index<geometry_upper_bound geometry ->
  0<=index<scalar_half iw Index -> (N.to_nat (region_admission_budget _ _ _ _ checked)<=fuel)%nat ->
  exists final,
    bind_execution (bind_runtime_values env [induction] [ScalarBinding (make_bits iw Index index)])
      (fun local=>eval_region_in_context fuel iw cfg context YieldExit [] body local memory)=Returned ([],final) /\
    memory_initialized_extension base final.
Proof.
  intros iw cfg context base facts env memory induction body geometry index fuel localfacts checked Hcontext Ebindfacts Henv Hmemory Hbounds Hindex Hfuel.
  assert (Hindexvalid:value_well_formed iw (Bits Index index)).
  { unfold value_well_formed;pose proof (index_half_modulus iw);lia. }
  assert (Hvalue:admission_binding_models iw cfg (execution_access_context context) base
    (AdmissionIndex (geometry_lower geometry) (geometry_upper_bound geometry))
    (ScalarBinding (make_bits iw Index index))).
  { exists index;unfold make_bits;rewrite (normalize_bits_small _ _ _ Hindexvalid);auto. }
  destruct (admission_bind_sound _ _ _ _ _ _ _ _ _ _ Ebindfacts Henv Hvalue) as [local [Ebind Hlocal]].
  destruct (region_admission_total _ _ _ _ checked cfg context base local memory fuel
    Hcontext Hlocal Hmemory Hfuel) as [final [Efinal Hfinal]].
  exists final;split;[|exact Hfinal].
  cbn [bind_runtime_values];rewrite Ebind;cbn [bind_execution];exact Efinal.
Qed.

Definition admit_bounded_loop iw facts lower upper step induction body geometry localfacts
  (Hgeometry:check_loop_geometry iw facts lower upper step geometry=true)
  (Ebindfacts:admission_bind facts induction
    (AdmissionIndex (geometry_lower geometry) (geometry_upper_bound geometry))=Some localfacts)
  (checked:region_admission iw YieldExit localfacts body) :
  instruction_admission iw facts (ForInstruction lower upper step induction [] [] [] [] body).
Proof.
  refine {|instruction_admission_budget:=N.max (region_admission_budget _ _ _ _ checked)
    (Z.to_N (Z.max 0 (geometry_upper_bound geometry-geometry_lower geometry)));
    instruction_admission_next:=facts|}.
  intros cfg context base env memory fuel Hcontext Henv Hmemory Hfuel.
  rewrite N2Nat.inj_max,Z_N_nat in Hfuel.
  assert (Hbodyfuel:(N.to_nat (region_admission_budget _ _ _ _ checked)<=fuel)%nat).
  { pose proof (Nat.le_max_l (N.to_nat (region_admission_budget _ _ _ _ checked))
      (Z.to_nat (Z.max 0 (geometry_upper_bound geometry-geometry_lower geometry))));lia. }
  assert (Hloopfuel:(loop_budget (geometry_lower geometry) (geometry_upper_bound geometry)<=fuel)%nat).
  { unfold loop_budget;pose proof (Nat.le_max_r (N.to_nat (region_admission_budget _ _ _ _ checked))
      (Z.to_nat (Z.max 0 (geometry_upper_bound geometry-geometry_lower geometry))));lia. }
  destruct (checked_loop_geometry _ _ _ _ _ _ _ _ _ _ Hgeometry Henv)
    as [actual_upper [Elower [Eupper [Estep [Hlowerbits [Hupperbits [Hstepbits [Hlower [Hupper [Hstep Hlast]]]]]]]]]].
  pose (runner:=admitted_loop_runner iw cfg context fuel env induction body).
  pose (invariant:=fun (values:list runtime_binding) (state:byte_memory)=>values=[] /\ memory_initialized_extension base state).
  assert (Hiteration:forall current carried state,
    geometry_lower geometry<=current<actual_upper -> runtime_arguments_check iw [] carried=true -> invariant carried state ->
    exists next final,runner current carried state=Returned (next,final) /\ runtime_arguments_check iw [] next=true /\ invariant next final).
  { intros current carried state Hcurrent Htypes [Ecarried Hstate];subst carried.
    destruct (composed_loop_iteration_total iw cfg context base facts env state induction body geometry current fuel localfacts checked
      Hcontext Ebindfacts Henv Hstate ltac:(lia) ltac:(lia) Hbodyfuel) as [final [Efinal Hfinal]].
    exists [],final;split;[exact Efinal|];split;[reflexivity|split;[reflexivity|exact Hfinal]]. }
  assert (Hbudget:(loop_budget (geometry_lower geometry) actual_upper<=fuel)%nat).
  { unfold loop_budget in *;lia. }
  pose proof (index_half_modulus iw) as Hwidth.
  destruct (run_typed_for_total runtime_binding fuel iw (runtime_arguments_check iw []) runner invariant
    (geometry_lower geometry) actual_upper (geometry_step geometry) (geometry_lower geometry) [] memory
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Hbudget eq_refl ltac:(split;[reflexivity|exact Hmemory]) Hiteration)
    as [out [final [Erun [Htypes [Eout Hfinal]]]]];subst out.
  exists env,final;split;[|split;[exact Henv|exact Hfinal]].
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
Defined.
