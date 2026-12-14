(** source-derived facts at every completed typed loop iteration. *)
From Stdlib Require Import Lists.List ZArith.ZArith NArith.NArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics ExecutionOutcome RuntimeBinding
  RuntimeTypes RuntimeStructured Structured StructuredIR SequenceAdmission FloatingTransportTotality.
From Kcert.Spec.machine Require Import ByteMemory MemoryTotality LaunchContext ThreadStep.
From Kcert.Analyses Require Import execution.ExecutionBudget admission.ValueRegionAdmission admission.LoopAdmission memory.RankOneAccess base.BoundedEnvironment execution.BoundedStructured base.BoundedBindingDomain.
Import ListNotations.
Open Scope Z_scope.

Theorem value_admission_after_completed_execution : forall iw expected facts types body
  (checked:value_region_admission iw expected facts types body) cfg context base env memory fuel values final,
  check_execution_context iw context=Returned tt ->
  admission_environment_models iw cfg (execution_access_context context) base facts env ->
  memory_initialized_extension base memory ->
  eval_region_in_context fuel iw cfg context expected types body env memory=Returned (values,final) ->
  Forall2 (defined_runtime_value iw) types values /\ memory_initialized_extension base final.
Proof.
  intros iw expected facts types body checked cfg context base env memory fuel values final Context Models Memory Executed.
  pose (budget:=Nat.max fuel (N.to_nat (value_region_admission_budget _ _ _ _ _ checked))).
  destruct (value_region_admission_total _ _ _ _ _ checked cfg context base env memory budget Context Models Memory
    ltac:(unfold budget;apply Nat.le_max_r)) as [actual [state [Actual Rest]]].
  pose proof (region_budget_complete fuel budget iw cfg context expected types body env memory values final
    ltac:(unfold budget;apply Nat.le_max_l) Executed) as Same.
  rewrite Same in Actual;inversion Actual;subst;exact Rest.
Qed.

Theorem run_typed_for_invariant_budget_complete : forall A fuel next_fuel iw check
    (first second:typed_loop_body A) (P:list A->byte_memory->Prop) lower upper,
  (fuel<=next_fuel)%nat ->
  (forall index values memory out final, lower<=index<upper -> P values memory ->
    first index values memory=Returned (out,final) ->
    second index values memory=Returned (out,final) /\ P out final) ->
  forall index step values memory out final,
  lower<=index -> 0<step -> P values memory ->
  run_typed_for fuel iw check first index upper step values memory=Returned (out,final) ->
  run_typed_for next_fuel iw check second index upper step values memory=Returned (out,final).
Proof.
  intros A fuel;induction fuel as [|fuel IH];
    intros next_fuel iw check first second P lower upper Fuel Body index step values memory out final Lower Step Invariant Executed.
  - cbn [run_typed_for] in Executed;destruct (index <? upper) eqn:Active;[discriminate|].
    destruct next_fuel;cbn [run_typed_for];rewrite Active;exact Executed.
  - destruct next_fuel as [|next_fuel];[lia|].
    cbn [run_typed_for] in Executed |- *;destruct (index <? upper) eqn:Active;[|exact Executed].
    apply Z.ltb_lt in Active.
    destruct (signed_index_rangeb iw (index+step));[|discriminate].
    unfold check_typed_region_result in Executed |- *.
    destruct (first index values memory) as [[next state]|reason| |reason|reason] eqn:First;
      cbn [bind_execution] in Executed;try discriminate.
    destruct (Body index values memory next state ltac:(lia) Invariant First) as [Second Next].
    rewrite Second;cbn [bind_execution].
    destruct (check next);cbn [bind_execution] in Executed |- *;[|discriminate].
    eapply IH;[lia|exact Body|lia|exact Step|exact Next|exact Executed].
Qed.

Theorem for_admitted_body_budget_complete : forall iw cfg context fuel extra bound facts base env memory
    lower upper step induction arguments initial results types first_body second_body geometry inductionfacts bodyfacts
    (checked:value_region_admission iw YieldExit bodyfacts types first_body) local final,
  check_loop_geometry iw facts lower upper step geometry=true ->
  admission_bind facts induction (AdmissionIndex (geometry_lower geometry) (geometry_upper_bound geometry))=Some inductionfacts ->
  admission_bind_typed inductionfacts arguments types=Some bodyfacts ->
  admission_runtime_operands_check facts initial types=true ->
  check_execution_context iw context=Returned tt ->
  admission_environment_models iw cfg (execution_access_context context) base facts env ->
  memory_initialized_extension base memory -> environment_absent_above bound env ->
  identities_below bound (induction::arguments) ->
  (forall body_env state values after,
    admission_environment_models iw cfg (execution_access_context context) base bodyfacts body_env ->
    environment_absent_above bound body_env -> memory_initialized_extension base state ->
    eval_region_in_context fuel iw cfg context YieldExit types first_body body_env state=Returned (values,after) ->
    eval_region_in_context (extra+fuel)%nat iw cfg context YieldExit types second_body body_env state=Returned (values,after)) ->
  eval_instruction_in_context iw cfg context fuel (eval_region_in_context fuel iw cfg context)
    (ForInstruction lower upper step induction arguments initial results types first_body) env memory=Returned (local,final) ->
  eval_instruction_in_context iw cfg context (extra+fuel)%nat (eval_region_in_context (extra+fuel)%nat iw cfg context)
    (ForInstruction lower upper step induction arguments initial results types second_body) env memory=Returned (local,final).
Proof.
  intros iw cfg context fuel extra bound facts base env memory lower upper step induction arguments initial results types
    first_body second_body geometry inductionfacts bodyfacts checked local final Geometry Induction Arguments Initial
    Context Models Memory Absent Binders Body Executed.
  destruct (checked_loop_geometry _ _ _ _ _ _ _ _ _ _ Geometry Models)
    as [actual_upper [Lower [Upper [Step [LowerValid [UpperValid [StepValid [LowerBounds [UpperBounds [StepBounds Last]]]]]]]]]].
  destruct (admission_runtime_operands_sound _ _ _ _ _ _ _ _ Initial Models) as [values [Values Defined]].
  pose proof (defined_runtime_arguments_checked _ _ _ Defined) as Types.
  unfold eval_instruction_in_context in Executed |- *;rewrite Context;rewrite Context in Executed;
    cbn [bind_execution] in Executed |- *.
  unfold lookup_scalar in Executed |- *;rewrite Lower,Upper,Step,Values in Executed |- *;
    cbn [bind_execution] in Executed |- *.
  destruct (Nat.eqb (length arguments) (length types) && Nat.eqb (length results) (length types));[|discriminate].
  unfold eval_runtime_for,eval_typed_for in Executed |- *.
  assert (Control:scalar_arguments_check iw [Index;Index;Index]
    [Bits Index (geometry_lower geometry);Bits Index actual_upper;Bits Index (geometry_step geometry)]=true).
  { cbn [scalar_arguments_check value_type];rewrite (proj2 (scalar_type_eqb_spec _ _) eq_refl),
      (proj2 (value_wfb_spec _ _) LowerValid),(proj2 (value_wfb_spec _ _) UpperValid),
      (proj2 (value_wfb_spec _ _) StepValid);reflexivity. }
  rewrite Control,Types in Executed |- *;cbn [andb] in Executed |- *.
  rewrite (signed_nonnegative_index _ _ LowerBounds),
    (signed_nonnegative_index iw actual_upper ltac:(lia)),
    (signed_nonnegative_index iw (geometry_step geometry) ltac:(lia)) in Executed |- *.
  rewrite (proj2 (Z.ltb_lt 0 (geometry_step geometry)) ltac:(lia)) in Executed |- *.
  destruct (run_typed_for fuel iw (runtime_arguments_check iw types) _ _ _ _ _ memory)
    as [[out state]|reason| |reason|reason] eqn:Run;
    cbn [bind_instruction_results bind_execution] in Executed;try discriminate.
  assert (Next:run_typed_for (extra+fuel)%nat iw (runtime_arguments_check iw types)
    (fun current carried state=>bind_execution
      (bind_runtime_values env (induction::arguments) (ScalarBinding (make_bits iw Index current)::carried))
      (fun body_env=>eval_region_in_context (extra+fuel)%nat iw cfg context YieldExit types second_body body_env state))
    (geometry_lower geometry) actual_upper (geometry_step geometry) values memory=Returned (out,state)).
  { eapply run_typed_for_invariant_budget_complete with
      (P:=fun carried state=>Forall2 (defined_runtime_value iw) types carried /\ memory_initialized_extension base state)
      (lower:=geometry_lower geometry) (fuel:=fuel);[lia| |lia|lia|split;assumption|exact Run].
    intros current carried before returned after Range [Carried State] First.
    assert (Valid:value_well_formed iw (Bits Index current)).
    { unfold value_well_formed;pose proof (index_half_modulus iw);lia. }
    assert (Index:admission_binding_models iw cfg (execution_access_context context) base
      (AdmissionIndex (geometry_lower geometry) (geometry_upper_bound geometry))
      (ScalarBinding (make_bits iw Index current))).
    { exists current;unfold make_bits;rewrite (normalize_bits_small _ _ _ Valid);split;[reflexivity|split;[exact Valid|lia]]. }
    destruct (admission_bind_sound _ _ _ _ _ _ _ _ _ _ Induction Models Index) as [withindex [IndexBind IndexModels]].
    destruct (admission_bind_typed_sound _ _ _ _ _ _ _ _ _ _ Arguments Carried IndexModels)
      as [body_env [CarryBind BodyModels]].
    cbn [bind_runtime_values] in First |- *;rewrite IndexBind in First |- *;
      cbn [bind_execution] in First |- *;rewrite CarryBind in First |- *;cbn [bind_execution] in First |- *.
    assert (BodyAbsent:environment_absent_above bound body_env).
    { eapply bounded_runtime_values_absent_above with (ids:=induction::arguments) (env:=env)
        (values:=ScalarBinding (make_bits iw Scalar.Index current)::carried);[exact Binders|exact Absent|].
      cbn [bind_runtime_values];rewrite IndexBind;cbn [bind_execution];exact CarryBind. }
    split;[eapply Body;eassumption|].
    eapply (value_admission_after_completed_execution iw YieldExit bodyfacts types first_body checked);
      [exact Context|exact BodyModels|exact State|exact First]. }
  rewrite Next;cbn [bind_instruction_results bind_execution];exact Executed.
Qed.

