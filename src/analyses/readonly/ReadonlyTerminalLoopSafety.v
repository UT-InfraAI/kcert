(** * Actual generated readonly For control enters the publication phase.
    The constructor checks geometry, carries, source operand facts, and body
    admission. Its result is a residual capability for the actual loop frame. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics ExecutionOutcome RuntimeStructured StructuredIR SequenceAdmission
  FloatingTransportTotality.
From Kcert.Spec.machine Require Import ByteMemory MemoryTotality LaunchContext ThreadStep.
From Kcert.Analyses Require Import memory.RankOneAccess admission.LoopAdmission admission.MappedLoopAdmission admission.ProgramAdmission contextual.ContextualAdmission admission.ValueRegionAdmission readonly.ReadonlyRegion admission.OwnedBlockLocalAdmission readonly.ReadonlyValueRegion admission.ValueSuffixControlAdmission readonly.ReadonlyValueSuffix readonly.ReadonlySuffixEffects readonly.ReadonlySuffixSafety.
Import ListNotations.
Open Scope Z_scope.
Record checked_terminal_value_loop iw scope facts lower upper stride induction arguments initial results types body:={
  terminal_loop_geometry:loop_geometry;
  terminal_loop_induction_facts:admission_facts;
  terminal_loop_local_facts:admission_facts;
  terminal_loop_result_facts:admission_facts;
  terminal_loop_geometry_checked:check_mapped_loop_geometry iw facts lower upper stride terminal_loop_geometry=true;
  terminal_loop_induction_binding:admission_bind facts induction
    (AdmissionIndex(geometry_lower terminal_loop_geometry)(geometry_upper_bound terminal_loop_geometry))=Some terminal_loop_induction_facts;
  terminal_loop_arguments_binding:admission_bind_typed terminal_loop_induction_facts arguments types=Some terminal_loop_local_facts;
  terminal_loop_results_binding:admission_bind_typed facts results types=Some terminal_loop_result_facts;
  terminal_loop_initial_checked:admission_runtime_operands_check facts initial types=true;
  terminal_loop_body_checked:checked_readonly_value_region iw scope YieldExit terminal_loop_local_facts types body;
}.
Definition certify_terminal_value_loop iw scope
  (checker:forall facts instruction,option(contextual_instruction_admission iw scope facts instruction))
  facts lower upper stride induction arguments initial results types body
  :option(checked_terminal_value_loop iw scope facts lower upper stride induction arguments initial results types body).
Proof.
  destruct(derive_loop_geometry facts lower upper stride)as [geometry|];[|exact None].
  destruct(check_mapped_loop_geometry iw facts lower upper stride geometry)eqn:Geometry;[|exact None].
  destruct(admission_bind facts induction(AdmissionIndex(geometry_lower geometry)(geometry_upper_bound geometry)))
    as [inductionfacts|]eqn:Induction;[|exact None].
  destruct(admission_bind_typed inductionfacts arguments types)as [localfacts|]eqn:Arguments;[|exact None].
  destruct(admission_bind_typed facts results types)as [resultfacts|]eqn:Results;[|exact None].
  destruct(admission_runtime_operands_check facts initial types)eqn:Initial;[|exact None].
  destruct(certify_readonly_value_region iw scope checker YieldExit localfacts types body)as [Body|];[|exact None].
  exact(Some{|terminal_loop_geometry:=geometry;terminal_loop_induction_facts:=inductionfacts;
    terminal_loop_local_facts:=localfacts;terminal_loop_result_facts:=resultfacts;
    terminal_loop_geometry_checked:=Geometry;terminal_loop_induction_binding:=Induction;
    terminal_loop_arguments_binding:=Arguments;terminal_loop_results_binding:=Results;
    terminal_loop_initial_checked:=Initial;terminal_loop_body_checked:=Body|}).
Defined.
Lemma readonly_suffix_begin_terminal_loop : forall ids following rootenv iw induction arguments types body lower upper stride values active,
  readonly_regionb body=true ->
  begin_loop iw(phase_local_parent ids following rootenv)induction arguments types body lower upper stride values FinishThread=Returned active ->
  readonly_suffix_control ids following rootenv active.
Proof.
  intros ids following rootenv iw induction arguments types body lower upper stride values active Body E;unfold begin_loop in E;cbn [phase_local_parent resume_results]in E.
  destruct(Nat.eqb(length arguments)(length types)&&Nat.eqb(length ids)(length types));[|discriminate].
  destruct(scalar_arguments_check iw [Index;Index;Index][lower;upper;stride]&&runtime_arguments_check iw types values);[|discriminate].
  destruct lower,upper,stride;try discriminate;destruct(0<?signed_bits iw Index bits1);[|discriminate].
  eapply readonly_suffix_enter_terminal_loop;[exact Body|exact E].
Qed.
Theorem checked_terminal_value_loop_step : forall iw scope facts lower upper stride induction arguments initial results types body
    (checked:checked_terminal_value_loop iw scope facts lower upper stride induction arguments initial results types body)
    cfg context base env memory following
    (Models:admission_environment_models iw cfg(execution_access_context context)base facts env),
  check_execution_context iw context=Returned tt ->exists active,
  step_thread iw cfg context
    (ThreadRunning ReturnExit [] (RegionDo(ForInstruction lower upper stride induction arguments initial results types body)following)env FinishThread)
    memory=Returned(active,memory) /\
  admitted_readonly_suffix_control iw scope cfg context base
    (readonly_value_suffix iw cfg context base types results following facts
      (terminal_loop_result_facts _ _ _ _ _ _ _ _ _ _ _ _ checked)env
      (terminal_loop_results_binding _ _ _ _ _ _ _ _ _ _ _ _ checked)Models)active.
Proof.
  intros iw scope facts lower upper stride induction arguments initial results types body checked cfg context base env memory following Models Context.
  destruct checked as [geometry inductionfacts localfacts resultfacts Geometry Induction Arguments Results Initial Body].
  destruct(checked_mapped_loop_geometry _ _ _ _ _ _ _ _ _ _ Geometry Models)
    as [lo[hi[Lower[Upper[Stride[LowerBits[UpperBits[StrideBits[LowerRange[LowerBound[UpperRange[Step Last]]]]]]]]]]]].
  destruct(admission_runtime_operands_sound _ _ _ _ _ _ _ _ Initial Models)as [values[Values Defined]].
  set(sink:=readonly_value_suffix iw cfg context base types results following facts resultfacts env Results Models).
  destruct(suffix_value_enter_terminal_loop_admitted iw scope cfg context base sink induction arguments body geometry
    inductionfacts localfacts hi lo values Induction Arguments(readonly_value_tree _ _ _ _ _ _ Body)
    LowerRange UpperRange Step Last Defined)as [active[Entered Typed]].
  assert(Begun:begin_loop iw(phase_local_parent results following env)induction arguments types body
    (Bits Index lo)(Bits Index hi)(Bits Index(geometry_step geometry))values FinishThread=Returned active).
  { unfold begin_loop;cbn [phase_local_parent resume_results].
    rewrite(admission_bind_typed_length _ _ _ _ Arguments),(admission_bind_typed_length _ _ _ _ Results),Nat.eqb_refl;cbn [andb].
    assert(ScalarChecked:scalar_arguments_check iw [Index;Index;Index]
      [Bits Index lo;Bits Index hi;Bits Index(geometry_step geometry)]=true).
    { cbn [scalar_arguments_check value_type];rewrite(proj2(value_wfb_spec _ _)LowerBits),
        (proj2(value_wfb_spec _ _)UpperBits),(proj2(value_wfb_spec _ _)StrideBits);reflexivity. }
    rewrite ScalarChecked,(defined_runtime_arguments_checked _ _ _ Defined);cbn [andb].
    rewrite(signed_nonnegative_index iw lo ltac:(lia)),(signed_nonnegative_index iw hi ltac:(lia)),
      (signed_nonnegative_index iw(geometry_step geometry)ltac:(lia)),(proj2(Z.ltb_lt _ _)(proj1 Step)).
    exact Entered. }
  exists active;split.
  - unfold step_thread;rewrite Context;cbn [bind_execution];unfold lookup_scalar;rewrite Lower;cbn [bind_execution];
      rewrite Upper;cbn [bind_execution];rewrite Stride;cbn [bind_execution];rewrite Values;cbn [bind_execution].
    change(bind_execution(begin_loop iw(phase_local_parent results following env)induction arguments types body
      (Bits Index lo)(Bits Index hi)(Bits Index(geometry_step geometry))values FinishThread)
      (fun next=>Returned(next,memory))=Returned(active,memory));rewrite Begun;reflexivity.
  - constructor;[exact Typed|].
    eapply readonly_suffix_begin_terminal_loop;[exact(readonly_value_effect _ _ _ _ _ _ Body)|exact Begun].
Qed.
