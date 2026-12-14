(** * Complete local replacements under independent void output loops.
    The invariant includes initialized caller memory, so inner replacements
    cannot invent readable scratch or silently forget writes by earlier outputs. *)
From Stdlib Require Import Lists.List ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeStructured Structured StructuredIR SequenceAdmission.
From Kcert.Spec.machine Require Import ByteMemory MemoryTotality LaunchContext.
From Kcert.Analyses Require Import memory.RankOneAccess admission.LoopAdmission admission.MappedLoopAdmission
 contextual.ContextualAdmission contextual.ContextualValueAdmission execution.OrdinaryLoopResults
 execution.TerminalValueLoopExecution rewrite.AdmittedReplacement.
Import ListNotations.
Open Scope Z_scope.

Lemma void_for_initialized_joint_completion : forall first_fuel second_fuel iw(first second:typed_loop_body runtime_binding)
 lower upper step index memory out final other last(invariant:byte_memory->Prop),
 0<step->lower<=index->invariant memory->
 (forall i current next written,i>=lower->i<upper->invariant current->
   first i [] current=Returned(next,written)->next=[] /\ invariant written)->
 (forall i current first_out first_memory second_out second_memory,i>=lower->i<upper->invariant current->
   first i [] current=Returned(first_out,first_memory)->second i [] current=Returned(second_out,second_memory)->
   first_out=second_out /\ first_memory=second_memory)->
 run_runtime_for first_fuel iw [] first index upper step [] memory=Returned(out,final)->
 run_runtime_for second_fuel iw [] second index upper step [] memory=Returned(other,last)->
 out=other /\ final=last.
Proof.
 intros first_fuel;induction first_fuel as[|first_fuel IH];intros second_fuel iw first second lower upper step index memory out final other last invariant Positive Lower Initial Preserve Bodies First Second;
 unfold run_runtime_for in First,Second;
 destruct(index<?upper)eqn:Active.
 - cbn[run_runtime_for run_typed_for]in First;rewrite Active in First;discriminate.
 - rewrite(run_typed_for_zero_iterations runtime_binding(runtime_arguments_check iw [])0 iw first index upper step [] memory(proj1(Z.ltb_ge _ _)Active))in First.
   rewrite(run_typed_for_zero_iterations runtime_binding(runtime_arguments_check iw [])second_fuel iw second index upper step [] memory(proj1(Z.ltb_ge _ _)Active))in Second.
   inversion First;inversion Second;subst;auto.
 - destruct second_fuel as[|second_fuel];cbn[run_runtime_for run_typed_for]in Second;rewrite Active in Second;[discriminate|].
   cbn[run_runtime_for run_typed_for]in First;rewrite Active in First.
   destruct(signed_index_rangeb iw(index+step));[|discriminate].
   unfold check_runtime_region_result,check_typed_region_result in First,Second.
   destruct(first index [] memory)as[[next written]|r| |r|r]eqn:Head;cbn[bind_execution]in First;try discriminate.
   destruct(Preserve index memory next written ltac:(lia)(proj1(Z.ltb_lt _ _)Active)Initial Head)as[-> Written].
   cbn[runtime_arguments_check bind_execution]in First.
   destruct(second index [] memory)as[[after changed]|r| |r|r]eqn:Other;cbn[bind_execution]in Second;try discriminate.
   destruct(Bodies index memory [] written after changed ltac:(lia)(proj1(Z.ltb_lt _ _)Active)Initial Head Other)as[<- <-].
   cbn[runtime_arguments_check bind_execution]in Second.
   eapply(IH second_fuel iw first second lower upper step(index+step)written out final other last invariant);[exact Positive|lia|exact Written|exact Preserve|exact Bodies|exact First|exact Second].
 - rewrite(run_typed_for_zero_iterations runtime_binding(runtime_arguments_check iw [])(S first_fuel)iw first index upper step [] memory(proj1(Z.ltb_ge _ _)Active))in First.
   rewrite(run_typed_for_zero_iterations runtime_binding(runtime_arguments_check iw [])second_fuel iw second index upper step [] memory(proj1(Z.ltb_ge _ _)Active))in Second.
   inversion First;inversion Second;subst;auto.
Qed.

Definition admitted_void_loop iw scope facts lower upper step induction body candidate geometry localfacts
 (Geometry:check_mapped_loop_geometry iw facts lower upper step geometry=true)
 (Induction:admission_bind facts induction(AdmissionIndex(geometry_lower geometry)(geometry_upper_bound geometry))=Some localfacts)
 (nested:admitted_region_rewrite iw scope YieldExit localfacts [] body candidate):
 admitted_instruction_rewrite iw scope facts
 (ForInstruction lower upper step induction [] [] [] [] body)
 (ForInstruction lower upper step induction [] [] [] [] candidate).
Proof.
 refine {|rewrite_instruction_source:=contextual_typed_bounded_loop iw scope facts lower upper step induction [] [] [] [] body
 geometry localfacts localfacts facts Geometry Induction eq_refl eq_refl eq_refl(rewrite_region_source _ _ _ _ _ _ _ nested)|}.
 intros cfg context base env memory first_fuel second_fuel local final other last Scope Context Models Init First Second.
 destruct(checked_mapped_loop_geometry _ _ _ _ _ _ _ _ _ _ Geometry Models)
 as[lo[hi[Lo[Hi[Step[LoBits[HiBits[StepBits[Lower[LoBound[Upper[Positive Last]]]]]]]]]]]].
 destruct(actual_loop_runtime_result first_fuel iw cfg context lower upper step induction [] [] [] [] body env memory local final lo hi(geometry_step geometry)[] Context Lo Hi Step eq_refl First)
 as[left[Left BindLeft]].
 destruct(actual_loop_runtime_result second_fuel iw cfg context lower upper step induction [] [] [] [] candidate env memory other last lo hi(geometry_step geometry)[] Context Lo Hi Step eq_refl Second)
 as[right[Right BindRight]].
 rewrite(signed_nonnegative_index iw lo ltac:(lia)),(signed_nonnegative_index iw hi ltac:(lia)),
 (signed_nonnegative_index iw(geometry_step geometry)ltac:(lia))in Left,Right.
 assert(Entry:forall i current,geometry_lower geometry<=i<hi->memory_initialized_extension base current->
  exists bound,bind_runtime_values env[induction][ScalarBinding(make_bits iw Index i)]=Returned bound /\
   admission_environment_models iw cfg(execution_access_context context)base localfacts bound).
 { intros i current Range Initialized.
   assert(Valid:value_well_formed iw(Bits Index i)).
   { unfold value_well_formed;pose proof(index_half_modulus iw);lia. }
   assert(Value:admission_binding_models iw cfg(execution_access_context context)base
    (AdmissionIndex(geometry_lower geometry)(geometry_upper_bound geometry))(ScalarBinding(make_bits iw Index i))).
   { exists i;unfold make_bits;rewrite(normalize_bits_small _ _ _ Valid);split;[reflexivity|split;[exact Valid|lia]]. }
   destruct(admission_bind_sound _ _ _ _ _ _ _ _ _ _ Induction Models Value)as[bound[Bind Bound]].
   exists bound;split;[cbn[bind_runtime_values];rewrite Bind;reflexivity|exact Bound]. }
 assert(Preserve:forall i current next written,i>=geometry_lower geometry->i<hi->memory_initialized_extension base current->
  ordinary_terminal_loop_body first_fuel iw cfg context env induction [] [] body i [] current=Returned(next,written)->
  next=[] /\ memory_initialized_extension base written).
 { intros i current next written Low High Initialized Run.
   destruct(Entry i current ltac:(lia)Initialized)as[bound[Bind Bound]].
   unfold ordinary_terminal_loop_body in Run;rewrite Bind in Run;cbn[bind_execution]in Run.
   destruct(completed_value_region_models _ _ _ _ _ _(rewrite_region_source _ _ _ _ _ _ _ nested)
    _ _ _ _ _ _ _ _ Scope Context Bound Initialized Run)as[Types Written].
   inversion Types;auto. }
 assert(Bodies:forall i current first_out first_memory second_out second_memory,
  i>=geometry_lower geometry->i<hi->memory_initialized_extension base current->
  ordinary_terminal_loop_body first_fuel iw cfg context env induction [] [] body i [] current=Returned(first_out,first_memory)->
  ordinary_terminal_loop_body second_fuel iw cfg context env induction [] [] candidate i [] current=Returned(second_out,second_memory)->
  first_out=second_out /\ first_memory=second_memory).
 { intros i current first_out first_memory second_out second_memory Low High Initialized Run Candidate.
   destruct(Entry i current ltac:(lia)Initialized)as[bound[Bind Bound]].
   unfold ordinary_terminal_loop_body in Run,Candidate;rewrite Bind in Run,Candidate;cbn[bind_execution]in Run,Candidate.
   eapply(rewrite_region_joint _ _ _ _ _ _ _ nested);eassumption. }
 destruct(void_for_initialized_joint_completion first_fuel second_fuel iw _ _
  (geometry_lower geometry)hi(geometry_step geometry)lo memory left final right last(memory_initialized_extension base)
  ltac:(lia)ltac:(lia)Init Preserve Bodies Left Right)as[Same Memory].
 subst right last;rewrite BindLeft in BindRight;injection BindRight;auto.
Defined.
