From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics StructuredIR RuntimeBinding RuntimeTypes RuntimeStructured
 ExecutionOutcome FloatingOps FloatingCompute FloatingNumericalBudget.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory LaunchContext AddressBinding.
From Kcert.Spec.problem Require Import NumericalProfiles.
From Kcert.Analyses Require Import halfdot.HalfDotForm halfdot.HalfDotSourceContextTrace halfdot.HalfDotLoopCoverage prefix.PrefixExecution execution.StructuredBindingFrame halfdot.GuardedHalfDotSyntax halfdot.GuardedHalfDotOutput readonly.ReadonlyPrefixReadSetTransport halfdot.GuardedHalfDotLoopCoupling halfdot.GuardedHalfDotLoopCoupling.
From Kcert.Domains.halfdot Require Import HalfDotSourceNumericalContext.
From Kcert.Analyses.numerics Require Import GuardedHalfDotFold.
From Kcert.Domains.halfdot Require Import GuardedHalfDotOutputExecution.
From Kcert.Domains.halfdot Require Import GuardedHalfDotConstructorCoupling.
From Kcert.Numerics.output Require Import GuardedHalfDotOutputNumerics.
From Kcert.Test.ir Require Import GuardedHalfDotOutputExecutionRegression.
Import ListNotations.
Open Scope Z_scope.

Lemma output_all_raw_constructor_facts:forall count left right source_fuel candidate_fuel source_memory candidate_memory,
 memory_headers_equal source_memory candidate_memory->
 guarded_dot_constructor_coupling output_shape output_guard output_ids source_fuel candidate_fuel Index64 output_cfg output_context
 (output_env count left right)(output_env count left right)source_memory candidate_memory.
Proof.
 intros count left right source_fuel candidate_fuel source_memory candidate_memory Headers;constructor.
 - intros fast_fuel constants Prefix index source_seed half_seed valid original candidate SourceBind CandidateBind.
   destruct(guarded_output_actual_constants _ _ _ _ _ _ _ _ _ _ _ Prefix)as(Half&True&Negative&Positive&Memory&Preserve).
   assert(SourceLeft:original 1%nat=Some(FloatingBinding(FloatBits Binary16 left)))
   by(eapply bind_runtime_values_preserves_existing;[exact SourceBind|reflexivity]).
   assert(SourceRight:original 2%nat=Some(FloatingBinding(FloatBits Binary16 right)))
   by(eapply bind_runtime_values_preserves_existing;[exact SourceBind|reflexivity]).
   assert(CandidateLeft:candidate 1%nat=Some(FloatingBinding(FloatBits Binary16 left)))
   by(eapply bind_runtime_values_preserves_existing;[exact CandidateBind|eapply Preserve;reflexivity]).
   assert(CandidateRight:candidate 2%nat=Some(FloatingBinding(FloatBits Binary16 right)))
   by(eapply bind_runtime_values_preserves_existing;[exact CandidateBind|eapply Preserve;reflexivity]).
   split.
   + change(environments_agree_on[1%nat;2%nat]original candidate);intros id[<-|[<-|[]]];congruence.
   + split;[intros id Member;contradiction|].
     split.
     * intros remaining local Empty;cbn[eval_instruction_prefix]in Empty;inversion Empty;subst.
       exists left,right;split;assumption.
     * split;[exact Headers|intros id binding args value event Member;contradiction].
 - intros fast_fuel constants fast_parent half wrapper Prefix Fast WrapperBind index seed original repeated SourceBind RepeatedBind.
   pose proof(instruction_prefix_preserves_existing _ _ _ _ _ _ _ _ _ _ Prefix)as PreserveConstants.
   pose proof(structured_instruction_preserves_existing _ _ _ _ _ _ _ _ _ _ Fast)as PreserveFast.
   pose proof(bind_runtime_values_preserves_existing _ _ _ _ WrapperBind)as PreserveWrapper.
   assert(SourceLeft:original 1%nat=Some(FloatingBinding(FloatBits Binary16 left)))
   by(eapply bind_runtime_values_preserves_existing;[exact SourceBind|reflexivity]).
   assert(SourceRight:original 2%nat=Some(FloatingBinding(FloatBits Binary16 right)))
   by(eapply bind_runtime_values_preserves_existing;[exact SourceBind|reflexivity]).
   assert(RepeatedLeft:repeated 1%nat=Some(FloatingBinding(FloatBits Binary16 left)))
   by(eapply bind_runtime_values_preserves_existing;[exact RepeatedBind|eapply PreserveWrapper;eapply PreserveFast;eapply PreserveConstants;reflexivity]).
   assert(RepeatedRight:repeated 2%nat=Some(FloatingBinding(FloatBits Binary16 right)))
   by(eapply bind_runtime_values_preserves_existing;[exact RepeatedBind|eapply PreserveWrapper;eapply PreserveFast;eapply PreserveConstants;reflexivity]).
   split.
   + change(environments_agree_on[1%nat;2%nat]original repeated);intros id [<-|[<-|[]]];congruence.
   + split;[intros id Member;contradiction|].
     split;[exact Headers|intros id binding args value event Member;contradiction].
Qed.

Definition output_complete_report count left right (source_memory candidate_memory:byte_memory) reference actual :=
 exists samples,
 List.length samples=Z.to_nat count /\
 produce_original_half_dot_operand_context(guarded_loop_form output_shape)50 Index64 output_cfg output_context
 (output_env count left right)14 0 0 count source_memory=
 Returned(Z.to_nat count,source_half_dot_norm samples,source_half_dot_finiteb samples) /\
 (FloatingBinding(FloatBits Binary16 actual)=FloatingBinding(FloatBits Binary16 reference) \/exists ref got norm,
 FloatingBinding(FloatBits Binary16 reference)=FloatingBinding(FloatBits Binary16 ref) /\
 FloatingBinding(FloatBits Binary16 actual)=FloatingBinding(FloatBits Binary16 got) /\
 source_half_dot_norm samples=Some norm /\source_half_dot_finiteb samples=true /\
 floating_budget_equiv Binary16(dot_output_budget DotFP16(Z.to_nat count)norm)ref got).

Lemma output_completed_report_from_actual:forall count left right accumulator reference actual source_memory candidate_memory,
 original_half_dot_source_bounds Index64(output_env count left right)16 17 18=Returned(0,count)->
 (Z.to_nat count<=256)%nat->memory_headers_equal source_memory candidate_memory->
 eval_instruction_in_context Index64 output_cfg output_context 50(eval_region_in_context 50 Index64 output_cfg output_context)
 (guarded_half_dot_source_loop output_shape)(output_env count left right)source_memory=
 Returned(output_source_after count left right accumulator,source_memory)->
 eval_instruction_in_context Index64 output_cfg output_context 8(eval_region_in_context 8 Index64 output_cfg output_context)
 (FloatingInstruction 29(FloatTruncate NearestEven)[20%nat])(output_source_after count left right accumulator)source_memory=
 Returned(output_source_truncated count left right accumulator reference,source_memory)->
 eval_region_in_context 300 Index64 output_cfg output_context YieldExit[FloatingType Binary16]
 output_candidate(output_env count left right)candidate_memory=Returned([FloatingBinding(FloatBits Binary16 actual)],candidate_memory)->
 output_complete_report count left right source_memory candidate_memory reference actual.
Proof.
 intros count left right accumulator reference actual source_memory candidate_memory Bounds Count Headers Source Truncate Candidate.
 destruct(actual_complete_guarded_dot_output output_shape output_guard output_ids 29 50 8 300 Index64 output_cfg output_context
 (output_env count left right)(output_source_after count left right accumulator)(output_source_truncated count left right accumulator reference)
 (output_env count left right)source_memory candidate_memory[FloatingBinding(FloatBits Binary16 actual)]candidate_memory count
 ltac:(vm_compute;reflexivity)ltac:(reflexivity)ltac:(discriminate)ltac:(discriminate)
 ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)ltac:(reflexivity)
 Bounds
 Count ltac:(intros id Member;reflexivity)(output_all_raw_constructor_facts _ _ _ _ _ _ _ Headers)
 Source Truncate Candidate)as(samples&stored&selected&Stored&Values&Final&Length&Prefix&Context&Boundary&Relation).
 assert(StoredValue:stored=FloatingBinding(FloatBits Binary16 reference)).
 { change(Some(FloatingBinding(FloatBits Binary16 reference))=Some stored)in Stored;congruence. }
 assert(SelectedValue:selected=FloatingBinding(FloatBits Binary16 actual))by(congruence).
 subst stored selected;exists samples;split;[exact Length|]. split;[exact Context|exact Relation].
Qed.

Example complete_normal_constructor_budget:output_complete_report 3 15360 16384 output_memory output_memory 17920 17920.
Proof. eapply output_completed_report_from_actual with(accumulator:=1086324736);[vm_compute;reflexivity|vm_compute;repeat constructor|intros id;reflexivity|vm_compute;reflexivity|vm_compute;reflexivity|vm_compute;reflexivity]. Qed.
Example complete_zero_trip_constructor_budget:output_complete_report 0 32256 31744 output_memory output_memory 0 0.
Proof. eapply output_completed_report_from_actual with(accumulator:=0);[vm_compute;reflexivity|vm_compute;repeat constructor|intros id;reflexivity|vm_compute;reflexivity|vm_compute;reflexivity|vm_compute;reflexivity]. Qed.
Example complete_nan_exact_fallback:output_complete_report 2 32256 16384 output_memory output_memory 32256 32256.
Proof. eapply output_completed_report_from_actual with(accumulator:=2143289344);[vm_compute;reflexivity|vm_compute;repeat constructor|intros id;reflexivity|vm_compute;reflexivity|vm_compute;reflexivity|vm_compute;reflexivity]. Qed.
Example complete_large_finite_exact_fallback:output_complete_report 2 22528 16384 output_memory output_memory 24576 24576.
Proof. eapply output_completed_report_from_actual with(accumulator:=1140850688);[vm_compute;reflexivity|vm_compute;repeat constructor|intros id;reflexivity|vm_compute;reflexivity|vm_compute;reflexivity|vm_compute;reflexivity]. Qed.

Example complete_nonzero_rounding_error:output_complete_report 17 15360 11878 output_memory output_memory 16076 16074.
Proof. eapply output_completed_report_from_actual with(accumulator:=1071221760);
 [vm_compute;reflexivity|vm_compute;repeat constructor|intros id;reflexivity|vm_compute;reflexivity|vm_compute;reflexivity|vm_compute;reflexivity]. Qed.
Example complete_nonzero_rounding_error_bound:exists samples norm,
 List.length samples=17%nat /\source_half_dot_norm samples=Some norm /\source_half_dot_finiteb samples=true /\
 floating_budget_equiv Binary16(dot_output_budget DotFP16 17 norm)16076 16074.
Proof.
 destruct complete_nonzero_rounding_error as(samples&Length&Context&Relation).
 destruct Relation as[Exact|(reference&actual&norm&Reference&Actual&Norm&Finite&Bound)];[discriminate Exact|].
 inversion Reference;inversion Actual;subst reference actual.
 exists samples,norm;split;[exact Length|]. split;[exact Norm|]. split;[exact Finite|exact Bound].
Qed.

Definition output_prior_allocation:byte_allocation:={|allocation_domain:=GlobalDomain;allocation_base:=8192;
 allocation_size:=32;allocation_live:=true;allocation_readable:=true;allocation_writable:=true;
 allocation_cells:=fun _=>None|}.
Definition output_prior_source:byte_memory:=fun id=>if Nat.eqb id 0 then Some output_prior_allocation else None.
Definition output_prior_target:byte_memory:=fun id=>if Nat.eqb id 0 then
 Some(with_cells output_prior_allocation(fun offset=>if Z.eqb offset 8 then Some 81 else None))else None.
Example output_prior_headers:memory_headers_equal output_prior_source output_prior_target.
Proof. intros id;unfold output_prior_source,output_prior_target;destruct(Nat.eqb id 0);reflexivity. Qed.
Example output_prior_memories_differ:output_prior_source<>output_prior_target.
Proof. intro Same;apply(f_equal(fun memory=>option_map(fun allocation=>allocation_cells allocation 8)(memory 0%nat)))in Same;
 vm_compute in Same;discriminate Same. Qed.
Example output_prior_original_bytes_undefined:option_map(fun allocation=>allocation_cells allocation 8)(output_prior_source 0%nat)=Some None.
Proof. reflexivity. Qed.
Example complete_rounding_with_distinct_prior_outputs:output_complete_report 17 15360 11878 output_prior_source output_prior_target 16076 16074.
Proof. eapply output_completed_report_from_actual with(accumulator:=1071221760);
 [vm_compute;reflexivity|vm_compute;repeat constructor|exact output_prior_headers|vm_compute;reflexivity|vm_compute;reflexivity|vm_compute;reflexivity]. Qed.
Example complete_nan_with_distinct_prior_outputs:output_complete_report 2 32256 16384 output_prior_source output_prior_target 32256 32256.
Proof. eapply output_completed_report_from_actual with(accumulator:=2143289344);
 [vm_compute;reflexivity|vm_compute;repeat constructor|exact output_prior_headers|vm_compute;reflexivity|vm_compute;reflexivity|vm_compute;reflexivity]. Qed.
