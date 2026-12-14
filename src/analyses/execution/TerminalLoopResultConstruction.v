(** Construct actual scoped loop execution from its checked control values and
    ordinary carried result. Intermediate bindings remain inside the region. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics ScalarOps ExecutionOutcome RuntimeBinding RuntimeStructured StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep ThreadCorrespondence.
From Kcert.Analyses Require Import execution.TerminalValueLoopExecution memory.RankOneAccess.
Import ListNotations.
Open Scope Z_scope.
Theorem ordinary_terminal_result_constructs_evaluation : forall fuel iw cfg context lower upper stride induction arguments initial results types body env memory
 lower_bits upper_bits stride_bits values returned final local,
 check_execution_context iw context=Returned tt->
 env lower=Some(ScalarBinding(Bits Index lower_bits))->env upper=Some(ScalarBinding(Bits Index upper_bits))->
 env stride=Some(ScalarBinding(Bits Index stride_bits))->lookup_bindings env initial=Returned values->
 0<=lower_bits<scalar_half iw Index->0<=upper_bits<scalar_half iw Index->0<stride_bits<scalar_half iw Index->
 List.length arguments=List.length types->List.length results=List.length types->runtime_arguments_check iw types values=true->
 run_runtime_for fuel iw types(ordinary_terminal_loop_body fuel iw cfg context env induction arguments types body)
 lower_bits upper_bits stride_bits values memory=Returned(returned,final)->
 bind_runtime_values env results returned=Returned local->
 eval_instruction_in_context iw cfg context fuel(eval_region_in_context fuel iw cfg context)
 (ForInstruction lower upper stride induction arguments initial results types body)env memory=Returned(local,final).
Proof.
 intros fuel iw cfg context lower upper stride induction arguments initial results types body env memory
 lower_bits upper_bits stride_bits values returned final local Context Lower Upper Stride Initial LowerRange UpperRange StrideRange Arguments Results Values Run Bind.
 assert(LowerValid:value_well_formed iw(Bits Index lower_bits))by(unfold value_well_formed;pose proof(index_half_modulus iw);lia).
 assert(UpperValid:value_well_formed iw(Bits Index upper_bits))by(unfold value_well_formed;pose proof(index_half_modulus iw);lia).
 assert(StrideValid:value_well_formed iw(Bits Index stride_bits))by(unfold value_well_formed;pose proof(index_half_modulus iw);lia).
 assert(Inputs:scalar_arguments_check iw[Index;Index;Index][Bits Index lower_bits;Bits Index upper_bits;Bits Index stride_bits]=true).
 { cbn[scalar_arguments_check value_type scalar_type_eqb];rewrite(proj2(value_wfb_spec _ _)LowerValid),
    (proj2(value_wfb_spec _ _)UpperValid),(proj2(value_wfb_spec _ _)StrideValid);reflexivity. }
 unfold eval_instruction_in_context;rewrite Context;cbn[bind_execution].
 unfold lookup_scalar;rewrite Lower;cbn[bind_execution];rewrite Upper;cbn[bind_execution];rewrite Stride;cbn[bind_execution];rewrite Initial;cbn[bind_execution].
 rewrite Arguments,Results,Nat.eqb_refl;cbn[andb].
 unfold bind_instruction_results,eval_runtime_for,eval_typed_for;rewrite Inputs,Values;cbn[andb].
 rewrite(signed_nonnegative_index iw lower_bits ltac:(lia)),(signed_nonnegative_index iw upper_bits ltac:(lia)),
  (signed_nonnegative_index iw stride_bits ltac:(lia)),(proj2(Z.ltb_lt 0 stride_bits)ltac:(lia)).
 change(bind_execution(run_runtime_for fuel iw types(ordinary_terminal_loop_body fuel iw cfg context env induction arguments types body)
 lower_bits upper_bits stride_bits values memory)
 (fun '(out,next)=>bind_execution(bind_runtime_values env results out)(fun bound=>Returned(bound,next)))=Returned(local,final)).
 rewrite Run;cbn[bind_execution];rewrite Bind;reflexivity.
Qed.
Theorem ordinary_terminal_result_constructs_thread_prefix : forall fuel iw cfg context lower upper stride induction arguments initial results types body env memory
 lower_bits upper_bits stride_bits values returned local expected following_types following continuation,
 check_execution_context iw context=Returned tt->
 env lower=Some(ScalarBinding(Bits Index lower_bits))->env upper=Some(ScalarBinding(Bits Index upper_bits))->
 env stride=Some(ScalarBinding(Bits Index stride_bits))->lookup_bindings env initial=Returned values->
 0<=lower_bits<scalar_half iw Index->0<=upper_bits<scalar_half iw Index->0<stride_bits<scalar_half iw Index->
 List.length arguments=List.length types->List.length results=List.length types->runtime_arguments_check iw types values=true->
 run_runtime_for fuel iw types(ordinary_terminal_loop_body fuel iw cfg context env induction arguments types body)
 lower_bits upper_bits stride_bits values memory=Returned(returned,memory)->
 bind_runtime_values env results returned=Returned local->
 thread_execution iw cfg context(ThreadRunning expected following_types(RegionDo(ForInstruction lower upper stride induction arguments initial results types body)following)env continuation)memory
 (ThreadRunning expected following_types following local continuation)memory.
Proof.
 intros;eapply actual_terminal_loop_evaluation_has_thread_prefix;[eassumption|].
 eapply ordinary_terminal_result_constructs_evaluation;eassumption.
Qed.
