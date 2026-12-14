(** A completed real point Read exposes its actual ordered dot runtime. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar FloatingValue ExecutionOutcome RuntimeBinding RuntimeStructured StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Analyses Require Import execution.OrdinaryLoopResults execution.TerminalValueLoopExecution execution.RuntimeResultReadFrames
 readonly.ReadonlyRegion staging.DenseOutputSource staging.DenseDotSourceBody staging.DensePointEvaluation.
Import ListNotations.
Theorem completed_dense_point_read_has_actual_runtime : forall fuel iw cfg context reduction environment memory values lower upper stride seed,
 check_execution_context iw context=Returned tt->
 readonly_regionb(described_dense_dot_body(dense_inner_argument reduction)(dense_inner_dot reduction))=true->
 environment(dense_inner_lower reduction)=Some(ScalarBinding(Bits Index lower))->
 environment(dense_inner_upper reduction)=Some(ScalarBinding(Bits Index upper))->
 environment(dense_inner_step reduction)=Some(ScalarBinding(Bits Index stride))->
 lookup_bindings environment[dense_inner_initial reduction]=Returned[seed]->
 dense_point_read fuel iw cfg context reduction environment memory=Returned values->
 run_runtime_for fuel iw[FloatingType Binary32]
  (ordinary_terminal_loop_body fuel iw cfg context environment(dense_inner_induction reduction)[dense_inner_argument reduction]
   [FloatingType Binary32](described_dense_dot_body(dense_inner_argument reduction)(dense_inner_dot reduction)))
  (signed_bits iw Index lower)(signed_bits iw Index upper)(signed_bits iw Index stride)[seed]memory=Returned(values,memory).
Proof.
 intros fuel iw cfg context reduction environment memory values lower upper stride seed Context Readonly Lower Upper Stride Seed Read.
 unfold dense_point_read in Read.
 destruct(eval_instruction_in_context iw cfg context fuel(eval_region_in_context fuel iw cfg context)
  (dense_source_dot_instruction reduction)environment memory)as[[local written]|reason| |reason|reason]eqn:Execute;
 cbn[bind_execution]in Read;try discriminate.
 assert(Memory:written=memory).
 { eapply(readonly_instruction_memory iw cfg context fuel(eval_region_in_context fuel iw cfg context)
    (dense_source_dot_instruction reduction)environment memory local written);[exact Readonly| |exact Execute].
   intros;eapply readonly_region_memory;eassumption. }
 subst written.
 unfold dense_source_dot_instruction in Execute.
 destruct(actual_loop_runtime_result fuel iw cfg context _ _ _ _ _ _ _ _ _ environment memory local memory
  lower upper stride[seed]Context Lower Upper Stride Seed Execute)as[returned[Run Bind]].
 pose proof(successful_runtime_results_readback _ _ _ _ Bind)as Lookup.
 rewrite Read in Lookup;injection Lookup as <-;exact Run.
Qed.

Theorem completed_runtime_for_exposes_ordered_run : forall fuel iw types body lower upper stride values memory returned final,
 eval_runtime_for fuel iw types body(Bits Index lower)(Bits Index upper)(Bits Index stride)values memory=Returned(returned,final)->
 run_runtime_for fuel iw types body(signed_bits iw Index lower)(signed_bits iw Index upper)(signed_bits iw Index stride)values memory=Returned(returned,final).
Proof.
 intros fuel iw types body lower upper stride values memory returned final Run.
 unfold eval_runtime_for,eval_typed_for in Run.
 destruct(ScalarSemantics.scalar_arguments_check iw[Index;Index;Index][Bits Index lower;Bits Index upper;Bits Index stride]&&runtime_arguments_check iw types values);[|discriminate].
 destruct(Z.ltb 0(signed_bits iw Index stride));[exact Run|discriminate].
Qed.

Lemma completed_dense_point_read_is_single_value : forall fuel iw cfg context reduction environment memory values,
 dense_point_read fuel iw cfg context reduction environment memory=Returned values->exists value,values=[value].
Proof.
 intros fuel iw cfg context reduction environment memory values Read;unfold dense_point_read in Read.
 destruct(eval_instruction_in_context iw cfg context fuel(eval_region_in_context fuel iw cfg context)
  (dense_source_dot_instruction reduction)environment memory)as[[local written]|reason| |reason|reason];
 cbn[bind_execution]in Read;try discriminate.
 cbn[lookup_bindings]in Read.
 destruct(local(dense_inner_result reduction))as[value|];cbn[bind_execution]in Read;try discriminate.
 injection Read as <-;exists value;reflexivity.
Qed.
