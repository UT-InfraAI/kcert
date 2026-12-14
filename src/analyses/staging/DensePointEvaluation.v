(** * Split an actual source output point into its ordered read and store.
    Read results come from the real source For instruction. The store binds
    that actual result and executes the retained source suffix. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar FloatingValue ExecutionOutcome RuntimeBinding RuntimeStructured StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Analyses Require Import staging.DenseOutputSource staging.DenseDotSourceBody
 execution.OrdinaryLoopResults execution.TerminalValueLoopExecution execution.RuntimeResultReadFrames
 readonly.ReadonlyFixedViews readonly.ReadonlyPairedCarriedLoops.
Import ListNotations.
Definition dense_source_dot_instruction reduction:=
 ForInstruction(dense_inner_lower reduction)(dense_inner_upper reduction)(dense_inner_step reduction)(dense_inner_induction reduction)
  [dense_inner_argument reduction][dense_inner_initial reduction][dense_inner_result reduction][FloatingType Binary32]
  (described_dense_dot_body(dense_inner_argument reduction)(dense_inner_dot reduction)).
Definition dense_point_read fuel iw cfg context reduction environment memory:=
 bind_execution(eval_instruction_in_context iw cfg context fuel(eval_region_in_context fuel iw cfg context)
  (dense_source_dot_instruction reduction)environment memory)
  (fun '(local,final)=>lookup_bindings local[dense_inner_result reduction]).
Definition dense_point_store fuel iw cfg context reduction environment value memory:=
 bind_execution(bind_runtime_values environment[dense_inner_result reduction]value)
  (fun local=>bind_execution(eval_region_in_context fuel iw cfg context YieldExit[]
   (described_dense_output_store(dense_inner_result reduction)(dense_inner_store reduction))local memory)
   (fun '(values,final)=>Returned final)).
Theorem actual_dense_point_read_replay : forall fuel views iw cfg context reduction environment first second value,
 fixed_views_instructionb views(dense_source_dot_instruction reduction)=true->
 fixed_views_memory_agree views environment first second->
 dense_point_read fuel iw cfg context reduction environment first=Returned value->
 dense_point_read fuel iw cfg context reduction environment second=Returned value.
Proof.
 intros fuel views iw cfg context reduction environment first second value Checked Agree Read.
 unfold dense_point_read in Read|-*.
 destruct(eval_instruction_in_context iw cfg context fuel(eval_region_in_context fuel iw cfg context)
  (dense_source_dot_instruction reduction)environment first)as[[local final]|reason| |reason|reason]eqn:Execute;
  cbn[bind_execution]in Read;try discriminate.
 destruct(fixed_views_instruction_transport views(dense_source_dot_instruction reduction)iw cfg context fuel
  (eval_region_in_context fuel iw cfg context)environment first second local final Checked Agree
  ltac:(intros;eapply checked_fixed_views_region_transport;eassumption)Execute)as[Memory Replay].
 rewrite Replay;cbn[bind_execution];exact Read.
Qed.
Theorem completed_source_point_has_actual_read_and_store : forall fuel views iw cfg context reduction environment memory final lower upper stride seed,
 check_execution_context iw context=Returned tt->
 environment(dense_inner_lower reduction)=Some(ScalarBinding(Bits Index lower))->
 environment(dense_inner_upper reduction)=Some(ScalarBinding(Bits Index upper))->
 environment(dense_inner_step reduction)=Some(ScalarBinding(Bits Index stride))->
 lookup_bindings environment[dense_inner_initial reduction]=Returned[seed]->
 fixed_views_instructionb views(dense_source_dot_instruction reduction)=true->
 eval_region_in_context(S fuel)iw cfg context YieldExit[](described_dense_output_reduction reduction)environment memory=Returned([],final)->
 exists value,
 dense_point_read fuel iw cfg context reduction environment memory=Returned[value]/\
 dense_point_store fuel iw cfg context reduction environment[value]memory=Returned final/\
 run_runtime_for fuel iw[FloatingType Binary32]
  (ordinary_terminal_loop_body fuel iw cfg context environment(dense_inner_induction reduction)[dense_inner_argument reduction]
   [FloatingType Binary32](described_dense_dot_body(dense_inner_argument reduction)(dense_inner_dot reduction)))
  (signed_bits iw Index lower)(signed_bits iw Index upper)(signed_bits iw Index stride)[seed]memory=Returned([value],memory).
Proof.
 intros fuel views iw cfg context reduction environment memory final lower upper stride seed Context Lower Upper Stride Seed Readonly Source.
 change(bind_execution(check_execution_context iw context)(fun _=>
  bind_execution(eval_instruction_in_context iw cfg context fuel(eval_region_in_context fuel iw cfg context)
   (dense_source_dot_instruction reduction)environment memory)
   (fun '(local,written)=>eval_region_in_context fuel iw cfg context YieldExit[]
    (described_dense_output_store(dense_inner_result reduction)(dense_inner_store reduction))local written))=Returned([],final))in Source.
 rewrite Context in Source;cbn[bind_execution]in Source.
 destruct(eval_instruction_in_context iw cfg context fuel(eval_region_in_context fuel iw cfg context)
  (dense_source_dot_instruction reduction)environment memory)as[[local written]|reason| |reason|reason]eqn:Execute;
  cbn[bind_execution]in Source;try discriminate.
 destruct(fixed_views_instruction_transport views(dense_source_dot_instruction reduction)iw cfg context fuel
  (eval_region_in_context fuel iw cfg context)environment memory memory local written Readonly
  (fixed_views_memory_agree_refl _ _ _)ltac:(intros;eapply checked_fixed_views_region_transport;eassumption)Execute)
  as[Memory Replay];subst written.
 destruct(actual_loop_runtime_result fuel iw cfg context(dense_inner_lower reduction)(dense_inner_upper reduction)(dense_inner_step reduction)
  (dense_inner_induction reduction)[dense_inner_argument reduction][dense_inner_initial reduction][dense_inner_result reduction][FloatingType Binary32]
  (described_dense_dot_body(dense_inner_argument reduction)(dense_inner_dot reduction))environment memory local memory lower upper stride[seed]
  Context Lower Upper Stride Seed Execute)as[values[Run Bind]].
 destruct values as[|value[|extra rest]];cbn[bind_runtime_values]in Bind;try discriminate.
 - destruct(bind_fresh environment(dense_inner_result reduction)value)as[after|reason| |reason|reason]eqn:Bound;
    cbn[bind_execution bind_runtime_values]in Bind;try discriminate;injection Bind as <-.
   exists value;split.
   + unfold dense_point_read;rewrite Execute;cbn[bind_execution lookup_bindings].
     rewrite(bind_fresh_lookup _ _ _ _ Bound);reflexivity.
   + split;[unfold dense_point_store;cbn[bind_runtime_values];rewrite Bound;cbn[bind_execution bind_runtime_values];rewrite Source;reflexivity|exact Run].
 - destruct(bind_fresh environment(dense_inner_result reduction)value);discriminate.
Qed.
