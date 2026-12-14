(** * Actual primitive store transition from exact checked runtime bindings. *)
From Stdlib Require Import Lists.List.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeMemory StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep AccessEvents Trace.
Import ListNotations.
Theorem actual_bound_runtime_store_step : forall iw cfg context expected types source_id value_id index_id following env rest memory
  source value index final event,
  check_execution_context iw context=Returned tt ->env source_id=Some source ->env value_id=Some value ->
  env index_id=Some(ScalarBinding index) ->
  traced_runtime_memref_store iw cfg(execution_access_context context)memory source[index]value=Returned(final,event) ->
  step_thread iw cfg context(ThreadRunning expected types(RegionDo(StoreInstruction source_id value_id[index_id])following)env rest)memory=
    Returned(ThreadRunning expected types following env rest,final) /\
  thread_access iw cfg context(ThreadRunning expected types(RegionDo(StoreInstruction source_id value_id[index_id])following)env rest)memory=
    Returned(Some event).
Proof.
  intros iw cfg context expected types source_id value_id index_id following env rest memory source value index final event Context Source Value Index Traced.
  assert(View:lookup_runtime_view env source_id=Returned source).
  { destruct source;cbn [traced_runtime_memref_store runtime_view_check]in Traced;try discriminate;
    unfold lookup_runtime_view;rewrite Source;reflexivity. }
  assert(Binding:lookup_binding env value_id=Returned value).
  { destruct(traced_runtime_store_origin _ _ _ _ _ _ _ _ _ Traced)as [layout[container[_[Stored _]]]].
    unfold lookup_binding;rewrite Value;destruct value;try reflexivity;
      destruct source;cbn [runtime_store_value]in Stored;discriminate. }
  assert(Indices:lookup_scalars env[index_id]=Returned[index]).
  { cbn [lookup_scalars];unfold lookup_scalar;rewrite Index;reflexivity. }
  split.
  - unfold step_thread;rewrite Context;cbn [bind_execution].
    unfold eval_instruction_in_context;rewrite Context;cbn [bind_execution];rewrite View;cbn [bind_execution];rewrite Binding;cbn [bind_execution];
      rewrite Indices;cbn [bind_execution];rewrite(traced_runtime_store_result _ _ _ _ _ _ _ _ _ Traced);reflexivity.
  - cbn [thread_access];rewrite View;cbn [bind_execution];rewrite Binding;cbn [bind_execution];rewrite Indices;cbn [bind_execution];rewrite Traced;reflexivity.
Qed.
