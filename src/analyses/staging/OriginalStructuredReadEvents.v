(** Any actual read in a source-checked structured controller retains its
    original caller allocation. Branch/carry scopes do not invent views. *)
From Stdlib Require Import Lists.List.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeMemory StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep AccessEvents Trace.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import execution.IterationControl execution.StructuredControlFrame execution.StructuredInputReadEvents
 correspondence.OriginalInputOutputEvents collective.BlockPoolConflicts.
Import ListNotations.
Theorem actual_structured_read_is_original_input : forall iw cfg parameters schema values entries instructions root context control memory event,
 input_contract_valid iw cfg(map snd parameters)schema values entries->
 readonly.ReadonlyGlobalPrefixContext.direct_parameter_loadsb parameters instructions=true->
 original_input_scopeb root instructions=true->
 structured_control_frame root(parameter_environment parameters values)control->
 event_mode event=ReadAccess->thread_access iw cfg context control memory=Returned(Some event)->
 input_read_event(original_input_allocation_ids parameters values instructions)event.
Proof.
 intros iw cfg parameters schema values entries instructions root context control memory event Caller Direct Scope Frame Read Access.
 destruct control as[expected types region env rest|];[|discriminate].
 destruct region as[kind operands|instruction following];[discriminate|].
 destruct instruction;try discriminate.
 - eapply actual_structured_load_is_original_input;eassumption.
 - cbn[thread_access]in Access.
   destruct(lookup_runtime_view env view)as[binding|reason| |reason|reason];cbn[bind_execution]in Access;try discriminate.
   destruct(lookup_binding env value)as[stored|reason| |reason|reason];cbn[bind_execution]in Access;try discriminate.
   destruct(lookup_scalars env indices)as[args|reason| |reason|reason];cbn[bind_execution]in Access;try discriminate.
   destruct(traced_runtime_memref_store iw cfg(execution_access_context context)memory binding args stored)
    as[[written recorded]|reason| |reason|reason]eqn:Store;cbn[bind_execution]in Access;try discriminate.
   injection Access as <-.
   destruct(traced_runtime_store_faithful _ _ _ _ _ _ _ _ _ Store)as[_[[Write _]_]].
   rewrite Write in Read;discriminate.
Qed.
