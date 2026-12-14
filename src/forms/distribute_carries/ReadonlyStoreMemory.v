(** A pure computation followed by its actual terminal store keeps every
    initialized byte valid and every allocation header unchanged. *)
From Stdlib Require Import Lists.List Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeMemory RuntimeStructured StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory MemoryTotality LaunchContext.
From Kcert.Analyses.prefix Require Import PrefixExecution PurePrefix.
From Kcert.Forms.distribute_carries Require Import AdmissionCarryEntry.
From Kcert.Domains.halfdot Require Import CanonicalOutputExecution.
Import ListNotations.

Theorem actual_runtime_store_initialized:forall iw cfg owner memory binding arguments value final,
 eval_runtime_memref_store iw cfg owner memory binding arguments value=Returned final->memory_initialized_extension memory final.
Proof.
 intros iw cfg owner memory binding arguments value final Store;rewrite runtime_store_erasure_equation in Store.
 destruct(runtime_view_check binding);[|discriminate].
 destruct(runtime_view_layout binding)as[view|];[|discriminate].
 destruct(runtime_store_value binding value)as[container|reason| |reason|reason];cbn[bind_execution]in Store;try discriminate.
 eapply memref_store_initialized_extension;exact Store.
Qed.

Theorem actual_literal_store_initialized:forall iw cfg context fuel run view value indices parent memory after final,
 eval_instruction_in_context iw cfg context fuel run(StoreInstruction view value indices)parent memory=Returned(after,final)->
 memory_initialized_extension memory final.
Proof.
 intros iw cfg context fuel run view value indices parent memory after final Store.
 unfold eval_instruction_in_context in Store.
 destruct(check_execution_context iw context)as[[]|reason| |reason|reason];cbn[bind_execution]in Store;try discriminate.
 destruct(lookup_runtime_view parent view)as[binding|reason| |reason|reason];cbn[bind_execution]in Store;try discriminate.
 destruct(lookup_binding parent value)as[held|reason| |reason|reason];cbn[bind_execution]in Store;try discriminate.
 destruct(lookup_scalars parent indices)as[arguments|reason| |reason|reason];cbn[bind_execution]in Store;try discriminate.
 destruct(eval_runtime_memref_store iw cfg(execution_access_context context)memory binding arguments held)
   as[written|reason| |reason|reason]eqn:Written;cbn[bind_execution]in Store;try discriminate.
 injection Store as <- <-;eapply actual_runtime_store_initialized;exact Written.
Qed.

Theorem actual_pure_prefix_terminal_store_initialized:forall prefix view value indices fuel iw cfg context parent memory final,
 forallb pure_prefix_instruction prefix=true->check_execution_context iw context=Returned tt->
 eval_region_in_context fuel iw cfg context YieldExit[]
   (fold_right RegionDo(RegionDo(StoreInstruction view value indices)(RegionEnd YieldExit[]))prefix)parent memory=Returned([],final)->
 memory_initialized_extension memory final.
Proof.
 intros prefix view value indices fuel iw cfg context parent memory final Pure Context Run.
 destruct(region_prefix_returned _ _ _ _ _ _ _ _ _ _ _ _ Run)as[remaining[before[before_memory[Prefix Rest]]]].
 destruct(actual_pure_instruction_prefix _ _ _ _ _ _ _ _ _ _ Pure Prefix)as[History Memory];subst before_memory.
 destruct(actual_region_instruction_then_tail _ _ _ _ _ _ _ _ _ _ _ _ Rest)
   as[store_fuel[after[written[Fuel[Store Tail]]]]].
 assert(Final:written=final).
 { destruct store_fuel;cbn[eval_region_in_context]in Tail;rewrite Context in Tail;cbn[bind_execution]in Tail;try discriminate.
   inversion Tail;reflexivity. }
 subst written;eapply actual_literal_store_initialized;exact Store.
Qed.
