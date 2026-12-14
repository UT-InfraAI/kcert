(** Exact primitive state and access transport across threads in one workgroup.
    Agreement is needed only on source identities. Unused earlier bindings and
    generated local bindings can have different values or be absent. *)
From Stdlib Require Import Lists.List Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeMemory StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep Trace AccessEvents.
From Kcert.Analyses Require Import execution.BoundedStructured rewrite.BodyCorrespondence scheduling.ScopedIdentityAgreement scheduling.ScopedIdentityExecution scheduling.WorkgroupMemoryContext scheduling.WorkgroupEventTransport.
Import ListNotations.

Theorem workgroup_primitive_context_exact : forall iw cfg first_context second_context instruction identities
 first_fuel second_fuel first_run second_run env memory,
 elementwise_instruction_ids instruction=Some identities ->
 check_execution_context iw first_context=Returned tt ->check_execution_context iw second_context=Returned tt ->
 context_block(execution_access_context first_context)=context_block(execution_access_context second_context) ->
 memory_nonprivate_domains memory ->
 eval_instruction_in_context iw cfg first_context first_fuel first_run instruction env memory=
 eval_instruction_in_context iw cfg second_context second_fuel second_run instruction env memory.
Proof.
 intros iw cfg first_context second_context instruction identities first_fuel second_fuel first_run second_run env memory
 Supported First Second Block Domains.
 destruct instruction;cbn[elementwise_instruction_ids]in Supported;try discriminate;
 unfold eval_instruction_in_context;rewrite First,Second;cbn[bind_execution];try reflexivity.
 - destruct(lookup_runtime_view env view)as[source|reason| |reason|reason];cbn[bind_execution];try reflexivity.
   destruct(lookup_scalars env indices)as[arguments|reason| |reason|reason];cbn[bind_execution];try reflexivity.
   rewrite(workgroup_runtime_load_context _ _ _ _ _ _ _ Domains Block);reflexivity.
 - destruct(lookup_runtime_view env view)as[source|reason| |reason|reason];cbn[bind_execution];try reflexivity.
   destruct(lookup_binding env value)as[datum|reason| |reason|reason];cbn[bind_execution];try reflexivity.
   destruct(lookup_scalars env indices)as[arguments|reason| |reason|reason];cbn[bind_execution];try reflexivity.
   rewrite(workgroup_runtime_store_context _ _ _ _ _ _ _ _ Domains Block);reflexivity.
Qed.

Theorem workgroup_primitive_nonprivate : forall iw cfg context instruction identities fuel run env memory local final,
 elementwise_instruction_ids instruction=Some identities ->memory_nonprivate_domains memory ->
 eval_instruction_in_context iw cfg context fuel run instruction env memory=Returned(local,final) ->
 memory_nonprivate_domains final.
Proof.
 intros iw cfg context instruction identities fuel run env memory local final Supported Domains Run.
 destruct instruction;cbn[elementwise_instruction_ids]in Supported;try discriminate;
 unfold eval_instruction_in_context in Run;
 destruct(check_execution_context iw context)as[[]|reason| |reason|reason];cbn[bind_execution]in Run;try discriminate.
 all:repeat match type of Run with
 | context[bind_execution ?outcome _]=>let payload:=fresh "payload" in let reason:=fresh "reason" in let E:=fresh "Operation" in
 destruct outcome as[payload|reason| |reason|reason]eqn:E;cbn[bind_execution]in Run;try discriminate
 end.
 all:inversion Run;subst;try exact Domains.
 eapply runtime_store_nonprivate_domains;[exact Domains|eassumption].
Qed.

Theorem workgroup_scoped_primitive_transport : forall scope iw cfg first_context second_context instruction identities
 first second memory local final,
 elementwise_instruction_ids instruction=Some identities ->scoped_structured_instruction scope instruction ->
 check_execution_context iw first_context=Returned tt ->check_execution_context iw second_context=Returned tt ->
 context_block(execution_access_context first_context)=context_block(execution_access_context second_context) ->
 memory_nonprivate_domains memory ->environments_agree_in_scope scope first second ->
 eval_instruction_in_context iw cfg first_context 0 no_nested_runner instruction first memory=Returned(local,final) ->
 exists after,eval_instruction_in_context iw cfg second_context 0 no_nested_runner instruction second memory=Returned(after,final) /\
 environments_agree_in_scope scope local after /\memory_nonprivate_domains final.
Proof.
 intros scope iw cfg first_context second_context instruction identities first second memory local final
 Supported Scoped First Second Block Domains Agree Run.
 destruct(scoped_instruction_complete scope iw cfg first_context 0 no_nested_runner no_nested_runner instruction
 first second memory local final Scoped Agree
 ltac:(intros expected types body env actual current values written Body Related Execute;discriminate)Run)
 as[after[Same Related]].
 rewrite(workgroup_primitive_context_exact _ _ _ _ _ _ 0 0 no_nested_runner no_nested_runner second memory
 Supported First Second Block Domains)in Same.
 exists after;split;[exact Same|];split;[exact Related|].
 eapply workgroup_primitive_nonprivate;[exact Supported|exact Domains|exact Run].
Qed.

Theorem workgroup_scoped_primitive_access : forall scope iw cfg first_context second_context expected types instruction following
 first second rest next memory observation identities,
 elementwise_instruction_ids instruction=Some identities ->scoped_structured_instruction scope instruction ->
 memory_nonprivate_domains memory ->
 context_block(execution_access_context first_context)=context_block(execution_access_context second_context) ->
 environments_agree_in_scope scope first second ->
 thread_access iw cfg first_context(ThreadRunning expected types(RegionDo instruction following)first rest)memory=Returned observation ->
 thread_access iw cfg second_context(ThreadRunning expected types(RegionDo instruction following)second next)memory=
 Returned(option_map(event_with_owner(execution_access_context second_context))observation).
Proof.
 intros scope iw cfg first_context second_context expected types instruction following first second rest next memory observation identities
 Supported Scoped Domains Block Agree Access.
 destruct instruction;cbn[elementwise_instruction_ids]in Supported;try discriminate;
 cbn[thread_access]in Access|-*;try(injection Access as <-;reflexivity).
 all:unfold scoped_structured_instruction,identities_in_scope in Scoped;cbn[structured_instruction_identities]in Scoped.
 - inversion Scoped as[|head ids Result Tail];subst;inversion Tail as[|v ids View Indices];subst.
   rewrite<-(scoped_lookup_view _ _ _ _ Agree View),<-(scoped_lookup_scalars _ _ _ _ Agree Indices).
   destruct(lookup_runtime_view first view)as[source|reason| |reason|reason];cbn[bind_execution]in Access|-*;try discriminate.
   destruct(lookup_scalars first indices)as[arguments|reason| |reason|reason];cbn[bind_execution]in Access|-*;try discriminate.
   destruct(traced_runtime_memref_load iw cfg(execution_access_context first_context)memory source arguments)
   as[[value event]|reason| |reason|reason]eqn:Read;cbn[bind_execution]in Access;try discriminate.
   rewrite(traced_runtime_workgroup_load_reowned _ _ _ _ _ _ _ _ _ Domains Block Read);cbn[bind_execution].
   injection Access as <-;reflexivity.
 - inversion Scoped as[|v ids View Tail];subst;inversion Tail as[|v ids Value Indices];subst.
   rewrite<-(scoped_lookup_view _ _ _ _ Agree View),<-(scoped_lookup_binding _ _ _ _ Agree Value),
   <-(scoped_lookup_scalars _ _ _ _ Agree Indices).
   destruct(lookup_runtime_view first view)as[source|reason| |reason|reason];cbn[bind_execution]in Access|-*;try discriminate.
   destruct(lookup_binding first value)as[datum|reason| |reason|reason];cbn[bind_execution]in Access|-*;try discriminate.
   destruct(lookup_scalars first indices)as[arguments|reason| |reason|reason];cbn[bind_execution]in Access|-*;try discriminate.
   destruct(traced_runtime_memref_store iw cfg(execution_access_context first_context)memory source arguments datum)
   as[[written event]|reason| |reason|reason]eqn:Write;cbn[bind_execution]in Access;try discriminate.
   rewrite(traced_runtime_workgroup_store_reowned _ _ _ _ _ _ _ _ _ _ Domains Block Write);cbn[bind_execution].
   injection Access as <-;reflexivity.
Qed.
