(** Exact admission environments certify absent SSA bindings as well as held
    values. Finite frames transport those facts to actual carry-body entries. *)
From Stdlib Require Import Lists.List Bool.Bool.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding StructuredIR SequenceAdmission ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Analyses.prefix Require Import PrefixExecution PurePrefix.
From Kcert.Analyses.execution Require Import StructuredBindingFrame RuntimeResultReadFrames.
From Kcert.Analyses.readonly Require Import ReadonlyPrefixReadSetTransport.
From Kcert.Forms.distribute_carries Require Import CarryEntryBindings.
Import ListNotations.

Definition admission_absent_idsb facts ids:=forallb(fun id=>match admission_lookup facts id with None=>true|_=>false end)ids.
Theorem checked_admission_absent_ids:forall iw cfg access base facts environment ids,
 admission_absent_idsb facts ids=true->admission_environment_models iw cfg access base facts environment->
 forall id,In id ids->environment id=None.
Proof.
 intros iw cfg access base facts environment ids Checked Models id Inside.
 apply forallb_forall with(x:=id)in Checked;[|exact Inside].
 specialize(Models id);destruct(admission_lookup facts id);[discriminate|exact Models].
Qed.

Theorem actual_pure_instruction_prefix:forall instructions fuel iw cfg context first memory remaining after final,
 forallb pure_prefix_instruction instructions=true->
 eval_instruction_prefix fuel iw cfg context instructions first memory=Returned(remaining,(after,final))->
 eval_pure_prefix iw context instructions first=Returned after/\final=memory.
Proof.
 induction instructions as[|instruction following IH];intros fuel iw cfg context first memory remaining after final Pure Run.
 - cbn[eval_instruction_prefix]in Run;injection Run as <- <- <-;split;reflexivity.
 - apply Bool.andb_true_iff in Pure as[Head Tail].
   cbn[eval_instruction_prefix]in Run.
   destruct(check_execution_context iw context)as[[]|reason| |reason|reason];cbn[bind_execution]in Run;try discriminate.
   destruct fuel as[|fuel];[discriminate|].
   rewrite(pure_instruction_memory_independent iw cfg context fuel(eval_region_in_context fuel iw cfg context)
     instruction first memory Head)in Run.
   destruct(eval_pure_instruction iw context instruction first)as[local|reason| |reason|reason]eqn:Step;
   cbn[bind_execution]in Run;try discriminate.
   destruct(IH fuel iw cfg context local memory remaining after final Tail Run)as[Rest Memory].
   split;[cbn[eval_pure_prefix];rewrite Step;cbn[bind_execution];exact Rest|exact Memory].
Qed.

Theorem actual_bound_prefix_existing_binding:forall ids values instructions first bound after
 fuel iw cfg context memory remaining final id value,
 first id=Some value->bind_runtime_values first ids values=Returned bound->
 eval_instruction_prefix fuel iw cfg context instructions bound memory=Returned(remaining,(after,final))->
 after id=Some value.
Proof.
 intros ids values instructions first bound after fuel iw cfg context memory remaining final id value Known Bind Prefix.
 eapply instruction_prefix_preserves_existing;[exact Prefix|].
 eapply bind_runtime_values_preserves_existing;[exact Bind|exact Known].
Qed.
Theorem actual_carry_prefix_absent_bindings:forall observations facts ids values instructions first bound after
 fuel iw cfg context base memory remaining final,
 admission_absent_idsb facts observations=true->
 result_ids_disjointb observations(ids++runtime_prefix_result_ids instructions)=true->
 admission_environment_models iw cfg(execution_access_context context)base facts first->
 bind_runtime_values first ids values=Returned bound->
 eval_instruction_prefix fuel iw cfg context instructions bound memory=Returned(remaining,(after,final))->
 forall id,In id observations->after id=None.
Proof.
 intros observations facts ids values instructions first bound after fuel iw cfg context base memory remaining final
 Absent Separate Models Bound Prefix id Inside.
 rewrite <-(actual_bound_prefix_entry_frame observations ids values instructions first bound after fuel iw cfg context
   memory remaining final Separate Bound Prefix id Inside).
 eapply checked_admission_absent_ids;[exact Absent|exact Models|exact Inside].
Qed.
Theorem actual_carry_prefix_shared_bindings:forall observations source_ids worker_ids source_values worker_values
 source_instructions worker_instructions source_parent worker_parent source_bound worker_bound source_after worker_after
 source_fuel worker_fuel iw cfg source_context worker_context source_memory worker_memory
 source_remaining worker_remaining source_final worker_final,
 environments_agree_on observations source_parent worker_parent->
 result_ids_disjointb observations(source_ids++runtime_prefix_result_ids source_instructions)=true->
 result_ids_disjointb observations(worker_ids++runtime_prefix_result_ids worker_instructions)=true->
 bind_runtime_values source_parent source_ids source_values=Returned source_bound->
 bind_runtime_values worker_parent worker_ids worker_values=Returned worker_bound->
 eval_instruction_prefix source_fuel iw cfg source_context source_instructions source_bound source_memory=
   Returned(source_remaining,(source_after,source_final))->
 eval_instruction_prefix worker_fuel iw cfg worker_context worker_instructions worker_bound worker_memory=
   Returned(worker_remaining,(worker_after,worker_final))->
 environments_agree_on observations source_after worker_after.
Proof.
 intros observations source_ids worker_ids source_values worker_values source_instructions worker_instructions
 source_parent worker_parent source_bound worker_bound source_after worker_after source_fuel worker_fuel iw cfg
 source_context worker_context source_memory worker_memory source_remaining worker_remaining source_final worker_final
 Agree SourceFrame WorkerFrame SourceBind WorkerBind SourcePrefix WorkerPrefix id Inside.
 rewrite <-(actual_bound_prefix_entry_frame observations source_ids source_values source_instructions source_parent source_bound
   source_after source_fuel iw cfg source_context source_memory source_remaining source_final SourceFrame SourceBind SourcePrefix id Inside).
 rewrite <-(actual_bound_prefix_entry_frame observations worker_ids worker_values worker_instructions worker_parent worker_bound
   worker_after worker_fuel iw cfg worker_context worker_memory worker_remaining worker_final WorkerFrame WorkerBind WorkerPrefix id Inside).
 apply Agree;exact Inside.
Qed.
