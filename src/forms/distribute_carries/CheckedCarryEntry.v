(** Assemble the sparse component entry relation from exact admission facts
    and actual loop bindings. The finite partition checks every source name,
    including names that must still be absent before the fragment executes. *)
From Stdlib Require Import Lists.List Bool.Bool.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding StructuredIR SequenceAdmission ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Analyses.prefix Require Import PrefixExecution.
From Kcert.Analyses.execution Require Import RuntimeResultReadFrames.
From Kcert.Analyses.readonly Require Import ReadonlyPrefixReadSetTransport.
From Kcert.Forms.distribute_carries Require Import CarryEntryBindings AdmissionCarryEntry.
From Kcert.Analyses.execution Require Import ScopedStructuredRenaming.
Import ListNotations.
Definition carry_entry_modified bound_ids prefix:=bound_ids++runtime_prefix_result_ids prefix.
Definition carry_entry_outsideb id ids:=negb(entry_identity_memberb id ids).
Definition carry_entry_presentb facts id:=match admission_lookup facts id with Some _=>true|None=>false end.
Definition carry_entry_shared_ids support rename source_facts worker_facts source_ids worker_ids(computed:list(nat*nat)):=filter(fun id=>
 Nat.eqb(rename id)id&&carry_entry_presentb source_facts id&&carry_entry_presentb worker_facts id&&
 carry_entry_outsideb id(map fst computed)&&carry_entry_outsideb id source_ids&&carry_entry_outsideb id worker_ids)support.
Definition carry_entry_absent_ids support rename source_facts worker_facts source_ids worker_ids:=filter(fun id=>
 admission_absent_idsb source_facts[id]&&admission_absent_idsb worker_facts[rename id]&&
 carry_entry_outsideb id source_ids&&carry_entry_outsideb(rename id)worker_ids)support.
Record checked_carry_entry support rename source_facts worker_facts source_bind worker_bind source_prefix worker_prefix computed:={
 carry_entry_shared:list nat;carry_entry_source_absent:list nat;
 carry_entry_source_absent_facts:admission_absent_idsb source_facts carry_entry_source_absent=true;
 carry_entry_worker_absent_facts:admission_absent_idsb worker_facts(map rename carry_entry_source_absent)=true;
 carry_entry_source_absent_frame:result_ids_disjointb carry_entry_source_absent(carry_entry_modified source_bind source_prefix)=true;
 carry_entry_worker_absent_frame:result_ids_disjointb(map rename carry_entry_source_absent)(carry_entry_modified worker_bind worker_prefix)=true;
 carry_entry_shared_source_frame:result_ids_disjointb carry_entry_shared(carry_entry_modified source_bind source_prefix)=true;
 carry_entry_shared_worker_frame:result_ids_disjointb carry_entry_shared(carry_entry_modified worker_bind worker_prefix)=true;
 carry_entry_partition:carry_entry_partitionb support rename carry_entry_shared carry_entry_source_absent
   (map rename carry_entry_source_absent)computed=true
}.
Definition certify_carry_entry support rename source_facts worker_facts source_bind worker_bind source_prefix worker_prefix computed:
 option(checked_carry_entry support rename source_facts worker_facts source_bind worker_bind source_prefix worker_prefix computed).
Proof.
 pose(source_ids:=carry_entry_modified source_bind source_prefix).
 pose(worker_ids:=carry_entry_modified worker_bind worker_prefix).
 pose(shared:=carry_entry_shared_ids support rename source_facts worker_facts source_ids worker_ids computed).
 pose(absent:=carry_entry_absent_ids support rename source_facts worker_facts source_ids worker_ids).
 destruct(admission_absent_idsb source_facts absent)eqn:SourceAbsent;[|exact None].
 destruct(admission_absent_idsb worker_facts(map rename absent))eqn:WorkerAbsent;[|exact None].
 destruct(result_ids_disjointb absent source_ids)eqn:SourceFresh;[|exact None].
 destruct(result_ids_disjointb(map rename absent)worker_ids)eqn:WorkerFresh;[|exact None].
 destruct(result_ids_disjointb shared source_ids)eqn:SourceShared;[|exact None].
 destruct(result_ids_disjointb shared worker_ids)eqn:WorkerShared;[|exact None].
 destruct(carry_entry_partitionb support rename shared absent(map rename absent)computed)eqn:Partition;[|exact None].
 exact(Some{|carry_entry_shared:=shared;carry_entry_source_absent:=absent;
   carry_entry_source_absent_facts:=SourceAbsent;carry_entry_worker_absent_facts:=WorkerAbsent;
   carry_entry_source_absent_frame:=SourceFresh;carry_entry_worker_absent_frame:=WorkerFresh;
   carry_entry_shared_source_frame:=SourceShared;carry_entry_shared_worker_frame:=WorkerShared;
   carry_entry_partition:=Partition|}).
Defined.

Theorem checked_actual_carry_entry:forall support rename source_facts worker_facts source_bind worker_bind source_prefix worker_prefix computed
 (checked:checked_carry_entry support rename source_facts worker_facts source_bind worker_bind source_prefix worker_prefix computed)
 iw cfg source_context worker_context source_base worker_base source_parent worker_parent source_values worker_values
 source_bound worker_bound source_after worker_after source_fuel worker_fuel source_remaining worker_remaining
 source_memory worker_memory source_final worker_final,
 admission_environment_models iw cfg(execution_access_context source_context)source_base source_facts source_parent->
 admission_environment_models iw cfg(execution_access_context worker_context)worker_base worker_facts worker_parent->
 environments_agree_on(carry_entry_shared _ _ _ _ _ _ _ _ _ checked)source_parent worker_parent->
 bind_runtime_values source_parent source_bind source_values=Returned source_bound->
 bind_runtime_values worker_parent worker_bind worker_values=Returned worker_bound->
 eval_instruction_prefix source_fuel iw cfg source_context source_prefix source_bound source_memory=
   Returned(source_remaining,(source_after,source_final))->
 eval_instruction_prefix worker_fuel iw cfg worker_context worker_prefix worker_bound worker_memory=
   Returned(worker_remaining,(worker_after,worker_final))->
 Forall(fun pair=>source_after(fst pair)=worker_after(snd pair))computed->
 scoped_renamed_environment(fun id=>In id support)rename source_after worker_after.
Proof.
 intros support rename source_facts worker_facts source_bind worker_bind source_prefix worker_prefix computed checked
 iw cfg source_context worker_context source_base worker_base source_parent worker_parent source_values worker_values
 source_bound worker_bound source_after worker_after source_fuel worker_fuel source_remaining worker_remaining
 source_memory worker_memory source_final worker_final SourceModels WorkerModels Shared SourceBind WorkerBind SourcePrefix WorkerPrefix Computed.
 eapply checked_carry_entry_partition_agrees.
 - exact(carry_entry_partition _ _ _ _ _ _ _ _ _ checked).
 - eapply actual_carry_prefix_shared_bindings;[exact Shared|exact(carry_entry_shared_source_frame _ _ _ _ _ _ _ _ _ checked)|
     exact(carry_entry_shared_worker_frame _ _ _ _ _ _ _ _ _ checked)|exact SourceBind|exact WorkerBind|exact SourcePrefix|exact WorkerPrefix].
 - eapply actual_carry_prefix_absent_bindings;[exact(carry_entry_source_absent_facts _ _ _ _ _ _ _ _ _ checked)|
     exact(carry_entry_source_absent_frame _ _ _ _ _ _ _ _ _ checked)|exact SourceModels|exact SourceBind|exact SourcePrefix].
 - eapply actual_carry_prefix_absent_bindings;[exact(carry_entry_worker_absent_facts _ _ _ _ _ _ _ _ _ checked)|
     exact(carry_entry_worker_absent_frame _ _ _ _ _ _ _ _ _ checked)|exact WorkerModels|exact WorkerBind|exact WorkerPrefix].
 - exact Computed.
Qed.
