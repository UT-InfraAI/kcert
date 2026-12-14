(** Actual SCF bindings establish the selected carry value. A finite identity
    partition assembles shared, absent, and computed bindings into the sparse
    environment relation used by the checked component comparison. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeTypes RuntimeStructured StructuredIR ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Analyses.prefix Require Import PrefixExecution.
From Kcert.Analyses.execution Require Import RuntimeResultReadFrames.
From Kcert.Analyses.readonly Require Import ReadonlyPrefixReadSetTransport.
From Kcert.Forms.distribute_carries Require Import IndependentCarryProjection CarryComponentExecution.
From Kcert.Analyses.execution Require Import ScopedStructuredRenaming.
Import ListNotations.

Theorem bind_runtime_values_nth_lookup:forall ids values environment after index id value,
 bind_runtime_values environment ids values=Returned after->
 nth_error ids index=Some id->nth_error values index=Some value->after id=Some value.
Proof.
 induction ids as[|head following IH];intros values environment after index id value Bind Identity Value;
 destruct values as[|first rest];cbn[bind_runtime_values]in Bind;try discriminate;
 destruct index as[|index];cbn[nth_error]in Identity,Value;try discriminate.
 - injection Identity as <-;injection Value as <-.
   eapply bind_runtime_head_lookup;exact Bind.
 - destruct(bind_fresh environment head first)as[local|reason| |reason|reason]eqn:Head;
   cbn[bind_execution]in Bind;try discriminate.
   eapply IH;[exact Bind|exact Identity|exact Value].
Qed.

Theorem actual_projected_carry_entry_binding:forall iw count ty lane arguments selected
 source_induction worker_induction worker_argument worker_validity carried source_index worker_index valid
 source_parent worker_parent source_entry worker_entry,
 (lane<count)%nat->runtime_arguments_check iw(repeat ty count)carried=true->nth_error arguments lane=Some selected->
 bind_runtime_values source_parent(source_induction::arguments)(source_index::carried)=Returned source_entry->
 bind_runtime_values worker_parent[worker_induction;worker_argument;worker_validity]
   (worker_index::singleton_carry_projection lane carried++[valid])=Returned worker_entry->
 source_entry selected=worker_entry worker_argument.
Proof.
 intros iw count ty lane arguments selected source_induction worker_induction worker_argument worker_validity carried
 source_index worker_index valid source_parent worker_parent source_entry worker_entry Lane Types Selected Source Worker.
 pose proof(runtime_arguments_length _ _ _ Types)as Length;rewrite repeat_length in Length.
 destruct(nth_error carried lane)as[value|]eqn:Value.
 - pose proof(bind_runtime_values_nth_lookup(source_induction::arguments)(source_index::carried)source_parent source_entry
     (S lane)selected value Source Selected Value)as SourceValue.
   rewrite(singleton_projection_at_index _ _ _ _ Value)in Worker.
   pose proof(bind_runtime_values_nth_lookup[worker_induction;worker_argument;worker_validity]
     [worker_index;value;valid]worker_parent worker_entry 1 worker_argument value Worker eq_refl eq_refl)as WorkerValue.
   rewrite SourceValue,WorkerValue;reflexivity.
 - apply nth_error_None in Value;lia.
Qed.

Theorem actual_projected_carry_prefix_binding:forall iw count ty lane arguments selected
 source_induction worker_induction worker_argument worker_validity carried source_index worker_index valid
 source_parent worker_parent source_entry worker_entry source_prefix worker_prefix
 source_fuel worker_fuel cfg source_context worker_context source_memory worker_memory
 source_remaining worker_remaining source_after worker_after source_final worker_final,
 (lane<count)%nat->runtime_arguments_check iw(repeat ty count)carried=true->nth_error arguments lane=Some selected->
 bind_runtime_values source_parent(source_induction::arguments)(source_index::carried)=Returned source_entry->
 bind_runtime_values worker_parent[worker_induction;worker_argument;worker_validity]
   (worker_index::singleton_carry_projection lane carried++[valid])=Returned worker_entry->
 eval_instruction_prefix source_fuel iw cfg source_context source_prefix source_entry source_memory=
   Returned(source_remaining,(source_after,source_final))->
 eval_instruction_prefix worker_fuel iw cfg worker_context worker_prefix worker_entry worker_memory=
   Returned(worker_remaining,(worker_after,worker_final))->
 source_after selected=worker_after worker_argument.
Proof.
 intros iw count ty lane arguments selected source_induction worker_induction worker_argument worker_validity carried
 source_index worker_index valid source_parent worker_parent source_entry worker_entry source_prefix worker_prefix source_fuel worker_fuel
 cfg source_context worker_context source_memory worker_memory source_remaining worker_remaining source_after worker_after source_final worker_final
 Lane Types Selected Source Worker SourcePrefix WorkerPrefix.
 pose proof(runtime_arguments_length _ _ _ Types)as Length;rewrite repeat_length in Length.
 destruct(nth_error carried lane)as[value|]eqn:Value;[|apply nth_error_None in Value;lia].
 pose proof(bind_runtime_values_nth_lookup(source_induction::arguments)(source_index::carried)source_parent source_entry
   (S lane)selected value Source Selected Value)as SourceValue.
 assert(WorkerValue:worker_entry worker_argument=Some value).
 { rewrite <-(actual_projected_carry_entry_binding iw count ty lane arguments selected source_induction worker_induction worker_argument
     worker_validity carried source_index worker_index valid source_parent worker_parent source_entry worker_entry
     Lane Types Selected Source Worker);exact SourceValue. }
 assert(SourceAfter:source_after selected=Some value)by(eapply instruction_prefix_preserves_existing;[exact SourcePrefix|exact SourceValue]).
 assert(WorkerAfter:worker_after worker_argument=Some value)by(eapply instruction_prefix_preserves_existing;[exact WorkerPrefix|exact WorkerValue]).
 congruence.
Qed.

Definition entry_identity_memberb id ids:=existsb(Nat.eqb id)ids.
Lemma entry_identity_memberb_sound:forall id ids,entry_identity_memberb id ids=true->In id ids.
Proof.
 intros id ids Checked;apply existsb_exists in Checked as[actual[Inside Equal]];apply Nat.eqb_eq in Equal;subst;exact Inside.
Qed.
Definition entry_shared_caseb shared rename id:=entry_identity_memberb id shared&&Nat.eqb(rename id)id.
Definition entry_absent_caseb source_absent worker_absent rename id:=
 entry_identity_memberb id source_absent&&entry_identity_memberb(rename id)worker_absent.
Definition entry_computed_caseb computed rename id:=existsb(fun pair=>
 Nat.eqb id(fst pair)&&Nat.eqb(rename id)(snd pair))computed.
Definition carry_entry_partitionb support rename shared source_absent worker_absent computed:=forallb(fun id=>
 entry_shared_caseb shared rename id||entry_absent_caseb source_absent worker_absent rename id||entry_computed_caseb computed rename id)support.

Theorem checked_carry_entry_partition_agrees:forall support rename shared source_absent worker_absent computed source worker,
 carry_entry_partitionb support rename shared source_absent worker_absent computed=true->
 environments_agree_on shared source worker->
 (forall id,In id source_absent->source id=None)->(forall id,In id worker_absent->worker id=None)->
 Forall(fun pair=>source(fst pair)=worker(snd pair))computed->
 scoped_renamed_environment(fun id=>In id support)rename source worker.
Proof.
 intros support rename shared source_absent worker_absent computed source worker Checked Shared SourceAbsent WorkerAbsent Computed id Included.
 apply forallb_forall with(x:=id)in Checked;[|exact Included].
 apply Bool.orb_true_iff in Checked as[Left|Right].
 - apply Bool.orb_true_iff in Left as[Same|Absent].
   + apply Bool.andb_true_iff in Same as[Member Identity];apply Nat.eqb_eq in Identity;rewrite Identity.
     apply Shared;eapply entry_identity_memberb_sound;exact Member.
   + apply Bool.andb_true_iff in Absent as[First Second].
     rewrite(SourceAbsent id(entry_identity_memberb_sound _ _ First)),
       (WorkerAbsent(rename id)(entry_identity_memberb_sound _ _ Second));reflexivity.
 - apply existsb_exists in Right as[[first second][Member Equal]];cbn[fst snd]in Equal.
   apply Bool.andb_true_iff in Equal as[First Second];apply Nat.eqb_eq in First,Second.
   apply Forall_forall with(x:=(first,second))in Computed;[|exact Member].
   cbn[fst snd]in Computed;congruence.
Qed.

Theorem actual_bound_prefix_entry_frame:forall observations ids values instructions first bound after
 fuel iw cfg context memory remaining final,
 result_ids_disjointb observations(ids++runtime_prefix_result_ids instructions)=true->
 bind_runtime_values first ids values=Returned bound->
 eval_instruction_prefix fuel iw cfg context instructions bound memory=Returned(remaining,(after,final))->
 environments_agree_on observations first after.
Proof.
 intros observations ids values instructions first bound after fuel iw cfg context memory remaining final Separate Bound Prefix id Member.
 pose proof(result_ids_disjointb_sound _ _ Separate id Member)as Excluded.
 rewrite(actual_prefix_outside_results _ _ _ _ _ _ _ _ _ _ Prefix id
   ltac:(intro Inside;apply Excluded;apply in_or_app;right;exact Inside)).
 symmetry;eapply bind_runtime_values_outside_ids;[exact Bound|].
 intro Inside;apply Excluded;apply in_or_app;left;exact Inside.
Qed.
