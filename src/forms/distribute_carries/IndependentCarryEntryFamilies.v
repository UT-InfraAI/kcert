(** Check the concrete entry partition for each actual full or tail component.
    Full loops supply their real bound arguments; static tails supply an empty
    source binding list because their controls and partials already exist. *)
From Stdlib Require Import Lists.List Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding StructuredIR SequenceAdmission.
From Kcert.Forms.distribute_carries Require Import PrefixedCarryComponent CheckedCarryEntry.
From Kcert.Analyses.execution Require Import RuntimeResultReadFrames.
From Kcert.Forms.distribute_carries Require Import IndependentCarryComponents IndependentCarryFamilies IndependentCarryStep.
Import ListNotations.
From Kcert.Analyses.collective Require Import OwnedOutputProfile.
Section OutputProfile.
Context {output_profile:owned_output_profile}.
Record checked_independent_entry_component bound views root source lane induction argument worker roles
 source_facts worker_facts source_bind proposed:={
 independent_entry_component:checked_independent_component bound views source lane induction argument worker roles proposed;
 independent_entry_literals:independent_component_literalsb roles root lane proposed=true;
 independent_entry_partition:checked_carry_entry(independent_component_support proposed)(independent_component_rename proposed)
   source_facts worker_facts source_bind
   [independent_worker_induction roles;independent_worker_carry roles;independent_worker_bookkeeping roles]
   (independent_step_prefix proposed)(carry_step_worker_address(independent_component_program proposed))
   (independent_step_computed induction argument roles proposed);
 independent_entry_input_frame:result_ids_disjointb views(source_bind++runtime_prefix_result_ids(independent_step_prefix proposed))=true
}.
Definition prepare_independent_entry_component bound views root source lane induction argument worker roles source_facts worker_facts source_bind:
 option{proposed:independent_component_proposal&
 checked_independent_entry_component bound views root source lane induction argument worker roles source_facts worker_facts source_bind proposed}.
Proof.
 destruct(prepare_independent_component bound views source lane induction argument worker roles)as[[proposed component]|];[|exact None].
 destruct(independent_component_literalsb roles root lane proposed)eqn:Literals;[|exact None].
 destruct(certify_carry_entry(independent_component_support proposed)(independent_component_rename proposed)
   source_facts worker_facts source_bind
   [independent_worker_induction roles;independent_worker_carry roles;independent_worker_bookkeeping roles]
   (independent_step_prefix proposed)(carry_step_worker_address(independent_component_program proposed))
   (independent_step_computed induction argument roles proposed))as[Entry|];[|exact None].
 destruct(result_ids_disjointb views(source_bind++runtime_prefix_result_ids(independent_step_prefix proposed)))eqn:Views;[|exact None].
 exact(Some(existT _ proposed{|independent_entry_component:=component;independent_entry_literals:=Literals;
   independent_entry_partition:=Entry;independent_entry_input_frame:=Views|})).
Defined.
Definition independent_entry_family_checkb bound views root source induction arguments worker roles source_facts worker_facts source_bind count:=
 Nat.eqb(List.length arguments)count&&forallb(fun lane=>match nth_error arguments lane with
 |Some argument=>match prepare_independent_entry_component bound views root source lane induction argument worker roles source_facts worker_facts source_bind with
   |Some _=>true|None=>false end
 |None=>false end)(seq 0 count).
Record checked_independent_entry_family bound views root source induction arguments worker roles source_facts worker_facts source_bind count:={
 independent_entry_family_checked:independent_entry_family_checkb bound views root source induction arguments worker roles
   source_facts worker_facts source_bind count=true
}.
Definition certify_independent_entry_family bound views root source induction arguments worker roles source_facts worker_facts source_bind count:
 option(checked_independent_entry_family bound views root source induction arguments worker roles source_facts worker_facts source_bind count).
Proof.
 destruct(independent_entry_family_checkb bound views root source induction arguments worker roles source_facts worker_facts source_bind count)eqn:Checked;
 [exact(Some{|independent_entry_family_checked:=Checked|})|exact None].
Defined.
Theorem checked_independent_entry_family_actual_component:forall bound views root source induction arguments worker roles
 source_facts worker_facts source_bind count
 (checked:checked_independent_entry_family bound views root source induction arguments worker roles source_facts worker_facts source_bind count)lane,
 (lane<count)%nat->exists argument proposed,nth_error arguments lane=Some argument/\
 inhabited(checked_independent_entry_component bound views root source lane induction argument worker roles source_facts worker_facts source_bind proposed).
Proof.
 intros bound views root source induction arguments worker roles source_facts worker_facts source_bind count checked lane Lane.
 pose proof(independent_entry_family_checked _ _ _ _ _ _ _ _ _ _ _ _ checked)as Checked.
 unfold independent_entry_family_checkb in Checked;apply Bool.andb_true_iff in Checked as[Length Cases].
 apply forallb_forall with(x:=lane)in Cases;[|apply in_seq;lia].
 destruct(nth_error arguments lane)as[argument|]eqn:Argument;[|discriminate].
 destruct(prepare_independent_entry_component bound views root source lane induction argument worker roles source_facts worker_facts source_bind)
   as[[proposed component]|];[|discriminate].
 exists argument,proposed;split;[reflexivity|constructor;exact component].
Qed.

End OutputProfile.
