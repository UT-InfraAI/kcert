(** Finite parent-name provenance for each actual source component. Shared
    names must belong to the original admitted carry-parent facts. *)
From Stdlib Require Import Lists.List Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding StructuredIR SequenceAdmission.
From Kcert.Forms.distribute_carries Require Import CarryEntryBindings CheckedCarryEntry PrefixedCarryComponent.
From Kcert.Forms.distribute_carries Require Import IndependentCarryComponents IndependentCarryEntryFamilies.
Import ListNotations.

From Kcert.Analyses.collective Require Import OwnedOutputProfile.
Section OutputProfile.
Context {output_profile:owned_output_profile}.
Record checked_independent_parent_entry bound views root source lane induction argument worker roles
 source_facts worker_facts source_bind observations proposed:={
 independent_parent_component:checked_independent_entry_component bound views root source lane induction argument worker roles
   source_facts worker_facts source_bind proposed;
 independent_parent_shared_names:forallb(fun id=>entry_identity_memberb id observations)
   (carry_entry_shared _ _ _ _ _ _ _ _ _(independent_entry_partition _ _ _ _ _ _ _ _ _ _ _ _ _ independent_parent_component))=true
}.
Definition prepare_independent_parent_entry bound views root source lane induction argument worker roles
 source_facts worker_facts source_bind observations:
 option{proposed:independent_component_proposal&checked_independent_parent_entry bound views root source lane induction argument worker roles
   source_facts worker_facts source_bind observations proposed}.
Proof.
 destruct(prepare_independent_entry_component bound views root source lane induction argument worker roles source_facts worker_facts source_bind)
   as[[proposed component]|];[|exact None].
 destruct(forallb(fun id=>entry_identity_memberb id observations)
   (carry_entry_shared _ _ _ _ _ _ _ _ _(independent_entry_partition _ _ _ _ _ _ _ _ _ _ _ _ _ component)))eqn:Shared;[|exact None].
 exact(Some(existT _ proposed{|independent_parent_component:=component;independent_parent_shared_names:=Shared|})).
Defined.
Definition independent_parent_family_checkb bound views root source induction arguments worker roles source_facts worker_facts source_bind observations count:=
 Nat.eqb(List.length arguments)count&&forallb(fun lane=>match nth_error arguments lane with
 |Some argument=>match prepare_independent_parent_entry bound views root source lane induction argument worker roles
   source_facts worker_facts source_bind observations with Some _=>true|None=>false end
 |None=>false end)(seq 0 count).
Record checked_independent_parent_family bound views root source induction arguments worker roles source_facts worker_facts source_bind observations count:={
 independent_parent_family_checked:independent_parent_family_checkb bound views root source induction arguments worker roles
   source_facts worker_facts source_bind observations count=true
}.
Definition certify_independent_parent_family bound views root source induction arguments worker roles source_facts worker_facts source_bind observations count:
 option(checked_independent_parent_family bound views root source induction arguments worker roles source_facts worker_facts source_bind observations count).
Proof.
 destruct(independent_parent_family_checkb bound views root source induction arguments worker roles source_facts worker_facts source_bind observations count)eqn:Checked;
 [exact(Some{|independent_parent_family_checked:=Checked|})|exact None].
Defined.
Theorem checked_independent_parent_family_actual_component:forall bound views root source induction arguments worker roles
 source_facts worker_facts source_bind observations count
 (checked:checked_independent_parent_family bound views root source induction arguments worker roles source_facts worker_facts source_bind observations count)lane,
 (lane<count)%nat->exists argument proposed,nth_error arguments lane=Some argument/\
 inhabited(checked_independent_parent_entry bound views root source lane induction argument worker roles source_facts worker_facts source_bind observations proposed).
Proof.
 intros bound views root source induction arguments worker roles source_facts worker_facts source_bind observations count checked lane Lane.
 pose proof(independent_parent_family_checked _ _ _ _ _ _ _ _ _ _ _ _ _ checked)as Checked.
 unfold independent_parent_family_checkb in Checked;apply Bool.andb_true_iff in Checked as[Length Cases].
 apply forallb_forall with(x:=lane)in Cases;[|apply in_seq;lia].
 destruct(nth_error arguments lane)as[argument|]eqn:Argument;[|discriminate].
 destruct(prepare_independent_parent_entry bound views root source lane induction argument worker roles source_facts worker_facts source_bind observations)
   as[[proposed component]|];[|discriminate].
 exists argument,proposed;split;[reflexivity|constructor;exact component].
Qed.
Theorem checked_independent_parent_entry_shared_subset:forall bound views root source lane induction argument worker roles
 source_facts worker_facts source_bind observations proposed
 (checked:checked_independent_parent_entry bound views root source lane induction argument worker roles source_facts worker_facts source_bind observations proposed),
 incl(carry_entry_shared _ _ _ _ _ _ _ _ _(independent_entry_partition _ _ _ _ _ _ _ _ _ _ _ _ _
   (independent_parent_component _ _ _ _ _ _ _ _ _ _ _ _ _ _ checked)))observations.
Proof.
 intros bound views root source lane induction argument worker roles source_facts worker_facts source_bind observations proposed checked id Member.
 pose proof(independent_parent_shared_names _ _ _ _ _ _ _ _ _ _ _ _ _ _ checked)as Shared.
 apply forallb_forall with(x:=id)in Shared;[|exact Member].
 eapply entry_identity_memberb_sound;exact Shared.
Qed.

End OutputProfile.
