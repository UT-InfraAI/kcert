(** Keep entry bindings and owned memory when a block changes its physical
    participant count. Workgroup reservations depend on the grid. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteMemory FiniteMemory StaticScratch StaticAttributions AttributedInvocation Invocation.
From Kcert.Analyses Require Import base.BoundedEnvironment base.BoundedBindingDomain correspondence.OwnedScratchConstruction scheduling.WorkgroupMemoryContext coalesce.CoalescedSetup.
Import ListNotations.
Open Scope Z_scope.

Theorem workgroup_instances_same_grid:forall cfg first second declarations caller,
 launch_grid first=launch_grid second->
 owned_workgroup_instances cfg first declarations caller=owned_workgroup_instances cfg second declarations caller.
Proof.
 intros cfg first second declarations caller Grid.
 unfold owned_workgroup_instances,owned_workgroup_prototypes,owned_template_pairs,owned_workgroup_blocks.
 rewrite Grid;reflexivity.
Qed.
Theorem workgroup_initial_memory_same_grid:forall cfg first second declarations caller,
 launch_grid first=launch_grid second->
 listed_memory(invocation_entries caller(owned_workgroup_instances cfg first declarations caller))=
 listed_memory(invocation_entries caller(owned_workgroup_instances cfg second declarations caller)).
Proof. intros;rewrite(workgroup_instances_same_grid _ _ _ _ _ H);reflexivity. Qed.

Theorem workgroup_initial_memory_nonprivate:forall cfg shape declarations caller,
 caller_globalsb caller=true->
 memory_nonprivate_domains(listed_memory(invocation_entries caller(owned_workgroup_instances cfg shape declarations caller))).
Proof.
 intros cfg shape declarations caller Global id allocation Lookup.
 destruct(lookup_allocation_entry _ _ _ Lookup)as[entry[Member[Identity Value]]].
 unfold invocation_entries,extended_entries in Member;apply in_app_or in Member as[Caller|Scratch].
 - apply caller_globalsb_spec in Global;rewrite Forall_forall in Global;specialize(Global _ Caller).
   rewrite<-Value,Global;exact I.
 - unfold invocation_reservations in Scratch;rewrite map_map in Scratch.
   apply in_map_iff in Scratch as[instance[<- Member]].
   destruct(owned_workgroup_instances_domain _ _ _ _ _ Member)as[block Domain].
   cbn[scratch_entry entry_allocation scratch_allocation allocation_domain]in Value.
   rewrite<-Value;cbn[scratch_allocation allocation_domain];rewrite Domain;exact I.
Qed.

Theorem workgroup_attribution_bindings_same_block:forall declarations instances first second env,
 owned_workgroup_declarationsb declarations=true->context_block first=context_block second->
 bind_attributions env declarations instances first=bind_attributions env declarations instances second.
Proof.
 induction declarations as[|declaration rest IH];intros instances first second env Workgroup Block;[reflexivity|].
 cbn[owned_workgroup_declarationsb forallb]in Workgroup;apply Bool.andb_true_iff in Workgroup as[Kind Rest].
 destruct(attribution_kind_id declaration)eqn:Declaration;[|discriminate].
 cbn[bind_attributions];unfold attribution_key,attribution_domain;rewrite Declaration,Block.
 destruct(lookup_instance instances(attribution_identity declaration,WorkgroupDomain(context_block second)))as[instance|];[|reflexivity].
 destruct(bind_fresh env(attribution_identity declaration)(attribution_binding declaration(instance_reservation instance)))
 as[local|reason| |reason|reason];cbn[bind_execution];try reflexivity;apply IH;assumption.
Qed.

Theorem bounded_attribution_bindings_absent:forall declarations instances owner bound env local,
 identities_below bound(map attribution_identity declarations)->environment_absent_above bound env->
 bind_attributions env declarations instances owner=Returned local->environment_absent_above bound local.
Proof.
 intros declarations instances owner bound env local Bounds Absent Bound id Above.
 rewrite(bind_attributions_frame _ _ _ _ _ _ Bound);[apply Absent;exact Above|].
 intros Member;apply Forall_forall with(x:=id)in Bounds;[lia|exact Member].
Qed.

Theorem coarsened_entry_truth_complete:forall bound env,
 environment_absent_above bound env->exists parent,
 bind_fresh env bound(ScalarBinding(Bits(Integer W1)1))=Returned parent/\
 environments_agree_below bound env parent/\
 lookup_scalar parent bound=Returned(Bits(Integer W1)1)/\environment_absent_above(S bound)parent.
Proof.
 intros bound env Absent.
 destruct(coalesced_bind_available env bound(ScalarBinding(Bits(Integer W1)1))(Absent bound ltac:(lia)))as[parent Bind].
 exists parent;split;[exact Bind|];split.
 - apply fresh_binding_preserves_below with(id:=bound)(value:=ScalarBinding(Bits(Integer W1)1));[lia|exact Bind].
 - split.
   + unfold lookup_scalar;rewrite(bind_fresh_lookup _ _ _ _ Bind);reflexivity.
   + intros id Above;rewrite(bind_fresh_frame _ _ _ _ _ Bind)by lia;apply Absent;lia.
Qed.
