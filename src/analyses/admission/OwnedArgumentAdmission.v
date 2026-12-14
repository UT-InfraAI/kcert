(** Admission facts lift only over their actual caller allocations. Fresh
    owned scratch is allowed in the target map, including uninitialized bytes. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding SequenceAdmission RuntimeMemory.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding Memref MemoryEquivalence KernelArguments FiniteMemory TypedStorage Invocation Barrier AttributedInvocation Interleaving.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import readonly.ReadonlyAllocationLocalTransport memory.GlobalMemoryContext admission.ArgumentAdmission.
From Kcert.Analyses Require Import correspondence.SourceOwnedScratch.
Import ListNotations.

Definition binding_allocation_lookup_equal(first second:byte_memory)binding:=
 forall view,runtime_view_layout binding=Some view->first(view_allocation view)=second(view_allocation view).
Lemma exact_lookup_one_allocation:forall first second id,
 first id=second id->one_allocation_agreement first second id.
Proof. intros first second id Equal;unfold one_allocation_agreement;rewrite Equal;destruct(second id);[apply allocation_equiv_refl|exact I]. Qed.
Lemma byte_store_same_allocation_total:forall iw cfg ctx first second id offset width value final,
 first id=second id->eval_byte_store iw cfg ctx first id offset width value=Returned final->
 exists next,eval_byte_store iw cfg ctx second id offset width value=Returned next.
Proof.
 intros iw cfg ctx first second id offset width [ty bits|ty] final Equal Store;[|discriminate].
 unfold eval_byte_store in Store|-*.
 destruct(scalar_type_eqb ty(storage_type width)&&value_wfb iw(Bits ty bits));[|discriminate].
 rewrite <-Equal;destruct(first id);[|discriminate].
 destruct(allocation_validb cfg b);[|discriminate].
 destruct(byte_access_check cfg ctx WriteAccess b offset width);[eexists;reflexivity|discriminate].
Qed.
Lemma memref_store_same_allocation_total:forall iw cfg ctx first second view args value final,
 first(view_allocation view)=second(view_allocation view)->
 eval_memref_store iw cfg ctx first view args value=Returned final->
 exists next,eval_memref_store iw cfg ctx second view args value=Returned next.
Proof.
 intros iw cfg ctx first second view args value final Equal Store;unfold eval_memref_store in Store|-*.
 rewrite <-(admit_descriptor_one_allocation _ _ _ _ _ (exact_lookup_one_allocation _ _ _ Equal)).
 destruct(admit_descriptor iw cfg first view)as[[]|reason| |reason|reason];cbn[bind_execution]in Store|-*;try discriminate.
 destruct(resolve_memref_access iw view args)as[offset|reason| |reason|reason];cbn[bind_execution]in Store|-*;try discriminate.
 eapply byte_store_same_allocation_total;eassumption.
Qed.
Theorem admission_binding_models_caller_allocation_lift:forall iw cfg source_context candidate_context first second fact binding,
 memory_global_domains first->binding_allocation_lookup_equal first second binding->
 admission_binding_models iw cfg source_context first fact binding->
 admission_binding_models iw cfg candidate_context second fact binding.
Proof.
 intros iw cfg source_context candidate_context first second fact binding Global Equal Model.
 destruct fact as[ty|lo hi|width extent readable writable|format|format extent readable writable|width literal|width lo hi];try exact Model.
 - destruct Model as[view[Binding[Width[Read Write]]]];subst binding;exists view;split;[reflexivity|];split;[exact Width|];split.
   + intros index Range Enabled;destruct(Read index Range Enabled)as[bits Load];exists bits.
     rewrite <-(memref_load_one_allocation iw cfg candidate_context first second view[Bits Index index]
       (exact_lookup_one_allocation _ _ _(Equal view eq_refl))).
     rewrite <-(global_memref_load_context iw cfg source_context candidate_context first view[Bits Index index]Global);exact Load.
   + intros index Range Enabled;destruct(Write index Range Enabled)as[final Store].
     rewrite(global_memref_store_context iw cfg source_context candidate_context first view[Bits Index index]
       (make_bits iw(storage_type width)0)Global)in Store.
     eapply memref_store_same_allocation_total;[exact(Equal view eq_refl)|exact Store].
 - destruct Model as[view[Binding[Typed[Read Write]]]];subst binding;exists view;split;[reflexivity|];split;[exact Typed|];split.
   + intros index Range Enabled;destruct(Read index Range Enabled)as[bits Load];exists bits.
     rewrite <-(memref_load_one_allocation iw cfg candidate_context first second view[Bits Index index]
       (exact_lookup_one_allocation _ _ _(Equal view eq_refl))).
     rewrite <-(global_memref_load_context iw cfg source_context candidate_context first view[Bits Index index]Global);exact Load.
   + intros index Range Enabled;destruct(Write index Range Enabled)as[final Store].
     rewrite(global_memref_store_context iw cfg source_context candidate_context first view[Bits Index index]
       (make_bits iw(storage_type(storage_representation(FloatingStorage format)))0)Global)in Store.
     eapply memref_store_same_allocation_total;[exact(Equal view eq_refl)|exact Store].
Qed.

Lemma caller_view_allocation_present:forall iw cfg entries view,
 caller_view_valid iw cfg(listed_memory entries)view->
 existsb(fun entry=>Nat.eqb(view_allocation view)(entry_identity entry))entries=true.
Proof.
 intros iw cfg entries view [_[_[allocation[Known Rest]]]].
 destruct(lookup_allocation_entry _ _ _ Known)as[entry[Member[Identity Object]]].
 apply existsb_exists;exists entry;split;[exact Member|apply Nat.eqb_eq;symmetry;exact Identity].
Qed.
Lemma caller_binding_projection_lookup:forall iw cfg entries second binding,
 caller_binding_valid iw cfg(listed_memory entries)binding->
 (forall id,owned_caller_projection entries second id=owned_caller_projection entries(listed_memory entries)id)->
 binding_allocation_lookup_equal(listed_memory entries)second binding.
Proof.
 intros iw cfg entries second binding Valid Projection view Layout.
 destruct binding as[scalar|layout|value|format layout];cbn[runtime_view_layout]in Layout;try discriminate;
 inversion Layout;subst view;pose proof(caller_view_allocation_present _ _ _ _ Valid)as Present;
 specialize(Projection(view_allocation layout));unfold owned_caller_projection in Projection;rewrite Present in Projection;symmetry;exact Projection.
Qed.

Theorem generated_argument_environment_owned_projection:forall iw cfg candidate_context parameters schema values entries arguments facts second,
 input_contract_valid iw cfg(map snd parameters)schema values entries->caller_globalsb entries=true->
 attach_arguments parameters values=Returned arguments->derive_parameter_facts iw cfg schema 0 parameters=Some facts->
 (forall id,owned_caller_projection entries second id=owned_caller_projection entries(listed_memory entries)id)->
 admission_environment_models iw cfg candidate_context second facts(argument_environment arguments).
Proof.
 intros iw cfg candidate_context parameters schema values entries arguments facts second Contract Globals Attached Derived Projection.
 pose proof(generated_argument_environment iw cfg candidate_context parameters schema values entries arguments facts Contract Attached Derived)as Model.
 pose proof(attach_arguments_exact _ _ _ Attached)as[Signature Values].
 destruct Contract as[Typed[Unique[Canonical[Callers Rest]]]].
 intros id;specialize(Model id);destruct(admission_lookup facts id)as[fact|]eqn:Fact;[|exact Model].
 destruct Model as[binding[Known Meaning]];exists binding;split;[exact Known|].
 destruct(lookup_argument_entry _ _ _ Known)as[argument[Member[Identity Binding]]].
 assert(Valid:caller_binding_valid iw cfg(listed_memory entries)binding).
 { rewrite Forall_forall in Callers;apply Callers;rewrite <-Values,<-Binding;apply in_map;exact Member. }
 eapply admission_binding_models_caller_allocation_lift;[apply caller_memory_global_domains;exact Globals| |exact Meaning].
 eapply caller_binding_projection_lookup;[exact Valid|exact Projection].
Qed.

Theorem initialize_owned_invocation_argument_models:forall settings declarations caller
 (realization:owned_scratch_realization settings declarations caller)capabilities body parameters values schema facts arguments initial context,
 input_contract_valid(launch_index_width(settings_limits settings))(settings_memory settings)(map snd parameters)schema values caller->
 attach_arguments parameters values=Returned arguments->
 derive_parameter_facts(launch_index_width(settings_limits settings))(settings_memory settings)schema 0 parameters=Some facts->
 initialize_owned_invocation _ _ _ realization capabilities body parameters values=Returned initial->
 admission_environment_models(launch_index_width(settings_limits settings))(settings_memory settings)context(collective_memory initial)facts(argument_environment arguments).
Proof.
 intros settings declarations caller realization capabilities body parameters values schema facts arguments initial context Contract Attached Derived Initialized.
 destruct(attributed_invocation_origin _ _ _ _ _ _ _ _ _ _ Initialized)as[Globals Rest].
 eapply generated_argument_environment_owned_projection;
 [exact Contract|exact Globals|exact Attached|exact Derived|].
 intros id;eapply initialize_owned_invocation_caller_projection;exact Initialized.
Qed.
