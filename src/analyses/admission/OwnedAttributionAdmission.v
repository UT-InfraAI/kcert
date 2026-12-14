(** Static rank-one owned attributions receive writable-only admission facts.
    Their initial cells remain uninitialized. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding SequenceAdmission StructuredIR NormalizedDeclarations NormalizedStructured.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding Memref MemoryTotality KernelArguments StaticScratch StaticAttributions
 AttributedInvocation Invocation FiniteMemory LaunchContext Barrier TypedStorage TypedMemref Interleaving ThreadStep LaunchCoverage CompactParticipants.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import memory.RankOneAccess correspondence.OwnedScratchConstruction readonly.ReadonlyAllocationLocalTransport correspondence.OwnedOriginalEntryAgreement admission.ArgumentAdmission.
From Kcert.Analyses Require Import correspondence.SourceOwnedScratch.
From Kcert.Analyses Require Import admission.OwnedArgumentAdmission.
Import ListNotations.
Open Scope Z_scope.

Theorem rank_one_visible_byte_access:forall iw cfg ctx memory view allocation extent index mode,
 admit_descriptor iw cfg memory view=Returned tt->memory(view_allocation view)=Some allocation->
 view_offset view=0->view_extents view=[extent]->view_strides view=[1]->
 allocation_live allocation=true->domain_visible ctx(allocation_domain allocation)->access_permission mode allocation=true->
 config_alignment cfg(view_element view)=Z.of_nat(storage_bytes(view_element view))->
 allocation_base allocation mod Z.of_nat(storage_bytes(view_element view))=0->0<=index<extent->
 byte_access_check cfg ctx mode allocation(Z.of_nat(storage_bytes(view_element view))*index)(view_element view)=true.
Proof.
 intros iw cfg ctx memory view allocation extent index mode Descriptor Known Offset Extents Strides Live Visible Permission Alignment Base Range.
 destruct(admit_descriptor_sound _ _ _ _ Descriptor)as[_[other[Other[_[_[_ End]]]]]].
 rewrite Known in Other;inversion Other;subst other.
 unfold view_byte_end,view_last_element,view_empty in End;rewrite Extents,Strides,Offset in End.
 cbn[existsb view_span]in End;assert(Nonempty:(extent=?0)=false)by(apply Z.eqb_neq;lia);rewrite Nonempty in End;cbn in End.
 pose proof(storage_bytes_positive(view_element view))as Positive.
 apply byte_access_check_spec;unfold byte_access_valid;rewrite Live,Permission,Alignment;
 repeat split;try exact Visible;try reflexivity;try nia.
 rewrite Z.add_mod by lia;rewrite Base,Z.mul_mod by lia;rewrite Z.mod_same by lia;reflexivity.
Qed.
Theorem rank_one_visible_write_total:forall iw cfg ctx memory view allocation extent index bits,
 admit_descriptor iw cfg memory view=Returned tt->memory(view_allocation view)=Some allocation->
 view_offset view=0->view_extents view=[extent]->view_strides view=[1]->
 allocation_live allocation=true->domain_visible ctx(allocation_domain allocation)->allocation_writable allocation=true->
 config_alignment cfg(view_element view)=Z.of_nat(storage_bytes(view_element view))->
 allocation_base allocation mod Z.of_nat(storage_bytes(view_element view))=0->
 0<=index<extent->value_well_formed iw(Bits(storage_type(view_element view))bits)->
 exists final,eval_memref_store iw cfg ctx memory view[Bits Index index](Bits(storage_type(view_element view))bits)=Returned final.
Proof.
 intros iw cfg ctx memory view allocation extent index bits Descriptor Known Offset Extents Strides Live Visible Write Alignment Base Range Valid.
 pose proof(rank_one_visible_byte_access _ _ _ _ _ _ _ _ WriteAccess Descriptor Known Offset Extents Strides Live Visible Write Alignment Base Range)as Access.
 destruct(admit_descriptor_sound _ _ _ _ Descriptor)as[_[other[Other[Allocation Rest]]]];rewrite Known in Other;inversion Other;subst other.
 unfold eval_memref_store;rewrite Descriptor,(resolve_rank_one_access _ _ _ _ _ _ Descriptor Offset Extents Strides Range);cbn[bind_execution].
 unfold eval_byte_store;rewrite(proj2(scalar_type_eqb_spec _ _)eq_refl),(proj2(value_wfb_spec _ _)Valid);cbn[andb].
 rewrite Known,(proj2(allocation_validb_spec _ _)Allocation),Access;eexists;reflexivity.
Qed.

Definition derive_attribution_admission_fact cfg declaration:option admission_fact:=
 match attribution_extents declaration,attribution_strides declaration with
 |[extent],[stride]=>if (attribution_offset declaration=?0)&&(stride=?1)&&
 (config_alignment cfg(attribution_element declaration)=?Z.of_nat(storage_bytes(attribution_element declaration)))
 then Some(match attribution_format declaration with
 |None=>AdmissionView(attribution_element declaration)extent false true
 |Some format=>AdmissionFloatingView format extent false true end)else None
 |_,_=>None end.
Fixpoint derive_owned_attribution_facts cfg declarations facts:option admission_facts:=
 match declarations with
 |[]=>Some facts
 |declaration::following=>match derive_attribution_admission_fact cfg declaration with
 |Some fact=>match admission_bind facts(attribution_identity declaration)fact with
 |Some next=>derive_owned_attribution_facts cfg following next|None=>None end
 |None=>None end end.
Lemma derived_attribution_fact_layout:forall cfg declaration fact,
 derive_attribution_admission_fact cfg declaration=Some fact->exists extent,
 attribution_offset declaration=0/\attribution_extents declaration=[extent]/\attribution_strides declaration=[1]/\
 config_alignment cfg(attribution_element declaration)=Z.of_nat(storage_bytes(attribution_element declaration))/\
 fact=match attribution_format declaration with
 |None=>AdmissionView(attribution_element declaration)extent false true
 |Some format=>AdmissionFloatingView format extent false true end.
Proof.
 intros cfg declaration fact Derived;unfold derive_attribution_admission_fact in Derived.
 destruct(attribution_extents declaration)as[|extent[|extra rest]]eqn:Extents;try discriminate.
 destruct(attribution_strides declaration)as[|stride[|extra rest]]eqn:Strides;try discriminate.
 destruct((attribution_offset declaration=?0)&&(stride=?1)&&
 (config_alignment cfg(attribution_element declaration)=?Z.of_nat(storage_bytes(attribution_element declaration))))eqn:Checked;[|discriminate].
 repeat rewrite Bool.andb_true_iff in Checked;destruct Checked as[[Offset Stride]Alignment];apply Z.eqb_eq in Offset,Stride,Alignment;subst stride.
 inversion Derived;subst fact;exists extent;repeat split;assumption || reflexivity.
Qed.

Theorem realized_owned_attribution_fact_models:forall settings declarations(plan:owned_workgroup_plan settings declarations)caller
 (realization:owned_scratch_realization settings declarations caller)owner declaration instance fact,
 In declaration declarations->lookup_instance(realized_owned_instances _ _ _ realization)(attribution_key declaration owner)=Some instance->
 derive_attribution_admission_fact(settings_memory settings)declaration=Some fact->
 admission_binding_models(launch_index_width(settings_limits settings))(settings_memory settings)owner
 (listed_memory(invocation_entries caller(realized_owned_instances _ _ _ realization)))fact
 (attribution_binding declaration(instance_reservation instance)).
Proof.
 intros settings declarations plan caller realization owner declaration instance fact Member Lookup Derived.
 pose proof(lookup_instance_in _ _ _ Lookup)as[Instance Key].
 destruct(covered_instance_declared_layout _ _ _ _ _ owner declaration instance(realized_owned_coverage _ _ _ realization)Member Lookup)as[Valid Domain].
 destruct Valid as[Format[OwnerKind[Elements[Size[Finite Descriptor]]]]].
 destruct(derived_attribution_fact_layout _ _ _ Derived)as[extent[Offset[Extents[Strides[Alignment Fact]]]]];subst fact.
 assert(Known:listed_memory(invocation_entries caller(realized_owned_instances _ _ _ realization))
 (scratch_identity(instance_reservation instance))=Some(scratch_allocation(instance_reservation instance))).
 { eapply checked_scratch_lookup;[exact(realized_owned_extension _ _ _ realization)|unfold invocation_reservations;apply in_map;exact Instance]. }
 assert(Local:one_allocation_agreement(listed_memory[scratch_entry(instance_reservation instance)])
 (listed_memory(invocation_entries caller(realized_owned_instances _ _ _ realization)))(scratch_identity(instance_reservation instance))).
 { apply exact_lookup_one_allocation;cbn[listed_memory lookup_allocation scratch_entry];rewrite Nat.eqb_refl;exact(eq_sym Known). }
 assert(DescriptorChecked:admit_descriptor(launch_index_width(settings_limits settings))(settings_memory settings)
 (listed_memory(invocation_entries caller(realized_owned_instances _ _ _ realization)))(attribution_descriptor declaration(instance_reservation instance))=Returned tt).
 { rewrite <-(admit_descriptor_one_allocation (launch_index_width(settings_limits settings))(settings_memory settings)
 (listed_memory[scratch_entry(instance_reservation instance)])
 (listed_memory(invocation_entries caller(realized_owned_instances _ _ _ realization)))
 (attribution_descriptor declaration(instance_reservation instance))Local);exact Descriptor. }
 assert(Visible:domain_visible owner(scratch_domain(scratch_owner_id(instance_reservation instance)))).
 { rewrite Domain;unfold attribution_domain;destruct(attribution_kind_id declaration);cbn;auto. }
 assert(Base:scratch_abstract_base(instance_reservation instance)mod Z.of_nat(storage_bytes(attribution_element declaration))=0).
 { pose proof(owned_workgroup_alignment_checked _ _ plan caller instance(attribution_element declaration)
 ltac:(rewrite <-(realized_owned_generated _ _ _ realization);exact Instance))as[Positive Aligned];rewrite Alignment in Aligned;exact Aligned. }
 assert(Write:forall index,0<=index<extent->exists final,
 eval_memref_store(launch_index_width(settings_limits settings))(settings_memory settings)owner
 (listed_memory(invocation_entries caller(realized_owned_instances _ _ _ realization)))(attribution_descriptor declaration(instance_reservation instance))
 [Bits Index index](make_bits(launch_index_width(settings_limits settings))(storage_type(attribution_element declaration))0)=Returned final).
 { intros index Range;unfold make_bits.
 eapply rank_one_visible_write_total with(allocation:=scratch_allocation(instance_reservation instance));
 [exact DescriptorChecked|exact Known|exact Offset|exact Extents|exact Strides|reflexivity|exact Visible|reflexivity|exact Alignment|exact Base|exact Range|apply normalize_bits_range]. }
 unfold attribution_binding;destruct(attribution_format declaration)as[format|]eqn:Floating;cbn[admission_binding_models].
 - exists(attribution_descriptor declaration(instance_reservation instance));split;[reflexivity|];split.
   + unfold typed_view_valid;cbn;unfold attribution_format_valid in Format;rewrite Floating in Format;exact Format.
   + split;[intros;discriminate|intros index Range Enabled;unfold attribution_format_valid in Format;rewrite Floating in Format;
     rewrite <-Format;exact(Write index Range)].
 - exists(attribution_descriptor declaration(instance_reservation instance));split;[reflexivity|];split;[reflexivity|].
   split;[intros;discriminate|intros index Range Enabled;exact(Write index Range)].
Qed.

Theorem bind_checked_attributions_admission_models:forall declarations iw cfg owner memory instances facts next first final,
 derive_owned_attribution_facts cfg declarations facts=Some next->
 admission_environment_models iw cfg owner memory facts first->
 (forall declaration instance fact,In declaration declarations->
   lookup_instance instances(attribution_key declaration owner)=Some instance->
   derive_attribution_admission_fact cfg declaration=Some fact->
   admission_binding_models iw cfg owner memory fact(attribution_binding declaration(instance_reservation instance)))->
 bind_attributions first declarations instances owner=Returned final->
 admission_environment_models iw cfg owner memory next final.
Proof.
 induction declarations as[|declaration following IH];intros iw cfg owner memory instances facts next first final Derived Initial Meanings Bind.
 - cbn[derive_owned_attribution_facts]in Derived;inversion Derived;subst next;cbn[bind_attributions]in Bind;inversion Bind;subst final;exact Initial.
 - cbn[derive_owned_attribution_facts]in Derived.
   destruct(derive_attribution_admission_fact cfg declaration)as[fact|]eqn:Fact;[|discriminate].
   destruct(admission_bind facts(attribution_identity declaration)fact)as[middle_facts|]eqn:Facts;[|discriminate].
   cbn[bind_attributions]in Bind.
   destruct(lookup_instance instances(attribution_key declaration owner))as[instance|]eqn:Instance;[|discriminate].
   destruct(bind_fresh first(attribution_identity declaration)(attribution_binding declaration(instance_reservation instance)))
     as[middle|reason| |reason|reason]eqn:Middle;cbn[bind_execution]in Bind;try discriminate.
   pose proof(Meanings declaration instance fact(or_introl eq_refl)Instance Fact)as Meaning.
   destruct(admission_bind_sound _ _ _ _ _ _ _ _ _ _ Facts Initial Meaning)as[after[Actual Model]].
   rewrite Middle in Actual;inversion Actual;subst after.
   eapply IH;[exact Derived|exact Model| |exact Bind].
   intros decl reservation info Member;apply Meanings;right;exact Member.
Qed.

Theorem bind_realized_owned_attribution_models:forall settings declarations(plan:owned_workgroup_plan settings declarations)caller
 (realization:owned_scratch_realization settings declarations caller)owner facts next first final,
 derive_owned_attribution_facts(settings_memory settings)declarations facts=Some next->
 admission_environment_models(launch_index_width(settings_limits settings))(settings_memory settings)owner
 (listed_memory(invocation_entries caller(realized_owned_instances _ _ _ realization)))facts first->
 bind_attributions first declarations(realized_owned_instances _ _ _ realization)owner=Returned final->
 admission_environment_models(launch_index_width(settings_limits settings))(settings_memory settings)owner
 (listed_memory(invocation_entries caller(realized_owned_instances _ _ _ realization)))next final.
Proof.
 intros settings declarations plan caller realization owner facts next first final Derived Initial Bind.
 eapply bind_checked_attributions_admission_models;[exact Derived|exact Initial| |exact Bind].
 intros declaration instance fact Member Lookup Fact;eapply(realized_owned_attribution_fact_models settings declarations plan caller realization);[exact Member|exact Lookup|exact Fact].
Qed.

Theorem initialized_owned_invocation_member_models:forall settings declarations(plan:owned_workgroup_plan settings declarations)caller
 (realization:owned_scratch_realization settings declarations caller)capabilities body parameters values schema arguments facts next initial physical parent,
 input_contract_valid(launch_index_width(settings_limits settings))(settings_memory settings)(map snd parameters)schema values caller->
 attach_arguments parameters values=Returned arguments->
 derive_parameter_facts(launch_index_width(settings_limits settings))(settings_memory settings)schema 0 parameters=Some facts->
 derive_owned_attribution_facts(settings_memory settings)declarations facts=Some next->
 initialize_owned_invocation _ _ _ realization capabilities body parameters values=Returned initial->
 In(start_collective(start_thread{|seed_context:=physical;seed_body:=body;seed_environment:=parent|}))(collective_threads initial)->
 admission_environment_models(launch_index_width(settings_limits settings))(settings_memory settings)(physical_access_context physical)
 (collective_memory initial)next parent/\
 check_execution_context(launch_index_width(settings_limits settings))(PhysicalContext(settings_limits settings)physical)=Returned tt.
Proof.
 intros settings declarations plan caller realization capabilities body parameters values schema arguments facts next initial physical parent
 Contract Attached Derived Extended Initialized Member.
 pose proof(initialize_owned_invocation_argument_models _ _ _ realization _ _ _ _ _ _ _ _ (physical_access_context physical)
 Contract Attached Derived Initialized)as Original.
 destruct(initialized_attributed_original_entry settings capabilities body
 (materialize_participants(settings_shape settings)CompleteLaunchParticipants)parameters values caller declarations
 (realized_owned_instances _ _ _ realization)initial arguments
 (start_collective(start_thread{|seed_context:=physical;seed_body:=body;seed_environment:=parent|}))[] Attached Initialized Member eq_refl)
 as[participant[Thread[Bindings[Context Agree]]]].
 inversion Thread;subst.
 destruct(initialize_owned_invocation_memory _ _ _ realization _ _ _ _ _ Initialized)as[Complete Memory].
 split;[|exact Context];rewrite Memory in Original|-*.
 eapply(bind_realized_owned_attribution_models settings declarations plan caller realization);[exact Extended|exact Original|exact Bindings].
Qed.

Theorem initialized_owned_candidate_member_models:forall settings source selector(plan:owned_candidate_plan settings source selector)caller
 (Finite:check_finite_memory(settings_memory settings)caller=true)(Global:caller_globalsb caller=true)
 capabilities values schema arguments facts next initial physical parent,
 input_contract_valid(launch_index_width(settings_limits settings))(settings_memory settings)
 (map snd(decoded_function_parameters(owned_candidate_kernel _ _ _ plan)))schema values caller->
 attach_arguments(decoded_function_parameters(owned_candidate_kernel _ _ _ plan))values=Returned arguments->
 derive_parameter_facts(launch_index_width(settings_limits settings))(settings_memory settings)schema 0
 (decoded_function_parameters(owned_candidate_kernel _ _ _ plan))=Some facts->
 derive_owned_attribution_facts(settings_memory settings)(decoded_function_attributions(owned_candidate_kernel _ _ _ plan))facts=Some next->
 initialize_owned_candidate _ _ _ plan caller Finite Global capabilities values=Returned initial->
 In(start_collective(start_thread{|seed_context:=physical;
 seed_body:=decoded_body(decoded_function_region(owned_candidate_kernel _ _ _ plan));seed_environment:=parent|}))(collective_threads initial)->
 admission_environment_models(launch_index_width(settings_limits settings))(settings_memory settings)(physical_access_context physical)
 (collective_memory initial)next parent/\
 check_execution_context(launch_index_width(settings_limits settings))(PhysicalContext(settings_limits settings)physical)=Returned tt.
Proof.
 intros settings source selector plan caller Finite Global capabilities values schema arguments facts next initial physical parent
 Contract Attached Derived Extended Initialized Member.
 eapply(initialized_owned_invocation_member_models settings(decoded_function_attributions(owned_candidate_kernel _ _ _ plan))
 (owned_candidate_scratch _ _ _ plan)caller(realize_owned_candidate _ _ _ plan caller Finite Global));
 [exact Contract|exact Attached|exact Derived|exact Extended|exact Initialized|exact Member].
Qed.
