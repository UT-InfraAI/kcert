(** * Owned declarations determine dense block views and exact entry bindings.
    The descriptor lookup is computed from the realized instance table. The
    owned plan derives access, alignment, and distinct allocation identities. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith NArith.NArith.
From Kcert.Spec.ir Require Import Scalar FloatingValue RuntimeBinding StructuredIR SequenceAdmission ExecutionOutcome.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref FiniteMemory MemoryTotality LaunchContext AttributedInvocation StaticScratch StaticAttributions Interleaving.
From Kcert.Analyses Require Import correspondence.OwnedScratchConstruction.
From Kcert.Analyses Require Import correspondence.SourceOwnedScratch.
From Kcert.Analyses Require Import boolean.CheckedBooleanBlockProtocol.
From Kcert.Analyses Require Import publication.OwnedPublishedWordArray.
From Kcert.Analyses Require Import boolean.OwnedBooleanEntryFactory.
Import ListNotations.
Definition boolean_owned_block_view declaration instances block:memref_descriptor:=
 match lookup_instance instances(attribution_key declaration{|context_block:=block;context_thread:=0|})with
 |Some instance=>attribution_descriptor declaration(instance_reservation instance)
 |None=>{|view_allocation:=0;view_element:=Store32;view_space:=WorkgroupSpace;view_offset:=0;view_extents:=[0];view_strides:=[1]|}end.
Theorem boolean_owned_block_view_actual :forall declaration instances owner instance,
 attribution_kind_id declaration=WorkgroupAttribution ->lookup_instance instances(attribution_key declaration owner)=Some instance ->
 boolean_owned_block_view declaration instances(context_block owner)=attribution_descriptor declaration(instance_reservation instance).
Proof.
 intros declaration instances owner instance Kind Lookup;unfold boolean_owned_block_view,attribution_key,attribution_domain in *.
 rewrite Kind in *;cbn in *;rewrite Lookup;reflexivity.
Qed.
Lemma distinct_member_map_identity :forall(A B:Type)(f:A->B)list first second,
 NoDup(map f list)->In first list->In second list->f first=f second ->first=second.
Proof.
 intros A B f list;induction list as[|head rest IH];intros first second Unique First Second Equal;[contradiction|].
 inversion Unique as[|x xs Absent Tail];subst;destruct First as[<-|First];destruct Second as[<-|Second];[reflexivity| | |eapply IH;eassumption].
 - exfalso;apply Absent;rewrite Equal;apply in_map;exact Second.
 - exfalso;apply Absent;rewrite <-Equal;apply in_map;exact First.
Qed.
Theorem actual_owned_declaration_binding :forall declarations arguments instances owner env declaration,
 NoDup(map attribution_identity declarations)->In declaration declarations ->attribution_kind_id declaration=WorkgroupAttribution ->
 bind_attributions arguments declarations instances owner=Returned env ->
 env(attribution_identity declaration)=Some(match attribution_format declaration with
 |Some format=>FloatingMemrefBinding format(boolean_owned_block_view declaration instances(context_block owner))
 |None=>MemrefBinding(boolean_owned_block_view declaration instances(context_block owner))end).
Proof.
 intros declarations arguments instances owner env declaration Unique Member Kind Bound.
 destruct(bind_attributions_exact _ _ _ _ _ Unique Bound _ Member)as[instance[Lookup Present]].
 rewrite(boolean_owned_block_view_actual _ _ _ _ Kind Lookup);exact Present.
Qed.

Theorem actual_boolean_dense_owned_pair :forall settings declarations parameters schema initial_facts syntax extent
 (entry:checked_owned_boolean_entry settings declarations parameters schema initial_facts syntax extent)caller
 (plan:owned_workgroup_plan settings declarations)(realization:owned_scratch_realization settings declarations caller)owner memory,
 In owner(owned_workgroup_owners(settings_shape settings)) ->
 memory_initialized_extension(listed_memory(invocation_entries caller(realized_owned_instances _ _ _ realization)))memory ->
 let partial:=boolean_owned_block_view(owned_boolean_partial_declaration _ _ _ _ _ _ _ entry)(realized_owned_instances _ _ _ realization)(context_block owner)in
 let flag:=boolean_owned_block_view(owned_boolean_flag_declaration _ _ _ _ _ _ _ entry)(realized_owned_instances _ _ _ realization)(context_block owner)in
 dense_owned_word_access(launch_index_width(settings_limits settings))(settings_memory settings)owner memory partial extent /\
 dense_owned_word_access(launch_index_width(settings_limits settings))(settings_memory settings)owner memory flag extent /\
 view_space partial=WorkgroupSpace /\view_space flag=WorkgroupSpace /\view_allocation partial<>view_allocation flag.
Proof.
 intros settings declarations parameters schema initial_facts syntax extent entry caller plan realization owner memory Owner Extension partial flag.
 destruct(boolean_owned_layoutb_sound _ _ _(owned_boolean_partial_layout _ _ _ _ _ _ _ entry))as[PK[PF[PE[PO[PX PS]]]]].
 destruct(boolean_owned_layoutb_sound _ _ _(owned_boolean_flag_layout _ _ _ _ _ _ _ entry))as[FK[FF[FE[FO[FX FS]]]]].
 destruct(owned_dense_word_access_derived settings declarations caller plan realization owner
 (owned_boolean_partial_declaration _ _ _ _ _ _ _ entry)extent memory Owner(owned_boolean_partial_member _ _ _ _ _ _ _ entry)
 PK PE PO PX PS(owned_boolean_word_alignment _ _ _ _ _ _ _ entry)Extension)as[pi[PL PA]].
 destruct(owned_dense_word_access_derived settings declarations caller plan realization owner
 (owned_boolean_flag_declaration _ _ _ _ _ _ _ entry)extent memory Owner(owned_boolean_flag_member _ _ _ _ _ _ _ entry)
 FK FE FO FX FS(owned_boolean_word_alignment _ _ _ _ _ _ _ entry)Extension)as[fi[FL FA]].
 unfold partial,flag;rewrite(boolean_owned_block_view_actual _ _ _ _ PK PL),(boolean_owned_block_view_actual _ _ _ _ FK FL).
 split;[exact PA|];split;[exact FA|];split;[change(attribution_space(owned_boolean_partial_declaration _ _ _ _ _ _ _ entry)=WorkgroupSpace);unfold attribution_space;rewrite PK;reflexivity|].
 split;[change(attribution_space(owned_boolean_flag_declaration _ _ _ _ _ _ _ entry)=WorkgroupSpace);unfold attribution_space;rewrite FK;reflexivity|].
 cbn[attribution_descriptor];intro Same.
 assert(Unique:NoDup(map(fun instance=>scratch_identity(instance_reservation instance))(realized_owned_instances _ _ _ realization))).
 { rewrite(realized_owned_generated _ _ _ realization);apply owned_workgroup_instances_unique. }
 destruct(lookup_instance_in _ _ _ PL)as[PM PKey];destruct(lookup_instance_in _ _ _ FL)as[FM FKey].
 assert(Equal:pi=fi)by(eapply distinct_member_map_identity;[exact Unique|exact PM|exact FM|exact Same]);subst fi.
 assert(Keys:attribution_key(owned_boolean_partial_declaration _ _ _ _ _ _ _ entry)owner=
   attribution_key(owned_boolean_flag_declaration _ _ _ _ _ _ _ entry)owner)by congruence.
 apply(f_equal fst)in Keys;change(attribution_identity(owned_boolean_partial_declaration _ _ _ _ _ _ _ entry)=attribution_identity(owned_boolean_flag_declaration _ _ _ _ _ _ _ entry))in Keys.
 rewrite(owned_boolean_partial_identity _ _ _ _ _ _ _ entry),(owned_boolean_flag_identity _ _ _ _ _ _ _ entry)in Keys.
 exact(owned_boolean_view_ids_distinct _ _ _ _ _ _ _ entry Keys).
Qed.
