(** Actual writes through separated source arguments cannot change a cached
    input. The separation comes from the immutable caller schema. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar NormalizedTypes NormalizedPrimitive NormalizedReadonlyCache NormalizedDeclarations.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory AccessEvents FiniteMemory Memref.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses.base Require Import InputFacts NativeArgumentSeparation ContractAlignment.
From Kcert.Analyses.cache Require Import ReadonlyCacheChecks.
From Kcert.Analyses.publication Require Import BlockWordPublication.
Import ListNotations.
Open Scope string_scope.

Theorem cache_checked_global_store_has_separated_argument :
 forall function schema cache operation value pointer width extents layout indices position,
 cache_store_separatedb function schema cache operation=true ->
 primitive_name operation="memref.store" ->
 primitive_operands operation=value::(pointer,NormalizedMemref width GlobalSpace extents layout)::indices ->
 cache_argument_position pointer 0(function_parameters function)=Some position ->
 native_contract_separatesb schema(readonly_cache_argument cache)position=true.
Proof.
 intros function schema cache operation value pointer width extents layout indices position Checked Name Operands Position.
 unfold cache_store_separatedb in Checked.
 rewrite Name,String.eqb_refl,Operands,Position in Checked.
 apply Bool.andb_true_iff in Checked as[_ Separated];exact Separated.
Qed.
Theorem cache_checked_floating_store_has_separated_argument :
 forall function schema cache operation value pointer format extents layout indices position,
 cache_store_separatedb function schema cache operation=true ->
 primitive_name operation="memref.store" ->
 primitive_operands operation=value::(pointer,NormalizedFloatingMemref format GlobalSpace extents layout)::indices ->
 cache_argument_position pointer 0(function_parameters function)=Some position ->
 native_contract_separatesb schema(readonly_cache_argument cache)position=true.
Proof.
 intros function schema cache operation value pointer format extents layout indices position Checked Name Operands Position.
 unfold cache_store_separatedb in Checked.
 rewrite Name,String.eqb_refl,Operands,Position in Checked.
 apply Bool.andb_true_iff in Checked as[_ Separated];exact Separated.
Qed.
Theorem cache_separated_actual_write_frames_input :
 forall iw cfg signature schema values entries source_position written_position source written memory next event,
 input_contract_valid iw cfg signature schema values entries ->
 native_contract_separatesb schema source_position written_position=true ->
 argument_view values source_position=Some source ->
 argument_view values written_position=Some written ->
 event_allocation event=view_allocation written ->
 write_event_effect cfg memory next event ->
 next(view_allocation source)=memory(view_allocation source).
Proof.
 intros iw cfg signature schema values entries source_position written_position source written memory next event
 Contract Separated Source Written Destination Effect.
 assert(Separations:Forall(argument_separation values)(contract_separations schema)).
 { destruct Contract as[_[_[_[_[_[_ Separations]]]]]];exact Separations. }
 destruct(native_contract_separates_sound _ _ _ _ Separations Separated)
 as[first[second[First[Second Different]]]].
 cbn in First,Second,Different;rewrite Source in First;injection First as <-.
 rewrite Written in Second;injection Second as <-.
 eapply actual_write_frames_external_allocation;[exact Effect|rewrite Destination;exact Different].
Qed.

Theorem cache_copy_address_alignment : forall alignment base slot,
 storage_alignment_compatibleb alignment Store32=true ->
 (base mod alignment=0)%Z ->
 ((base+4*slot)mod 4=0)%Z.
Proof.
 intros alignment base slot Checked Base.
 pose proof(stronger_alignment_respects_storage alignment Store32 base Checked Base)as Aligned.
 change(base mod 4=0)%Z in Aligned.
 rewrite Z.add_mod,Z.mul_mod by discriminate;rewrite Aligned;reflexivity.
Qed.
