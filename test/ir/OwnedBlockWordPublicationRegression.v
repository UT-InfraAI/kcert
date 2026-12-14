(** * Universal publication from the actual checked owned template. *)
From Stdlib Require Import Lists.List ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory FiniteMemory Memref MemoryTotality AccessEvents StaticScratch StaticAttributions AttributedInvocation.
From Kcert.Analyses Require Import publication.BlockWordPublication.
From Kcert.Analyses Require Import correspondence.SourceOwnedScratch publication.OwnedBlockWordPublication.
From Kcert.Spec.profiles.a100_v0 Require Import MemoryLayout.
From Kcert.Test.ir Require Import OwnedBlockPhaseRegression.
Import ListNotations.
Open Scope Z_scope.
Theorem every_valid_word_can_be_published_without_initialized_scratch : forall lane raw,
  0<=lane<32 ->value_well_formed Index64(Bits(Integer W32)raw) ->
  exists instance final event,
  lookup_instance(realized_owned_instances _ _ _ realization)(attribution_key partials{|context_block:=0;context_thread:=0|})=Some instance /\
  traced_memref_store Index64 a100_byte_memory_config{|context_block:=0;context_thread:=0|}
    (listed_memory(invocation_entries caller(realized_owned_instances _ _ _ realization)))
    (attribution_descriptor partials(instance_reservation instance))[Bits Index lane](Bits(Integer W32)raw)=Returned(final,event) /\
  memory_initialized_extension(listed_memory(invocation_entries caller(realized_owned_instances _ _ _ realization)))final /\
  event_owner event={|context_block:=0;context_thread:=0|} /\event_allocation event=scratch_identity(instance_reservation instance) /\
  event_width event=Store32 /\event_offset event=4*lane /\
  initialized_word a100_byte_memory_config final(scratch_identity(instance_reservation instance))(4*lane)raw.
Proof.
  intros lane raw Range Wellformed.
  exact(owned_dense_word_publication_total settings declarations caller plan realization
    {|context_block:=0;context_thread:=0|}partials 32
    (listed_memory(invocation_entries caller(realized_owned_instances _ _ _ realization)))lane raw
    ltac:(vm_compute;auto)ltac:(left;reflexivity)eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl
    (memory_initialized_extension_refl _)Range Wellformed).
Qed.
Example publication_includes_negative_zero_bits:
  value_well_formed Index64(Bits(Integer W32)2147483648).
Proof. change(0<=2147483648<4294967296)%Z;lia. Qed.
Example publication_includes_valid_nan_bits:
  value_well_formed Index64(Bits(Integer W32)2143289344).
Proof. change(0<=2143289344<4294967296)%Z;lia. Qed.
