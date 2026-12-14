(** Actual checked scratch stores maintain the complete caller/slice relation. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory MemoryEquivalence.
From Kcert.Analyses Require Import memory.GlobalMemoryContext coalesce.CoalescedBlockLayout.
From Kcert.Analyses Require Import coalesce.CoalescedMemoryRelation.
Import ListNotations.
Open Scope Z_scope.
Lemma coalesced_raw_store_effect:forall iw cfg owner memory id offset width raw final,
 eval_byte_store iw cfg owner memory id offset width(Bits(storage_type width)raw)=Returned final->
 exists allocation,memory id=Some allocation /\
 final=replace_allocation memory id(with_cells allocation(write_bytes(allocation_cells allocation)offset(encode_integer(config_byte_order cfg)width raw))).
Proof.
 intros iw cfg owner memory id offset width raw final Store;unfold eval_byte_store in Store.
 destruct(scalar_type_eqb _ _&&value_wfb _ _);[|discriminate].
 destruct(memory id)as[allocation|]eqn:Known;[|discriminate].
 destruct(allocation_validb cfg allocation);[|discriminate].
 destruct(byte_access_check cfg owner WriteAccess allocation offset width);[|discriminate].
 inversion Store;subst final;exists allocation;auto.
Qed.
Theorem coalesced_actual_word_store:forall iw cfg old_owner new_owner groups callers keys key first second word value first_after,
 coalesced_memory_layout groups callers keys->coalesced_memory_related groups callers keys first second->In key keys->
 eval_byte_store iw cfg old_owner first(slice_source key)(4*word)Store32 value=Returned first_after->
 (forall allocation,second(slice_parent key)=Some allocation->
 allocation_validb cfg allocation=true /\
 byte_access_check cfg new_owner WriteAccess allocation(4*coalesced_word groups(slice_slot key)word)Store32=true)->
 exists second_after,eval_byte_store iw cfg new_owner second(slice_parent key)
 (4*coalesced_word groups(slice_slot key)word)Store32 value=Returned second_after /\
 coalesced_memory_related groups callers keys first_after second_after.
Proof.
 intros iw cfg old_owner new_owner groups callers keys key first second word value first_after Layout Related Member Store Ready.
 destruct(eval_byte_store_safe _ _ _ _ _ _ _ _ _ Store)as[old[raw[Old[Value[Wellformed Rest]]]]];subst value.
 destruct(coalesced_raw_store_effect _ _ _ _ _ _ _ _ _ Store)as[before[Before After]].
 rewrite Old in Before;inversion Before;subst before first_after.
 destruct(proj2 Related key Member)as[a[b[KnownA[KnownB Cells]]]];rewrite Old in KnownA;inversion KnownA;subst a.
 destruct(Ready b KnownB)as[Valid Access].
 exists(replace_allocation second(slice_parent key)(with_cells b(write_bytes(allocation_cells b)
 (4*coalesced_word groups(slice_slot key)word)(encode_integer(config_byte_order cfg)Store32 raw))));split.
 - unfold eval_byte_store;rewrite(proj2(value_wfb_spec _ _)Wellformed);cbn[scalar_type_eqb andb];rewrite KnownB,Valid,Access;reflexivity.
 - eapply coalesced_slice_write_preserves_relation;[exact Layout|exact Related|exact Member|exact Old|exact KnownB|apply encode_integer_length].
Qed.

Theorem coalesced_caller_load_exact:forall iw cfg first_owner second_owner groups callers keys first second id offset width,
 coalesced_memory_related groups callers keys first second->In id callers->
 (forall allocation,first id=Some allocation->allocation_domain allocation=GlobalDomain)->
 eval_byte_load iw cfg first_owner first id offset width=eval_byte_load iw cfg second_owner second id offset width.
Proof.
 intros iw cfg first_owner second_owner groups callers keys first second id offset width[Copied Slices]Member Global.
 destruct(Copied id Member)as[a[b[KnownA[KnownB[Header Cells]]]]].
 assert(Domain:allocation_domain b=GlobalDomain).
 { pose proof(Global a KnownA)as A;destruct a,b;unfold allocation_header in Header;cbn in Header,A|-*;inversion Header;subst;auto. }
 destruct(allocation_header_checks cfg first_owner ReadAccess offset width a b Header)as[Valid Access].
 unfold eval_byte_load;rewrite KnownA,KnownB,Valid,Access,
 (global_byte_access_context cfg first_owner second_owner ReadAccess b offset width Domain).
 destruct(allocation_validb cfg b);[|reflexivity].
 destruct(byte_access_check cfg second_owner ReadAccess b offset width);[|reflexivity].
 rewrite(read_bytes_extensional(storage_bytes width)(allocation_cells a)(allocation_cells b)offset ltac:(intros;apply Cells));reflexivity.
Qed.
Theorem coalesced_actual_caller_store:forall iw cfg old_owner new_owner groups callers keys first second id offset width value first_after,
 coalesced_memory_layout groups callers keys->coalesced_memory_related groups callers keys first second->In id callers->
 (forall allocation,first id=Some allocation->allocation_domain allocation=GlobalDomain)->
 eval_byte_store iw cfg old_owner first id offset width value=Returned first_after->
 exists second_after,eval_byte_store iw cfg new_owner second id offset width value=Returned second_after /\
 coalesced_memory_related groups callers keys first_after second_after.
Proof.
 intros iw cfg old_owner new_owner groups callers keys first second id offset width value first_after Layout Related Member Global Store.
 destruct(eval_byte_store_safe _ _ _ _ _ _ _ _ _ Store)as[old[raw[Old[Value[Wellformed[OldValid OldAccess]]]]]];subst value.
 destruct(coalesced_raw_store_effect _ _ _ _ _ _ _ _ _ Store)as[before[Before After]].
 rewrite Old in Before;inversion Before;subst before first_after.
 destruct(proj1 Related id Member)as[a[b[KnownA[KnownB[Header Cells]]]]];rewrite Old in KnownA;inversion KnownA;subst a.
 assert(Domain:allocation_domain b=GlobalDomain).
 { pose proof(Global old Old)as A;destruct old,b;unfold allocation_header in Header;cbn in Header,A|-*;inversion Header;subst;auto. }
 destruct(allocation_header_checks cfg old_owner WriteAccess offset width old b Header)as[Valid Access].
 assert(TargetValid:allocation_validb cfg b=true).
 { rewrite <-Valid;apply allocation_validb_spec;exact OldValid. }
 assert(TargetAccess:byte_access_check cfg new_owner WriteAccess b offset width=true).
 { rewrite <-(global_byte_access_context cfg old_owner new_owner WriteAccess b offset width Domain),<-Access;
 apply byte_access_check_spec;exact OldAccess. }
 exists(replace_allocation second id(with_cells b(write_bytes(allocation_cells b)offset(encode_integer(config_byte_order cfg)width raw))));split.
 - unfold eval_byte_store;rewrite(proj2(scalar_type_eqb_spec _ _)eq_refl),(proj2(value_wfb_spec _ _)Wellformed);cbn[andb];
   rewrite KnownB,TargetValid,TargetAccess;reflexivity.
 - eapply coalesced_caller_write_preserves_relation;[exact Layout|exact Related|exact Member|exact Old|exact KnownB].
Qed.
