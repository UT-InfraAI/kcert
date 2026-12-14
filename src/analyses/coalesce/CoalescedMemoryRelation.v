(** A caller frame and interleaved owned slices survive matching writes. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat Lia.
From Kcert.Spec.machine Require Import ByteMemory MemoryEquivalence.
From Kcert.Analyses Require Import coalesce.CoalescedWordMemory coalesce.CoalescedBlockLayout coalesce.CoalescedByteTransport.
Import ListNotations.
Open Scope Z_scope.
Record coalesced_memory_key:={slice_source:nat;slice_parent:nat;slice_slot:Z}.
Record coalesced_memory_layout groups(callers:list nat)(keys:list coalesced_memory_key):Prop:={
 slice_groups_positive:0<groups;
 slice_slot_bound:forall key,In key keys->0<=slice_slot key<groups;
 slice_source_unique:forall first second,In first keys->In second keys->slice_source first=slice_source second->first=second;
 slice_parent_slot_unique:forall first second,In first keys->In second keys->slice_parent first=slice_parent second->slice_slot first=slice_slot second->slice_source first=slice_source second;
 slice_source_fresh:forall key id,In key keys->In id callers->slice_source key<>id;
 slice_parent_fresh:forall key id,In key keys->In id callers->slice_parent key<>id
}.
Definition coalesced_copied_allocations callers(first second:byte_memory):=
 forall id,In id callers->exists a b,first id=Some a /\second id=Some b /\allocation_equiv a b.
Definition coalesced_slice_allocation groups key(first second:byte_memory):=
 exists a b,first(slice_source key)=Some a /\second(slice_parent key)=Some b /\
 forall offset,allocation_cells a offset=coalesced_project groups(slice_slot key)(allocation_cells b)offset.
Definition coalesced_memory_related groups callers keys first second:=
 coalesced_copied_allocations callers first second /\forall key,In key keys->coalesced_slice_allocation groups key first second.
Theorem coalesced_caller_write_preserves_relation:forall groups callers keys first second id a b offset bytes,
 coalesced_memory_layout groups callers keys->coalesced_memory_related groups callers keys first second->In id callers->
 first id=Some a->second id=Some b->
 coalesced_memory_related groups callers keys
 (replace_allocation first id(with_cells a(write_bytes(allocation_cells a)offset bytes)))
 (replace_allocation second id(with_cells b(write_bytes(allocation_cells b)offset bytes))).
Proof.
 intros groups callers keys first second id a b offset bytes Layout[Copied Slices]Member KnownA KnownB.
 split.
 - intros other Present;destruct(Nat.eq_dec other id)as[Same|Different].
   + subst other;destruct(Copied id Member)as[old_a[old_b[LookupA[LookupB Equal]]]].
     rewrite KnownA in LookupA;rewrite KnownB in LookupB;inversion LookupA;inversion LookupB;subst old_a old_b.
     exists(with_cells a(write_bytes(allocation_cells a)offset bytes)),(with_cells b(write_bytes(allocation_cells b)offset bytes));
     split;[apply replace_allocation_same|];split;[apply replace_allocation_same|apply with_written_cells_equiv;exact Equal].
   + destruct(Copied other Present)as[x[y[X[Y Equal]]]];exists x,y;
     repeat split;try(rewrite replace_allocation_other by exact Different;assumption);exact(proj1 Equal)||exact(proj2 Equal).
 - intros key Present;destruct(Slices key Present)as[x[y[X[Y Cells]]]];exists x,y;split.
   + rewrite replace_allocation_other;[exact X|exact(slice_source_fresh _ _ _ Layout key id Present Member)].
   + split;[rewrite replace_allocation_other;[exact Y|exact(slice_parent_fresh _ _ _ Layout key id Present Member)]|exact Cells].
Qed.
Theorem coalesced_slice_write_preserves_relation:forall groups callers keys key first second a b word bytes,
 coalesced_memory_layout groups callers keys->coalesced_memory_related groups callers keys first second->In key keys->
 first(slice_source key)=Some a->second(slice_parent key)=Some b->length bytes=4%nat->
 coalesced_memory_related groups callers keys
 (replace_allocation first(slice_source key)(with_cells a(write_bytes(allocation_cells a)(4*word)bytes)))
 (replace_allocation second(slice_parent key)(with_cells b(write_bytes(allocation_cells b)(4*coalesced_word groups(slice_slot key)word)bytes))).
Proof.
 intros groups callers keys key first second a b word bytes Layout[Copied Slices]Member KnownA KnownB Length.
 pose proof(slice_groups_positive _ _ _ Layout)as Positive.
 pose proof(slice_slot_bound _ _ _ Layout key Member)as Slot.
 assert(Original:forall offset,allocation_cells a offset=coalesced_project groups(slice_slot key)(allocation_cells b)offset).
 { destruct(Slices key Member)as[x[y[X[Y Cells]]]];rewrite KnownA in X;rewrite KnownB in Y;inversion X;inversion Y;subst x y;exact Cells. }
 split.
 - intros id Present;destruct(Copied id Present)as[x[y[X[Y Equal]]]];exists x,y;split.
   + rewrite replace_allocation_other;[exact X|intro Same;apply(slice_source_fresh _ _ _ Layout key id Member Present);symmetry;exact Same].
   + split;[rewrite replace_allocation_other;[exact Y|intro Same;apply(slice_parent_fresh _ _ _ Layout key id Member Present);symmetry;exact Same]|exact Equal].
 - intros other Present;destruct(Nat.eq_dec(slice_source other)(slice_source key))as[Same|Different].
   + assert(Keys:other=key)by(eapply slice_source_unique;eassumption);subst other.
     exists(with_cells a(write_bytes(allocation_cells a)(4*word)bytes)),
     (with_cells b(write_bytes(allocation_cells b)(4*coalesced_word groups(slice_slot key)word)bytes)).
     split;[apply replace_allocation_same|];split;[apply replace_allocation_same|];intros offset.
     change(write_bytes(allocation_cells a)(4*word)bytes offset=
     coalesced_project groups(slice_slot key)(write_bytes(allocation_cells b)(4*coalesced_word groups(slice_slot key)word)bytes)offset).
     rewrite coalesced_write_bytes_same_group by assumption;apply write_bytes_equiv;exact Original.
   + destruct(Slices other Present)as[x[y[X[Y Cells]]]].
     destruct(Nat.eq_dec(slice_parent other)(slice_parent key))as[Parent|OtherParent].
     * rewrite Parent,KnownB in Y;inversion Y;subst y.
       assert(OtherSlot:slice_slot other<>slice_slot key).
       { intro Equal;apply Different;eapply slice_parent_slot_unique;eassumption. }
       exists x,(with_cells b(write_bytes(allocation_cells b)(4*coalesced_word groups(slice_slot key)word)bytes));split.
       -- rewrite replace_allocation_other by exact Different;exact X.
       -- split;[rewrite Parent;apply replace_allocation_same|];intros offset.
          change(allocation_cells x offset=coalesced_project groups(slice_slot other)
          (write_bytes(allocation_cells b)(4*coalesced_word groups(slice_slot key)word)bytes)offset).
          rewrite coalesced_write_bytes_other_group;try assumption.
          ++ apply Cells.
          ++ exact(slice_slot_bound _ _ _ Layout other Present).
     * exists x,y;split;[rewrite replace_allocation_other by exact Different;exact X|];
       split;[rewrite replace_allocation_other by exact OtherParent;exact Y|exact Cells].
Qed.
