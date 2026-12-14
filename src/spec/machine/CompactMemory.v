(** * Compact byte sources with structural initialization evidence.
    Total sources contain normalized bytes. Holes and concatenations retain
    exact initialization boundaries. Evidence is bound to constructed cells. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding FiniteMemory.
From Kcert.Spec.problem Require Import InputContract.
Import ListNotations.
Open Scope Z_scope.

Inductive byte_source :=
  | TotalBytes (capacity:Z) (contents:Z->Z)
  | HoleBytes (capacity:Z)
  | ConcatBytes (lhs rhs:byte_source).
Fixpoint source_capacity source := match source with
  | TotalBytes capacity _ | HoleBytes capacity=>Z.max 0 capacity
  | ConcatBytes lhs rhs=>source_capacity lhs+source_capacity rhs end.
Fixpoint source_cell source offset := match source with
  | TotalBytes capacity contents=>if (0<=?offset) && (offset<?Z.max 0 capacity)
      then Some (contents offset mod 256) else None
  | HoleBytes _=>None
  | ConcatBytes lhs rhs=>if offset<?source_capacity lhs then source_cell lhs offset
      else source_cell rhs (offset-source_capacity lhs) end.
Fixpoint source_initialized source start count :=
  if count<=?0 then true else match source with
  | TotalBytes capacity _=>(0<=?start) && (start+count<=?Z.max 0 capacity)
  | HoleBytes _=>false
  | ConcatBytes lhs rhs=>
      if start+count<=?source_capacity lhs then source_initialized lhs start count
      else if source_capacity lhs<=?start then source_initialized rhs (start-source_capacity lhs) count
      else source_initialized lhs start (source_capacity lhs-start) &&
        source_initialized rhs 0 (start+count-source_capacity lhs)
  end.
Lemma source_capacity_nonnegative : forall source,0<=source_capacity source.
Proof. induction source;cbn;lia. Qed.
Theorem source_initialized_sound : forall source start count,
  source_initialized source start count=true -> forall displacement,0<=displacement<count ->
  exists byte,source_cell source (start+displacement)=Some byte /\ byte_valid byte.
Proof.
  induction source as [capacity contents|capacity|lhs IHleft rhs IHright];intros start count H displacement Hd;
    cbn [source_initialized] in H;destruct (count<=?0) eqn:Ecount;
    try (apply Z.leb_le in Ecount;lia).
  - apply Bool.andb_true_iff in H as [Hstart Hbound];apply Z.leb_le in Hstart,Hbound.
    cbn [source_cell];rewrite (proj2 (Z.leb_le 0 (start+displacement)) ltac:(lia)),(proj2 (Z.ltb_lt (start+displacement) (Z.max 0 capacity)) ltac:(lia));cbn.
    eexists;split;[reflexivity|unfold byte_valid;apply Z.mod_pos_bound;lia].
  - discriminate.
  - cbn [source_cell];destruct (start+count<=?source_capacity lhs) eqn:Eleft.
    + apply Z.leb_le in Eleft;rewrite (proj2 (Z.ltb_lt (start+displacement) (source_capacity lhs)) ltac:(lia));apply IHleft with count;assumption.
    + apply Z.leb_gt in Eleft;destruct (source_capacity lhs<=?start) eqn:Eright.
      * apply Z.leb_le in Eright;rewrite (proj2 (Z.ltb_ge (start+displacement) (source_capacity lhs)) ltac:(lia)).
        replace (start+displacement-source_capacity lhs) with ((start-source_capacity lhs)+displacement) by lia.
        apply IHright with count;assumption.
      * apply Z.leb_gt in Eright;apply Bool.andb_true_iff in H as [Hl Hr].
        destruct (start+displacement<?source_capacity lhs) eqn:Ecell.
        -- apply Z.ltb_lt in Ecell;apply IHleft with (source_capacity lhs-start);[exact Hl|lia].
        -- apply Z.ltb_ge in Ecell;replace (start+displacement-source_capacity lhs) with
             (0+(start+displacement-source_capacity lhs)) by lia.
           apply IHright with (start+count-source_capacity lhs);[exact Hr|lia].
Qed.

Record compact_allocation_entry := {
  compact_identity:nat;
  compact_virtual_base:Z;
  compact_header:byte_allocation;
  compact_source:byte_source;
}.
Definition materialize_entry entry : allocation_entry :=
  {|entry_identity:=compact_identity entry;entry_virtual_base:=compact_virtual_base entry;
    entry_allocation:={|allocation_domain:=allocation_domain (compact_header entry);
      allocation_base:=allocation_base (compact_header entry);allocation_size:=source_capacity (compact_source entry);
      allocation_live:=allocation_live (compact_header entry);allocation_readable:=allocation_readable (compact_header entry);
      allocation_writable:=allocation_writable (compact_header entry);allocation_cells:=source_cell (compact_source entry)|}|}.
Definition compact_entries entries := map materialize_entry entries.
Fixpoint compact_initialization_check entries identity start count := match entries with
  | []=>false
  | entry::rest=>if Nat.eqb identity (compact_identity entry) then source_initialized (compact_source entry) start count
      else compact_initialization_check rest identity start count end.
Theorem compact_initialization_check_sound : forall entries identity allocation start count,
  listed_memory (compact_entries entries) identity=Some allocation ->
  compact_initialization_check entries identity start count=true -> initialized_bytes allocation start count.
Proof.
  induction entries as [|entry rest IH];intros identity allocation start count E H;[discriminate|].
  cbn [listed_memory compact_entries map lookup_allocation materialize_entry entry_identity compact_initialization_check] in E,H.
  destruct (Nat.eqb identity (compact_identity entry));[|eapply IH;eassumption].
  inversion E;subst allocation;unfold initialized_bytes;cbn [allocation_cells];apply source_initialized_sound;exact H.
Qed.
