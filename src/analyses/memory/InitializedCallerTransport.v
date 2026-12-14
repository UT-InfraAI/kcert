(** Caller contracts survive completed source writes. Headers and existing
    initialized bytes are retained; values in writable storage may change.
    This supports ordered launches with workspace initialized at setup. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeTypes.
From Kcert.Spec.machine Require Import ByteMemory MemoryEquivalence MemoryTotality FiniteMemory
  AddressBinding Memref Invocation.
From Kcert.Spec.problem Require Import InputContract.
Import ListNotations.
Open Scope Z_scope.

Definition refreshed_entry (memory:byte_memory) entry : allocation_entry :=
 {|entry_identity:=entry_identity entry;entry_virtual_base:=entry_virtual_base entry;
   entry_allocation:=with_cells (entry_allocation entry) (fun address=>
     match memory (entry_identity entry) with
     |Some allocation=>allocation_cells allocation address
     |None=>allocation_cells (entry_allocation entry) address end)|}.
Definition refreshed_entries memory entries := map (refreshed_entry memory) entries.

Lemma refreshed_ids : forall memory entries,
 map entry_identity (refreshed_entries memory entries)=map entry_identity entries.
Proof. intros;unfold refreshed_entries;rewrite map_map;reflexivity. Qed.
Lemma refreshed_bindings : forall memory entries,
 listed_bindings (refreshed_entries memory entries)=listed_bindings entries.
Proof.
 intros memory entries;induction entries as [|entry rest IH];[reflexivity|].
 unfold refreshed_entries,listed_bindings in *;cbn [map filter entry_allocation refreshed_entry with_cells allocation_live].
 destruct (allocation_live (entry_allocation entry));cbn;rewrite IH;reflexivity.
Qed.
Lemma refreshed_globals : forall memory entries,
 caller_globalsb (refreshed_entries memory entries)=caller_globalsb entries.
Proof.
 intros memory entries;induction entries as[|entry rest IH];[reflexivity|].
 unfold caller_globalsb,refreshed_entries in *;cbn [map forallb refreshed_entry entry_allocation with_cells allocation_domain].
 rewrite IH;reflexivity.
Qed.
Lemma refreshed_lookup : forall entries memory id,
 listed_memory (refreshed_entries memory entries) id=
 option_map (fun original=>with_cells original (fun address=>match memory id with
   |Some allocation=>allocation_cells allocation address|None=>allocation_cells original address end))
   (listed_memory entries id).
Proof.
 induction entries as [|entry rest IH];intros memory id;[reflexivity|].
 unfold listed_memory,refreshed_entries in *;cbn [map lookup_allocation refreshed_entry entry_identity entry_allocation].
 destruct (Nat.eqb id (entry_identity entry)) eqn:Equal;[|apply IH].
 apply Nat.eqb_eq in Equal;subst id;reflexivity.
Qed.
Lemma refreshed_headers : forall entries memory,
 memory_headers_equal (listed_memory entries) (listed_memory (refreshed_entries memory entries)).
Proof.
 intros entries memory id;rewrite refreshed_lookup;destruct (listed_memory entries id);reflexivity.
Qed.
Lemma initialized_extension_headers : forall first second,
 memory_initialized_extension first second -> memory_headers_equal first second.
Proof.
 intros first second Extension id;specialize(Extension id).
 destruct(first id),(second id);try contradiction;[cbn;f_equal;tauto|reflexivity].
Qed.
Lemma initialized_extension_equiv : forall first second,
 byte_memory_equiv first second -> memory_initialized_extension first second.
Proof.
 intros first second Equal id;specialize(Equal id).
 destruct(first id),(second id);try contradiction;[|exact I].
 destruct Equal as[Header Cells];split;[exact Header|].
 intros address[byte[Value Valid]];exists byte;split;[rewrite <-(Cells address);exact Value|exact Valid].
Qed.
Lemma refreshed_memory_equiv : forall entries memory,
 memory_initialized_extension (listed_memory entries) memory ->
 byte_memory_equiv (listed_memory (refreshed_entries memory entries)) memory.
Proof.
 intros entries memory Extension id;rewrite refreshed_lookup;specialize(Extension id).
 destruct(listed_memory entries id)as[original|],(memory id)as[actual|];try contradiction;[|exact I].
 destruct Extension as[Header Cells];split;[exact Header|intro address;reflexivity].
Qed.
Lemma initialized_extension_refreshed : forall entries memory,
 memory_initialized_extension (listed_memory entries) memory ->
 memory_initialized_extension (listed_memory entries) (listed_memory (refreshed_entries memory entries)).
Proof.
 intros;eapply memory_initialized_extension_trans;[exact H|].
 apply initialized_extension_equiv,byte_memory_equiv_sym,refreshed_memory_equiv;exact H.
Qed.

Lemma initialized_extension_allocation : forall first second id original,
 memory_initialized_extension first second -> first id=Some original ->
 exists actual,second id=Some actual /\ allocation_header original=allocation_header actual /\
 cells_initialized_extension (allocation_cells original) (allocation_cells actual).
Proof.
 intros first second id original Extension Lookup;specialize(Extension id);rewrite Lookup in Extension.
 destruct(second id)as[actual|]eqn:Actual;[exists actual;tauto|contradiction].
Qed.
Lemma caller_binding_initialized_extension : forall iw cfg first second value,
 memory_initialized_extension first second -> caller_binding_valid iw cfg first value ->
 caller_binding_valid iw cfg second value.
Proof.
 intros iw cfg first second value Extension Valid.
 destruct value as[scalar|view|floating|format view];try exact Valid.
 all:destruct Valid as[Space[Descriptor[original[Lookup Live]]]];
 destruct(initialized_extension_allocation _ _ _ _ Extension Lookup)as[actual[Actual[Header Cells]]];
 split;[exact Space|];split;
 [rewrite <-(descriptor_admission_initialized_extension _ _ _ _ _ Extension);exact Descriptor|];
 exists actual;split;[exact Actual|];
 destruct original as[od ob os ol or ow oc],actual as[ad ab az al ar aw ac];
 unfold allocation_header in Header;cbn in Header;inversion Header;subst;exact Live.
Qed.
Lemma initialized_region_extension : forall iw values original actual region,
 allocation_header original=allocation_header actual ->
 cells_initialized_extension (allocation_cells original) (allocation_cells actual) ->
 initialized_region_valid iw values original region -> initialized_region_valid iw values actual region.
Proof.
 intros iw values original actual region Header Cells[start[count[Start[Count[Positive[Nonnegative[Bound Ready]]]]]]].
 exists start,count;repeat split;try assumption.
 - destruct original as[od ob os ol or ow oc],actual as[ad ab az al ar aw ac];
   unfold allocation_header in Header;cbn in Header;inversion Header;subst;exact Bound.
 - intros displacement Range;apply Cells;apply Ready;exact Range.
Qed.
Lemma buffer_requirement_initialized_extension : forall iw values first second bindings requirement,
 memory_initialized_extension first second -> buffer_requirement_valid iw values first bindings requirement ->
 buffer_requirement_valid iw values second bindings requirement.
Proof.
 intros iw values first second bindings requirement Extension
   [view[original[View[Lookup[Alignment[Base[Virtual[Readable[Writable Ready]]]]]]]]].
 destruct(initialized_extension_allocation _ _ _ _ Extension Lookup)as[actual[Actual[Header Cells]]].
 exists view,actual;split;[exact View|];split;[exact Actual|];split;[exact Alignment|].
 assert(Fields:allocation_base original=allocation_base actual /\
   allocation_readable original=allocation_readable actual /\
   allocation_writable original=allocation_writable actual).
 { destruct original as[od ob os ol or ow oc],actual as[ad ab az al ar aw ac];
   unfold allocation_header in Header;cbn in Header;inversion Header;subst;auto. }
 destruct Fields as[BaseEqual[ReadEqual WriteEqual]].
 rewrite <-BaseEqual,<-ReadEqual,<-WriteEqual;repeat split;try assumption.
 eapply Forall_impl;[|exact Ready];intros region Valid.
 eapply initialized_region_extension;eassumption.
Qed.

Theorem input_contract_initialized_refresh : forall iw cfg signature schema values entries memory,
 input_contract_valid iw cfg signature schema values entries ->
 memory_initialized_extension (listed_memory entries) memory ->
 input_contract_valid iw cfg signature schema values (refreshed_entries memory entries).
Proof.
 intros iw cfg signature schema values entries memory
   [Types[Distinct[Bindings[Arguments[Scalars[Buffers Separate]]]]]] Extension.
 pose proof(initialized_extension_refreshed _ _ Extension)as Refreshed.
 split;[exact Types|];split;[rewrite refreshed_ids;exact Distinct|];split.
 - rewrite refreshed_bindings;apply check_canonical_bindings_spec.
   rewrite <-(check_canonical_bindings_headers_equal _ _ _ _ (refreshed_headers entries memory)).
   apply check_canonical_bindings_spec;exact Bindings.
 - split;[eapply Forall_impl;[|exact Arguments];intros value Valid;
     eapply caller_binding_initialized_extension;eassumption|].
   split;[exact Scalars|];split;[|exact Separate].
   rewrite refreshed_bindings;eapply Forall_impl;[|exact Buffers];intros requirement Valid.
   eapply buffer_requirement_initialized_extension;eassumption.
Qed.
