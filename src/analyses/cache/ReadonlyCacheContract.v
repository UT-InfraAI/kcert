(** Whole-view cache reads follow from the immutable initialized caller region,
    including zero-work calls. No witness bytes or allocation alias are used. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory FiniteMemory Memref.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses.base Require Import InputFacts.
From Kcert.Analyses.cache Require Import ReadonlyCacheChecks.
Import ListNotations.
Open Scope Z_scope.

Theorem cache_schema_whole_view_initialized :
 forall iw cfg signature schema values entries requirement position extent,
 input_contract_valid iw cfg signature schema values entries ->
 In requirement(contract_buffers schema) ->
 cache_buffer_coversb position extent requirement=true -> 0<=extent ->
 exists view allocation,
 argument_view values position=Some view /\
 listed_memory entries(view_allocation view)=Some allocation /\
 allocation_readable allocation=true /\
 initialized_bytes allocation
 (Z.of_nat(storage_bytes(view_element view))*view_offset view)(4*extent).
Proof.
 intros iw cfg signature schema values entries requirement position extent Contract Member Checked Extent.
 pose proof(input_contract_buffer_fact _ _ _ _ _ _ _ Contract Member)as Buffer.
 unfold cache_buffer_coversb in Checked;repeat rewrite Bool.andb_true_iff in Checked.
 destruct Checked as[[[[Argument Readable]Readonly]Alignment]Region].
 apply Nat.eqb_eq in Argument.
 destruct Buffer as[view[allocation[View[Allocation[Align[Physical[Mapping[ReadPermission[WritePermission Initialized]]]]]]]]].
 rewrite Argument in View;rewrite Readable in ReadPermission.
 apply existsb_exists in Region as[region[Region Checked]].
 apply Forall_forall with(x:=region)in Initialized;[|exact Region].
 destruct region as[start length];destruct start as[constant|argument|offset|left right|factor value];try discriminate.
 destruct length as[bytes|argument|offset'|left right|factor value];try discriminate.
 apply Bool.andb_true_iff in Checked as[Offset Length];apply Nat.eqb_eq in Offset;subst offset.
 apply Z.leb_le in Length.
 destruct Initialized as[first[count[Start[Count[First[Nonnegative[Bound Initialized]]]]]]].
 cbn[initialized_start initialized_length contract_expression_value]in Start,Count.
 rewrite View in Start;injection Start as <-;injection Count as <-.
 exists view,allocation;split;[exact View|].
 split;[exact Allocation|].
 split;[apply ReadPermission;reflexivity|].
 intros displacement Range;apply Initialized;lia.
Qed.

Theorem cache_schema_each_copy_has_initialized_source_bytes :
 forall iw cfg signature schema values entries requirement position extent slot,
 input_contract_valid iw cfg signature schema values entries ->
 In requirement(contract_buffers schema) ->
 cache_buffer_coversb position extent requirement=true -> 0<=slot<extent ->
 exists view allocation bytes,
 argument_view values position=Some view /\
 listed_memory entries(view_allocation view)=Some allocation /\
 read_bytes(allocation_cells allocation)
 (Z.of_nat(storage_bytes(view_element view))*view_offset view+4*slot)4=Returned bytes.
Proof.
 intros iw cfg signature schema values entries requirement position extent slot Contract Member Checked Slot.
 destruct(cache_schema_whole_view_initialized _ _ _ _ _ _ _ _ _ Contract Member Checked ltac:(lia))
 as[view[allocation[View[Allocation[Readable Initialized]]]]].
 destruct(initialized_bytes_readable 4 allocation
 (Z.of_nat(storage_bytes(view_element view))*view_offset view)(4*extent)
 (Z.of_nat(storage_bytes(view_element view))*view_offset view+4*slot)Initialized ltac:(lia)ltac:(lia))as[bytes Read].
 exists view,allocation,bytes;auto.
Qed.
