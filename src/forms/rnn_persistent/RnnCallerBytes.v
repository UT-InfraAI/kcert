(** Recover complete caller bytes from the words of a dense RNN view and the
    frame outside that view. Allocation cells are indexed by all integers. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar FloatingBits RuntimeTypes RuntimeBinding ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteEncoding TypedStorage ByteMemory Memref MemoryEquivalence FiniteMemory NormalizedInvocation.
From Kcert.Spec.target Require Import GridBarrier.
From Kcert.Spec.problem Require Import BaselineSource.
From Kcert.Analyses.grid Require Import RnnStep RnnSourceRun RnnSourcePhases.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses.base Require Import ExactFloatingSlots InputFacts ContractArguments.
From Kcert.Analyses.phases Require Import WordMemory ViewAccess.
Import ListNotations.
Open Scope Z_scope.

Definition rnn_exact_fp32_allocationb (memory:byte_memory) (binding:runtime_binding) : bool :=
 match binding with
 | FloatingMemrefBinding Binary32 view =>
   match view_extents view, view_strides view, memory (view_allocation view) with
   | [extent], [stride], Some allocation =>
     (view_offset view =? 0) && (stride =? 1) && (0 <=? extent) && (allocation_size allocation =? 4*extent)
   | _, _, _ => false end
 | _ => false end.

Definition rnn_exact_caller_allocationsb memory (values:list runtime_binding) : bool :=
 Nat.eqb (length values) 8 && forallb (rnn_exact_fp32_allocationb memory) values.

Lemma rnn_exact_caller_allocation : forall memory values view,
 rnn_exact_caller_allocationsb memory values=true -> In (FloatingMemrefBinding Binary32 view) values ->
 exists extent allocation, view_extents view=[extent] /\ view_strides view=[1] /\ view_offset view=0 /\
   0<=extent /\ memory (view_allocation view)=Some allocation /\ allocation_size allocation=4*extent.
Proof.
 intros memory values view C Member. unfold rnn_exact_caller_allocationsb in C.
 apply Bool.andb_true_iff in C as [_ C]. rewrite forallb_forall in C. specialize (C _ Member).
 cbn[rnn_exact_fp32_allocationb] in C.
 destruct (view_extents view) as [|extent [|next rest]];try discriminate.
 destruct (view_strides view) as [|stride [|next rest]];try discriminate.
 destruct (memory (view_allocation view)) as [allocation|] eqn:At;try discriminate.
 repeat rewrite Bool.andb_true_iff in C. destruct C as [[[Offset Stride] Positive] Size].
 apply Z.eqb_eq in Offset,Stride,Size; apply Z.leb_le in Positive;subst stride.
 exists extent,allocation; auto 10.
Qed.

Theorem rnn_words_and_frame_allocation : forall (first second:byte_memory) id a b extent,
 first id=Some a -> second id=Some b -> allocation_header a=allocation_header b ->
 (forall position,(position<extent)%nat -> exists bytes,
   word_at first id (Z.of_nat position) bytes /\ word_at second id (Z.of_nat position) bytes) ->
 (forall address, address<0 \/ 4*Z.of_nat extent<=address -> allocation_cells a address=allocation_cells b address) ->
 allocation_equiv a b.
Proof.
 intros first second id a b extent A B Headers Words Outside. split;[exact Headers|].
 intros address. destruct (Z_lt_ge_dec address 0) as [Negative|Nonnegative];[apply Outside;lia|].
 destruct (Z_lt_ge_dec address (4*Z.of_nat extent)) as [Inside|Above];[|apply Outside;lia].
 pose proof (Z.div_mod address 4 ltac:(lia)) as Divide.
 pose proof (Z.mod_pos_bound address 4 ltac:(lia)) as Remainder.
 assert (Pos:0<=address/4) by (apply Z.div_pos;lia).
 set (position := Z.to_nat (address/4)).
 assert (Index:Z.of_nat position=address/4) by (unfold position;apply Z2Nat.id;lia).
 destruct (Words position ltac:(lia)) as [bytes[[left[Left ReadL]][right[Right ReadR]]]].
 rewrite A in Left;injection Left as <-. rewrite B in Right;injection Right as <-.
 eapply equal_read_bytes_cells;[exact ReadL|exact ReadR|change (4*Z.of_nat position <= address < 4*Z.of_nat position+4);lia].
Qed.

(** P1 observes only global allocations. Every caller id is global in the
    canonical run. Projecting first therefore gives full byte equivalence. *)
Theorem rnn_caller_result_device : forall input canonical device_final,
 (forall id, existsb (fun entry=>Nat.eqb id (entry_identity entry)) (input_caller input)=true ->
   exists a, canonical id=Some a /\ allocation_domain a=GlobalDomain) ->
 global_memory_equiv canonical device_final ->
 byte_memory_equiv (caller_result input canonical) (caller_result input device_final).
Proof.
 intros input canonical device_final Global Equiv id. unfold caller_result.
 destruct (existsb _ _) eqn:Caller;[|exact I].
 destruct (Global id Caller) as [a[Known Domain]]. specialize (Equiv id).
 rewrite Known in *. destruct (device_final id);[apply Equiv;auto|contradiction].
Qed.

(** Each dense output position names one sequence, batch, direction and hidden
    index. The same decomposition applies to the two final states. *)
Lemma rnn_unflatten_pair : forall outer inner k, (k<outer*inner)%nat ->
 exists left right, (left<outer)%nat /\ (right<inner)%nat /\ k=(left*inner+right)%nat.
Proof.
 intros outer inner k B. assert (0<inner)%nat by (destruct inner;nia).
 exists (k/inner)%nat,(k mod inner)%nat.
 split;[apply Nat.Div0.div_lt_upper_bound;nia|]. split;[apply Nat.mod_upper_bound;lia|].
 pose proof (Nat.div_mod k inner ltac:(lia));nia.
Qed.

Lemma rnn_state_index_covers : forall dims k,
 (k < rn_dirs dims * rn_batch dims * rn_hidden dims)%nat ->
 exists d b j, (d<rn_dirs dims)%nat /\ (b<rn_batch dims)%nat /\ (j<rn_hidden dims)%nat /\
   rn_state_index dims d b j=k.
Proof.
 intros dims k Bound. destruct (rnn_unflatten_pair _ _ _ Bound) as [row[j[R[J ->]]]].
 destruct (rnn_unflatten_pair _ _ _ R) as [d[b[D[B ->]]]]. exists d,b,j;auto.
Qed.

Lemma rnn_out_index_covers : forall dims k,
 (k < rn_steps dims * rn_batch dims * rn_dirs dims * rn_hidden dims)%nat ->
 exists t b d j, (t<rn_steps dims)%nat /\ (b<rn_batch dims)%nat /\ (d<rn_dirs dims)%nat /\
   (j<rn_hidden dims)%nat /\ rn_out_index dims t b d j=k.
Proof.
 intros dims k Bound. destruct (rnn_unflatten_pair _ _ _ Bound) as [row[j[R[J ->]]]].
 destruct (rnn_unflatten_pair _ _ _ R) as [tb[d[TB[D ->]]]].
 destruct (rnn_unflatten_pair _ _ _ TB) as [t[b[T[B ->]]]]. exists t,b,d,j;auto 8.
Qed.

(** The word function is total outside the caller view as required by the
    kernel relation. Inside it, decoding and re-encoding preserves all bytes. *)
Definition rnn_caller_word cfg (allocation:byte_allocation) (position:nat) : Z :=
 match read_bytes (allocation_cells allocation) (4*Z.of_nat position) 4 with
 | Returned bytes=>decode_integer (config_byte_order cfg) bytes
 | _=>0
 end.

Lemma rnn_caller_word_valid : forall cfg allocation position,
 rs_valid (rnn_caller_word cfg allocation position).
Proof.
 intros cfg allocation position. unfold rnn_caller_word,rs_valid.
 destruct (read_bytes _ _ _) as [bytes| | | |] eqn:Read;try (split;[lia|compute;reflexivity]).
 destruct (read_bytes_valid _ _ _ _ Read) as [Length Valid].
 pose proof (decode_integer_range (config_byte_order cfg) bytes Valid) as Range.
 rewrite Length in Range;exact Range.
Qed.

Theorem rnn_initialized_caller_words : forall cfg memory view extent allocation,
 memory (view_allocation view)=Some allocation ->
 initialized_bytes allocation 0 (4*Z.of_nat extent) ->
 rk_words cfg memory view extent (rnn_caller_word cfg allocation).
Proof.
 intros cfg memory view extent allocation At Init i Inside.
 split;[|apply rnn_caller_word_valid].
 destruct (initialized_bytes_readable 4 allocation 0 (4*Z.of_nat extent) (4*Z.of_nat i) Init
   ltac:(lia) ltac:(change (4*Z.of_nat i+4<=0+4*Z.of_nat extent);lia)) as [bytes Read].
 destruct (read_bytes_valid _ _ _ _ Read) as [Length Valid].
 unfold rnn_caller_word;rewrite Read. unfold word_at,flat_store_bytes.
 exists allocation;split;[exact At|]. rewrite encode_decode_integer by assumption. exact Read.
Qed.

(** A positive, aligned buffer requirement and its statically typed parameter
    supply the view and access facts consumed by the B3 serial theorem. *)
Theorem rnn_checked_caller_view : forall cfg signature schema values entries p extent value req context mode,
 input_contract_valid Index64 cfg signature schema values entries ->
 nth_error signature p=Some (FloatingMemrefType Binary32 (rank_one_constraints Store32 extent)) ->
 nth_error values p=Some value -> In req (contract_buffers schema) -> buffer_argument req=p ->
 (4 | buffer_alignment req) ->
 (match mode with ReadAccess=>buffer_readable req | WriteAccess=>buffer_writable req end)=true ->
 config_alignment cfg Store32=4 -> 4*extent<scalar_half Index64 Index ->
 exists view allocation, value=FloatingMemrefBinding Binary32 view /\
   listed_memory entries (view_allocation view)=Some allocation /\
   rs_view cfg context mode (listed_memory entries) view extent /\
   Forall (initialized_region_valid Index64 values allocation) (buffer_initialized req).
Proof.
 intros cfg signature schema values entries p extent value req context mode Contract Sig Val Member Arg Align Can Cfg Range.
 destruct (input_contract_rank_one_floating_view _ _ _ _ _ _ _ _ _ _ _ Contract Sig Val)
   as [view[allocation[Value[View[Found[Live[Global[Admit[Element[_[Offset[Extents[Strides _]]]]]]]]]]]]].
 destruct (input_contract_buffer_fact _ _ _ _ _ _ _ Contract Member)
   as [other[a[Other[At[Positive[Base[_[Readable[Writable Regions]]]]]]]]].
 rewrite Arg,View in Other;injection Other as <-. rewrite Found in At;injection At as <-.
 exists view,allocation;split;[exact Value|];split;[exact Found|];split;[|exact Regions].
 exists GlobalDomain,(allocation_base allocation),allocation. split;[|auto].
 constructor.
 - unfold flat_view;auto.
 - exact Admit.
 - exact Found.
 - exact Live.
 - rewrite Global;exact I.
 - destruct mode;cbn in *;auto.
 - exact Cfg.
 - rewrite Offset,Z.mul_0_r,Z.add_0_r in Base.
   apply Z.mod_divide;[lia|]. eapply Z.divide_trans;[exact Align|].
   apply Z.mod_divide;[lia|exact Base].
 - exact Range.
Qed.
