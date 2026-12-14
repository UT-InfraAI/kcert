(** Geometry of the direct four-stage TF32-RNA WGMMA operand ring. *)
From Stdlib Require Import Bool.Bool Arith.PeanoNat Lists.List Lia ZArith.ZArith.
From Kcert.Spec.machine Require Import WgmmaTf32Contraction.
From Kcert.Spec.target Require Import Tf32Numerics TmaMulticast.
From Kcert.Spec.ir Require Import FloatingBits.
From Kcert.Analyses.wgmma Require Import WgmmaLayout WgmmaGemmPlan WgmmaWidePlan.
Open Scope nat_scope.

(** The packed input preparation does not change the single-RNA source
    operands of the contraction. The words may include NaNs or subnormals. *)
Lemma wgrn_round_prepared_operands : forall (a b:nat->Z),
  (forall i,floating_raw_valid Binary32 (a i)) ->
  (forall i,floating_raw_valid Binary32 (b i)) ->
  forall i j,
  tf32_rna_word (tf32_rna_word (a i))=tf32_rna_word (a i) /\
  tf32_rna_word (tf32_rna_word (b j))=tf32_rna_word (b j).
Proof. intros;split;apply tf32_rna_word_idempotent;auto. Qed.

(** The four-stage direct ring keeps the pre-rounded words in the exact
    SW128 shared addresses the tensor instructions read. *)
Definition wgrn_direct_stages := 4.
Definition wgrn_operand_stages (narrow store:bool) :=
  if store && negb narrow then 3 else wgrn_direct_stages.
Definition wgrn_operand_bytes (narrow:bool) := if narrow then 32*1024 else 48*1024.
Definition wgrn_store_width := 128.
Definition wgrn_store_rows := 64.
Definition wgrn_store_bytes := 4*2*wgrn_store_rows*wgrn_store_width.
Definition wgrn_register_ring_stages := 6.
Definition wgrn_store_start narrow store := wgrn_operand_stages narrow store*wgrn_operand_bytes narrow.
Definition wgrn_barrier_start narrow store := wgrn_store_start narrow store +
  (if store then wgrn_store_bytes else 0).
Definition wgrn_dynamic_bytes narrow store :=
  wgrn_barrier_start narrow store+16*wgrn_operand_stages narrow store+1024.

Lemma wgrn_direct_shared_memory_fits : forall narrow store,
  (Z.of_nat (wgrn_dynamic_bytes narrow store)<=227328)%Z.
Proof. intros [] [];vm_compute;discriminate. Qed.

(** The independent CTA uses two consumer warpgroups, each with one local
    arrival per lane after its group wait. The wait and refill refer to the
    same slot of the preceding four-slot epoch. *)
Definition wgrn_local_arrivals := 2*128.

Lemma wgrn_local_release_complete : forall (read_done arrive:nat->nat) completed refill,
  (forall lane,lane<wgrn_local_arrivals -> read_done lane<=arrive lane) ->
  length (filter (fun lane=>arrive lane<=?completed) (seq 0 wgrn_local_arrivals))=wgrn_local_arrivals ->
  completed<refill -> forall lane,lane<wgrn_local_arrivals -> read_done lane<refill.
Proof.
  assert (Exhausted:forall (p:nat->bool) lanes,
    length (filter p lanes)=length lanes -> forall lane,In lane lanes -> p lane=true).
  { intros p lanes;induction lanes as [|head tail IH];intros Full lane Member;[contradiction|].
    simpl in Full. destruct (p head) eqn:Head; simpl in Full.
    - destruct Member as [<-|Member];[exact Head|apply IH;auto].
    - assert (Bound:length (filter p tail)<=length tail).
      { clear IH Full Member. induction tail as [|next rest Bound];simpl;[lia|].
        destruct (p next);simpl;lia. }
      lia. }
  intros read_done arrive completed refill Done Full Refill lane Lane.
  assert (All:length (filter (fun i=>arrive i<=?completed) (seq 0 wgrn_local_arrivals))=
    length (seq 0 wgrn_local_arrivals)). { now rewrite length_seq. }
  assert (Member:In lane (seq 0 wgrn_local_arrivals)) by (apply in_seq;lia).
  apply (Exhausted _ _ All) in Member; apply Nat.leb_le in Member.
  specialize (Done lane Lane);lia.
Qed.

(** In the narrow register-publication experiment, the complete operand
    ring precedes the full barriers, then the empty barriers. *)
Lemma wgrn_register_ring_six_frame : forall g,
  let count:=wgrn_register_ring_stages in
  let slot:=g mod count in
  let full_base:=count*wgrn_operand_bytes true in
  let empty_base:=full_base+8*count in
  slot*wgrn_operand_bytes true+wgrn_operand_bytes true<=full_base /\
  full_base+8*slot+8<=empty_base /\
  empty_base+8*slot+8<=full_base+16*count /\
  full_base+16*count+1024<=227328.
Proof.
  intros g;cbv zeta.
  change ((g mod 6)*32768+32768<=196608 /\
    196608+8*(g mod 6)+8<=196656 /\
    196656+8*(g mod 6)+8<=196704 /\ 197728<=227328).
  pose proof (Nat.mod_upper_bound g 6 ltac:(lia)) as Slot.
  assert (Index:g mod 6=0 \/ g mod 6=1 \/ g mod 6=2 \/
                 g mod 6=3 \/ g mod 6=4 \/ g mod 6=5) by lia.
  destruct Index as [I|[I|[I|[I|[I|I]]]]];rewrite I;
    repeat split;apply Nat.leb_le;vm_compute;reflexivity.
Qed.

Lemma wgrn_register_ring_six_epoch : forall g,
  let count:=wgrn_register_ring_stages in
  (g+count) mod count=g mod count /\
  (g+count)/count=S (g/count).
Proof.
  intros g;cbv zeta;unfold wgrn_register_ring_stages.
  replace (g+6) with (g+1*6) by lia.
  rewrite Nat.mod_add,Nat.div_add by lia;lia.
Qed.

(** A full 64-by-128 epoch per consumer is enough for either tile width.
    The 256-column path publishes two epochs and needs a shorter operand ring. *)
Lemma wgrn_store_buffer_fits : forall narrow group row column,
  group<2 -> row<wgrn_store_rows -> column<wgrn_store_width ->
  let word:=wgrn_store_start narrow true/4+
    (group*wgrn_store_rows+row)*wgrn_store_width+column in
  wgrn_store_start narrow true/4<=word< wgrn_barrier_start narrow true/4.
Proof.
  intros narrow group row column G R C; cbv zeta.
  unfold wgrn_barrier_start,wgrn_store_bytes,wgrn_store_rows,wgrn_store_width in *.
  replace (wgrn_store_start narrow true+4*2*64*128)
    with ((2*64*128)*4+wgrn_store_start narrow true) by lia.
  rewrite Nat.div_add_l by lia. lia.
Qed.

Definition wgrn_direct_stage_bytes := 32768%Z.
Definition wgrn_cluster_ring stages : mc_ring :=
  {| mr_ctas:=2;mr_stages:=stages;mr_local:=256;mr_remote:=8;
     mr_expected:=264;mr_cluster_sync:=true |}.
Definition wgrn_direct_ring := wgrn_cluster_ring wgrn_direct_stages.
Lemma wgrn_direct_ring_valid : mc_ring_validb wgrn_direct_ring=true.
Proof. reflexivity. Qed.

Lemma wgrn_register_ring_six_valid :
  mc_ring_validb (wgrn_cluster_ring wgrn_register_ring_stages)=true.
Proof. reflexivity. Qed.

Definition wgrn_half_cluster_ring stages : mc_ring :=
  {| mr_ctas:=2;mr_stages:=stages;mr_local:=128;mr_remote:=4;
     mr_expected:=132;mr_cluster_sync:=true |}.

Lemma wgrn_half_cluster_ring_valid : forall store,
  mc_ring_validb (wgrn_half_cluster_ring (wgrn_operand_stages false store))=true.
Proof. intros [];reflexivity. Qed.

Lemma wgrn_operand_ring_valid : forall narrow store,
  mc_ring_validb (wgrn_cluster_ring (wgrn_operand_stages narrow store))=true.
Proof. intros [] []; reflexivity. Qed.

(** Each rank waits for one local 128-row box and the broadcast boxes,
    including a broadcast issued by the other rank. *)
Lemma wgrn_operand_expected_bytes : forall narrow,
  wgrn_operand_bytes narrow = 16*1024 + (if narrow then 1 else 2)*16*1024.
Proof. intros [];reflexivity. Qed.

Definition wgrn_stage_slot (chunk:nat) := chunk mod wgrn_direct_stages.
Definition wgrn_stage_start base slot := (base+wgrn_direct_stage_bytes*Z.of_nat slot)%Z.
Definition wgrn_operand_descriptor destination slice : wg_descriptor :=
  {| wg_start:=((destination+32*Z.of_nat slice)/16)%Z;
     wg_leading:=1%Z;wg_stride:=64%Z;wg_base_offset:=0%Z;
     wg_swizzle_mode:=WgSwizzle128 |}.

Lemma wgrn_stage_start_aligned : forall base slot,
  (base mod 1024=0)%Z -> (wgrn_stage_start base slot mod 1024=0)%Z.
Proof.
  intros base slot Base. unfold wgrn_stage_start,wgrn_direct_stage_bytes.
  replace (base+32768*Z.of_nat slot)%Z with (base+(32*Z.of_nat slot)*1024)%Z by lia.
  now rewrite Z.mod_add by lia.
Qed.

Lemma wgrn_descriptor_reads_swizzled_box : forall destination slice row term,
  (0<=destination)%Z -> (destination mod 1024=0)%Z -> term<8 ->
  wg_k_address (wgrn_operand_descriptor destination slice) row term =
  wg_xor_swizzle 3 (destination+128*Z.of_nat row+4*Z.of_nat (8*slice+term))%Z.
Proof.
  intros destination slice row term Address Align Term.
  unfold wg_k_address,wg_linear_address,wgrn_operand_descriptor.
  cbn [wg_start wg_leading wg_stride wg_base_offset wg_swizzle_mode wg_swizzle_bits].
  change (wg_swizzle_width WgSwizzle128) with 128%Z.
  destruct (ww_exact_start destination (Z.of_nat slice) (ww_atom_mod16 destination Align)) as [Start _].
  rewrite Start.
  assert (Row:Z.of_nat row=(8*Z.of_nat (row/8)+Z.of_nat (row mod 8))%Z)
    by (pose proof (Nat.div_mod row 8 ltac:(lia));lia).
  f_equal;lia.
Qed.

Lemma wgrn_direct_arena_fits :
  (Z.of_nat wgrn_direct_stages*wgrn_direct_stage_bytes+65536+64+1024 <= 227328)%Z.
Proof. vm_compute;discriminate. Qed.

(** The two peers fill disjoint B halves. The unicast A load occupies the
    first 16 KiB. Every complete use expects the A box and both B halves. *)
Definition wgrn_weight_map pitch columns : mc_map :=
  {|mc_d0:=32%Z;mc_d1:=(pitch/32)%Z;mc_d2:=columns;mc_rows:=64%Z|}.
Definition wgrn_weight_load base slot column chunk rank : mc_load :=
  {|mc_dst:=(wgrn_stage_start base slot+16384+8192*rank)%Z;
    mc_c:=0%Z;mc_y:=chunk;mc_z:=(column+64*rank)%Z;mc_mask:=3%Z|}.

Section DirectWeightBoxes.
Local Open Scope Z_scope.

Lemma wgrn_weight_map_valid : forall pitch columns,32<=pitch -> 0<columns ->
  mc_map_validb (wgrn_weight_map pitch columns)=true.
Proof.
  intros pitch columns P N.
  unfold mc_map_validb,wgrn_weight_map;cbn [mc_d0 mc_d1 mc_d2 mc_rows].
  repeat rewrite andb_true_iff;repeat split;try reflexivity;apply Z.ltb_lt.
  - apply Z.div_str_pos;lia.
  - exact N.
Qed.

Lemma wgrn_weight_load_valid : forall pitch columns base slot column chunk rank,
  0<=base -> base mod 1024=0 -> (slot<4)%nat -> base+131072<=2^18 ->
  0<=column -> column+128<=columns -> 0<=chunk<pitch/32 -> 0<=rank<2 ->
  mc_load_validb (wgrn_weight_map pitch columns) (wgrn_weight_load base slot column chunk rank)=true.
Proof.
  intros pitch columns base slot column chunk rank B Align Slot Address Column Fits Chunk Rank.
  unfold mc_load_validb,mc_tx_bytes,wgrn_weight_load,wgrn_weight_map,wgrn_stage_start,wgrn_direct_stage_bytes.
  cbn [mc_dst mc_c mc_y mc_z mc_mask mc_rows mc_d0 mc_d1 mc_d2].
  replace (base+32768*Z.of_nat slot+16384+8192*rank)
    with (base+(32*Z.of_nat slot+16+8*rank)*1024) by lia.
  rewrite Z.mod_add by lia;rewrite Align.
  repeat rewrite andb_true_iff.
  repeat split;try reflexivity;try (apply Z.ltb_lt;lia);apply Z.leb_le;lia.
Qed.

Lemma wgrn_weight_source_index : forall pitch columns base slot column chunk rank row term,
  pitch mod 32=0 ->
  mc_element (wgrn_weight_map pitch columns) (wgrn_weight_load base slot column chunk rank) row term =
  (column+64*rank+row)*pitch+32*chunk+term.
Proof.
  intros pitch columns base slot column chunk rank row term Divisible.
  unfold mc_element,wgrn_weight_map,wgrn_weight_load;cbn [mc_d0 mc_d1 mc_z mc_y mc_c].
  pose proof (Z.div_mod pitch 32 ltac:(lia)) as Packed;rewrite Divisible in Packed;nia.
Qed.

Lemma wgrn_weight_shared_index : forall base slot column chunk rank row term,
  mc_address (wgrn_weight_load base slot column chunk rank) row term =
  wg_xor_swizzle 3 (wgrn_stage_start base slot+16384+128*(64*rank+row)+4*term).
Proof.
  intros;unfold mc_address,wgrn_weight_load;cbn [mc_dst]. f_equal;lia.
Qed.

Theorem wgrn_multicast_words : forall device release pitch columns base slot column chunk rank tx words before landed read,
  h100_tma_multicast_conformance device release ->
  mc_map_validb (wgrn_weight_map pitch columns)=true ->
  mc_load_validb (wgrn_weight_map pitch columns) (wgrn_weight_load base slot column chunk rank)=true ->
  pitch mod 32=0 ->
  device (wgrn_weight_map pitch columns) (wgrn_weight_load base slot column chunk rank) tx words before landed ->
  release wgrn_direct_ring landed read ->
  forall k row term,(k<2)%nat -> 0<=row<64 -> 0<=term<32 ->
  tx k=8192 /\
  read k (wg_xor_swizzle 3 (wgrn_stage_start base slot+16384+128*(64*rank+row)+4*term)) =
    words ((column+64*rank+row)*pitch+32*chunk+term).
Proof.
  intros device release pitch columns base slot column chunk rank tx words before landed read
    [Complete [Place [_ Read]]] Map Load Divisible Device Release k row term K Row Term.
  assert (Mask:mc_inb (wgrn_weight_load base slot column chunk rank) k=true).
  { apply mc_inb_both;[reflexivity|exact K]. }
  split.
  - rewrite (Complete _ _ _ _ _ _ Map Load Device k),Mask;reflexivity.
  - rewrite <-wgrn_weight_shared_index with (column:=column) (chunk:=chunk).
    rewrite (Read _ _ _ wgrn_direct_ring_valid Release k _ K).
    rewrite (Place _ _ _ _ _ _ Map Load Device k Mask row term Row Term).
    f_equal;apply wgrn_weight_source_index;exact Divisible.
Qed.

End DirectWeightBoxes.

(** A single one-dimensional launch handles both independent input views.
    The boundary between them is in packets, so no packet straddles the
    branch. Each packet supplies four contiguous words to the selected view. *)
Definition wdr_packet_width := 4.
Definition wdr_packet_index left packet := if packet <? left then packet else packet-left.
Definition wdr_left_packet left packet := packet <? left.
Definition wdr_packet_word packet lane := wdr_packet_width*packet+lane.

Lemma wdr_packet_view_bounds : forall left right packet lane,
  packet<left+right -> lane<wdr_packet_width ->
  let local:=wdr_packet_index left packet in
  if wdr_left_packet left packet then wdr_packet_word local lane<wdr_packet_width*left
  else wdr_packet_word local lane<wdr_packet_width*right.
Proof.
  intros left right packet lane Packet Lane.
  unfold wdr_packet_index,wdr_left_packet,wdr_packet_word,wdr_packet_width in *.
  destruct (packet <? left) eqn:Left;[apply Nat.ltb_lt in Left|apply Nat.ltb_ge in Left];lia.
Qed.
Lemma wdr_packet_index_coverage : forall extent i,
  i<wdr_packet_width*extent ->
  exists packet lane, packet<extent /\ lane<wdr_packet_width /\ wdr_packet_word packet lane=i.
Proof.
  intros extent i I;exists (i/wdr_packet_width),(i mod wdr_packet_width).
  pose proof (Nat.div_mod i 4 ltac:(lia));pose proof (Nat.mod_upper_bound i 4 ltac:(lia)).
  unfold wdr_packet_word,wdr_packet_width in *;lia.
Qed.
Lemma wdr_packet_word_injective : forall p q a b,
  a<wdr_packet_width -> b<wdr_packet_width -> wdr_packet_word p a=wdr_packet_word q b -> p=q /\ a=b.
Proof. unfold wdr_packet_word,wdr_packet_width;intros;lia. Qed.

Lemma wdr_left_global_packet : forall left local,
  local<left -> wdr_left_packet left local=true /\ wdr_packet_index left local=local.
Proof.
  intros left local L;unfold wdr_left_packet,wdr_packet_index.
  rewrite (proj2 (Nat.ltb_lt local left) L);auto.
Qed.
Lemma wdr_right_global_packet : forall left local,
  wdr_left_packet left (left+local)=false /\ wdr_packet_index left (left+local)=local.
Proof.
  intros left local;unfold wdr_left_packet,wdr_packet_index.
  rewrite (proj2 (Nat.ltb_ge (left+local) left) ltac:(lia));split;[reflexivity|lia].
Qed.
