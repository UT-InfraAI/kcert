(** The compact finishing launch executes five warp exchanges for each
    reduction, publishes two values per lane to shared memory, then reads
    the transposed slots after the workgroup rendezvous. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat Logic.FunctionalExtensionality Lia.
From Kcert.Spec.ir Require Import FloatingBits FloatingCompute FloatingHardware.
From Kcert.Spec.machine Require Import OrderedWarpRow.
From Kcert.Spec.target Require Import HardwareArithmetic.
From Kcert.Spec.numerics Require Import FloatingSubtraction PolicyOperations PolicySelection.
From Kcert.Analyses.warprow Require Import WarpRowTree.
From Kcert.Emit Require Import CompactVolumeChannelGate.
From Kcert.Policies.kernelbench_l2_49 Require Import CompactArithmetic CompactChannel CompactLayout
  CompactTailCaller CompactTailMemory CompactTailRow.
Import ListNotations.
Local Open Scope nat_scope.

Definition l49_exchange offset (combine:Z->Z->Z) (registers:nat->Z) lane :=
  combine (registers lane) (registers (Nat.lxor lane offset)).
Definition l49_native_reduce combine registers :=
  fold_left (fun previous offset=>l49_exchange offset combine previous) vcc_exchange_offsets registers.

Lemma l49_native_reduce_word : forall combine registers lane,
  l49_native_reduce combine registers lane=l49_xor_value combine registers 5 lane.
Proof. reflexivity. Qed.

Definition l49_native_exp hw raw :=
  fp32_hw_register (hardware_ex2 hw (policy_multiply raw fp32_hw_log2e)).
Definition l49_native_reciprocal hw raw := fp32_hw_register (hardware_rcp hw raw).
Definition l49_native_term hw logits max_registers lane part :=
  l49_native_exp hw (policy_subtract (logits (lane+32*part)) (max_registers lane)).

Definition l49_native_warp hw logits (lane part:nat) :=
  let maximum:=l49_native_reduce policy_max_step (l49_pair policy_max_step logits) in
  let term:=l49_native_term hw logits maximum in
  let total:=l49_native_reduce policy_add (fun thread=>policy_add (term thread 0) (term thread 1)) lane in
  let probability:=policy_multiply (term lane part) (l49_native_reciprocal hw total) in
  let power:=l49_native_exp hw (floating_compute_flip_sign Binary32 probability) in
  l49_native_reciprocal hw (policy_add fp32_hw_one power).

Lemma l49_native_exp_word : forall hw raw,
  floating_raw_valid Binary32 raw -> l49_native_exp hw raw=l49_exp_word hw raw.
Proof.
  intros hw raw Valid. unfold l49_native_exp,l49_exp_word,policy_multiply,policy_binary.
  unfold floating_hardware_compute,fp32_exp_hw_compute.
  destruct (floating_compute_binary Binary32 NearestEven ComputeMultiply raw fp32_hw_log2e) as [scaled|] eqn:Product;[reflexivity|].
  destruct (floating_hardware_defined hw HardwareFP32ExpV1 raw Valid) as [result [Exp _]].
  unfold floating_hardware_compute,fp32_exp_hw_compute in Exp. now rewrite Product in Exp.
Qed.

Definition l49_native_cta_lane hw (load_logits:nat->nat->nat->nat->Z) block warp iteration lane part :=
  l49_native_warp hw (load_logits block warp iteration) lane part.

Lemma l49_native_reciprocal_word : forall hw raw,
  fp32_hardware_documented hw -> floating_raw_valid Binary32 raw ->
  l49_native_reciprocal hw raw=hardware_rcp hw raw.
Proof.
  intros hw raw Documented Valid. unfold l49_native_reciprocal. apply fp32_hw_register_word.
  exact (fp32_rcp_approx_permitted_valid _ _ (hardware_rcp_documented hw Documented raw Valid)).
Qed.

Lemma l49_native_lane_channel : forall lane part,lane<32 -> part<2 ->
  (lane+32*part) mod 32=lane /\ lane+32*part<64.
Proof. intros;split;[rewrite (Nat.mul_comm 32 part),Nat.Div0.mod_add;now apply Nat.mod_small|lia]. Qed.

Lemma l49_native_term_word : forall hw logits lane part,
  lane<32 -> part<2 ->
  l49_native_term hw logits (l49_native_reduce policy_max_step (l49_pair policy_max_step logits)) lane part=
  l49_row_term hw logits (l49_owned_maximum logits) (lane+32*part).
Proof.
  intros hw logits lane part Lane Part. destruct (l49_native_lane_channel _ _ Lane Part) as [Owner Bound].
  unfold l49_native_term,l49_row_term,l49_owned_maximum. rewrite (proj2 (Nat.ltb_lt _ _) Bound),Owner,l49_native_reduce_word.
  apply l49_native_exp_word,l49_policy_binary_word.
Qed.

Theorem l49_native_warp_word : forall hw logits lane part,
  fp32_hardware_documented hw -> lane<32 -> part<2 ->
  l49_native_warp hw logits lane part=l49_native_channel_word hw logits (lane+32*part).
Proof.
  intros hw logits lane part Documented Lane Part. destruct (l49_native_lane_channel _ _ Lane Part) as [Owner Bound].
  unfold l49_native_warp,l49_native_channel_word,l49_native_probability.
  rewrite Owner,l49_native_term_word by assumption. rewrite l49_native_reduce_word.
  set (terms:=l49_row_term hw logits (l49_owned_maximum logits)).
  assert (Sum:forall thread,thread<32 ->
    (fun thread=>policy_add
      (l49_native_term hw logits (l49_native_reduce policy_max_step (l49_pair policy_max_step logits)) thread 0)
      (l49_native_term hw logits (l49_native_reduce policy_max_step (l49_pair policy_max_step logits)) thread 1)) thread
    =l49_pair policy_add terms thread).
  { intros thread Thread. unfold l49_pair,terms. rewrite !l49_native_term_word by lia. f_equal;f_equal;lia. }
  assert (Xor:forall combine a b level thread,
    (forall i,i<32 -> a i=b i) -> level<=5 -> thread<32 ->
    l49_xor_value combine a level thread=l49_xor_value combine b level thread).
  { intros combine a b level. induction level as [|level IH];intros thread Agree Levels Thread.
    - now apply Agree.
    - assert (Peer:warp_row_peer 5 level thread<32).
      { change (warp_row_peer 5 level thread<warp_row_width 5).
        exact (warp_row_peer_in_segment 5 level thread ltac:(lia) ltac:(lia) Thread). }
      cbn [l49_xor_value].
      now rewrite (IH thread Agree ltac:(lia) Thread), (IH _ Agree ltac:(lia) Peer). }
  erewrite Xor with (b:=l49_pair policy_add terms) by (try exact Sum;lia).
  rewrite !l49_native_reciprocal_word by (try exact Documented;unfold l49_div_denominator,policy_add;
    cbn [l49_xor_value];apply l49_policy_binary_word).
  unfold l49_div_denominator,policy_one. f_equal. f_equal.
  apply l49_native_exp_word.
  match goal with |- floating_raw_valid _ (floating_compute_flip_sign _ ?value)=>set (q:=value) end.
  assert (Valid:floating_raw_valid Binary32 q) by (unfold q;apply l49_policy_binary_word).
  change (0<=q<4294967296)%Z in Valid. unfold floating_compute_flip_sign.
  change (floating_sign_place Binary32) with 2147483648%Z.
  destruct (q <? 2147483648)%Z eqn:Sign.
  - apply Z.ltb_lt in Sign. change (0<=q+2147483648<4294967296)%Z. lia.
  - apply Z.ltb_ge in Sign. change (0<=q-2147483648<4294967296)%Z. lia.
Qed.

Definition l49_shared_writes (row:nat->nat->nat->nat->nat->Z) block : list (nat*Z) :=
  flat_map (fun warp=>flat_map (fun iteration=>flat_map (fun lane=>map (fun part=>
    (l49_tail_compute_slot warp iteration lane part,
      row block warp iteration lane part)) (seq 0 2)) (seq 0 32)) (seq 0 8)) (seq 0 8).

Lemma l49_shared_writes_site : forall row block warp iteration lane part,
  warp<8 -> iteration<8 -> lane<32 -> part<2 ->
  In (l49_tail_compute_slot warp iteration lane part,row block warp iteration lane part) (l49_shared_writes row block).
Proof.
  intros. unfold l49_shared_writes. apply in_flat_map. exists warp. split;[apply in_seq;lia|].
  apply in_flat_map. exists iteration. split;[apply in_seq;lia|].
  apply in_flat_map. exists lane. split;[apply in_seq;lia|]. apply in_map_iff. exists part. split;[reflexivity|apply in_seq;lia].
Qed.

Lemma l49_shared_writes_origin : forall row block address raw,
  In (address,raw) (l49_shared_writes row block) ->
  exists warp iteration lane part,warp<8 /\ iteration<8 /\ lane<32 /\ part<2 /\
    address=l49_tail_compute_slot warp iteration lane part /\ raw=row block warp iteration lane part.
Proof.
  intros row block address raw At. unfold l49_shared_writes in At.
  apply in_flat_map in At as [warp [W At]]. apply in_flat_map in At as [iteration [I At]].
  apply in_flat_map in At as [lane [L At]]. apply in_map_iff in At as [part [Same P]].
  injection Same as <- <-. apply in_seq in W,I,L,P. exists warp,iteration,lane,part. repeat split;lia.
Qed.

Lemma l49_shared_writer_unique : forall warp iteration lane part other step thread half,
  warp<8 -> iteration<8 -> lane<32 -> part<2 -> other<8 -> step<8 -> thread<32 -> half<2 ->
  l49_tail_compute_slot warp iteration lane part=l49_tail_compute_slot other step thread half ->
  warp=other /\ iteration=step /\ lane=thread /\ part=half.
Proof.
  intros warp iteration lane part other step thread half W I L P W' I' L' P' Same.
  unfold l49_tail_compute_slot in Same. apply l49_tile_slot_injective in Same as [Channel Position];
    unfold l49_compute_position in *;lia.
Qed.

Definition l49_shared_load (words:list (nat*Z)) address :=
  option_map snd (find (fun entry=>Nat.eqb (fst entry) address) words).

Lemma l49_shared_load_word : forall row block warp iteration lane part,
  warp<8 -> iteration<8 -> lane<32 -> part<2 ->
  l49_shared_load (l49_shared_writes row block) (l49_tail_compute_slot warp iteration lane part)=
    Some (row block warp iteration lane part).
Proof.
  intros row block warp iteration lane part W I L P. unfold l49_shared_load.
  set (address:=l49_tail_compute_slot warp iteration lane part).
  destruct (find (fun entry=>Nat.eqb (fst entry) address) (l49_shared_writes row block)) as [[position raw]|] eqn:Find.
  - apply find_some in Find as [Member At]. cbn [fst] in At. apply Nat.eqb_eq in At as ->.
    destruct (l49_shared_writes_origin _ _ _ _ Member) as (other & step & thread & half & OW & OI & OL & OP & Same & ->).
    destruct (l49_shared_writer_unique _ _ _ _ _ _ _ _ W I L P OW OI OL OP Same) as (-> & -> & -> & ->). reflexivity.
  - pose proof (l49_shared_writes_site row block warp iteration lane part W I L P) as Written.
    pose proof (find_none _ _ Find _ Written) as Impossible. cbn [fst] in Impossible. now rewrite Nat.eqb_refl in Impossible.
Qed.

Definition l49_native_ready_tile hw load_logits block :=
  l49_shared_writes (l49_native_cta_lane hw load_logits) block.

Definition l49_native_block_log hw load_logits batches block :=
  let shared:=l49_native_ready_tile hw load_logits block in
  l49_tail_block_log batches (fun _ channel spatial=>
    match l49_shared_load shared (l49_tile_slot channel (spatial mod 64)) with
    | Some value=>value | None=>0%Z end) block.

Definition l49_native_finish_log hw load_logits batches :=
  flat_map (l49_native_block_log hw load_logits batches) (seq 0 32768).

Lemma l49_read_after_rendezvous : forall hw load_logits logits block warp iteration lane segment,
  fp32_hardware_documented hw ->
  (forall w i,w<8 -> i<8 -> load_logits block w i=logits (l49_tail_batch block)
    (l49_tail_spatial block (l49_compute_position w i))) ->
  warp<8 -> iteration<8 -> lane<32 -> segment<2 ->
  let channel:=l49_write_channel warp iteration in
  let spatial:=l49_tail_spatial block (l49_write_position lane segment) in
  l49_shared_load (l49_native_ready_tile hw load_logits block) (l49_tile_slot channel (spatial mod 64))=
  Some (l49_native_channel_word hw (logits (l49_tail_batch block) spatial) channel).
Proof.
  intros hw load_logits logits block warp iteration lane segment Documented Loaded W I L S channel spatial.
  assert (Local:spatial mod 64=l49_write_position lane segment).
  { unfold spatial,l49_tail_spatial. rewrite Nat.add_comm,Nat.Div0.mod_add.
    apply Nat.mod_small. unfold l49_write_position. lia. }
  rewrite Local.
  destruct (l49_tail_read_slot_computed _ _ _ _ W I L S) as (w & i & thread & part & W' & I' & L' & P & C & X & Same).
  change (l49_shared_load (l49_native_ready_tile hw load_logits block) (l49_tail_read_slot warp iteration lane segment)=
    Some (l49_native_channel_word hw (logits (l49_tail_batch block) spatial) channel)).
  rewrite <-Same. unfold l49_native_ready_tile. rewrite l49_shared_load_word by assumption.
  unfold l49_native_cta_lane. rewrite (Loaded _ _ W' I'),l49_native_warp_word by assumption.
  fold channel spatial. now rewrite C,X.
Qed.

Theorem l49_native_finish_publication : forall hw load_logits logits batches,
  fp32_hardware_documented hw ->
  (forall block warp iteration,warp<8 -> iteration<8 -> load_logits block warp iteration=
    logits (l49_tail_batch block) (l49_tail_spatial block (l49_compute_position warp iteration))) ->
  l49_native_finish_log hw load_logits batches=
    l49_tail_log batches (fun batch channel pixel=>l49_native_channel_word hw (logits batch pixel) channel).
Proof.
  intros hw load_logits logits batches Documented Loads. unfold l49_native_finish_log,l49_tail_log.
  apply flat_map_ext. intro block. unfold l49_native_block_log, l49_tail_block_log.
  destruct (l49_tail_batch block<?batches);[|reflexivity].
  rewrite !flat_map_concat_map. f_equal. apply map_ext_in. intros warp W. apply in_seq in W.
  rewrite !flat_map_concat_map. f_equal. apply map_ext_in. intros iteration I. apply in_seq in I.
  rewrite !flat_map_concat_map. f_equal. apply map_ext_in. intros lane L. apply in_seq in L.
  apply map_ext_in. intros segment S. apply in_seq in S.
  now rewrite (l49_read_after_rendezvous hw load_logits logits block warp iteration lane segment
    Documented (Loads block) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)).
Qed.
