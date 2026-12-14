(** * Hopper Wide WGMMA Two-Ring Epoch Refinement (KCert #1649, Phase 3b)

    Layer-5 refinement [EpochMachine ⊑ spec/machine/WgmmaWideContraction.v]
    for the warp-specialized two-ring Hopper kernel ([WgmmaTwoRing]: Producer
    TMA raw ring of depth [R >= 2] + 2x128 Consumer rounding pass & [wgmma]
    operand ping-pong ring of depth [2], across persistent tiles).

    The refinement is driven by the CONCURRENT data semantics of
    [analyses/staged/EpochDataflow.v]:

    - [ww_data_pcs R total cs] is the two-ring program annotated with values;
      it erases to exactly [wgmma_conc_pcs R total] ([ww_erase_data_pcs]).
      The Producer's TMA issues carry the raw boxes [cs_raw k gg]; each
      Consumer's staging store into the operand ring is the rounding and
      swizzle [cs_cvt k gg] of the raw box it READ from the raw ring
      ([ww_stage_fn], a function of the consumer's local read view); the
      [wgmma.mma_async] issues read the operand ring.
    - [ww_wgmma_reads_staged] (headline): for EVERY state reachable by
      [data_conc_step] from the initial data state (every interleaving, all
      [R >= 2], all [total]), whenever a consumer's next action is its
      [wgmma] issue for global chunk [gg], the operand-ring slots it reads
      hold exactly the staged image [cs_cvt k gg (cs_raw k gg)].
      [ww_every_interleaving_reads_staged] restates it over every
      [conc_reach_n] run of [wgmma_conc_pcs] (via [data_reach_complete]).
    - [ww_observed_image_a] / [ww_observed_image_b] are the values READ from
      those reached data states ([ds_mem] of the operand slots), and
      [ww_epoch_refines_tile_machine] concludes [ww_run] from a tile run
      whose premises are data-run observations ([ww_unit_observes]).
    - For the spec instance [ww_block_spec] (block [bid], [K] chunks per
      tile, persistent tiles [count = gg / K]), [cs_cvt k gg (cs_raw k gg)]
      is [ww_round_and_swizzle (ww_raw_box_of ...)] of chunk [gg mod K], and
      [ww_spec_images_staged] proves it is [wg_staged] for
      [WgmmaWidePlan.ww_plan]. *)

From Stdlib Require Import ZArith.ZArith Lists.List Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.target Require Import Tf32Numerics.
From Kcert.Spec.machine Require Import WgmmaTf32Contraction WgmmaWideContraction.
From Kcert.Analyses.wgmma Require Import WgmmaLayout WgmmaWidePlan.
From Kcert.Spec.machine Require Import EpochState EpochStep.
From Kcert.Analyses.staged Require Import
  AsyncProtocolChecker
  AsyncWgmmaTwoRingBase AsyncComposites EpochDataflow.

Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ** 1. Slot & Mbarrier Indexing for the Two-Ring Hopper Pipeline *)

Definition ww_raw_a0_slot (R gg : nat) : slot_id := gg mod R.
Definition ww_raw_a1_slot (R gg : nat) : slot_id := R + gg mod R.
Definition ww_raw_b_slot  (R gg : nat) : slot_id := 2 * R + gg mod R.

Definition ww_op_a0_slot (R gg : nat) : slot_id := 3 * R + gg mod 2.
Definition ww_op_a1_slot (R gg : nat) : slot_id := 3 * R + 2 + gg mod 2.
Definition ww_op_b_slot  (R gg : nat) : slot_id := 3 * R + 4 + gg mod 2.

Definition ww_full_mbar  (R gg : nat) : mbar_id := gg mod R.
Definition ww_empty_mbar (R gg : nat) : mbar_id := R + gg mod R.

(** ** 2. Spec Images and Stage Values *)

Record ww_raw_box : Type := mk_ww_raw_box {
  wrb_a0 : nat -> nat -> Z;
  wrb_a1 : nat -> nat -> Z;
  wrb_b  : nat -> nat -> Z
}.

Record ww_op_stage : Type := mk_ww_op_stage {
  wos_a0 : nat -> Z -> Z;
  wos_a1 : nat -> Z -> Z;
  wos_b  : nat -> Z -> Z
}.

(** Raw TMA box words loaded by [RoleProd] for chunk [g] of block tile [(tile0, tile1)]
    (out-of-bounds rows/cols are zero-filled by TMA OOB predication). *)
Definition ww_raw_box_of (s : wg_shape) (tile0 tile1 : nat) (a b : nat -> Z) (g : nat)
    : ww_raw_box :=
  mk_ww_raw_box
    (fun m kk =>
       if Nat.ltb (wg_tile_row s tile0 + m) (wg_rows s)
       then a (wg_index s (wg_tile_row s tile0 + m) (32 * g + kk))
       else 0%Z)
    (fun m kk =>
       if Nat.ltb (wg_tile_row s tile1 + m) (wg_rows s)
       then a (wg_index s (wg_tile_row s tile1 + m) (32 * g + kk))
       else 0%Z)
    (fun n kk =>
       if Nat.ltb (wg_tile_col s tile0 + n) (wg_cols s)
       then b (wg_index s (wg_tile_col s tile0 + n) (32 * g + kk))
       else 0%Z).

(** Rounding (TF32 RNA) and 128-byte swizzle of one raw box, per operand. *)
Definition ww_round_a (kind : ww_kind) (s : wg_shape) (grid : nat) (base : Z)
    (tile g : nat) (x : nat -> nat -> Z) : nat -> Z -> Z :=
  fun q addr =>
    wg_image (ww_a_descriptor kind s grid base tile (4 * g + q)) 64
      (fun m k => tf32_rna_word (x m (8 * q + k))) addr.

Definition ww_round_b (kind : ww_kind) (s : wg_shape) (grid : nat) (base : Z)
    (tile g : nat) (x : nat -> nat -> Z) : nat -> Z -> Z :=
  fun q addr =>
    wg_image (ww_b_descriptor kind s grid base tile (4 * g + q)) (ww_tile_n kind)
      (fun n k => tf32_rna_word (x n (8 * q + k))) addr.

(** Rounded, 128-byte swizzled operand stage of [raw], matching
    [WgmmaWidePlan.ww_plan]. *)
Definition ww_round_and_swizzle
    (kind : ww_kind) (s : wg_shape) (grid : nat) (base : Z)
    (tile0 tile1 g : nat) (raw : ww_raw_box) : ww_op_stage :=
  mk_ww_op_stage
    (ww_round_a kind s grid base tile0 g (wrb_a0 raw))
    (ww_round_a kind s grid base tile1 g (wrb_a1 raw))
    (ww_round_b kind s grid base tile0 g (wrb_b raw)).

(** Slot values: a raw TMA box (raw ring) or an operand stage, indexed by the
    [wgmma] slice [q] and the shared-memory address (operand ring). *)
Inductive ww_stage_value : Type :=
| WwRawImage (raw : nat -> nat -> Z)
| WwOperandImage (op : nat -> Z -> Z).

(** A chunk specification: for operand [k] ([0] = A half 0, [1] = A half 1,
    [2] = B) and global chunk [gg], the raw box [cs_raw k gg] and the
    rounding/swizzle [cs_cvt k gg] that the consumers apply to it. *)
Record ww_chunk_spec : Type := mk_ww_chunk_spec {
  cs_raw : nat -> nat -> (nat -> nat -> Z);
  cs_cvt : nat -> nat -> (nat -> nat -> Z) -> (nat -> Z -> Z)
}.

Definition ww_rawv (cs : ww_chunk_spec) (k gg : nat) : ww_stage_value :=
  WwRawImage (cs_raw cs k gg).

(** The staged image of operand [k] for chunk [gg]. *)
Definition ww_opv (cs : ww_chunk_spec) (k gg : nat) : ww_stage_value :=
  WwOperandImage (cs_cvt cs k gg (cs_raw cs k gg)).

(** The consumer staging store: round and swizzle the raw box read from [src]. *)
Definition ww_stage_fn (cs : ww_chunk_spec) (k gg : nat) (src : slot_id)
    (loc : slot_id -> option ww_stage_value) : ww_stage_value :=
  match loc src with
  | Some (WwRawImage x) => WwOperandImage (cs_cvt cs k gg x)
  | _ => WwOperandImage (fun _ _ => 0%Z)
  end.

(** ** 3. The Value-Annotated Two-Ring Program *)

Definition ww_prod_chunk_dacts (R : nat) (cs : ww_chunk_spec) (gg : nat)
    : list (data_action ww_stage_value) :=
  let s := gg mod R in
  [ DAct (ActMbarTryWait RoleProd (R + s) (negb (Nat.odd (gg / R))) true);
    DAct (ActMbarExpectTx RoleProd s 3 true);
    DTmaIssue RoleProd s [(s, ww_rawv cs 0 gg)];
    DTmaIssue RoleProd s [(R + s, ww_rawv cs 1 gg)];
    DTmaIssue RoleProd s [(2 * R + s, ww_rawv cs 2 gg)] ].

Definition ww_cons0_chunk_dacts (R : nat) (cs : ww_chunk_spec) (gg : nat)
    : list (data_action ww_stage_value) :=
  let s := gg mod R in
  let p := gg mod 2 in
  [ DAct (ActMbarTryWait RoleCons0 s (Nat.odd (gg / R)) false);
    DAct (ActGenericRead RoleCons0 s);
    DAct (ActGenericRead RoleCons0 (2 * R + s));
    DWrite RoleCons0 (3 * R + p) (ww_stage_fn cs 0 gg s);
    DWrite RoleCons0 (3 * R + 4 + p) (ww_stage_fn cs 2 gg (2 * R + s));
    DAct (ActFenceProxyAsync RoleCons0 false);
    DAct (ActMbarArrive RoleCons0 (R + s) 1 false);
    DAct (ActBarSync 1 [RoleCons0; RoleCons1] 256);
    DAct (ActWgmmaFence RoleCons0);
    DAct (ActWgmmaIssue RoleCons0 [3 * R + p; 3 * R + 4 + p] [0]);
    DAct (ActWgmmaCommit RoleCons0);
    DAct (ActWgmmaWait RoleCons0 1);
    DAct (ActBarSync 1 [RoleCons0; RoleCons1] 256) ].

Definition ww_cons1_chunk_dacts (R : nat) (cs : ww_chunk_spec) (gg : nat)
    : list (data_action ww_stage_value) :=
  let s := gg mod R in
  let p := gg mod 2 in
  [ DAct (ActMbarTryWait RoleCons1 s (Nat.odd (gg / R)) false);
    DAct (ActGenericRead RoleCons1 (R + s));
    DAct (ActGenericRead RoleCons1 (2 * R + s));
    DWrite RoleCons1 (3 * R + 2 + p) (ww_stage_fn cs 1 gg (R + s));
    DAct (ActFenceProxyAsync RoleCons1 false);
    DAct (ActMbarArrive RoleCons1 (R + s) 1 false);
    DAct (ActBarSync 1 [RoleCons0; RoleCons1] 256);
    DAct (ActWgmmaFence RoleCons1);
    DAct (ActWgmmaIssue RoleCons1 [3 * R + 2 + p; 3 * R + 4 + p] [1]);
    DAct (ActWgmmaCommit RoleCons1);
    DAct (ActWgmmaWait RoleCons1 1);
    DAct (ActBarSync 1 [RoleCons0; RoleCons1] 256) ].

Definition ww_cons0_drain_dacts : list (data_action ww_stage_value) :=
  [ DAct (ActWgmmaWait RoleCons0 0); DAct (ActBarSync 1 [RoleCons0; RoleCons1] 256) ].

Definition ww_cons1_drain_dacts : list (data_action ww_stage_value) :=
  [ DAct (ActWgmmaWait RoleCons1 0); DAct (ActBarSync 1 [RoleCons0; RoleCons1] 256) ].

Definition ww_data_pcs (R total : nat) (cs : ww_chunk_spec) : data_pcs ww_stage_value :=
  [ (RoleProd,  flat_map (ww_prod_chunk_dacts R cs) (seq 0 total));
    (RoleCons0, flat_map (ww_cons0_chunk_dacts R cs) (seq 0 total) ++ ww_cons0_drain_dacts);
    (RoleCons1, flat_map (ww_cons1_chunk_dacts R cs) (seq 0 total) ++ ww_cons1_drain_dacts) ].

Definition ww_prod_dtail (R total : nat) (cs : ww_chunk_spec) (pg p_pc : nat)
    : list (data_action ww_stage_value) :=
  if pg <? total then
    skipn p_pc (ww_prod_chunk_dacts R cs pg) ++
    flat_map (ww_prod_chunk_dacts R cs) (seq (S pg) (total - S pg))
  else [].

Definition ww_cons0_dtail (R total : nat) (cs : ww_chunk_spec) (g c0_pc : nat)
    : list (data_action ww_stage_value) :=
  if g <? total then
    skipn c0_pc (ww_cons0_chunk_dacts R cs g) ++
    flat_map (ww_cons0_chunk_dacts R cs) (seq (S g) (total - S g)) ++
    ww_cons0_drain_dacts
  else skipn c0_pc ww_cons0_drain_dacts.

Definition ww_cons1_dtail (R total : nat) (cs : ww_chunk_spec) (g c1_pc : nat)
    : list (data_action ww_stage_value) :=
  if g <? total then
    skipn c1_pc (ww_cons1_chunk_dacts R cs g) ++
    flat_map (ww_cons1_chunk_dacts R cs) (seq (S g) (total - S g)) ++
    ww_cons1_drain_dacts
  else skipn c1_pc ww_cons1_drain_dacts.

Definition ww_data_tails (R total : nat) (cs : ww_chunk_spec) (pg p_pc g c0_pc c1_pc : nat)
    : data_pcs ww_stage_value :=
  [ (RoleProd,  ww_prod_dtail R total cs pg p_pc);
    (RoleCons0, ww_cons0_dtail R total cs g c0_pc);
    (RoleCons1, ww_cons1_dtail R total cs g c1_pc) ].

(** *** Erasure to the protocol program *)

Lemma ww_map_flat_map : forall (A B C : Type) (f : B -> C) (g : A -> list B) l,
  map f (flat_map g l) = flat_map (fun x => map f (g x)) l.
Proof.
  intros A B C f g l. induction l as [|x l IH]; simpl; [reflexivity|].
  rewrite map_app, IH. reflexivity.
Qed.

Lemma ww_erase_prod_chunk : forall R cs gg,
  map erase_da (ww_prod_chunk_dacts R cs gg) = prod_chunk_acts R gg.
Proof. reflexivity. Qed.
Lemma ww_erase_cons0_chunk : forall R cs gg,
  map erase_da (ww_cons0_chunk_dacts R cs gg) = cons0_chunk_acts R gg.
Proof. reflexivity. Qed.
Lemma ww_erase_cons1_chunk : forall R cs gg,
  map erase_da (ww_cons1_chunk_dacts R cs gg) = cons1_chunk_acts R gg.
Proof. reflexivity. Qed.

Lemma ww_erase_flat : forall (f : nat -> list (data_action ww_stage_value))
    (g : nat -> list epoch_action) l,
  (forall x, map erase_da (f x) = g x) ->
  map erase_da (flat_map f l) = flat_map g l.
Proof.
  intros f g l H. rewrite ww_map_flat_map. apply flat_map_ext. exact H.
Qed.

Lemma ww_erase_prod_dtail : forall R total cs pg p_pc,
  map erase_da (ww_prod_dtail R total cs pg p_pc) = prod_tail R total pg p_pc.
Proof.
  intros. unfold ww_prod_dtail, prod_tail. destruct (pg <? total); [|reflexivity].
  rewrite map_app, <- skipn_map, ww_erase_prod_chunk.
  rewrite (ww_erase_flat _ _ _ (ww_erase_prod_chunk R cs)). reflexivity.
Qed.

Lemma ww_erase_cons0_dtail : forall R total cs g c0,
  map erase_da (ww_cons0_dtail R total cs g c0) = cons0_tail R total g c0.
Proof.
  intros. unfold ww_cons0_dtail, cons0_tail. destruct (g <? total).
  - rewrite !map_app, <- skipn_map, ww_erase_cons0_chunk.
    rewrite (ww_erase_flat _ _ _ (ww_erase_cons0_chunk R cs)). reflexivity.
  - rewrite <- skipn_map. reflexivity.
Qed.

Lemma ww_erase_cons1_dtail : forall R total cs g c1,
  map erase_da (ww_cons1_dtail R total cs g c1) = cons1_tail R total g c1.
Proof.
  intros. unfold ww_cons1_dtail, cons1_tail. destruct (g <? total).
  - rewrite !map_app, <- skipn_map, ww_erase_cons1_chunk.
    rewrite (ww_erase_flat _ _ _ (ww_erase_cons1_chunk R cs)). reflexivity.
  - rewrite <- skipn_map. reflexivity.
Qed.

Lemma ww_erase_tails : forall R total cs pg p_pc g c0 c1,
  erase_pcs (ww_data_tails R total cs pg p_pc g c0 c1) =
  [ (RoleProd,  prod_tail R total pg p_pc);
    (RoleCons0, cons0_tail R total g c0);
    (RoleCons1, cons1_tail R total g c1) ].
Proof.
  intros. unfold ww_data_tails, erase_pcs. cbn [map fst snd].
  rewrite ww_erase_prod_dtail, ww_erase_cons0_dtail, ww_erase_cons1_dtail. reflexivity.
Qed.

Lemma ww_data_pcs_init : forall R total cs,
  ww_data_pcs R total cs = ww_data_tails R total cs 0 0 0 0 0.
Proof.
  intros R [|t] cs; [reflexivity|].
  unfold ww_data_pcs, ww_data_tails, ww_prod_dtail, ww_cons0_dtail, ww_cons1_dtail. simpl.
  rewrite Nat.sub_0_r. reflexivity.
Qed.

Theorem ww_erase_data_pcs : forall R total cs,
  erase_pcs (ww_data_pcs R total cs) = wgmma_conc_pcs R total.
Proof.
  intros. rewrite ww_data_pcs_init, ww_erase_tails, wgmma_conc_pcs_init. reflexivity.
Qed.

Lemma ww_forallb_flat : forall (f : nat -> list (data_action ww_stage_value)) l,
  (forall x, forallb da_wf (f x) = true) -> forallb da_wf (flat_map f l) = true.
Proof.
  intros f l H. induction l as [|x l IH]; simpl; [reflexivity|].
  rewrite forallb_app, H, IH. reflexivity.
Qed.

Theorem ww_data_pcs_wf : forall R total cs, dpcs_wf (ww_data_pcs R total cs) = true.
Proof.
  intros. unfold ww_data_pcs, dpcs_wf. cbn [forallb snd].
  rewrite !forallb_app, !ww_forallb_flat by reflexivity. reflexivity.
Qed.

(** *** Program-counter arithmetic of the data tails *)

Lemma ww_flat_seq_tail : forall (A : Type) (f : nat -> list A) a total,
  flat_map f (seq a (total - a)) =
  if a <? total then f a ++ flat_map f (seq (S a) (total - S a)) else [].
Proof.
  intros A f a total. destruct (Nat.ltb_spec a total).
  - replace (total - a) with (S (total - S a)) by lia. reflexivity.
  - replace (total - a) with 0 by lia. reflexivity.
Qed.

Lemma ww_prod_dtail_cons : forall R total cs pg p_pc da rest,
  ww_prod_dtail R total cs pg p_pc = da :: rest ->
  (pg < total -> p_pc < 5) ->
  pg < total /\ nth_error (ww_prod_chunk_dacts R cs pg) p_pc = Some da /\
  rest = ww_prod_dtail R total cs (if p_pc =? 4 then S pg else pg)
                                  (if p_pc =? 4 then 0 else S p_pc).
Proof.
  intros R total cs pg p_pc da rest H Hb. unfold ww_prod_dtail in H |- *.
  destruct (Nat.ltb_spec pg total) as [Hlt|]; [|discriminate].
  specialize (Hb Hlt).
  destruct p_pc as [|[|[|[|[|n]]]]]; try lia; cbn [skipn ww_prod_chunk_dacts app] in H;
    injection H as <- <-; (split; [exact Hlt | split; [reflexivity|]]);
    cbn [Nat.eqb]; try (rewrite (proj2 (Nat.ltb_lt _ _) Hlt); reflexivity).
  rewrite ww_flat_seq_tail. reflexivity.
Qed.

Lemma ww_cons0_dtail_cons : forall R total cs g c0 da rest,
  ww_cons0_dtail R total cs g c0 = da :: rest ->
  (g < total -> c0 <= 12) ->
  (g < total /\ nth_error (ww_cons0_chunk_dacts R cs g) c0 = Some da /\
   rest = ww_cons0_dtail R total cs (if c0 =? 12 then S g else g) (if c0 =? 12 then 0 else S c0)) \/
  (total <= g /\ nth_error ww_cons0_drain_dacts c0 = Some da /\
   rest = ww_cons0_dtail R total cs g (S c0)).
Proof.
  intros R total cs g c0 da rest H Hb. unfold ww_cons0_dtail in H |- *.
  destruct (Nat.ltb_spec g total) as [Hlt|Hge].
  - left. specialize (Hb Hlt).
    destruct c0 as [|[|[|[|[|[|[|[|[|[|[|[|[|n]]]]]]]]]]]]]; try lia;
      cbn [skipn ww_cons0_chunk_dacts app] in H;
      injection H as <- <-; (split; [exact Hlt | split; [reflexivity|]]);
      cbn [Nat.eqb]; try (rewrite (proj2 (Nat.ltb_lt _ _) Hlt); reflexivity).
    rewrite ww_flat_seq_tail. destruct (S g <? total); cbn [skipn];
      [rewrite <- app_assoc|]; reflexivity.
  - right. split; [exact Hge|].
    destruct c0 as [|[|n]]; cbn [skipn ww_cons0_drain_dacts] in H;
      [| | destruct n; discriminate];
      injection H as <- <-; split; reflexivity.
Qed.

Lemma ww_cons1_dtail_cons : forall R total cs g c1 da rest,
  ww_cons1_dtail R total cs g c1 = da :: rest ->
  (g < total -> c1 <= 11) ->
  (g < total /\ nth_error (ww_cons1_chunk_dacts R cs g) c1 = Some da /\
   rest = ww_cons1_dtail R total cs (if c1 =? 11 then S g else g) (if c1 =? 11 then 0 else S c1)) \/
  (total <= g /\ nth_error ww_cons1_drain_dacts c1 = Some da /\
   rest = ww_cons1_dtail R total cs g (S c1)).
Proof.
  intros R total cs g c1 da rest H Hb. unfold ww_cons1_dtail in H |- *.
  destruct (Nat.ltb_spec g total) as [Hlt|Hge].
  - left. specialize (Hb Hlt).
    destruct c1 as [|[|[|[|[|[|[|[|[|[|[|[|n]]]]]]]]]]]]; try lia;
      cbn [skipn ww_cons1_chunk_dacts app] in H;
      injection H as <- <-; (split; [exact Hlt | split; [reflexivity|]]);
      cbn [Nat.eqb]; try (rewrite (proj2 (Nat.ltb_lt _ _) Hlt); reflexivity).
    rewrite ww_flat_seq_tail. destruct (S g <? total); cbn [skipn];
      [rewrite <- app_assoc|]; reflexivity.
  - right. split; [exact Hge|].
    destruct c1 as [|[|n]]; cbn [skipn ww_cons1_drain_dacts] in H;
      [| | destruct n; discriminate];
      injection H as <- <-; split; reflexivity.
Qed.

(** *** Injectivity of the protocol tails (by length) *)

Lemma ww_prod_tail_length : forall R total pg p_pc,
  (pg < total -> p_pc < 5) ->
  length (prod_tail R total pg p_pc) = if pg <? total then 5 * (total - pg) - p_pc else 0.
Proof.
  intros R total pg p_pc Hb. unfold prod_tail.
  destruct (Nat.ltb_spec pg total) as [Hlt|]; [|reflexivity].
  rewrite length_app, length_skipn, (flat_map_constant_length (c := 5)) by reflexivity.
  rewrite length_seq. cbn [length prod_chunk_acts]. specialize (Hb Hlt). lia.
Qed.

Lemma ww_cons0_tail_length : forall R total g c0,
  (g < total -> c0 <= 12) ->
  length (cons0_tail R total g c0) = if g <? total then 13 * (total - g) + 2 - c0 else 2 - c0.
Proof.
  intros R total g c0 Hb. unfold cons0_tail.
  destruct (Nat.ltb_spec g total) as [Hlt|].
  - rewrite !length_app, length_skipn, (flat_map_constant_length (c := 13)) by reflexivity.
    rewrite length_seq. cbn [length cons0_chunk_acts cons0_drain_acts]. specialize (Hb Hlt). lia.
  - rewrite length_skipn. reflexivity.
Qed.

Lemma ww_cons1_tail_length : forall R total g c1,
  (g < total -> c1 <= 11) ->
  length (cons1_tail R total g c1) = if g <? total then 12 * (total - g) + 2 - c1 else 2 - c1.
Proof.
  intros R total g c1 Hb. unfold cons1_tail.
  destruct (Nat.ltb_spec g total) as [Hlt|].
  - rewrite !length_app, length_skipn, (flat_map_constant_length (c := 12)) by reflexivity.
    rewrite length_seq. cbn [length cons1_chunk_acts cons1_drain_acts]. specialize (Hb Hlt). lia.
  - rewrite length_skipn. reflexivity.
Qed.

(** Counter well-formedness, as in [wgmma_conc_inv], and a weaker bound form. *)
Definition ww_ok (total pg p_pc g c0 c1 : nat) : Prop :=
  pg <= total /\ g <= total /\
  (pg < total -> p_pc < 5) /\ (pg = total -> p_pc = 0) /\
  (g < total -> (c0 <= 7 /\ c1 <= 6) \/ (8 <= c0 <= 12 /\ 7 <= c1 <= 11)) /\
  (g = total -> c0 <= 2 /\ c1 <= 2 /\ (c0 = 2 <-> c1 = 2)).

Definition ww_weak_ok (total pg p_pc g c0 c1 : nat) : Prop :=
  pg <= total /\ g <= total /\
  (pg < total -> p_pc < 5) /\ (pg = total -> p_pc = 0) /\
  (g < total -> c0 <= 12 /\ c1 <= 11) /\ (g = total -> c0 <= 2 /\ c1 <= 2).

Lemma ww_ok_weak : forall total pg p_pc g c0 c1,
  ww_ok total pg p_pc g c0 c1 -> ww_weak_ok total pg p_pc g c0 c1.
Proof. unfold ww_ok, ww_weak_ok. intros. lia. Qed.

Lemma ww_prod_tail_inj : forall R total pg p_pc pg' p_pc',
  pg <= total -> pg' <= total ->
  (pg < total -> p_pc < 5) -> (pg = total -> p_pc = 0) ->
  (pg' < total -> p_pc' < 5) -> (pg' = total -> p_pc' = 0) ->
  prod_tail R total pg p_pc = prod_tail R total pg' p_pc' -> pg = pg' /\ p_pc = p_pc'.
Proof.
  intros R total pg p_pc pg' p_pc' H1 H2 H3 H4 H5 H6 Hp.
  apply (f_equal (@length _)) in Hp.
  rewrite !ww_prod_tail_length in Hp by assumption.
  destruct (Nat.ltb_spec pg total), (Nat.ltb_spec pg' total).
  - specialize (H3 ltac:(assumption)). specialize (H5 ltac:(assumption)). clear H4 H6. lia.
  - lia.
  - lia.
  - specialize (H4 ltac:(lia)). specialize (H6 ltac:(lia)). lia.
Qed.

Lemma ww_cons_tail_len_inj : forall n total g c g' c',
  n >= 3 -> g <= total -> g' <= total ->
  (g < total -> c < n) -> (g = total -> c <= 2) ->
  (g' < total -> c' < n) -> (g' = total -> c' <= 2) ->
  (if g <? total then n * (total - g) + 2 - c else 2 - c) =
  (if g' <? total then n * (total - g') + 2 - c' else 2 - c') ->
  g = g' /\ c = c'.
Proof.
  intros n total g c g' c' Hn H1 H2 H3 H4 H5 H6 H.
  assert (Hmono : forall a a', a < a' -> n * a + n <= n * a').
  { intros a a' Hlt. replace (n * a + n) with (n * S a) by lia. apply Nat.mul_le_mono_l. lia. }
  assert (Hpos : forall a, 1 <= a -> n <= n * a).
  { intros a Ha. replace n with (n * 1) at 1 by lia. apply Nat.mul_le_mono_l. lia. }
  destruct (Nat.ltb_spec g total), (Nat.ltb_spec g' total).
  - specialize (H3 ltac:(assumption)). specialize (H5 ltac:(assumption)). clear H4 H6.
    pose proof (Hmono (total - g) (total - g')). pose proof (Hmono (total - g') (total - g)).
    pose proof (Hpos (total - g) ltac:(lia)). pose proof (Hpos (total - g') ltac:(lia)).
    assert (total - g = total - g') by lia. lia.
  - specialize (H3 ltac:(assumption)). specialize (H6 ltac:(lia)).
    pose proof (Hpos (total - g) ltac:(lia)). lia.
  - specialize (H5 ltac:(assumption)). specialize (H4 ltac:(lia)).
    pose proof (Hpos (total - g') ltac:(lia)). lia.
  - specialize (H4 ltac:(lia)). specialize (H6 ltac:(lia)). lia.
Qed.

Lemma ww_tails_inj : forall R total pg p_pc g c0 c1 pg' p_pc' g' c0' c1',
  ww_weak_ok total pg p_pc g c0 c1 -> ww_weak_ok total pg' p_pc' g' c0' c1' ->
  prod_tail R total pg p_pc = prod_tail R total pg' p_pc' ->
  cons0_tail R total g c0 = cons0_tail R total g' c0' ->
  cons1_tail R total g c1 = cons1_tail R total g' c1' ->
  pg = pg' /\ p_pc = p_pc' /\ g = g' /\ c0 = c0' /\ c1 = c1'.
Proof.
  intros R total pg p_pc g c0 c1 pg' p_pc' g' c0' c1' Hw Hw' Hp H0 H1.
  destruct Hw as (Ha & Hb & Hc & Hd & He & Hf). destruct Hw' as (Ha' & Hb' & Hc' & Hd' & He' & Hf').
  destruct (ww_prod_tail_inj R total pg p_pc pg' p_pc' Ha Ha' Hc Hd Hc' Hd' Hp) as [-> ->].
  apply (f_equal (@length _)) in H0, H1.
  rewrite !ww_cons0_tail_length in H0
    by (intros X; first [exact (proj1 (He X)) | exact (proj1 (He' X))]).
  rewrite !ww_cons1_tail_length in H1
    by (intros X; first [exact (proj2 (He X)) | exact (proj2 (He' X))]).
  destruct (ww_cons_tail_len_inj 13 total g c0 g' c0') as [-> ->];
    [lia | lia | lia | intros X; specialize (He X); lia | intros X; specialize (Hf X); lia
    | intros X; specialize (He' X); lia | intros X; specialize (Hf' X); lia | exact H0 |].
  destruct (ww_cons_tail_len_inj 12 total g' c1 g' c1') as [_ ->];
    [lia | lia | lia | intros X; specialize (He X); lia | intros X; specialize (Hf X); lia
    | intros X; specialize (He' X); lia | intros X; specialize (Hf' X); lia | exact H1 |].
  auto.
Qed.

(** *** The protocol invariant, with explicit counters *)

Definition ww_comps (R total pg p_pc g c0 c1 : nat) (st : epoch_state) : Prop :=
  es_n_roles st = 3 /\
  es_n_slots st = 3 * R + 6 /\
  es_role_threads st = wgmma_threads /\
  (forall m, m >= 2 * R -> es_mbars st m = None) /\
  (forall s, s < R -> wgmma_raw_slot_inv R total pg p_pc g c0 c1 st s) /\
  wgmma_op_ring_inv R total g c0 c1 st /\
  wgmma_unfenced_inv R total g c0 c1 st.

Lemma ww_conc_inv_unpack : forall R total st pg p_pc g c0 c1,
  wgmma_conc_core R total st
    [ (RoleProd,  prod_tail R total pg p_pc);
      (RoleCons0, cons0_tail R total g c0);
      (RoleCons1, cons1_tail R total g c1) ] ->
  ww_weak_ok total pg p_pc g c0 c1 ->
  ww_ok total pg p_pc g c0 c1 /\ ww_comps R total pg p_pc g c0 c1 st.
Proof.
  intros R total st pg p_pc g c0 c1 Hinv Hw.
  destruct Hinv as [pg' [p_pc' [g' [c0' [c1'
    [Ha [Hb [Hc [Hd [He [Hf [Hpcs [Hnr [Hns [Hth [Hmb [Hraw [Hop Hunf]]]]]]]]]]]]]]]]]].
  injection Hpcs as Hp H0 H1.
  assert (Hw' : ww_weak_ok total pg' p_pc' g' c0' c1') by (unfold ww_weak_ok; lia).
  destruct (ww_tails_inj R total pg p_pc g c0 c1 pg' p_pc' g' c0' c1' Hw Hw' Hp H0 H1)
    as [-> [-> [-> [-> ->]]]].
  split; [unfold ww_ok; lia | unfold ww_comps; auto 10].
Qed.

Lemma ww_conc_inv_pack : forall R total st pg p_pc g c0 c1,
  ww_ok total pg p_pc g c0 c1 -> ww_comps R total pg p_pc g c0 c1 st ->
  wgmma_conc_core R total st
    [ (RoleProd,  prod_tail R total pg p_pc);
      (RoleCons0, cons0_tail R total g c0);
      (RoleCons1, cons1_tail R total g c1) ].
Proof.
  intros R total st pg p_pc g c0 c1 Hok Hc.
  destruct Hok as [Ha [Hb [Hcc [Hd [He Hf]]]]].
  destruct Hc as [Hnr [Hns [Hth [Hmb [Hraw [Hop Hunf]]]]]].
  exists pg, p_pc, g, c0, c1. auto 20.
Qed.

(** *** Facts extracted from the per-slot raw-ring invariant *)

Definition ww_prod_cur (total pg p_pc s : nat) (R : nat) : Prop :=
  pg < total /\ s = pg mod R /\ 1 <= p_pc.

Lemma ww_raw_facts : forall R total pg p_pc g c0 c1 st s,
  wgmma_raw_slot_inv R total pg p_pc g c0 c1 st s ->
  exists fm em,
    es_mbars st s = Some fm /\ es_mbars st (R + s) = Some em /\
    mb_phase_slots em = [] /\
    (g < total -> s = g mod R -> 1 <= c0 -> S (g / R) <= mb_phase fm) /\
    (g < total -> s = g mod R -> 1 <= c1 -> S (g / R) <= mb_phase fm) /\
    mb_phase fm <= prod_started_cycles R total pg p_pc s /\
    prod_started_cycles R total pg p_pc s <=
      Nat.min (cons0_arrived_cycles R total g c0 s) (cons1_arrived_cycles R total g c1 s) + 1 /\
    ((mb_phase fm = prod_started_cycles R total pg p_pc s /\
      mb_phase_slots fm = [] /\
      ~ (pg < total /\ s = pg mod R /\ 1 <= p_pc) /\
      (forall k, k < 3 -> sl_owner (es_slots st (k * R + s)) = OwnerNone)) \/
     (exists ph,
        prod_started_cycles R total pg p_pc s = S ph /\ mb_phase fm = ph /\
        (~ (pg < total /\ s = pg mod R /\ p_pc = 1) ->
           forall k, k < 3 -> slot_is_raw_tma_active R total pg p_pc s k = true ->
                     In (k * R + s) (mb_phase_slots fm)) /\
        (forall x, In x (mb_phase_slots fm) -> x < 3 * R) /\
        (forall k, k < 3 -> slot_is_raw_tma_active R total pg p_pc s k = true ->
                   sl_owner (es_slots st (k * R + s)) = OwnerTma s ph))).
Proof.
  intros R total pg p_pc g c0 c1 st s H.
  destruct H as (fm & em & Hf & He & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ &
                 _ & _ & H15 & H16 & H17 & H18 & _ & _ & _ & _ & _ & H24 & _ & _ & _ & Hdisj).
  exists fm, em. split_and; try assumption.
  - intros Hg Hs Hc. exact (H15 (conj Hg (conj Hs Hc))).
  - intros Hg Hs Hc. exact (H16 (conj Hg (conj Hs Hc))).
  - destruct Hdisj as [(Hph & _ & _ & _ & _ & Hsl & Hncur & Hown & _ & _) | (ph & Hps & Hph & Hif & Hown)].
    + left. split_and; assumption.
    + right. exists ph. split_and; try assumption.
      * intros Hn k Hk Hact.
        destruct ((pg <? total) && (s =? pg mod R) && (p_pc =? 1)) eqn:Ec.
        -- exfalso. apply Hn. apply andb_true_iff in Ec as [Ec Ep]. apply andb_true_iff in Ec as [Ec Es].
           apply Nat.ltb_lt in Ec. apply Nat.eqb_eq in Es. apply Nat.eqb_eq in Ep. auto.
        -- destruct Hif as (_ & _ & _ & _ & _ & Hin & _). exact (Hin k Hk Hact).
      * intros x Hx.
        destruct ((pg <? total) && (s =? pg mod R) && (p_pc =? 1)).
        -- destruct Hif as (_ & _ & _ & _ & Hsl). rewrite Hsl in Hx. inversion Hx.
        -- destruct Hif as (_ & _ & _ & _ & _ & _ & Hb). exact (Hb x Hx).
      * intros k Hk Hact. specialize (Hown k Hk). rewrite Hact in Hown. exact Hown.
Qed.

(** ** 4. The Data Invariant *)

(** In-flight TMA values of raw slot [k * R + s]: the box of the chunk of its phase. *)
Definition ww_tma_facts (R : nat) (cs : ww_chunk_spec) (dst : data_state ww_stage_value) : Prop :=
  forall s k m p, s < R -> k < 3 ->
    sl_owner (es_slots (ds_epoch dst) (k * R + s)) = OwnerTma m p ->
    m = s /\ ds_tma dst s p (k * R + s) = Some (ww_rawv cs k (p * R + s)).

(** Landed raw slots hold the box of the last completed phase of [full_mbar s]. *)
Definition ww_landed_facts (R : nat) (cs : ww_chunk_spec) (dst : data_state ww_stage_value) : Prop :=
  forall s k mb ph, s < R -> k < 3 ->
    es_mbars (ds_epoch dst) s = Some mb -> mb_phase mb = S ph ->
    ds_mem dst (k * R + s) = Some (ww_rawv cs k (ph * R + s)).

(** What each consumer has read for the current chunk, until it stages it. *)
Definition ww_loc_facts (R total : nat) (cs : ww_chunk_spec) (g c0 c1 : nat)
    (dst : data_state ww_stage_value) : Prop :=
  g < total ->
  ((c0 = 2 \/ c0 = 3) -> ds_loc dst RoleCons0 (g mod R) = Some (ww_rawv cs 0 g)) /\
  ((c0 = 3 \/ c0 = 4) -> ds_loc dst RoleCons0 (2 * R + g mod R) = Some (ww_rawv cs 2 g)) /\
  ((c1 = 2 \/ c1 = 3) -> ds_loc dst RoleCons1 (R + g mod R) = Some (ww_rawv cs 1 g)).

(** The operand ring holds the staged images of the current chunk once written. *)
Definition ww_op_facts (R total : nat) (cs : ww_chunk_spec) (g c0 c1 : nat)
    (dst : data_state ww_stage_value) : Prop :=
  g < total ->
  (4 <= c0 -> ds_mem dst (3 * R + g mod 2) = Some (ww_opv cs 0 g)) /\
  (5 <= c0 -> ds_mem dst (3 * R + 4 + g mod 2) = Some (ww_opv cs 2 g)) /\
  (4 <= c1 -> ds_mem dst (3 * R + 2 + g mod 2) = Some (ww_opv cs 1 g)).

Definition ww_data_inv (R total : nat) (cs : ww_chunk_spec)
    (dst : data_state ww_stage_value) (dpcs : data_pcs ww_stage_value) : Prop :=
  exists pg p_pc g c0 c1,
    ww_ok total pg p_pc g c0 c1 /\
    dpcs = ww_data_tails R total cs pg p_pc g c0 c1 /\
    ww_comps R total pg p_pc g c0 c1 (ds_epoch dst) /\
    ww_tma_facts R cs dst /\ ww_landed_facts R cs dst /\
    ww_loc_facts R total cs g c0 c1 dst /\ ww_op_facts R total cs g c0 c1 dst.

(** *** Arithmetic helpers *)

Lemma ww_raw_slot_inj : forall R k s k' s',
  k * R + s = k' * R + s' -> s < R -> s' < R -> k < 3 -> k' < 3 -> k = k' /\ s = s'.
Proof.
  intros R k s k' s' H Hs Hs' Hk Hk'.
  destruct k as [|[|[|]]]; destruct k' as [|[|[|]]]; simpl in H; lia.
Qed.

Lemma ww_raw_slot_lt : forall R k s, s < R -> k < 3 -> k * R + s < 3 * R.
Proof. intros R k s Hs Hk. destruct k as [|[|[|]]]; simpl; lia. Qed.

Lemma ww_div_mod_eq : forall R g, R > 0 -> g / R * R + g mod R = g.
Proof.
  intros R g HR. rewrite Nat.mul_comm. symmetry. apply Nat.div_mod. lia.
Qed.

Ltac ww_unroles := unfold RoleProd, RoleCons0, RoleCons1 in *.

(** *** Phase facts from the protocol invariant *)

Lemma ww_prod_cur_phase : forall R total pg p_pc g c0 c1 st,
  R >= 1 -> ww_comps R total pg p_pc g c0 c1 st ->
  pg < total -> 1 <= p_pc ->
  exists fm, es_mbars st (pg mod R) = Some fm /\ mb_phase fm = pg / R.
Proof.
  intros R total pg p_pc g c0 c1 st HR Hc Hpg Hp.
  destruct Hc as (_ & _ & _ & _ & Hraw & _).
  pose proof (Nat.mod_upper_bound pg R ltac:(lia)) as Hs.
  destruct (ww_raw_facts _ _ _ _ _ _ _ _ _ (Hraw _ Hs))
    as (fm & em & Hf & _ & _ & _ & _ & _ & _ & Hdisj).
  exists fm. split; [exact Hf|].
  assert (Hps : prod_started_cycles R total pg p_pc (pg mod R) = S (pg / R)).
  { unfold prod_started_cycles. rewrite ring_slot_phase_current by lia.
    rewrite (proj2 (Nat.ltb_lt _ _) Hpg), Nat.eqb_refl, (proj2 (Nat.leb_le _ _) Hp). simpl. lia. }
  destruct Hdisj as [(_ & _ & Hn & _) | (ph & Hps' & Hph & _)].
  - exfalso. apply Hn. auto.
  - lia.
Qed.

Lemma ww_cons_phase : forall R total pg p_pc g c0 c1 st,
  R >= 1 -> ww_comps R total pg p_pc g c0 c1 st ->
  g < total -> (1 <= c0 <= 5) \/ (1 <= c1 <= 4) ->
  exists fm, es_mbars st (g mod R) = Some fm /\ mb_phase fm = S (g / R).
Proof.
  intros R total pg p_pc g c0 c1 st HR Hc Hg Hcc.
  destruct Hc as (_ & _ & _ & _ & Hraw & _).
  pose proof (Nat.mod_upper_bound g R ltac:(lia)) as Hs.
  destruct (ww_raw_facts _ _ _ _ _ _ _ _ _ (Hraw _ Hs))
    as (fm & em & Hf & _ & _ & H15 & H16 & H17 & H18 & _).
  exists fm. split; [exact Hf|].
  unfold cons0_arrived_cycles, cons1_arrived_cycles in H18.
  rewrite !ring_slot_phase_current in H18 by lia.
  rewrite (proj2 (Nat.ltb_lt _ _) Hg), Nat.eqb_refl in H18. cbn [andb] in H18.
  destruct (Nat.leb_spec 7 c0), (Nat.leb_spec 6 c1); destruct Hcc as [Hcc | Hcc];
    [ lia | lia | lia | | lia | | lia | lia ];
    first [ pose proof (H15 Hg eq_refl ltac:(lia)) | pose proof (H16 Hg eq_refl ltac:(lia)) ]; lia.
Qed.

Lemma ww_raw_read : forall R total cs pg p_pc g c0 c1 dst k,
  R >= 1 -> ww_comps R total pg p_pc g c0 c1 (ds_epoch dst) -> ww_landed_facts R cs dst ->
  g < total -> (1 <= c0 <= 5) \/ (1 <= c1 <= 4) -> k < 3 ->
  ds_mem dst (k * R + g mod R) = Some (ww_rawv cs k g).
Proof.
  intros R total cs pg p_pc g c0 c1 dst k HR Hc Hl Hg Hcc Hk.
  destruct (ww_cons_phase _ _ _ _ _ _ _ _ HR Hc Hg Hcc) as (fm & Hf & Hph).
  rewrite (Hl _ _ _ _ (Nat.mod_upper_bound g R ltac:(lia)) Hk Hf Hph).
  rewrite ww_div_mod_eq by lia. reflexivity.
Qed.

Lemma ww_phase_slots_bound : forall R total pg p_pc g c0 c1 st m mb x,
  R >= 1 -> ww_comps R total pg p_pc g c0 c1 st ->
  es_mbars st m = Some mb -> In x (mb_phase_slots mb) -> x < 3 * R.
Proof.
  intros R total pg p_pc g c0 c1 st m mb x HR Hc Hm Hx.
  destruct Hc as (_ & _ & _ & Hhi & Hraw & _).
  destruct (Nat.lt_ge_cases m R) as [HmR | HmR].
  - destruct (ww_raw_facts _ _ _ _ _ _ _ _ _ (Hraw _ HmR))
      as (fm & em & Hf & _ & _ & _ & _ & _ & _ & Hdisj).
    rewrite Hm in Hf. injection Hf as <-.
    destruct Hdisj as [(_ & Hsl & _) | (ph & _ & _ & _ & Hb & _)];
      [rewrite Hsl in Hx; inversion Hx | exact (Hb x Hx)].
  - destruct (Nat.lt_ge_cases m (2 * R)) as [Hm2 | Hm2]; [| rewrite (Hhi m Hm2) in Hm; discriminate].
    destruct (ww_raw_facts _ _ _ _ _ _ _ _ _ (Hraw (m - R) ltac:(lia)))
      as (fm & em & _ & He & Hsl & _).
    replace (R + (m - R)) with m in He by lia. rewrite Hm in He. injection He as <-.
    rewrite Hsl in Hx. inversion Hx.
Qed.

Lemma ww_no_land_high : forall R total pg p_pc g c0 c1 st st' x,
  R >= 1 -> ww_comps R total pg p_pc g c0 c1 st -> 3 * R <= x ->
  tma_lands st st' x = None.
Proof.
  intros R total pg p_pc g c0 c1 st st' x HR Hc Hx.
  unfold tma_lands. destruct (sl_owner (es_slots st x)); try reflexivity.
  unfold tma_slot_completes.
  destruct (es_mbars st m) as [mb|] eqn:Em; [|reflexivity].
  destruct (es_mbars st' m); [|reflexivity].
  destruct (nat_in_list x (mb_phase_slots mb)) eqn:Ein.
  - apply nat_in_list_true_iff in Ein.
    pose proof (ww_phase_slots_bound _ _ _ _ _ _ _ _ _ _ _ HR Hc Em Ein). lia.
  - rewrite andb_false_r. reflexivity.
Qed.

Lemma ww_op_mem : forall R total pg p_pc g c0 c1 (dst : data_state ww_stage_value) da st' x,
  R >= 1 -> ww_comps R total pg p_pc g c0 c1 (ds_epoch dst) -> 3 * R <= x ->
  ds_mem (data_effect dst da st') x =
  match da with
  | DWrite r s f => if Nat.eqb x s then Some (f (ds_loc dst r)) else ds_mem dst x
  | DAct (ActCpAsyncWait r keep) =>
      if cp_slot_retires (ds_epoch dst) r keep x then ds_cp dst r x else ds_mem dst x
  | _ => ds_mem dst x
  end.
Proof.
  intros. rewrite data_effect_mem. erewrite ww_no_land_high by eassumption. reflexivity.
Qed.

(** *** TMA-landing readiness *)

Definition ww_adv_land (R : nat) (st st' : epoch_state) : Prop :=
  forall s mb mb', s < R ->
    es_mbars st s = Some mb -> es_mbars st' s = Some mb' ->
    mb_phase mb' = S (mb_phase mb) ->
    forall k, k < 3 ->
      sl_owner (es_slots st (k * R + s)) = OwnerTma s (mb_phase mb) /\
      In (k * R + s) (mb_phase_slots mb).

Lemma ww_active_all : forall R total pg p_pc s k,
  ~ (pg < total /\ s = pg mod R /\ 1 <= p_pc) ->
  slot_is_raw_tma_active R total pg p_pc s k = true.
Proof.
  intros R total pg p_pc s k Hn. unfold slot_is_raw_tma_active.
  destruct ((pg <? total) && (s =? pg mod R)) eqn:E; [|reflexivity].
  apply andb_true_iff in E as [E1 E2]. apply Nat.ltb_lt in E1. apply Nat.eqb_eq in E2.
  destruct p_pc; [reflexivity|]. exfalso. apply Hn. split_and; [exact E1 | exact E2 | lia].
Qed.

(** When the producer counters do not move, a phase completion of a
    [full_mbar] lands all three raw slots. *)
Lemma ww_adv_land_same_prod : forall R total pg p_pc g c0 c1 g' c0' c1' st st',
  R >= 1 ->
  ww_comps R total pg p_pc g c0 c1 st -> ww_comps R total pg p_pc g' c0' c1' st' ->
  ww_adv_land R st st'.
Proof.
  intros R total pg p_pc g c0 c1 g' c0' c1' st st' HR Hc Hc' s mb mb' Hs Hm Hm' Hadv k Hk.
  destruct Hc as (_ & _ & _ & _ & Hraw & _). destruct Hc' as (_ & _ & _ & _ & Hraw' & _).
  destruct (ww_raw_facts _ _ _ _ _ _ _ _ _ (Hraw _ Hs))
    as (fm & em & Hf & _ & _ & _ & _ & H17 & _ & Hdisj).
  destruct (ww_raw_facts _ _ _ _ _ _ _ _ _ (Hraw' _ Hs))
    as (fm' & em' & Hf' & _ & _ & _ & _ & H17' & _ & Hdisj').
  rewrite Hm in Hf. injection Hf as <-. rewrite Hm' in Hf'. injection Hf' as <-.
  destruct Hdisj as [(Hph & _) | (ph & Hps & Hph & Hin & _ & Hown)]; [lia|].
  destruct Hdisj' as [(Hph' & _ & Hncur & _) | (ph' & Hps' & Hph' & _)]; [|lia].
  subst ph. split.
  - apply Hown; [exact Hk | apply ww_active_all; exact Hncur].
  - apply Hin; [intros (? & ? & ?); apply Hncur; split_and; auto; lia | exact Hk |
                apply ww_active_all; exact Hncur].
Qed.

(** *** Generic preservation of the TMA and landing facts *)

Lemma ww_tma_facts_frame : forall R cs (dst : data_state ww_stage_value) da st',
  ww_tma_facts R cs dst ->
  epoch_step_outcome (ds_epoch dst) (erase_da da) = StepOk st' ->
  (forall r m sl, erase_da da <> ActMbarTmaIssue r m sl) ->
  ww_tma_facts R cs (data_effect dst da st').
Proof.
  intros R cs dst da st' Ht Hst Hni s k m p Hs Hk Hown.
  rewrite data_effect_epoch in Hown.
  destruct (epoch_step_owner_tma_origin _ _ _ _ _ _ Hst Hown)
    as [Hold | (r & sl & mb & Ha & _)]; [| exfalso; exact (Hni _ _ _ Ha)].
  destruct (Ht s k m p Hs Hk Hold) as [-> Hv]. split; [reflexivity|].
  rewrite data_effect_tma_frame; [exact Hv | exact Hst | rewrite Hold; discriminate].
Qed.

Lemma ww_landed_step : forall R total pg p_pc g c0 c1 cs (dst : data_state ww_stage_value) da st',
  R >= 1 ->
  ww_comps R total pg p_pc g c0 c1 (ds_epoch dst) ->
  ww_tma_facts R cs dst -> ww_landed_facts R cs dst ->
  epoch_step_outcome (ds_epoch dst) (erase_da da) = StepOk st' ->
  (forall x, x < 3 * R -> da_writes_mem (ds_epoch dst) da x = false) ->
  ww_adv_land R (ds_epoch dst) st' ->
  ww_landed_facts R cs (data_effect dst da st').
Proof.
  intros R total pg p_pc g c0 c1 cs dst da st' HR Hc Ht Hl Hst Hnw Hadv s k mb' ph Hs Hk Hm' Hph.
  rewrite data_effect_epoch in Hm'.
  pose proof Hc as Hc0. destruct Hc0 as (_ & _ & _ & _ & Hraw & _).
  destruct (ww_raw_facts _ _ _ _ _ _ _ _ _ (Hraw _ Hs)) as (mb & em & Hm & _).
  destruct (epoch_step_mbar_phase _ _ _ _ _ Hst Hm) as (mb'' & Hm'' & Hph'').
  rewrite Hm' in Hm''. injection Hm'' as <-.
  pose proof (ww_raw_slot_lt R k s Hs Hk) as Hx.
  destruct Hph'' as [Hsame | [Hsucc _]].
  - rewrite data_effect_mem_frame; [| | exact (Hnw _ Hx)].
    + apply (Hl s k mb ph Hs Hk Hm). lia.
    + destruct (tma_lands (ds_epoch dst) st' (k * R + s)) as [[m p]|] eqn:El; [|reflexivity].
      exfalso. destruct (tma_lands_some _ _ _ _ _ El) as [Ho Hcm].
      destruct (Ht s k m p Hs Hk Ho) as [-> _].
      destruct (tma_slot_completes_implies_phase _ _ _ _ _ _ Ho Hcm)
        as [_ (mb0 & mb0' & H0 & H0' & Hp0 & Hlt0)].
      rewrite Hm in H0. injection H0 as <-. rewrite Hm' in H0'. injection H0' as <-. lia.
  - assert (ph = mb_phase mb) by lia. subst ph.
    destruct (Hadv s mb mb' Hs Hm Hm' Hsucc k Hk) as [Ho Hin].
    rewrite (data_effect_tma_lands _ dst da st' (k * R + s) s (mb_phase mb)).
    + destruct (Ht s k s (mb_phase mb) Hs Hk Ho) as [_ Hv]. exact Hv.
    + apply tma_lands_of_owner; [exact Ho|].
      unfold tma_slot_completes. rewrite Hm, Hm', Ho, Hsucc, !Nat.eqb_refl.
      apply nat_in_list_true_iff in Hin. rewrite Hin, (proj2 (Nat.ltb_lt _ _) (Nat.lt_succ_diag_r _)).
      reflexivity.
Qed.

Lemma ww_loc_frame : forall R total cs g c0 c1 (dst : data_state ww_stage_value) da st',
  (forall r x, da_reads da r x = false) ->
  ww_loc_facts R total cs g c0 c1 dst -> ww_loc_facts R total cs g c0 c1 (data_effect dst da st').
Proof.
  intros R total cs g c0 c1 dst da st' Hr Hloc Hg.
  rewrite !data_effect_loc, !Hr. exact (Hloc Hg).
Qed.

Lemma ww_op_frame : forall R total pg p_pc g c0 c1 cs (dst : data_state ww_stage_value) da st',
  R >= 1 -> ww_comps R total pg p_pc g c0 c1 (ds_epoch dst) ->
  (forall x, 3 * R <= x -> da_writes_mem (ds_epoch dst) da x = false) ->
  ww_op_facts R total cs g c0 c1 dst -> ww_op_facts R total cs g c0 c1 (data_effect dst da st').
Proof.
  intros R total pg p_pc g c0 c1 cs dst da st' HR Hc Hnw Hop Hg.
  rewrite !data_effect_mem_frame;
    [ exact (Hop Hg) | | | | | | ];
    first [ apply Hnw; lia | eapply ww_no_land_high; [exact HR | exact Hc | lia] ].
Qed.

(** *** Producer step *)

Lemma ww_tma_facts_issue : forall R total pg p_pc g c0 c1 cs (dst : data_state ww_stage_value) j st',
  R >= 1 -> ww_comps R total pg p_pc g c0 c1 (ds_epoch dst) -> pg < total -> 1 <= p_pc -> j < 3 ->
  ww_tma_facts R cs dst ->
  epoch_step_outcome (ds_epoch dst) (ActMbarTmaIssue RoleProd (pg mod R) [j * R + pg mod R]) = StepOk st' ->
  ww_tma_facts R cs
    (data_effect dst (DTmaIssue RoleProd (pg mod R) [(j * R + pg mod R, ww_rawv cs j pg)]) st').
Proof.
  intros R total pg p_pc g c0 c1 cs dst j st' HR Hc Hpg Hp Hj Ht Hst s k m p Hs Hk Hown.
  rewrite data_effect_epoch in Hown.
  destruct (epoch_step_owner_tma_origin _ _ _ _ _ _ Hst Hown)
    as [Hold | (r & sl & mb & Ha & Hin & Hmb & Hpm)].
  - destruct (Ht s k m p Hs Hk Hold) as [-> Hv]. split; [reflexivity|].
    rewrite data_effect_tma_frame; [exact Hv | exact Hst | rewrite Hold; discriminate].
  - injection Ha as Hr Hm Hsl. subst m sl.
    destruct Hin as [Hx | []].
    pose proof (Nat.mod_upper_bound pg R ltac:(lia)) as Hlt.
    destruct (ww_raw_slot_inj R j (pg mod R) k s Hx Hlt Hs Hj Hk) as [<- <-].
    split; [reflexivity|].
    destruct (ww_prod_cur_phase _ _ _ _ _ _ _ _ HR Hc Hpg Hp) as (fm & Hf & Hfp).
    rewrite Hmb in Hf. injection Hf as <-. subst p.
    assert (Hpo : mbar_phase_of (ds_epoch dst) (pg mod R) = mb_phase mb)
      by (unfold mbar_phase_of; rewrite Hmb; reflexivity).
    rewrite data_effect_tma, Hpo, !Nat.eqb_refl. cbn [andb slot_assoc]. rewrite Nat.eqb_refl.
    rewrite Hfp, ww_div_mod_eq by lia. reflexivity.
Qed.

Lemma ww_prod_step_data : forall R total cs pg p_pc g c0 c1 (dst : data_state ww_stage_value) da rest st',
  R >= 2 ->
  ww_ok total pg p_pc g c0 c1 -> ww_comps R total pg p_pc g c0 c1 (ds_epoch dst) ->
  ww_tma_facts R cs dst -> ww_landed_facts R cs dst ->
  ww_loc_facts R total cs g c0 c1 dst -> ww_op_facts R total cs g c0 c1 dst ->
  ww_prod_dtail R total cs pg p_pc = da :: rest ->
  epoch_step_outcome (ds_epoch dst) (erase_da da) = StepOk st' ->
  ww_data_inv R total cs (data_effect dst da st')
    [ (RoleProd, rest);
      (RoleCons0, ww_cons0_dtail R total cs g c0);
      (RoleCons1, ww_cons1_dtail R total cs g c1) ].
Proof.
  intros R total cs pg p_pc g c0 c1 dst da rest st' HR Hok Hc Ht Hl Hloc Hop Hd Hst.
  assert (HR1 : R >= 1) by lia.
  pose proof Hok as Hok0. destruct Hok0 as (Hpg & Hgt & Hplt & Hpeq & Hglt & Hgeq).
  destruct (ww_prod_dtail_cons _ _ _ _ _ _ _ Hd Hplt) as (Hlt & Hnth & Hrest).
  pose proof (Hplt Hlt) as Hp5.
  assert (Htail : prod_tail R total pg p_pc = erase_da da :: map erase_da rest)
    by (rewrite <- (ww_erase_prod_dtail R total cs), Hd; reflexivity).
  pose proof Hc as Hc0. destruct Hc0 as (Hnr & Hns & Hth & Hhi & Hraw & Hopi & Hunf).
  destruct (wgmma_prod_step_ok R total pg p_pc g c0 c1 _ _ _ HR Hpg Hgt Hplt Hpeq Hglt Hgeq
              Hnr Hns Hth Hhi Hraw Hopi Hunf Htail) as [_ Hpres].
  specialize (Hpres st' Hst). rewrite Hrest, ww_erase_prod_dtail in Hpres.
  assert (Hw' : ww_weak_ok total (if p_pc =? 4 then S pg else pg) (if p_pc =? 4 then 0 else S p_pc) g c0 c1).
  { unfold ww_weak_ok. destruct (Nat.eqb_spec p_pc 4); lia. }
  destruct (ww_conc_inv_unpack _ _ _ _ _ _ _ _ Hpres Hw') as [Hok' Hc'].
  assert (Hrd : forall r x, da_reads da r x = false).
  { intros r x. destruct p_pc as [|[|[|[|[|]]]]]; try lia; simpl in Hnth; injection Hnth as <-; reflexivity. }
  assert (Hnw : forall x, da_writes_mem (ds_epoch dst) da x = false).
  { intros x. destruct p_pc as [|[|[|[|[|]]]]]; try lia; simpl in Hnth; injection Hnth as <-; reflexivity. }
  assert (Hadv : ww_adv_land R (ds_epoch dst) st').
  { intros s mb mb' Hs Hm Hm' Hph k Hk. exfalso.
    destruct (epoch_step_mbar_phase _ _ _ _ _ Hst Hm) as (mb'' & Hm'' & Hph'').
    rewrite Hm' in Hm''. injection Hm'' as <-.
    destruct Hph'' as [Hsame | [_ Hcompl]]; [lia|].
    destruct p_pc as [|[|[|[|[|]]]]]; try lia; simpl in Hnth; injection Hnth as <-;
      simpl in Hcompl; try exact Hcompl.
    subst s. cbn [Nat.eqb] in Hc'.
    destruct (ww_prod_cur_phase _ _ _ _ _ _ _ _ HR1 Hc Hlt (le_n 1)) as (fm & Hf & Hfp).
    destruct (ww_prod_cur_phase _ _ _ _ _ _ _ _ HR1 Hc' Hlt ltac:(lia)) as (fm' & Hf' & Hfp').
    rewrite Hm in Hf. injection Hf as <-. rewrite Hm' in Hf'. injection Hf' as <-. lia. }
  exists (if p_pc =? 4 then S pg else pg), (if p_pc =? 4 then 0 else S p_pc), g, c0, c1.
  split; [exact Hok'|]. split; [rewrite Hrest; reflexivity|]. split; [exact Hc'|].
  split; [| split; [| split]].
  - destruct p_pc as [|[|[|[|[|]]]]]; try lia; simpl in Hnth; injection Hnth as <-;
      try (apply ww_tma_facts_frame; [exact Ht | exact Hst | discriminate]).
    + exact (ww_tma_facts_issue R total pg 2 g c0 c1 cs dst 0 st' HR1 Hc Hlt ltac:(lia) ltac:(lia) Ht Hst).
    + replace (R + pg mod R) with (1 * R + pg mod R) in Hst |- * by lia.
      exact (ww_tma_facts_issue R total pg 3 g c0 c1 cs dst 1 st' HR1 Hc Hlt ltac:(lia) ltac:(lia) Ht Hst).
    + exact (ww_tma_facts_issue R total pg 4 g c0 c1 cs dst 2 st' HR1 Hc Hlt ltac:(lia) ltac:(lia) Ht Hst).
  - eapply ww_landed_step; [exact HR1 | exact Hc | exact Ht | exact Hl | exact Hst | intros; apply Hnw | exact Hadv].
  - apply ww_loc_frame; assumption.
  - eapply ww_op_frame; [exact HR1 | exact Hc | intros; apply Hnw | exact Hop].
Qed.

(** *** Environment TMA completion step *)

Lemma ww_env_step_data : forall R total cs pg p_pc g c0 c1 (dst : data_state ww_stage_value) m mb st',
  R >= 2 ->
  ww_ok total pg p_pc g c0 c1 -> ww_comps R total pg p_pc g c0 c1 (ds_epoch dst) ->
  ww_tma_facts R cs dst -> ww_landed_facts R cs dst ->
  ww_loc_facts R total cs g c0 c1 dst -> ww_op_facts R total cs g c0 c1 dst ->
  es_mbars (ds_epoch dst) m = Some mb -> mb_completed_tmas mb < mb_issued_tmas mb ->
  epoch_step_outcome (ds_epoch dst) (ActMbarTmaComplete m) = StepOk st' ->
  ww_data_inv R total cs (data_effect dst (DAct (ActMbarTmaComplete m)) st')
    (ww_data_tails R total cs pg p_pc g c0 c1).
Proof.
  intros R total cs pg p_pc g c0 c1 dst m mb st' HR Hok Hc Ht Hl Hloc Hop Hmb Hlt Hst.
  assert (HR1 : R >= 1) by lia.
  pose proof Hok as Hok0. destruct Hok0 as (Hpg & Hgt & Hplt & Hpeq & Hglt & Hgeq).
  pose proof Hc as Hc0. destruct Hc0 as (Hnr & Hns & Hth & Hhi & Hraw & Hopi & Hunf).
  destruct (wgmma_env_tma_step_ok R total pg p_pc g c0 c1 _ m mb HR Hpg Hgt Hplt Hpeq Hglt Hgeq
              Hnr Hns Hth Hhi Hraw Hopi Hunf Hmb Hlt) as [_ Hpres].
  destruct (ww_conc_inv_unpack _ _ _ _ _ _ _ _ (Hpres st' Hst) (ww_ok_weak _ _ _ _ _ _ Hok))
    as [_ Hc'].
  exists pg, p_pc, g, c0, c1.
  split; [exact Hok|]. split; [reflexivity|]. split; [exact Hc'|].
  split; [| split; [| split]].
  - apply ww_tma_facts_frame; [exact Ht | exact Hst | discriminate].
  - eapply ww_landed_step; [exact HR1 | exact Hc | exact Ht | exact Hl | exact Hst | reflexivity |].
    exact (ww_adv_land_same_prod _ _ _ _ _ _ _ _ _ _ _ _ HR1 Hc Hc').
  - apply ww_loc_frame; [reflexivity | exact Hloc].
  - eapply ww_op_frame; [exact HR1 | exact Hc | reflexivity | exact Hop].
Qed.

(** *** Consumer steps *)

Lemma ww_cons0_chunk_props : forall R cs g da,
  In da (ww_cons0_chunk_dacts R cs g) ->
  (forall r m sl, erase_da da <> ActMbarTmaIssue r m sl) /\
  (forall st x, x < 3 * R -> da_writes_mem st da x = false) /\
  (forall x, da_reads da RoleCons1 x = false).
Proof.
  intros R cs g da H. unfold ww_cons0_chunk_dacts in H.
  repeat (destruct H as [<- | H];
          [split_and; [intros; discriminate | intros st x Hx; simpl; try reflexivity;
                       apply Nat.eqb_neq; lia | intros x; reflexivity] |]).
  destruct H.
Qed.

Lemma ww_cons1_chunk_props : forall R cs g da,
  In da (ww_cons1_chunk_dacts R cs g) ->
  (forall r m sl, erase_da da <> ActMbarTmaIssue r m sl) /\
  (forall st x, x < 3 * R -> da_writes_mem st da x = false) /\
  (forall x, da_reads da RoleCons0 x = false).
Proof.
  intros R cs g da H. unfold ww_cons1_chunk_dacts in H.
  repeat (destruct H as [<- | H];
          [split_and; [intros; discriminate | intros st x Hx; simpl; try reflexivity;
                       apply Nat.eqb_neq; lia | intros x; reflexivity] |]).
  destruct H.
Qed.

Lemma ww_cons0_frame : forall R total pg p_pc g c0 c1 cs (dst : data_state ww_stage_value) da st',
  R >= 1 -> ww_comps R total pg p_pc g c0 c1 (ds_epoch dst) -> (c0 = 0 \/ 5 <= c0) ->
  (forall x, da_reads da RoleCons1 x = false) ->
  (forall x, da_writes_mem (ds_epoch dst) da x = false) ->
  ww_loc_facts R total cs g c0 c1 dst -> ww_op_facts R total cs g c0 c1 dst ->
  ww_loc_facts R total cs g (S c0) c1 (data_effect dst da st') /\
  ww_op_facts R total cs g (S c0) c1 (data_effect dst da st').
Proof.
  intros R total pg p_pc g c0 c1 cs dst da st' HR Hc Hc0 Hr Hw Hloc Hop. split.
  - intros Hg. destruct (Hloc Hg) as (_ & _ & L1).
    split_and; [intros; lia | intros; lia | intros Hc1; rewrite data_effect_loc, Hr; exact (L1 Hc1)].
  - intros Hg. destruct (Hop Hg) as (O0 & O2 & O1).
    split_and; intros Hx; (rewrite data_effect_mem_frame;
      [ | eapply ww_no_land_high; [exact HR | exact Hc | lia] | apply Hw ]);
      [apply O0 | apply O2 | apply O1]; lia.
Qed.

Lemma ww_cons1_frame : forall R total pg p_pc g c0 c1 cs (dst : data_state ww_stage_value) da st',
  R >= 1 -> ww_comps R total pg p_pc g c0 c1 (ds_epoch dst) -> (c1 = 0 \/ 4 <= c1) ->
  (forall x, da_reads da RoleCons0 x = false) ->
  (forall x, da_writes_mem (ds_epoch dst) da x = false) ->
  ww_loc_facts R total cs g c0 c1 dst -> ww_op_facts R total cs g c0 c1 dst ->
  ww_loc_facts R total cs g c0 (S c1) (data_effect dst da st') /\
  ww_op_facts R total cs g c0 (S c1) (data_effect dst da st').
Proof.
  intros R total pg p_pc g c0 c1 cs dst da st' HR Hc Hc1 Hr Hw Hloc Hop. split.
  - intros Hg. destruct (Hloc Hg) as (L0 & L2 & _).
    split_and; [intros H; rewrite data_effect_loc, Hr; exact (L0 H)
               | intros H; rewrite data_effect_loc, Hr; exact (L2 H) | intros; lia].
  - intros Hg. destruct (Hop Hg) as (O0 & O2 & O1).
    split_and; intros Hx; (rewrite data_effect_mem_frame;
      [ | eapply ww_no_land_high; [exact HR | exact Hc | lia] | apply Hw ]);
      [apply O0 | apply O2 | apply O1]; lia.
Qed.

Ltac ww_role_eqb :=
  repeat match goal with
  | |- context [Nat.eqb RoleCons1 RoleCons0] => change (Nat.eqb RoleCons1 RoleCons0) with false
  | |- context [Nat.eqb RoleCons0 RoleCons1] => change (Nat.eqb RoleCons0 RoleCons1) with false
  end; rewrite ?Nat.eqb_refl; cbn [andb].

Lemma ww_some_inj : forall (A : Type) (x y : A), Some x = Some y -> y = x.
Proof. intros A x y H. injection H as H. symmetry; exact H. Qed.

Ltac ww_some H := apply ww_some_inj in H; match type of H with ?a = _ => subst a end.

Ltac ww_nth H :=
  cbn [nth_error ww_cons0_chunk_dacts ww_cons1_chunk_dacts ww_cons0_drain_dacts ww_cons1_drain_dacts] in H.

Ltac ww_neqb :=
  repeat match goal with
  | |- context [Nat.eqb ?a ?b] => destruct (Nat.eqb_spec a b); [lia|]
  end; cbn [andb].

Lemma ww_cons0_step_data : forall R total cs pg p_pc g c0 c1 (dst : data_state ww_stage_value) da rest st',
  R >= 2 ->
  ww_ok total pg p_pc g c0 c1 -> ww_comps R total pg p_pc g c0 c1 (ds_epoch dst) ->
  ww_tma_facts R cs dst -> ww_landed_facts R cs dst ->
  ww_loc_facts R total cs g c0 c1 dst -> ww_op_facts R total cs g c0 c1 dst ->
  ww_cons0_dtail R total cs g c0 = da :: rest ->
  is_local_action (erase_da da) = true ->
  epoch_step_outcome (ds_epoch dst) (erase_da da) = StepOk st' ->
  ww_data_inv R total cs (data_effect dst da st')
    [ (RoleProd, ww_prod_dtail R total cs pg p_pc);
      (RoleCons0, rest);
      (RoleCons1, ww_cons1_dtail R total cs g c1) ].
Proof.
  intros R total cs pg p_pc g c0 c1 dst da rest st' HR Hok Hc Ht Hl Hloc Hop Hd Hla Hst.
  assert (HR1 : R >= 1) by lia.
  pose proof Hok as Hok0. destruct Hok0 as (Hpg & Hgt & Hplt & Hpeq & Hglt & Hgeq).
  pose proof Hc as Hc0. destruct Hc0 as (Hnr & Hns & Hth & Hhi & Hraw & Hopi & Hunf).
  assert (Htail : cons0_tail R total g c0 = erase_da da :: map erase_da rest)
    by (rewrite <- (ww_erase_cons0_dtail R total cs), Hd; reflexivity).
  destruct (wgmma_cons0_step_ok R total pg p_pc g c0 c1 _ _ _ HR Hpg Hgt Hplt Hpeq Hglt Hgeq
              Hnr Hns Hth Hhi Hraw Hopi Hunf Htail Hla) as [_ Hpres].
  specialize (Hpres st' Hst).
  assert (Hb12 : g < total -> c0 <= 12) by (intros X; specialize (Hglt X); lia).
  destruct (ww_cons0_dtail_cons _ _ _ _ _ _ _ Hd Hb12) as [(Hlt & Hnth & Hrest) | (Hge & Hnth & Hrest)].
  - assert (Hn12 : c0 <> 12 /\ c0 <> 7).
    { split; intros ->; ww_nth Hnth; ww_some Hnth; discriminate Hla. }
    rewrite (proj2 (Nat.eqb_neq _ _) (proj1 Hn12)) in Hrest.
    rewrite Hrest, ww_erase_cons0_dtail in Hpres.
    assert (Hw' : ww_weak_ok total pg p_pc g (S c0) c1)
      by (unfold ww_weak_ok; specialize (Hglt Hlt); lia).
    destruct (ww_conc_inv_unpack _ _ _ _ _ _ _ _ Hpres Hw') as [Hok' Hc'].
    destruct (ww_cons0_chunk_props R cs g da (nth_error_In _ _ Hnth)) as (Hni & Hnraw & Hr1).
    exists pg, p_pc, g, (S c0), c1.
    split; [exact Hok'|]. split; [rewrite Hrest; reflexivity|]. split; [exact Hc'|].
    split; [apply ww_tma_facts_frame; assumption|]. split.
    { eapply ww_landed_step; [exact HR1 | exact Hc | exact Ht | exact Hl | exact Hst
                             | intros; apply Hnraw; assumption |].
      exact (ww_adv_land_same_prod _ _ _ _ _ _ _ _ _ _ _ _ HR1 Hc Hc'). }
    pose proof (Nat.mod_upper_bound g R ltac:(lia)) as HsR.
    pose proof (Nat.mod_upper_bound g 2 ltac:(lia)) as Hp2.
    destruct c0 as [|[|[|[|[|c0]]]]].
    + ww_nth Hnth; ww_some Hnth.
      apply (ww_cons0_frame R total pg p_pc g 0 c1); auto.
    + ww_nth Hnth; ww_some Hnth. split.
      * intros Hg. destruct (Hloc Hg) as (_ & _ & L1). split_and.
        -- intros _. rewrite data_effect_read_records.
           refine (ww_raw_read R total cs pg p_pc g 1 c1 dst 0 HR1 Hc Hl Hg _ _); lia.
        -- intros; lia.
        -- intros Hc1. rewrite data_effect_loc. cbn [da_reads]. ww_role_eqb. exact (L1 Hc1).
      * intros Hg. destruct (Hop Hg) as (_ & _ & O1).
        split_and; [intros; lia | intros; lia |].
        intros Hc1. rewrite data_effect_mem_frame;
          [exact (O1 Hc1) | eapply ww_no_land_high; [exact HR1 | exact Hc | lia] | reflexivity].
    + ww_nth Hnth; ww_some Hnth. split.
      * intros Hg. destruct (Hloc Hg) as (L0 & _ & L1). split_and.
        -- intros _. rewrite data_effect_loc. cbn [da_reads]. ww_role_eqb.
           ww_neqb.
           exact (L0 (or_introl eq_refl)).
        -- intros _. rewrite data_effect_read_records.
           refine (ww_raw_read R total cs pg p_pc g 2 c1 dst 2 HR1 Hc Hl Hg _ _); lia.
        -- intros Hc1. rewrite data_effect_loc. cbn [da_reads]. ww_role_eqb. exact (L1 Hc1).
      * intros Hg. destruct (Hop Hg) as (_ & _ & O1).
        split_and; [intros; lia | intros; lia |].
        intros Hc1. rewrite data_effect_mem_frame;
          [exact (O1 Hc1) | eapply ww_no_land_high; [exact HR1 | exact Hc | lia] | reflexivity].
    + ww_nth Hnth; ww_some Hnth. split.
      * intros Hg. destruct (Hloc Hg) as (L0 & L2 & L1). split_and.
        -- intros; lia.
        -- intros _. rewrite data_effect_loc. cbn [da_reads]. exact (L2 (or_introl eq_refl)).
        -- intros Hc1. rewrite data_effect_loc. cbn [da_reads]. exact (L1 Hc1).
      * intros Hg. destruct (Hloc Hg) as (L0 & _ & _). destruct (Hop Hg) as (_ & _ & O1).
        split_and.
        -- intros _. erewrite ww_op_mem by (eassumption || lia).
           rewrite Nat.eqb_refl. unfold ww_stage_fn. rewrite (L0 (or_intror eq_refl)). reflexivity.
        -- intros; lia.
        -- intros Hc1. erewrite ww_op_mem by (eassumption || lia).
           ww_neqb. exact (O1 Hc1).
    + ww_nth Hnth; ww_some Hnth. split.
      * intros Hg. destruct (Hloc Hg) as (_ & _ & L1). split_and.
        -- intros; lia.
        -- intros; lia.
        -- intros Hc1. rewrite data_effect_loc. cbn [da_reads]. exact (L1 Hc1).
      * intros Hg. destruct (Hloc Hg) as (_ & L2 & _). destruct (Hop Hg) as (O0 & _ & O1).
        split_and.
        -- intros _. erewrite ww_op_mem by (eassumption || lia).
           ww_neqb. exact (O0 (le_n 4)).
        -- intros _. erewrite ww_op_mem by (eassumption || lia).
           rewrite Nat.eqb_refl. unfold ww_stage_fn. rewrite (L2 (or_intror eq_refl)). reflexivity.
        -- intros Hc1. erewrite ww_op_mem by (eassumption || lia).
           ww_neqb. exact (O1 Hc1).
    + assert (Hnw : forall x, da_writes_mem (ds_epoch dst) da x = false).
      { intros x. clear -Hnth.
        do 8 (destruct c0 as [|c0]; [ww_nth Hnth; ww_some Hnth; reflexivity|]).
        ww_nth Hnth. destruct c0; discriminate. }
      apply (ww_cons0_frame R total pg p_pc g (5 + c0) c1); auto. right; lia.
  - assert (Hg : g = total) by lia. subst g.
    assert (Hc00 : c0 = 0).
    { destruct c0 as [|[|c0]]; [reflexivity | | ]; ww_nth Hnth;
        [ww_some Hnth; discriminate Hla | destruct c0; discriminate]. }
    subst c0. ww_nth Hnth. ww_some Hnth.
    rewrite Hrest, ww_erase_cons0_dtail in Hpres.
    assert (Hw' : ww_weak_ok total pg p_pc total 1 c1)
      by (unfold ww_weak_ok; specialize (Hgeq eq_refl); lia).
    destruct (ww_conc_inv_unpack _ _ _ _ _ _ _ _ Hpres Hw') as [Hok' Hc'].
    exists pg, p_pc, total, 1, c1.
    split; [exact Hok'|]. split; [rewrite Hrest; reflexivity|]. split; [exact Hc'|].
    split; [apply ww_tma_facts_frame; [exact Ht | exact Hst | discriminate]|]. split.
    { eapply ww_landed_step; [exact HR1 | exact Hc | exact Ht | exact Hl | exact Hst | reflexivity |].
      exact (ww_adv_land_same_prod _ _ _ _ _ _ _ _ _ _ _ _ HR1 Hc Hc'). }
    split; intros Hg; lia.
Qed.

Lemma ww_cons1_step_data : forall R total cs pg p_pc g c0 c1 (dst : data_state ww_stage_value) da rest st',
  R >= 2 ->
  ww_ok total pg p_pc g c0 c1 -> ww_comps R total pg p_pc g c0 c1 (ds_epoch dst) ->
  ww_tma_facts R cs dst -> ww_landed_facts R cs dst ->
  ww_loc_facts R total cs g c0 c1 dst -> ww_op_facts R total cs g c0 c1 dst ->
  ww_cons1_dtail R total cs g c1 = da :: rest ->
  is_local_action (erase_da da) = true ->
  epoch_step_outcome (ds_epoch dst) (erase_da da) = StepOk st' ->
  ww_data_inv R total cs (data_effect dst da st')
    [ (RoleProd, ww_prod_dtail R total cs pg p_pc);
      (RoleCons0, ww_cons0_dtail R total cs g c0);
      (RoleCons1, rest) ].
Proof.
  intros R total cs pg p_pc g c0 c1 dst da rest st' HR Hok Hc Ht Hl Hloc Hop Hd Hla Hst.
  assert (HR1 : R >= 1) by lia.
  pose proof Hok as Hok0. destruct Hok0 as (Hpg & Hgt & Hplt & Hpeq & Hglt & Hgeq).
  pose proof Hc as Hc0. destruct Hc0 as (Hnr & Hns & Hth & Hhi & Hraw & Hopi & Hunf).
  assert (Htail : cons1_tail R total g c1 = erase_da da :: map erase_da rest)
    by (rewrite <- (ww_erase_cons1_dtail R total cs), Hd; reflexivity).
  destruct (wgmma_cons1_step_ok R total pg p_pc g c0 c1 _ _ _ HR Hpg Hgt Hplt Hpeq Hglt Hgeq
              Hnr Hns Hth Hhi Hraw Hopi Hunf Htail Hla) as [_ Hpres].
  specialize (Hpres st' Hst).
  assert (Hb11 : g < total -> c1 <= 11) by (intros X; specialize (Hglt X); lia).
  destruct (ww_cons1_dtail_cons _ _ _ _ _ _ _ Hd Hb11) as [(Hlt & Hnth & Hrest) | (Hge & Hnth & Hrest)].
  - assert (Hn11 : c1 <> 11 /\ c1 <> 6).
    { split; intros ->; ww_nth Hnth; ww_some Hnth; discriminate Hla. }
    rewrite (proj2 (Nat.eqb_neq _ _) (proj1 Hn11)) in Hrest.
    rewrite Hrest, ww_erase_cons1_dtail in Hpres.
    assert (Hw' : ww_weak_ok total pg p_pc g c0 (S c1))
      by (unfold ww_weak_ok; specialize (Hglt Hlt); lia).
    destruct (ww_conc_inv_unpack _ _ _ _ _ _ _ _ Hpres Hw') as [Hok' Hc'].
    destruct (ww_cons1_chunk_props R cs g da (nth_error_In _ _ Hnth)) as (Hni & Hnraw & Hr0).
    exists pg, p_pc, g, c0, (S c1).
    split; [exact Hok'|]. split; [rewrite Hrest; reflexivity|]. split; [exact Hc'|].
    split; [apply ww_tma_facts_frame; assumption|]. split.
    { eapply ww_landed_step; [exact HR1 | exact Hc | exact Ht | exact Hl | exact Hst
                             | intros; apply Hnraw; assumption |].
      exact (ww_adv_land_same_prod _ _ _ _ _ _ _ _ _ _ _ _ HR1 Hc Hc'). }
    pose proof (Nat.mod_upper_bound g R ltac:(lia)) as HsR.
    pose proof (Nat.mod_upper_bound g 2 ltac:(lia)) as Hp2.
    destruct c1 as [|[|[|[|c1]]]].
    + ww_nth Hnth; ww_some Hnth.
      apply (ww_cons1_frame R total pg p_pc g c0 0); auto.
    + ww_nth Hnth; ww_some Hnth. split.
      * intros Hg. destruct (Hloc Hg) as (L0 & L2 & _). split_and.
        -- intros H. rewrite data_effect_loc. cbn [da_reads]. ww_role_eqb. exact (L0 H).
        -- intros H. rewrite data_effect_loc. cbn [da_reads]. ww_role_eqb. exact (L2 H).
        -- intros _. rewrite data_effect_read_records.
           replace (R + g mod R) with (1 * R + g mod R) by lia.
           refine (ww_raw_read R total cs pg p_pc g c0 1 dst 1 HR1 Hc Hl Hg _ _); lia.
      * intros Hg. destruct (Hop Hg) as (O0 & O2 & _).
        split_and; [ | | intros; lia];
          intros Hc0'; rewrite data_effect_mem_frame;
          [ | eapply ww_no_land_high; [exact HR1 | exact Hc | lia] | reflexivity
          | | eapply ww_no_land_high; [exact HR1 | exact Hc | lia] | reflexivity ];
          [exact (O0 Hc0') | exact (O2 Hc0')].
    + ww_nth Hnth; ww_some Hnth. split.
      * intros Hg. destruct (Hloc Hg) as (L0 & L2 & L1). split_and.
        -- intros H. rewrite data_effect_loc. cbn [da_reads]. ww_role_eqb. exact (L0 H).
        -- intros H. rewrite data_effect_loc. cbn [da_reads]. ww_role_eqb. exact (L2 H).
        -- intros _. rewrite data_effect_loc. cbn [da_reads]. ww_role_eqb.
           ww_neqb.
           exact (L1 (or_introl eq_refl)).
      * intros Hg. destruct (Hop Hg) as (O0 & O2 & _).
        split_and; [ | | intros; lia];
          intros Hc0'; rewrite data_effect_mem_frame;
          [ | eapply ww_no_land_high; [exact HR1 | exact Hc | lia] | reflexivity
          | | eapply ww_no_land_high; [exact HR1 | exact Hc | lia] | reflexivity ];
          [exact (O0 Hc0') | exact (O2 Hc0')].
    + ww_nth Hnth; ww_some Hnth. split.
      * intros Hg. destruct (Hloc Hg) as (L0 & L2 & _). split_and.
        -- intros H. rewrite data_effect_loc. cbn [da_reads]. exact (L0 H).
        -- intros H. rewrite data_effect_loc. cbn [da_reads]. exact (L2 H).
        -- intros; lia.
      * intros Hg. destruct (Hloc Hg) as (_ & _ & L1). destruct (Hop Hg) as (O0 & O2 & _).
        split_and.
        -- intros Hc0'. erewrite ww_op_mem by (eassumption || lia).
           ww_neqb. exact (O0 Hc0').
        -- intros Hc0'. erewrite ww_op_mem by (eassumption || lia).
           ww_neqb. exact (O2 Hc0').
        -- intros _. erewrite ww_op_mem by (eassumption || lia).
           rewrite Nat.eqb_refl. unfold ww_stage_fn. rewrite (L1 (or_intror eq_refl)). reflexivity.
    + assert (Hnw : forall x, da_writes_mem (ds_epoch dst) da x = false).
      { intros x. clear -Hnth.
        do 8 (destruct c1 as [|c1]; [ww_nth Hnth; ww_some Hnth; reflexivity|]).
        ww_nth Hnth. destruct c1; discriminate. }
      apply (ww_cons1_frame R total pg p_pc g c0 (4 + c1)); auto. right; lia.
  - assert (Hg : g = total) by lia. subst g.
    assert (Hc10 : c1 = 0).
    { destruct c1 as [|[|c1]]; [reflexivity | | ]; ww_nth Hnth;
        [ww_some Hnth; discriminate Hla | destruct c1; discriminate]. }
    subst c1. ww_nth Hnth. ww_some Hnth.
    rewrite Hrest, ww_erase_cons1_dtail in Hpres.
    assert (Hw' : ww_weak_ok total pg p_pc total c0 1)
      by (unfold ww_weak_ok; specialize (Hgeq eq_refl); lia).
    destruct (ww_conc_inv_unpack _ _ _ _ _ _ _ _ Hpres Hw') as [Hok' Hc'].
    exists pg, p_pc, total, c0, 1.
    split; [exact Hok'|]. split; [rewrite Hrest; reflexivity|]. split; [exact Hc'|].
    split; [apply ww_tma_facts_frame; [exact Ht | exact Hst | discriminate]|]. split.
    { eapply ww_landed_step; [exact HR1 | exact Hc | exact Ht | exact Hl | exact Hst | reflexivity |].
      exact (ww_adv_land_same_prod _ _ _ _ _ _ _ _ _ _ _ _ HR1 Hc Hc'). }
    split; intros Hg; lia.
Qed.

(** *** Barrier step *)

Lemma ww_cons0_bar_pos : forall R cs g c da b ps t,
  nth_error (ww_cons0_chunk_dacts R cs g) c = Some da ->
  erase_da da = ActBarSync b ps t -> c = 7 \/ c = 12.
Proof.
  intros R cs g c da b ps t H He.
  do 13 (destruct c as [|c];
         [ww_nth H; ww_some H; cbn [erase_da] in He; first [discriminate He | lia] |]).
  ww_nth H. destruct c; discriminate.
Qed.

Lemma ww_cons1_bar_pos : forall R cs g c da b ps t,
  nth_error (ww_cons1_chunk_dacts R cs g) c = Some da ->
  erase_da da = ActBarSync b ps t -> c = 6 \/ c = 11.
Proof.
  intros R cs g c da b ps t H He.
  do 12 (destruct c as [|c];
         [ww_nth H; ww_some H; cbn [erase_da] in He; first [discriminate He | lia] |]).
  ww_nth H. destruct c; discriminate.
Qed.

Lemma ww_cons0_drain_bar_pos : forall c da b ps t,
  nth_error ww_cons0_drain_dacts c = Some da -> erase_da da = ActBarSync b ps t -> c = 1.
Proof.
  intros c da b ps t H He.
  do 2 (destruct c as [|c];
         [ww_nth H; ww_some H; cbn [erase_da] in He; first [discriminate He | lia] |]).
  ww_nth H. destruct c; discriminate.
Qed.

Lemma ww_cons1_drain_bar_pos : forall c da b ps t,
  nth_error ww_cons1_drain_dacts c = Some da -> erase_da da = ActBarSync b ps t -> c = 1.
Proof.
  intros c da b ps t H He.
  do 2 (destruct c as [|c];
         [ww_nth H; ww_some H; cbn [erase_da] in He; first [discriminate He | lia] |]).
  ww_nth H. destruct c; discriminate.
Qed.

Lemma ww_erase_cons_head : forall (l : list (data_action ww_stage_value)) a t,
  map erase_da l = a :: t -> exists da rest, l = da :: rest /\ erase_da da = a /\ map erase_da rest = t.
Proof.
  intros [|da rest] a t H; [discriminate|]. injection H as H1 H2. eauto.
Qed.

Lemma ww_advance_bar : forall (a b c : list (data_action ww_stage_value)),
  advance_barrier_dpcs [RoleCons0; RoleCons1] [(RoleProd, a); (RoleCons0, b); (RoleCons1, c)] =
  [(RoleProd, a); (RoleCons0, tl b); (RoleCons1, tl c)].
Proof. intros a [|? ?] [|? ?]; reflexivity. Qed.

Lemma ww_bar_step_data : forall R total cs pg p_pc g c0 c1 (dst : data_state ww_stage_value) b ps thr st',
  R >= 2 ->
  ww_ok total pg p_pc g c0 c1 -> ww_comps R total pg p_pc g c0 c1 (ds_epoch dst) ->
  ww_tma_facts R cs dst -> ww_landed_facts R cs dst ->
  ww_loc_facts R total cs g c0 c1 dst -> ww_op_facts R total cs g c0 c1 dst ->
  (es_bars (ds_epoch dst) 1 = None \/ es_bars (ds_epoch dst) 1 = Some ([RoleCons0; RoleCons1], 256)) ->
  ps <> [] ->
  all_at_barrier b ps thr (erase_pcs (ww_data_tails R total cs pg p_pc g c0 c1)) ->
  epoch_step_outcome (ds_epoch dst) (ActBarSync b ps thr) = StepOk st' ->
  ww_data_inv R total cs (data_effect dst (DAct (ActBarSync b ps thr)) st')
    (advance_barrier_dpcs ps (ww_data_tails R total cs pg p_pc g c0 c1)).
Proof.
  intros R total cs pg p_pc g c0 c1 dst b ps thr st' HR Hok Hc Ht Hl Hloc Hop Hb1 Hne Hall Hst.
  assert (HR1 : R >= 1) by lia.
  rewrite ww_erase_tails in Hall.
  destruct (wgmma_all_at_barrier_shape _ _ _ _ _ _ _ _ _ _ Hne Hall)
    as (-> & -> & -> & [t0 Ht0] & [t1 Ht1]).
  pose proof Hok as Hok0. destruct Hok0 as (Hpg & Hgt & Hplt & Hpeq & Hglt & Hgeq).
  pose proof Hc as Hc0. destruct Hc0 as (Hnr & Hns & Hth & Hhi & Hraw & Hopi & Hunf).
  destruct (wgmma_bar_step_ok R total pg p_pc g c0 c1 _ HR Hpg Hgt Hplt Hpeq Hglt Hgeq
              Hnr Hns Hth Hhi Hraw Hopi Hunf Hb1 (ex_intro _ t0 Ht0) (ex_intro _ t1 Ht1)) as [_ Hpres].
  specialize (Hpres st' t0 t1 Ht0 Ht1 Hst).
  rewrite <- (ww_erase_cons0_dtail R total cs) in Ht0.
  rewrite <- (ww_erase_cons1_dtail R total cs) in Ht1.
  destruct (ww_erase_cons_head _ _ _ Ht0) as (da0 & r0 & Hd0 & He0 & Hr0).
  destruct (ww_erase_cons_head _ _ _ Ht1) as (da1 & r1 & Hd1 & He1 & Hr1).
  subst t0 t1.
  unfold ww_data_tails. rewrite ww_advance_bar, Hd0, Hd1. cbn [tl].
  assert (Hb12 : g < total -> c0 <= 12) by (intros X; specialize (Hglt X); lia).
  assert (Hb11 : g < total -> c1 <= 11) by (intros X; specialize (Hglt X); lia).
  assert (Hcom : forall g' c0' c1',
    r0 = ww_cons0_dtail R total cs g' c0' -> r1 = ww_cons1_dtail R total cs g' c1' ->
    ww_weak_ok total pg p_pc g' c0' c1' ->
    (ww_loc_facts R total cs g' c0' c1' (data_effect dst (DAct (ActBarSync 1 [RoleCons0; RoleCons1] 256)) st')) ->
    (ww_op_facts R total cs g c0 c1 (data_effect dst (DAct (ActBarSync 1 [RoleCons0; RoleCons1] 256)) st') ->
     ww_op_facts R total cs g' c0' c1' (data_effect dst (DAct (ActBarSync 1 [RoleCons0; RoleCons1] 256)) st')) ->
    ww_data_inv R total cs (data_effect dst (DAct (ActBarSync 1 [RoleCons0; RoleCons1] 256)) st')
      [(RoleProd, ww_prod_dtail R total cs pg p_pc); (RoleCons0, r0); (RoleCons1, r1)]).
  { intros g' c0' c1' -> -> Hw' Hloc' Hop'.
    rewrite !ww_erase_cons0_dtail, !ww_erase_cons1_dtail in Hpres.
    destruct (ww_conc_inv_unpack _ _ _ _ _ _ _ _ Hpres Hw') as [Hok' Hc'].
    exists pg, p_pc, g', c0', c1'.
    split; [exact Hok'|]. split; [reflexivity|]. split; [exact Hc'|].
    split; [apply ww_tma_facts_frame; [exact Ht | exact Hst | discriminate]|]. split.
    { eapply ww_landed_step; [exact HR1 | exact Hc | exact Ht | exact Hl | exact Hst | reflexivity |].
      exact (ww_adv_land_same_prod _ _ _ _ _ _ _ _ _ _ _ _ HR1 Hc Hc'). }
    split; [exact Hloc'|]. apply Hop'.
    eapply ww_op_frame; [exact HR1 | exact Hc | reflexivity | exact Hop]. }
  destruct (ww_cons0_dtail_cons _ _ _ _ _ _ _ Hd0 Hb12) as [(Hlt & Hn0 & Hq0) | (Hge & Hn0 & Hq0)];
  destruct (ww_cons1_dtail_cons _ _ _ _ _ _ _ Hd1 Hb11) as [(Hlt' & Hn1 & Hq1) | (Hge' & Hn1 & Hq1)];
    try lia.
  - pose proof (ww_cons0_bar_pos _ _ _ _ _ _ _ _ Hn0 He0) as P0.
    pose proof (ww_cons1_bar_pos _ _ _ _ _ _ _ _ Hn1 He1) as P1.
    specialize (Hglt Hlt).
    assert (Hcase : (c0 = 7 /\ c1 = 6) \/ (c0 = 12 /\ c1 = 11)) by lia.
    destruct Hcase as [[-> ->] | [-> ->]]; cbn [Nat.eqb] in Hq0, Hq1.
    + apply (Hcom g 8 7 Hq0 Hq1); [unfold ww_weak_ok; lia | |].
      * intros Hg. split_and; intros; lia.
      * intros Hop' Hg. destruct (Hop' Hg) as (O0 & O2 & O1).
        split_and; intros; [apply O0 | apply O2 | apply O1]; lia.
    + apply (Hcom (S g) 0 0 Hq0 Hq1); [unfold ww_weak_ok; lia | |].
      * intros Hg. split_and; intros; lia.
      * intros _ Hg. split_and; intros; lia.
  - pose proof (ww_cons0_drain_bar_pos _ _ _ _ _ Hn0 He0) as ->.
    pose proof (ww_cons1_drain_bar_pos _ _ _ _ _ Hn1 He1) as ->.
    apply (Hcom g 2 2 Hq0 Hq1); [unfold ww_weak_ok; lia | |].
    + intros Hg. lia.
    + intros _ Hg. lia.
Qed.

(** *** Preservation, initialisation and reachability *)

(** The barrier and drain parts of [wgmma_conc_inv], kept alongside [ww_data_inv]. *)
Definition ww_frame_inv (st : epoch_state) : Prop := wgmma_bars_ok st /\ wgmma_drain_inv st.

Definition ww_full_inv (R total : nat) (cs : ww_chunk_spec)
    (dst : data_state ww_stage_value) (dpcs : data_pcs ww_stage_value) : Prop :=
  ww_data_inv R total cs dst dpcs /\ ww_frame_inv (ds_epoch dst).

Lemma ww_frame_step : forall (dst : data_state ww_stage_value) da st',
  ww_frame_inv (ds_epoch dst) -> wgmma_act_frame_ok (erase_da da) = true ->
  epoch_step_outcome (ds_epoch dst) (erase_da da) = StepOk st' ->
  ww_frame_inv (ds_epoch (data_effect dst da st')).
Proof.
  intros dst da st' [Hb Hd] Hok Ho. rewrite data_effect_epoch.
  assert (Hs : epoch_step (ds_epoch dst) (erase_da da) = Some st')
    by (rewrite epoch_step_outcome_compat, Ho; reflexivity).
  split; [exact (wgmma_bars_step _ _ _ Hs Hok Hb) | exact (wgmma_drain_step _ _ _ Hs Hok Hd)].
Qed.

Lemma ww_dtail_frame_ok : forall (l rest : list (data_action ww_stage_value)) da t,
  map erase_da l = t -> forallb wgmma_act_frame_ok t = true -> l = da :: rest ->
  wgmma_act_frame_ok (erase_da da) = true.
Proof.
  intros l rest da t <- H ->. cbn [map forallb] in H. apply andb_true_iff in H. exact (proj1 H).
Qed.

Lemma ww_data_inv_step_core : forall R total cs (dst dst' : data_state ww_stage_value) dpcs dpcs',
  R >= 2 ->
  ww_data_inv R total cs dst dpcs -> ww_frame_inv (ds_epoch dst) ->
  data_conc_step dst dpcs dst' dpcs' ->
  ww_data_inv R total cs dst' dpcs'.
Proof.
  intros R total cs dst dst' dpcs dpcs' HR Hinv [[_ Hb1] _] Hs.
  destruct Hs as [dst0 dpcs0 r da rest st' Hlk Hwf Hla Hst
                 | dst0 dpcs0 b ps thr st' Hne Hall Hst
                 | dst0 dpcs0 m mb st' Hmb Hlt Hst];
    destruct Hinv as (pg & p_pc & g & c0 & c1 & Hok & -> & Hc & Ht & Hl & Hlo & Hop).
  - destruct r as [|[|[|r]]];
      unfold ww_data_tails in Hlk;
      cbn [lookup_dpc Nat.eqb RoleProd RoleCons0 RoleCons1] in Hlk;
      [ | | | discriminate];
      apply ww_some_inj in Hlk; symmetry in Hlk.
    + exact (ww_prod_step_data R total cs pg p_pc g c0 c1 dst0 da rest st' HR Hok Hc Ht Hl Hlo Hop Hlk Hst).
    + exact (ww_cons0_step_data R total cs pg p_pc g c0 c1 dst0 da rest st' HR Hok Hc Ht Hl Hlo Hop Hlk Hla Hst).
    + exact (ww_cons1_step_data R total cs pg p_pc g c0 c1 dst0 da rest st' HR Hok Hc Ht Hl Hlo Hop Hlk Hla Hst).
  - exact (ww_bar_step_data R total cs pg p_pc g c0 c1 dst0 b ps thr st' HR Hok Hc Ht Hl Hlo Hop Hb1 Hne Hall Hst).
  - exact (ww_env_step_data R total cs pg p_pc g c0 c1 dst0 m mb st' HR Hok Hc Ht Hl Hlo Hop Hmb Hlt Hst).
Qed.

Lemma ww_full_inv_step : forall R total cs (dst dst' : data_state ww_stage_value) dpcs dpcs',
  R >= 2 ->
  ww_full_inv R total cs dst dpcs -> data_conc_step dst dpcs dst' dpcs' ->
  ww_full_inv R total cs dst' dpcs'.
Proof.
  intros R total cs dst dst' dpcs dpcs' HR [Hinv Hfr] Hs.
  split; [exact (ww_data_inv_step_core R total cs dst dst' dpcs dpcs' HR Hinv Hfr Hs)|].
  destruct Hs as [dst0 dpcs0 r da rest st' Hlk Hwf Hla Hst
                 | dst0 dpcs0 b ps thr st' Hne Hall Hst
                 | dst0 dpcs0 m mb st' Hmb Hlt Hst];
    destruct Hinv as (pg & p_pc & g & c0 & c1 & _ & -> & _);
    destruct (wgmma_frame_ok_tails R total pg p_pc g c0 c1) as (F0 & F1 & F2).
  - apply (ww_frame_step dst0 da st' Hfr); [|exact Hst].
    destruct r as [|[|[|r]]];
      unfold ww_data_tails in Hlk;
      cbn [lookup_dpc Nat.eqb RoleProd RoleCons0 RoleCons1] in Hlk;
      [ | | | discriminate];
      apply ww_some_inj in Hlk; symmetry in Hlk.
    + exact (ww_dtail_frame_ok _ rest da _ (ww_erase_prod_dtail R total cs pg p_pc) F0 Hlk).
    + exact (ww_dtail_frame_ok _ rest da _ (ww_erase_cons0_dtail R total cs g c0) F1 Hlk).
    + exact (ww_dtail_frame_ok _ rest da _ (ww_erase_cons1_dtail R total cs g c1) F2 Hlk).
  - rewrite ww_erase_tails in Hall.
    destruct (wgmma_all_at_barrier_shape _ _ _ _ _ _ _ _ _ _ Hne Hall) as (-> & -> & -> & _).
    exact (ww_frame_step dst0 (DAct (ActBarSync 1 [RoleCons0; RoleCons1] 256)) st' Hfr eq_refl Hst).
  - exact (ww_frame_step dst0 (DAct (ActMbarTmaComplete m)) st' Hfr eq_refl Hst).
Qed.

Lemma ww_prod_started_zero : forall R total s,
  R >= 1 -> prod_started_cycles R total 0 0 s = 0.
Proof.
  intros R total s HR. unfold prod_started_cycles.
  rewrite ring_slot_phase_zero by lia.
  destruct ((0 <? total) && (s =? 0 mod R)); reflexivity.
Qed.

Lemma ww_data_inv_init : forall R total cs st0,
  R >= 2 ->
  wgmma_conc_inv R total st0 (wgmma_conc_pcs R total) ->
  ww_full_inv R total cs (init_data_state st0) (ww_data_pcs R total cs).
Proof.
  intros R total cs st0 HR [Hinv Hfr].
  split; [| exact Hfr].
  rewrite wgmma_conc_pcs_init in Hinv.
  destruct (ww_conc_inv_unpack R total st0 0 0 0 0 0 Hinv) as [Hok Hc];
    [unfold ww_weak_ok; lia|].
  pose proof Hc as Hc0. destruct Hc0 as (_ & _ & _ & _ & Hraw & _).
  exists 0, 0, 0, 0, 0.
  split; [exact Hok|]. split; [apply ww_data_pcs_init|]. split; [exact Hc|].
  split; [| split; [| split]].
  - intros s k m p Hs Hk Hown. exfalso. cbn [ds_epoch init_data_state] in Hown.
    destruct (ww_raw_facts _ _ _ _ _ _ _ _ _ (Hraw _ Hs))
      as (fm & em & _ & _ & _ & _ & _ & _ & _ & Hdisj).
    rewrite (ww_prod_started_zero R total s ltac:(lia)) in Hdisj.
    destruct Hdisj as [(_ & _ & _ & Hno) | (ph & Hz & _)]; [|discriminate].
    rewrite (Hno k Hk) in Hown. discriminate.
  - intros s k mb ph Hs Hk Hm Hph. exfalso. cbn [ds_epoch init_data_state] in Hm.
    destruct (ww_raw_facts _ _ _ _ _ _ _ _ _ (Hraw _ Hs))
      as (fm & em & Hf & _ & _ & _ & _ & Hle & _).
    rewrite (ww_prod_started_zero R total s ltac:(lia)) in Hle.
    rewrite Hm in Hf. injection Hf as <-. lia.
  - intros Hg. split_and; intros; lia.
  - intros Hg. split_and; intros; lia.
Qed.

Theorem ww_data_inv_reach : forall R total cs st0 n (d : data_state ww_stage_value) p,
  R >= 2 ->
  wgmma_conc_inv R total st0 (wgmma_conc_pcs R total) ->
  data_conc_reach_n n (init_data_state st0) (ww_data_pcs R total cs) d p ->
  ww_data_inv R total cs d p.
Proof.
  intros R total cs st0 n d p HR Hinit Hr.
  apply (data_reach_inv _ (ww_full_inv R total cs) _ _ (ww_data_inv_init R total cs st0 HR Hinit)
           (fun d p d' p' Hi Hs => ww_full_inv_step R total cs d d' p p' HR Hi Hs) n d p Hr).
Qed.

(** ** 5. Headline: every [wgmma] issue reads the staged operand images *)

(** The Consumer-0 tail at position [9] of chunk [gg] and the Consumer-1
    tail at position [8] start with the [wgmma] issue of chunk [gg]. *)
Lemma ww_cons0_wgmma_head : forall R total cs gg,
  gg < total ->
  exists rest, ww_cons0_dtail R total cs gg 9 =
    DAct (ActWgmmaIssue RoleCons0 [ww_op_a0_slot R gg; ww_op_b_slot R gg] [0]) :: rest.
Proof.
  intros R total cs gg H. unfold ww_cons0_dtail. rewrite (proj2 (Nat.ltb_lt _ _) H).
  eexists. reflexivity.
Qed.

Lemma ww_cons1_wgmma_head : forall R total cs gg,
  gg < total ->
  exists rest, ww_cons1_dtail R total cs gg 8 =
    DAct (ActWgmmaIssue RoleCons1 [ww_op_a1_slot R gg; ww_op_b_slot R gg] [1]) :: rest.
Proof.
  intros R total cs gg H. unfold ww_cons1_dtail. rewrite (proj2 (Nat.ltb_lt _ _) H).
  eexists. reflexivity.
Qed.

Lemma ww_cons0_dtail_inj : forall R total cs g c0 gg c,
  g <= total -> (g < total -> c0 <= 12) -> (g = total -> c0 <= 2) ->
  gg < total -> c <= 12 ->
  ww_cons0_dtail R total cs g c0 = ww_cons0_dtail R total cs gg c -> g = gg /\ c0 = c.
Proof.
  intros R total cs g c0 gg c Hg Hb Hd Hgg Hc H.
  apply (f_equal (map erase_da)) in H. rewrite !ww_erase_cons0_dtail in H.
  apply (f_equal (@length _)) in H.
  rewrite ww_cons0_tail_length in H by exact Hb.
  rewrite ww_cons0_tail_length in H by (intros; exact Hc).
  apply (ww_cons_tail_len_inj 13 total g c0 gg c); try lia; intros X; try (specialize (Hb X)); try (specialize (Hd X)); lia.
Qed.

Lemma ww_cons1_dtail_inj : forall R total cs g c1 gg c,
  g <= total -> (g < total -> c1 <= 11) -> (g = total -> c1 <= 2) ->
  gg < total -> c <= 11 ->
  ww_cons1_dtail R total cs g c1 = ww_cons1_dtail R total cs gg c -> g = gg /\ c1 = c.
Proof.
  intros R total cs g c1 gg c Hg Hb Hd Hgg Hc H.
  apply (f_equal (map erase_da)) in H. rewrite !ww_erase_cons1_dtail in H.
  apply (f_equal (@length _)) in H.
  rewrite ww_cons1_tail_length in H by exact Hb.
  rewrite ww_cons1_tail_length in H by (intros; exact Hc).
  apply (ww_cons_tail_len_inj 12 total g c1 gg c); try lia; intros X; try (specialize (Hb X)); try (specialize (Hd X)); lia.
Qed.

(** What a consumer reads when it is about to issue its [wgmma] for chunk [gg]. *)
Definition ww_reads_staged (R total : nat) (cs : ww_chunk_spec)
    (d : data_state ww_stage_value) (p : data_pcs ww_stage_value) : Prop :=
  (forall gg, gg < total ->
     lookup_dpc RoleCons0 p = Some (ww_cons0_dtail R total cs gg 9) ->
     ds_mem d (ww_op_a0_slot R gg) = Some (ww_opv cs 0 gg) /\
     ds_mem d (ww_op_b_slot R gg) = Some (ww_opv cs 2 gg)) /\
  (forall gg, gg < total ->
     lookup_dpc RoleCons1 p = Some (ww_cons1_dtail R total cs gg 8) ->
     ds_mem d (ww_op_a1_slot R gg) = Some (ww_opv cs 1 gg) /\
     ds_mem d (ww_op_b_slot R gg) = Some (ww_opv cs 2 gg)).

Lemma ww_data_inv_reads_staged : forall R total cs d p,
  ww_data_inv R total cs d p -> ww_reads_staged R total cs d p.
Proof.
  intros R total cs d p Hinv.
  destruct Hinv as (pg & p_pc & g & c0 & c1 & Hok & -> & _ & _ & _ & _ & Hop).
  pose proof Hok as Hok0. destruct Hok0 as (Hpg & Hgt & Hplt & Hpeq & Hglt & Hgeq).
  assert (Hb12 : g < total -> c0 <= 12) by (intros X; specialize (Hglt X); lia).
  assert (Hb11 : g < total -> c1 <= 11) by (intros X; specialize (Hglt X); lia).
  split; intros gg Hgg Hlk; unfold ww_data_tails in Hlk;
    cbn [lookup_dpc Nat.eqb RoleProd RoleCons0 RoleCons1] in Hlk;
    apply ww_some_inj in Hlk; symmetry in Hlk.
  - destruct (ww_cons0_dtail_inj R total cs g c0 gg 9 Hgt Hb12
                (fun X => proj1 (Hgeq X)) Hgg ltac:(lia) Hlk) as [-> ->].
    destruct (Hop Hgg) as (O0 & O2 & _).
    split; [apply O0 | apply O2]; lia.
  - destruct (ww_cons1_dtail_inj R total cs g c1 gg 8 Hgt Hb11
                (fun X => proj1 (proj2 (Hgeq X))) Hgg ltac:(lia) Hlk) as [-> ->].
    specialize (Hglt Hgg).
    destruct (Hop Hgg) as (_ & O2 & O1).
    split; [apply O1 | apply O2]; lia.
Qed.

(** Headline: in EVERY state reached by the concurrent data semantics from
    the initial data state, a consumer about to issue its [wgmma] for chunk
    [gg] reads the staged images [cs_cvt k gg (cs_raw k gg)] of chunk [gg]. *)
Theorem ww_wgmma_reads_staged : forall R total cs st0 n (d : data_state ww_stage_value) p,
  R >= 2 ->
  wgmma_conc_inv R total st0 (wgmma_conc_pcs R total) ->
  data_conc_reach_n n (init_data_state st0) (ww_data_pcs R total cs) d p ->
  ww_reads_staged R total cs d p.
Proof.
  intros R total cs st0 n d p HR Hinit Hr.
  exact (ww_data_inv_reads_staged R total cs d p (ww_data_inv_reach R total cs st0 n d p HR Hinit Hr)).
Qed.

(** The same, over every interleaving of the protocol program
    [wgmma_conc_pcs R total]: each [conc_reach_n] run is the erasure of a
    data run whose reached state satisfies [ww_reads_staged]. *)
Theorem ww_every_interleaving_reads_staged : forall R total cs st0 n st pcs,
  R >= 2 ->
  wgmma_conc_inv R total st0 (wgmma_conc_pcs R total) ->
  conc_reach_n n st0 (wgmma_conc_pcs R total) st pcs ->
  exists (d : data_state ww_stage_value) p,
    data_conc_reach_n n (init_data_state st0) (ww_data_pcs R total cs) d p /\
    ds_epoch d = st /\ erase_pcs p = pcs /\ ww_reads_staged R total cs d p.
Proof.
  intros R total cs st0 n st pcs HR Hinit Hr.
  destruct (data_reach_complete ww_stage_value n st0 (wgmma_conc_pcs R total) st pcs Hr
              (init_data_state st0) (ww_data_pcs R total cs) eq_refl
              (ww_erase_data_pcs R total cs) (ww_data_pcs_wf R total cs))
    as (d & p & Hd & He & Hp & _).
  exists d, p. split_and; try assumption.
  exact (ww_wgmma_reads_staged R total cs st0 n d p HR Hinit Hd).
Qed.

(** Hazard freedom of the protocol program (every interleaving). *)
Theorem ww_two_ring_hazard_free :
  forall R (tile_chunks : list nat) st0,
    R >= 2 ->
    let total := fold_right Nat.add 0 tile_chunks in
    wgmma_conc_inv R total st0 (wgmma_conc_pcs R total) ->
    forall o,
      exec_concurrent st0 (wgmma_conc_pcs R total) o ->
      o <> ExecErr.
Proof.
  intros R tile_chunks st0 HR total Hinit o Hexec.
  exact (wgmma_persistent_tiles_concurrent_no_err R tile_chunks st0 HR Hinit o Hexec).
Qed.

(** The same for the value-annotated program, whose erasure it is. *)
Theorem ww_data_hazard_free :
  forall R total cs st0,
    R >= 2 ->
    wgmma_conc_inv R total st0 (wgmma_conc_pcs R total) ->
    forall o,
      exec_concurrent (ds_epoch (init_data_state (V := ww_stage_value) st0))
        (erase_pcs (ww_data_pcs R total cs)) o ->
      o <> ExecErr.
Proof.
  intros R total cs st0 HR Hinit o Hexec.
  rewrite ww_erase_data_pcs in Hexec. cbn [ds_epoch init_data_state] in Hexec.
  exact (ww_two_ring_hazard_free R [total] st0 HR
           ltac:(cbn [fold_right]; rewrite Nat.add_0_r; exact Hinit) o
           ltac:(cbn [fold_right]; rewrite Nat.add_0_r; exact Hexec)).
Qed.

(** ** 6. The Spec Chunk Instance and Its Staged Images *)

(** Block [bid] runs [K] chunks per persistent tile; global chunk [gg] is
    chunk [gg mod K] of the block's tile [count = gg / K] (units [2 * bid]
    and [2 * bid + 1]). *)
Definition ww_block_spec (kind : ww_kind) (s : wg_shape) (grid : nat) (base : Z)
    (a b : nat -> Z) (bid K : nat) : ww_chunk_spec :=
  mk_ww_chunk_spec
    (fun k gg =>
       let box := ww_raw_box_of s (ww_unit_tile s grid (2 * bid) (gg / K))
                    (ww_unit_tile s grid (2 * bid + 1) (gg / K)) a b (gg mod K) in
       match k with 0 => wrb_a0 box | 1 => wrb_a1 box | _ => wrb_b box end)
    (fun k gg x =>
       let tile0 := ww_unit_tile s grid (2 * bid) (gg / K) in
       let tile1 := ww_unit_tile s grid (2 * bid + 1) (gg / K) in
       match k with
       | 0 => ww_round_a kind s grid base tile0 (gg mod K) x
       | 1 => ww_round_a kind s grid base tile1 (gg mod K) x
       | _ => ww_round_b kind s grid base tile0 (gg mod K) x
       end).

Lemma tf32_rna_word_zero : tf32_rna_word 0%Z = 0%Z.
Proof. reflexivity. Qed.

Lemma ww_unit_pair_shared_col_and_block :
  forall s grid bid count,
    0 < wg_col_tiles s ->
    let tile0 := ww_unit_tile s grid (2 * bid) count in
    let tile1 := ww_unit_tile s grid (2 * bid + 1) count in
    wg_tile_col s tile0 = wg_tile_col s tile1 /\
    ww_tile_block s tile0 = ww_tile_block s tile1 /\
    ww_tile_count s grid tile0 = ww_tile_count s grid tile1.
Proof.
  intros s grid bid count Hc tile0 tile1.
  assert (Hu0_div : (2 * bid) / 2 = bid) by (rewrite Nat.mul_comm, Nat.div_mul by lia; reflexivity).
  assert (Hu0_mod : (2 * bid) mod 2 = 0) by (rewrite Nat.mul_comm, Nat.Div0.mod_mul; reflexivity).
  assert (Hu1_div : (2 * bid + 1) / 2 = bid).
  { replace (2 * bid + 1) with (1 + bid * 2) by lia.
    rewrite Nat.div_add by lia. simpl. lia. }
  assert (Hu1_mod : (2 * bid + 1) mod 2 = 1).
  { replace (2 * bid + 1) with (1 + bid * 2) by lia.
    rewrite Nat.Div0.mod_add. reflexivity. }
  set (bt := bid + count * grid).
  assert (Hbt0 : ww_block_tile grid (2 * bid) count = bt)
    by (unfold ww_block_tile, bt; rewrite Hu0_div; reflexivity).
  assert (Hbt1 : ww_block_tile grid (2 * bid + 1) count = bt)
    by (unfold ww_block_tile, bt; rewrite Hu1_div; reflexivity).
  assert (Ht0 : tile0 = (bt mod wg_col_tiles s) + (2 * (bt / wg_col_tiles s)) * wg_col_tiles s)
    by (unfold tile0, ww_unit_tile; rewrite Hbt0, Hu0_mod; lia).
  assert (Ht1 : tile1 = (bt mod wg_col_tiles s) + (2 * (bt / wg_col_tiles s) + 1) * wg_col_tiles s)
    by (unfold tile1, ww_unit_tile; rewrite Hbt1, Hu1_mod; lia).
  pose proof (Nat.mod_upper_bound bt (wg_col_tiles s) ltac:(lia)) as Hmod_lt.
  assert (Ht0_mod : tile0 mod wg_col_tiles s = bt mod wg_col_tiles s).
  { rewrite Ht0, Nat.Div0.mod_add, Nat.mod_small by exact Hmod_lt. reflexivity. }
  assert (Ht1_mod : tile1 mod wg_col_tiles s = bt mod wg_col_tiles s).
  { rewrite Ht1, Nat.Div0.mod_add, Nat.mod_small by exact Hmod_lt. reflexivity. }
  assert (Ht0_div : tile0 / wg_col_tiles s = 2 * (bt / wg_col_tiles s)).
  { rewrite Ht0, Nat.div_add, Nat.div_small by lia. lia. }
  assert (Ht1_div : tile1 / wg_col_tiles s = 2 * (bt / wg_col_tiles s) + 1).
  { rewrite Ht1, Nat.div_add, Nat.div_small by lia. lia. }
  assert (Hrow0_div : ww_row_tile s tile0 / 2 = bt / wg_col_tiles s).
  { unfold ww_row_tile. rewrite Ht0_div, Nat.mul_comm, Nat.div_mul by lia. reflexivity. }
  assert (Hrow1_div : ww_row_tile s tile1 / 2 = bt / wg_col_tiles s).
  { unfold ww_row_tile. rewrite Ht1_div.
    replace (2 * (bt / wg_col_tiles s) + 1) with (1 + (bt / wg_col_tiles s) * 2) by lia.
    rewrite Nat.div_add by lia. simpl. lia. }
  assert (Hblk : ww_tile_block s tile0 = ww_tile_block s tile1).
  { unfold ww_tile_block. rewrite Hrow0_div, Hrow1_div, Ht0_mod, Ht1_mod. reflexivity. }
  split; [unfold wg_tile_col; rewrite Ht0_mod, Ht1_mod; reflexivity|].
  split; [exact Hblk | unfold ww_tile_count; rewrite Hblk; reflexivity].
Qed.

Lemma ww_unit_pair_shared_b_descriptor :
  forall kind s grid base bid count st,
    0 < wg_col_tiles s ->
    ww_b_descriptor kind s grid base (ww_unit_tile s grid (2 * bid) count) st =
    ww_b_descriptor kind s grid base (ww_unit_tile s grid (2 * bid + 1) count) st.
Proof.
  intros kind s grid base bid count st Hc.
  destruct (ww_unit_pair_shared_col_and_block s grid bid count Hc) as [_ [_ Hcnt]].
  unfold ww_b_descriptor, ww_stage. rewrite Hcnt. reflexivity.
Qed.

Lemma ww_unit_pair_shared_b_word :
  forall s grid b bid count n k,
    0 < wg_col_tiles s ->
    wg_b_word s b (ww_unit_tile s grid (2 * bid) count) n k =
    wg_b_word s b (ww_unit_tile s grid (2 * bid + 1) count) n k.
Proof.
  intros s grid b bid count n k Hc.
  destruct (ww_unit_pair_shared_col_and_block s grid bid count Hc) as [Hcol _].
  unfold wg_b_word. rewrite Hcol. reflexivity.
Qed.

(** The spec staged images of wgmma step [st] (chunk [st / 4], slice [st mod 4]). *)
Definition ww_spec_image_a0
    (kind : ww_kind) (s : wg_shape) (grid : nat) (base : Z)
    (tile0 tile1 : nat) (a b : nat -> Z) (st : nat) : Z -> Z :=
  let g := st / 4 in
  let q := st mod 4 in
  wos_a0 (ww_round_and_swizzle kind s grid base tile0 tile1 g
            (ww_raw_box_of s tile0 tile1 a b g)) q.

Definition ww_spec_image_a1
    (kind : ww_kind) (s : wg_shape) (grid : nat) (base : Z)
    (tile0 tile1 : nat) (a b : nat -> Z) (st : nat) : Z -> Z :=
  let g := st / 4 in
  let q := st mod 4 in
  wos_a1 (ww_round_and_swizzle kind s grid base tile0 tile1 g
            (ww_raw_box_of s tile0 tile1 a b g)) q.

Definition ww_spec_image_b
    (kind : ww_kind) (s : wg_shape) (grid : nat) (base : Z)
    (tile0 tile1 : nat) (a b : nat -> Z) (st : nat) : Z -> Z :=
  let g := st / 4 in
  let q := st mod 4 in
  wos_b (ww_round_and_swizzle kind s grid base tile0 tile1 g
           (ww_raw_box_of s tile0 tile1 a b g)) q.

(** Both consumer warpgroups' spec staged images satisfy [wg_staged]
    for [WgmmaWidePlan.ww_plan]. *)
Theorem ww_spec_images_staged :
  forall (narrow : bool) (s : wg_shape) (grid : nat) (base : Z)
         (a b : nat -> Z) (bid count : nat),
    let kind := ww_single_kind narrow in
    let plan := ww_plan kind s grid base in
    let tile0 := ww_unit_tile s grid (2 * bid) count in
    let tile1 := ww_unit_tile s grid (2 * bid + 1) count in
    wg_tile_n s = ww_tile_n kind ->
    0 < wg_col_tiles s ->
    ww_base_validb kind base = true ->
    wg_staged s plan a b tile0
      (ww_spec_image_a0 kind s grid base tile0 tile1 a b)
      (ww_spec_image_b  kind s grid base tile0 tile1 a b) /\
    wg_staged s plan a b tile1
      (ww_spec_image_a1 kind s grid base tile0 tile1 a b)
      (ww_spec_image_b  kind s grid base tile0 tile1 a b).
Proof.
  intros narrow s grid base a b bid count kind plan tile0 tile1 Htn Hc Hbase.
  assert (Hstep_decomp : forall st, 4 * (st / 4) + st mod 4 = st)
    by (intros st; pose proof (Nat.div_mod st 4 ltac:(lia)); lia).
  assert (Hk_decomp : forall st k, 32 * (st / 4) + (8 * (st mod 4) + k) = 8 * st + k)
    by (intros st k; pose proof (Hstep_decomp st); lia).
  split.
  - (* Half 0: RoleCons0 *)
    intros st Hst. split.
    + intros m k Hm Hk.
      unfold ww_spec_image_a0, ww_round_and_swizzle, plan;
        cbn [wos_a0 wg_plan_a ww_plan]; unfold ww_round_a.
      rewrite Hstep_decomp.
      rewrite wg_image_staged by (try apply ww_a_descriptor_valid; assumption).
      unfold ww_raw_box_of; cbn [wrb_a0]. rewrite Hk_decomp.
      unfold wg_a_word.
      destruct (Nat.ltb (wg_tile_row s tile0 + m) (wg_rows s)); [reflexivity | exact tf32_rna_word_zero].
    + intros n k Hn Hk.
      unfold ww_spec_image_b, ww_round_and_swizzle, plan;
        cbn [wos_b wg_plan_b ww_plan]; unfold ww_round_b.
      rewrite Hstep_decomp.
      rewrite wg_image_staged by (try apply ww_b_descriptor_valid; try rewrite <- Htn; assumption).
      unfold ww_raw_box_of; cbn [wrb_b]. rewrite Hk_decomp.
      unfold wg_b_word.
      destruct (Nat.ltb (wg_tile_col s tile0 + n) (wg_cols s)); [reflexivity | exact tf32_rna_word_zero].
  - (* Half 1: RoleCons1 (shares B stage written by RoleCons0) *)
    intros st Hst. split.
    + intros m k Hm Hk.
      unfold ww_spec_image_a1, ww_round_and_swizzle, plan;
        cbn [wos_a1 wg_plan_a ww_plan]; unfold ww_round_a.
      rewrite Hstep_decomp.
      rewrite wg_image_staged by (try apply ww_a_descriptor_valid; assumption).
      unfold ww_raw_box_of; cbn [wrb_a1]. rewrite Hk_decomp.
      unfold wg_a_word.
      destruct (Nat.ltb (wg_tile_row s tile1 + m) (wg_rows s)); [reflexivity | exact tf32_rna_word_zero].
    + intros n k Hn Hk.
      unfold ww_spec_image_b, ww_round_and_swizzle, plan;
        cbn [wos_b wg_plan_b ww_plan]; unfold ww_round_b.
      rewrite Hstep_decomp.
      unfold tile0, tile1.
      rewrite <- (ww_unit_pair_shared_b_descriptor kind s grid base bid count st Hc).
      rewrite wg_image_staged by (try apply ww_b_descriptor_valid; try rewrite <- Htn; assumption).
      unfold ww_raw_box_of; cbn [wrb_b]. rewrite Hk_decomp.
      rewrite <- (ww_unit_pair_shared_b_word s grid b bid count n (8 * st + k) Hc).
      unfold wg_b_word.
      destruct (Nat.ltb (wg_tile_col s (ww_unit_tile s grid (2 * bid) count) + n) (wg_cols s)); [reflexivity | exact tf32_rna_word_zero].
Qed.


(** ** 7. Observed Images: Values Read From Reached Data States *)

(** The operand image held by a slot value ([0] if it is not an operand stage). *)
Definition ww_slot_image (v : option ww_stage_value) : nat -> Z -> Z :=
  match v with
  | Some (WwOperandImage op) => op
  | _ => fun _ _ => 0%Z
  end.

(** Unit [unit] of block [unit / 2] is consumer [unit mod 2]. *)
Definition ww_unit_role (unit : nat) : role_id :=
  if Nat.eqb (unit mod 2) 0 then RoleCons0 else RoleCons1.

Definition ww_unit_a_slot (R unit gg : nat) : slot_id :=
  if Nat.eqb (unit mod 2) 0 then ww_op_a0_slot R gg else ww_op_a1_slot R gg.

(** The consumer's remaining program just before its [wgmma] issue for [gg]. *)
Definition ww_unit_wgmma_tail (R total : nat) (cs : ww_chunk_spec) (unit gg : nat)
    : list (data_action ww_stage_value) :=
  if Nat.eqb (unit mod 2) 0 then ww_cons0_dtail R total cs gg 9
  else ww_cons1_dtail R total cs gg 8.

(** Observed images of unit [unit] at tile [count]: wgmma step [st] reads the
    operand slots of chunk [count * K + st / 4] in data state [obs (st / 4)]. *)
Definition ww_observed_image_a (R unit count K : nat)
    (obs : nat -> data_state ww_stage_value) : nat -> Z -> Z :=
  fun st => ww_slot_image (ds_mem (obs (st / 4)) (ww_unit_a_slot R unit (count * K + st / 4)))
              (st mod 4).

Definition ww_observed_image_b (R count K : nat)
    (obs : nat -> data_state ww_stage_value) : nat -> Z -> Z :=
  fun st => ww_slot_image (ds_mem (obs (st / 4)) (ww_op_b_slot R (count * K + st / 4)))
              (st mod 4).

(** [obs j] is a state reached by the concurrent data semantics of block
    pipeline [ww_data_pcs R total cs] in which the unit's consumer is about to
    issue its [wgmma] for chunk [count * K + j]. *)
Definition ww_unit_observes (R total : nat) (cs : ww_chunk_spec) (st0 : epoch_state)
    (unit count K : nat) (obs : nat -> data_state ww_stage_value) : Prop :=
  forall j, j < K ->
    count * K + j < total /\
    exists n p,
      data_conc_reach_n n (init_data_state st0) (ww_data_pcs R total cs) (obs j) p /\
      lookup_dpc (ww_unit_role unit) p = Some (ww_unit_wgmma_tail R total cs unit (count * K + j)).

Lemma ww_block_spec_opv : forall kind s grid base a b bid K count st,
  st / 4 < K ->
  let cs := ww_block_spec kind s grid base a b bid K in
  let tile0 := ww_unit_tile s grid (2 * bid) count in
  let tile1 := ww_unit_tile s grid (2 * bid + 1) count in
  ww_slot_image (Some (ww_opv cs 0 (count * K + st / 4))) (st mod 4) =
    ww_spec_image_a0 kind s grid base tile0 tile1 a b st /\
  ww_slot_image (Some (ww_opv cs 1 (count * K + st / 4))) (st mod 4) =
    ww_spec_image_a1 kind s grid base tile0 tile1 a b st /\
  ww_slot_image (Some (ww_opv cs 2 (count * K + st / 4))) (st mod 4) =
    ww_spec_image_b kind s grid base tile0 tile1 a b st.
Proof.
  intros kind s grid base a b bid K count st Hj cs tile0 tile1.
  assert (Hd : (count * K + st / 4) / K = count).
  { rewrite Nat.add_comm, Nat.div_add, Nat.div_small by lia. reflexivity. }
  assert (Hm : (count * K + st / 4) mod K = st / 4).
  { rewrite Nat.add_comm, Nat.Div0.mod_add, Nat.mod_small by lia. reflexivity. }
  unfold ww_slot_image, ww_opv, cs, ww_block_spec, ww_spec_image_a0, ww_spec_image_a1,
    ww_spec_image_b, ww_round_and_swizzle, tile0, tile1.
  cbn [cs_raw cs_cvt wos_a0 wos_a1 wos_b]. rewrite Hd, Hm.
  split_and; reflexivity.
Qed.

(** Observed = spec, read off the reached data states via [ww_wgmma_reads_staged]. *)
Lemma ww_observed_spec : forall kind s grid base a b R K ntiles st0 unit count obs st,
  R >= 2 ->
  wgmma_conc_inv R (ntiles * K) st0 (wgmma_conc_pcs R (ntiles * K)) ->
  ww_unit_observes R (ntiles * K) (ww_block_spec kind s grid base a b (unit / 2) K) st0
    unit count K obs ->
  st < 4 * K ->
  let tile0 := ww_unit_tile s grid (2 * (unit / 2)) count in
  let tile1 := ww_unit_tile s grid (2 * (unit / 2) + 1) count in
  ww_observed_image_a R unit count K obs st =
    (if Nat.eqb (unit mod 2) 0 then ww_spec_image_a0 kind s grid base tile0 tile1 a b st
     else ww_spec_image_a1 kind s grid base tile0 tile1 a b st) /\
  ww_observed_image_b R count K obs st = ww_spec_image_b kind s grid base tile0 tile1 a b st.
Proof.
  intros kind s grid base a b R K ntiles st0 unit count obs st HR Hinit Hobs Hst tile0 tile1.
  assert (Hj : st / 4 < K) by (apply Nat.Div0.div_lt_upper_bound; lia).
  destruct (Hobs (st / 4) Hj) as (Hlt & n & p & Hr & Hlk).
  destruct (ww_wgmma_reads_staged R (ntiles * K) _ st0 n (obs (st / 4)) p HR Hinit Hr) as [R0 R1].
  destruct (ww_block_spec_opv kind s grid base a b (unit / 2) K count st Hj) as (E0 & E1 & E2).
  unfold ww_observed_image_a, ww_observed_image_b, ww_unit_a_slot.
  unfold ww_unit_role, ww_unit_wgmma_tail in Hlk.
  destruct (Nat.eqb (unit mod 2) 0).
  - destruct (R0 _ Hlt Hlk) as [Ha Hb]. rewrite Ha, Hb. split; assumption.
  - destruct (R1 _ Hlt Hlk) as [Ha Hb]. rewrite Ha, Hb. split; assumption.
Qed.

(** ** 8. End-to-End Refinement ([EpochMachine ⊑ WgmmaWideContraction])

    A unit's tile step consumes the operand images OBSERVED in data states
    reached by its block's two-ring pipeline ([ww_unit_observes]); block
    [bid] runs [ww_data_pcs R (ntiles * K) (ww_block_spec ... bid K)] from
    epoch state [st0 bid]. *)

Inductive ww_epoch_tile_step
    (native : mma_tf32_dot -> Z -> Prop) (narrow : bool)
    (s : wg_shape) (grid : nat) (base : Z) (a b : nat -> Z)
    (R K ntiles : nat) (st0 : nat -> epoch_state)
    : nat -> wg_state -> wg_state -> Prop :=
| WwEpochTileStep : forall unit state value obs,
    unit < ww_units grid ->
    let count := wg_progress state unit in
    let tile := ww_unit_tile s grid unit count in
    let kind := ww_single_kind narrow in
    let plan := ww_plan kind s grid base in
    ww_block_tile grid unit count < ww_block_tiles s ->
    tile < wg_tiles s ->
    ww_unit_observes R (ntiles * K) (ww_block_spec kind s grid base a b (unit / 2) K)
      (st0 (unit / 2)) unit count K obs ->
    wg_tile_values native s plan a b tile
      (ww_observed_image_a R unit count K obs)
      (ww_observed_image_b R count K obs) value ->
    ww_epoch_tile_step native narrow s grid base a b R K ntiles st0 unit state
      {| wg_progress := wg_set_progress (wg_progress state) unit (S count);
         wg_log := rev (wg_tile_outputs s tile value) ++ wg_log state |}.

Inductive ww_epoch_tile_run
    (native : mma_tf32_dot -> Z -> Prop) (narrow : bool)
    (s : wg_shape) (grid : nat) (base : Z) (a b : nat -> Z)
    (R K ntiles : nat) (st0 : nat -> epoch_state)
    : list nat -> wg_state -> wg_state -> Prop :=
| WwEpochRunDone : forall state,
    ww_epoch_tile_run native narrow s grid base a b R K ntiles st0 [] state state
| WwEpochRunStep : forall unit rest state mid final,
    ww_epoch_tile_step native narrow s grid base a b R K ntiles st0 unit state mid ->
    ww_epoch_tile_run native narrow s grid base a b R K ntiles st0 rest mid final ->
    ww_epoch_tile_run native narrow s grid base a b R K ntiles st0 (unit :: rest) state final.

Lemma ww_epoch_step_refines_ww_step :
  forall native narrow s grid base a b R K ntiles st0 unit st st',
    let kind := ww_single_kind narrow in
    let plan := ww_plan kind s grid base in
    R >= 2 -> wg_steps s <= 4 * K ->
    (forall bid, wgmma_conc_inv R (ntiles * K) (st0 bid) (wgmma_conc_pcs R (ntiles * K))) ->
    wg_tile_n s = ww_tile_n kind ->
    ww_base_validb kind base = true ->
    ww_epoch_tile_step native narrow s grid base a b R K ntiles st0 unit st st' ->
    ww_step native s plan grid a b unit st st'.
Proof.
  intros native narrow s grid base a b R K ntiles st0 unit st st' kind plan
    HR HK Hinit Htn Hbase Hstep.
  destruct Hstep as [unit st value obs Hunit count tile kind0 plan0 Hbt Htile Hobs Hvals].
  set (bid := unit / 2) in *.
  assert (Hc : 0 < wg_col_tiles s).
  { destruct (Nat.eq_dec (wg_col_tiles s) 0) as [Ec | Hnz]; [|lia].
    unfold wg_tiles in Htile. rewrite Ec in Htile. lia. }
  destruct (ww_spec_images_staged narrow s grid base a b bid count Htn Hc Hbase)
    as [Hst0 Hst1].
  pose proof (Nat.div_mod unit 2 ltac:(lia)) as Hdm.
  pose proof (Nat.mod_upper_bound unit 2 ltac:(lia)) as Hm2.
  econstructor; [exact Hunit | exact Hbt | exact Htile | | exact Hvals].
  intros q Hq.
  destruct (ww_observed_spec kind s grid base a b R K ntiles (st0 bid) unit count obs q
              HR (Hinit bid) Hobs ltac:(lia)) as [Ea Eb].
  fold bid in Ea, Eb. rewrite Ea, Eb.
  destruct (unit mod 2) as [|[|?]] eqn:Em; [| | lia]; cbn [Nat.eqb].
  - replace (ww_unit_tile s grid unit (wg_progress st unit))
      with (ww_unit_tile s grid (2 * bid) count)
      by (unfold count; f_equal; lia).
    exact (Hst0 q Hq).
  - replace (ww_unit_tile s grid unit (wg_progress st unit))
      with (ww_unit_tile s grid (2 * bid + 1) count)
      by (unfold count; f_equal; lia).
    exact (Hst1 q Hq).
Qed.

(** Headline refinement: every epoch tile run whose operand images are those
    read from reached concurrent data states is a run of
    [spec/machine/WgmmaWideContraction.v]'s [ww_run]. *)
Theorem ww_epoch_refines_tile_machine :
  forall native narrow s grid base a b R K ntiles st0 actions st_init st_final,
    let kind := ww_single_kind narrow in
    let plan := ww_plan kind s grid base in
    R >= 2 -> wg_steps s <= 4 * K ->
    (forall bid, wgmma_conc_inv R (ntiles * K) (st0 bid) (wgmma_conc_pcs R (ntiles * K))) ->
    wg_tile_n s = ww_tile_n kind ->
    ww_base_validb kind base = true ->
    ww_epoch_tile_run native narrow s grid base a b R K ntiles st0 actions st_init st_final ->
    ww_run native s plan grid a b actions st_init st_final.
Proof.
  intros native narrow s grid base a b R K ntiles st0 actions st_init st_final kind plan
    HR HK Hinit Htn Hbase Hrun.
  induction Hrun as [st | unit rest st mid final Hstep _ IH].
  - constructor.
  - econstructor.
    + exact (ww_epoch_step_refines_ww_step native narrow s grid base a b R K ntiles st0
               unit st mid HR HK Hinit Htn Hbase Hstep).
    + exact IH.
Qed.

(** ** 9. Axiom-Freedom Verification

   Print Assumptions ww_wgmma_reads_staged.
   Print Assumptions ww_every_interleaving_reads_staged.
   Print Assumptions ww_two_ring_hazard_free.
   Print Assumptions ww_epoch_refines_tile_machine. *)
