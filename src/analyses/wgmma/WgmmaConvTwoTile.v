(** * The two-tile plan of the guard-free im2col [wgmma] convolution (study/compiler_requests/gh200-l1-65-oc64)
    The im2col form ([wc_im2colb], analyses/wgmma/WgmmaConvPlan.v) at [OC = 64] with two [128 x 64] machine tiles per
    consumer warpgroup, requested by [contraction.tf32_wgmma [grid] ["conv-premised-2t"]] (emit/WgmmaConvPrinter.v,
    [wc_t2_threads]).

    A printed block runs four machine blocks: its consumer [j] runs the machine tiles [4*T + 2*j] and
    [4*T + 2*j + 1] of its super tile [T] (the [512] output positions from [512*T]), as four [m64n64k8] chains, so the
    machine grid is four times the launch grid. Per chunk (one tap, [32] channels) the producer stages, in one ring
    stage of [wc2_stage_bytes] (72 KB):
    - at stage byte [0], the [256]-pixel im2col box of the positions [512*T .. 512*T + 255] (consumer 0's tiles);
    - at stage byte [32768], the weight box ([64] channels by [32] words), the B tile of every unit of the stage;
    - at stage byte [40960] ([wc2_box_bytes]), the im2col box of the positions [512*T + 256 ..] (consumer 1's tiles).
    So box [q = (t/2) mod 2] of a stage holds the machine tiles [2*(t/2)] and [2*(t/2) + 1], which is the one-tile
    form's super tile [t/2] (the same load coordinates, analyses/numerics/WgmmaConvIm2col.v [wc_i2_load]), at the
    destination [wc2_box_base]; inside a box, unit tile [ut = 2*t + half] reads the rows [64*(ut mod 4) ..], as in the
    one-tile form. The weight box lands at the one-tile form's byte [32768], so the two forms describe the same tensor
    maps. The ring has [wc2_stages = 3] stages.

    The plan ([wc2_plan]) gives the descriptors of every unit tile and step, at a machine grid [grid] (four times the
    launch grid): the stage of step [st] of the [t/grid]-th tile of its machine block is
    [((t/grid)*42 + st/4) mod 3] for a 42-chunk tile, as the one-tile form's [wc_stage] with three stages. *)
From Stdlib Require Import ZArith.ZArith Lists.List Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.machine Require Import Tf32ConvContraction WgmmaTf32Contraction WgmmaConvContraction WgmmaConvVolume.
From Kcert.Analyses.wgmma Require Import WgmmaLayout WgmmaConvPlan WgmmaConvImages.
Import ListNotations.
Open Scope nat_scope.

(** ** The shapes: the planar im2col form at [OC = 64] *)
Definition wc2_shapeb (s:tg_shape) := wc_im2colb s && Nat.eqb (tg_out_channels s) 64 && Nat.eqb (tg_depth s) 1.

(** ** The ring *)
Definition wc2_stages : nat := 3.
(** Box 0 and the weight box: [32768 + 8192] bytes; box 1 starts there. *)
Definition wc2_box_bytes : Z := 40960.
Definition wc2_b_offset : Z := 32768.
Definition wc2_stage_bytes : Z := 73728.
Definition wc2_ring_bytes : Z := (Z.of_nat wc2_stages*wc2_stage_bytes)%Z.
(** The ring stage of step [st] of the [t/grid]-th tile of its machine block. *)
Definition wc2_stage s grid t st := ((t/grid)*wc_tile_stages s+st/wc_stage_steps s) mod wc2_stages.
Definition wc2_stage_base (base:Z) stage : Z := (base+Z.of_nat stage*wc2_stage_bytes)%Z.
(** The destination of the im2col box that holds machine tile [t]: box [(t/2) mod 2] of its stage. *)
Definition wc2_box_base s grid (base:Z) t st : Z :=
  (wc2_stage_base base (wc2_stage s grid t st)+wc2_box_bytes*Z.of_nat ((t/2) mod 2))%Z.

(** ** Descriptors and the plan
    Unit tile [ut = 2*t + half]: rows of [128] bytes, 8-row groups [1024] bytes apart (SBO [64]), the 128-byte
    swizzle; K slice [wc_slice s st] of the chunk. *)
Definition wc2_a_descriptor s grid (base:Z) ut st : wg_descriptor :=
  {|wg_start:=((wc2_box_base s grid base (ut/2) st+8192*Z.of_nat (ut mod 4)+32*Z.of_nat (wc_slice s st))/16)%Z;
    wg_leading:=1;wg_stride:=64;wg_base_offset:=0;wg_swizzle_mode:=WgSwizzle128|}.
Definition wc2_b_descriptor s grid (base:Z) ut st : wg_descriptor :=
  {|wg_start:=((wc2_stage_base base (wc2_stage s grid (ut/2) st)+wc2_b_offset+32*Z.of_nat (wc_slice s st))/16)%Z;
    wg_leading:=1;wg_stride:=64;wg_base_offset:=0;wg_swizzle_mode:=WgSwizzle128|}.
Definition wc2_plan s grid (base:Z) : wg_plan :=
  {|wg_plan_a:=wc2_a_descriptor s grid base;wg_plan_b:=wc2_b_descriptor s grid base|}.
Definition wc2_base_validb (base:Z) :=
  (0<=?base)%Z && (base mod 1024=?0)%Z && (base+wc2_ring_bytes<=?2^18)%Z.

Lemma wc2_base_valid_facts : forall base,wc2_base_validb base=true ->
  (0<=base /\ base mod 1024=0 /\ base+221184<=2^18)%Z.
Proof.
  intros base V;unfold wc2_base_validb in V;repeat rewrite andb_true_iff in V.
  destruct V as [[A B] C];apply Z.leb_le in A,C;apply Z.eqb_eq in B;unfold wc2_ring_bytes in C;cbn in C;lia.
Qed.
Lemma wc2_zero_base : wc2_base_validb 0=true.
Proof. reflexivity. Qed.

Lemma wc2_stage_bound : forall s grid t st,wc2_stage s grid t st<wc2_stages.
Proof. intros;unfold wc2_stage;apply Nat.mod_upper_bound;unfold wc2_stages;lia. Qed.

(** The box base is a 1024-byte multiple, and the box and the [32] KB it holds lie in the ring. *)
Lemma wc2_box_base_facts : forall s grid base t st,wc2_base_validb base=true ->
  let d:=wc2_box_base s grid base t st in (0<=d /\ d mod 1024=0 /\ d+32768<=2^18)%Z.
Proof.
  intros s grid base t st V d.
  destruct (wc2_base_valid_facts base V) as [B0 [BA Fit]].
  pose proof (wc2_stage_bound s grid t st) as St;unfold wc2_stages in St.
  pose proof (Nat.mod_upper_bound (t/2) 2 ltac:(lia)) as Q.
  unfold d,wc2_box_base,wc2_stage_base,wc2_stage_bytes,wc2_box_bytes.
  set (k:=wc2_stage s grid t st) in *;set (q:=(t/2) mod 2) in *.
  assert (Kz:(0<=Z.of_nat k<=2)%Z) by lia.
  assert (Qz:(0<=Z.of_nat q<=1)%Z) by lia.
  split;[nia|split;[|nia]].
  assert (Eq:(base+Z.of_nat k*73728+40960*Z.of_nat q=(base/1024+72*Z.of_nat k+40*Z.of_nat q)*1024)%Z)
    by (pose proof (Z.div_mod base 1024 ltac:(lia));lia).
  rewrite Eq,Z_mod_mult;reflexivity.
Qed.

(** ** Images: every descriptor of the plan at a non-negative base is in the class of
    analyses/wgmma/WgmmaConvImages.v (the 128-byte swizzle, SBO [8*128] bytes), so images exist at its addresses. *)
Lemma wc2_plan_image_descriptors : forall s grid base ut st,(0<=base)%Z ->
  wc_image_descriptor (wg_plan_a (wc2_plan s grid base) ut st) /\
  wc_image_descriptor (wg_plan_b (wc2_plan s grid base) ut st).
Proof.
  intros s grid base ut st B0.
  unfold wc_image_descriptor;cbn [wg_plan_a wg_plan_b wc2_plan].
  unfold wc2_a_descriptor,wc2_b_descriptor,wc2_box_base,wc2_stage_base,wc2_stage_bytes,wc2_box_bytes,wc2_b_offset;
    cbn [wg_swizzle_mode wg_start wg_stride wg_swizzle_width].
  repeat split;try (right;reflexivity);apply Z.div_pos;nia.
Qed.

Lemma wc2_raw_images : forall s grid a w t half,
  exists ia ib,wcv_staged_with s a (wc2_plan s grid 0) w t half ia ib.
Proof.
  intros s grid a w t half.
  set (p:=wc_unit_plan (wc2_plan s grid 0) (wc_unit_tile t half)).
  exists (fun st=>wg_image (wg_plan_a p 0 st) 64
    (fun m k=>a (wg_index (wc_unit_shape s) m (8*st+k)))),
    (fun st=>wg_image (wg_plan_b p 0 st) (tg_out_channels s)
    (fun n k=>wc_unit_b s w (wg_index (wc_unit_shape s) n (8*st+k)))).
  intros st St;destruct (wc2_plan_image_descriptors s grid 0 (wc_unit_tile t half) st ltac:(lia)) as [A B].
  split;intros;rewrite wc_image_lookup by assumption;reflexivity.
Qed.

Lemma wc2_rounded_images : forall s g rows grid w x t half,
  exists ia ib,wc_staged s g rows (wc2_plan s grid 0) w x t half ia ib.
Proof.
  intros s g rows grid w x t half.
  set (u:=wc_unit_shape s);set (p:=wc_unit_plan (wc2_plan s grid 0) (wc_unit_tile t half)).
  exists (fun st=>wg_image (wg_plan_a p 0 st) 64
    (fun m k=>wg_a_word u (wc_unit_a s g rows x t half) 0 m (8*st+k))),
    (fun st=>wg_image (wg_plan_b p 0 st) (wg_tile_n u)
    (fun n k=>wg_b_word u (wc_unit_b s w) 0 n (8*st+k))).
  intros st St;destruct (wc2_plan_image_descriptors s grid 0 (wc_unit_tile t half) st ltac:(lia)) as [A B].
  split;intros;rewrite wc_image_lookup by assumption;reflexivity.
Qed.
