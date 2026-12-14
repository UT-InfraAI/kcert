(** * The A operand of the two-tile im2col [wgmma] convolution, placed by TMA im2col loads
    (study/compiler_requests/gh200-l1-65-oc64)

    The two-tile plan (analyses/wgmma/WgmmaConvTwoTile.v, [wc2_plan]) stages, per chunk, two [256]-pixel im2col boxes
    in one ring stage. The box that holds machine tile [t] is the one-tile form's load of its super tile [t/2]
    (analyses/numerics/WgmmaConvIm2col.v, [wc_i2_load]: the same tensor coordinates and im2col offsets) at the
    destination [wc2_box_base] ([wc2_i2_load]); its placed values are the one-tile load's ([wc2_i2_value]), so the
    one-tile form's value lemma applies unchanged.

    Every load of the plan is in the class of the h100@v0 TMA im2col premise (spec/target/TmaIm2col.v,
    [wc2_i2_loads_in_class]: the one-tile map, a 1024-byte aligned destination inside the ring, the one-tile
    coordinates), so the premise's placement half ([i2_places] of [tma_im2col_conformance]) states that each load
    places its box ([wc2_i2_placed]). [wc2_im2col_a_reads_placed]: when the load of step [st] has placed its box, the
    word at every address the A descriptor of the two-tile plan reads for unit tile [2*t + half] and step [st] is the
    raw A word of the machine's unit instance ([wc_unit_a]). The device stages the rows of dead slots as well; the
    machine's image is the device's with [+0] at their A addresses ([wc2_i2_patched]), and
    [wc2_im2col_a_staged_placed] states that it is the A part of the guard-free machine's staged image
    ([wcv_staged_with] of spec/machine/WgmmaConvUnguarded.v [wcf_staged]): the operand tile of the existing stage, so
    the guard-free numerical theorems apply to a run over [wc2_plan] unchanged. The weight box is a tiled TMA load, as
    in the other forms (a printer detail). No new premise.

    The placement is a hypothesis of these theorems, not the premise itself: a statement that names the premise must
    be listed in ci/hardware_hypothesis_policy.json (trusted text). The one-line instances under the premise are
    proposed in study/compiler_requests/gh200-l1-65-oc64/README.md for approval; they follow from
    [wc2_i2_loads_in_class] and [i2_places].

    Hypotheses of the device side, as for the one-tile form: the global words past the map's [N] images are [+0], and
    the machine tile starts below [N*OP]. *)
From Stdlib Require Import ZArith.ZArith Lists.List Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import FloatingBits.
From Kcert.Spec.target Require Import Tf32Numerics TmaIm2col.
From Kcert.Spec.machine Require Import Tf32MmaContraction Tf32ConvContraction WgmmaTf32Contraction WgmmaConvContraction
  WgmmaConvVolume.
From Kcert.Analyses.wgmma Require Import WgmmaLayout WgmmaConvPlan WgmmaConvImages WgmmaConvTwoTile.
From Kcert.Analyses.numerics Require Import WgmmaConvNumerics WgmmaConvIm2col.
Import ListNotations.
Open Scope nat_scope.

(** ** The loads: the one-tile coordinates at the box's destination *)
Definition wc2_i2_load s (base:Z) grid t st : im2col_load :=
  let l:=wc_i2_load s 0 grid t st in
  {|i2_dst:=wc2_box_base s grid base t st;i2_c:=i2_c l;i2_w:=i2_w l;i2_h:=i2_h l;i2_n:=i2_n l;
    i2_off_w:=i2_off_w l;i2_off_h:=i2_off_h l|}.

(** The placed values do not depend on the destination. *)
Lemma wc2_i2_value : forall m x s base grid t st i c,
  i2_value m x (wc2_i2_load s base grid t st) i c=i2_value m x (wc_i2_load s 0 grid t st) i c.
Proof. reflexivity. Qed.

(** ** The A descriptors read the placement addresses of the box *)
Lemma wc2_i2_address : forall s grid base t half st m kk,wc_i2_plan_facts s -> wc2_base_validb base=true -> half<2 ->
  m<64 -> kk<8 ->
  wg_k_address (wc2_a_descriptor s grid base (wc_unit_tile t half) st) m kk=
  i2_address (wc2_i2_load s base grid t st) (Z.of_nat (64*(2*(t mod 2)+half)+m)) (Z.of_nat (8*(st mod 4)+kk)).
Proof.
  intros s grid base t half st m kk F V H M K.
  destruct (wc2_box_base_facts s grid base t st V) as [D0 [DA _]].
  unfold wg_k_address,i2_address,wc2_a_descriptor,wc_unit_tile,wc2_i2_load;cbn [wg_start wg_stride wg_swizzle_mode i2_dst].
  rewrite (wipf_slice s F).
  unfold wg_linear_address;cbn [wg_start wg_stride wg_swizzle_mode wg_leading wg_swizzle_bits wg_swizzle_width].
  replace ((2*t+half)/2) with t by (replace (2*t+half) with (half+t*2) by lia;rewrite Nat.div_add by lia;
    rewrite Nat.div_small by lia;lia).
  rewrite (wc_i2_unit_mod t half H).
  set (S:=wc2_box_base s grid base t st) in *.
  set (u:=2*(t mod 2)+half).
  assert (Start:(16*((S+8192*Z.of_nat u+32*Z.of_nat (st mod 4))/16)=S+8192*Z.of_nat u+32*Z.of_nat (st mod 4))%Z).
  { assert (Sk:(S=1024*(S/1024))%Z) by (pose proof (Z.div_mod S 1024 ltac:(lia));lia).
    rewrite Sk;replace (1024*(S/1024)+8192*Z.of_nat u+32*Z.of_nat (st mod 4))%Z with
      ((64*(S/1024)+512*Z.of_nat u+2*Z.of_nat (st mod 4))*16)%Z by lia.
    rewrite Z.div_mul by lia;lia. }
  f_equal.
  rewrite Start.
  change (wg_swizzle_width WgSwizzle128) with 128%Z.
  pose proof (Nat.div_mod_eq m 8);pose proof (Nat.mod_upper_bound m 8 ltac:(lia)).
  rewrite !Nat2Z.inj_add,!Nat2Z.inj_mul.
  assert (Z.of_nat m=Z.of_nat (m/8)*8+Z.of_nat (m mod 8))%Z by lia.
  lia.
Qed.

(** ** The loads are in the premise's class *)
Lemma wc2_i2_load_valid : forall s N grid base t st,wc_i2_facts s -> tg_shape_validb s=true -> wc2_base_validb base=true ->
  st<tg_steps s -> 128*t<N*tg_out_plane s -> i2_load_validb (wc_i2_map s N) (wc2_i2_load s base grid t st)=true.
Proof.
  intros s N grid base t st F V B St Tl.
  assert (B0:wc_base_validb s 0=true)
    by (apply wc_printed_zero_base;destruct (wif_oc s F) as [E|[E|E]];rewrite E;auto).
  pose proof (wc_i2_load_valid s N grid 0 t st F V B0 St Tl) as L.
  destruct (wc2_box_base_facts s grid base t st B) as [D0 [DA DF]].
  unfold i2_load_validb,i2_offsetb in *;cbn [wc2_i2_load i2_dst i2_c i2_w i2_h i2_n i2_off_w i2_off_h] in *.
  repeat match goal with Hb:_ && _=true |- _=>apply andb_true_iff in Hb;destruct Hb end.
  repeat (apply andb_true_iff;split);try assumption.
  - apply Z.leb_le;exact D0.
  - apply Z.eqb_eq;exact DA.
  - apply Z.leb_le;unfold i2_tx_bytes,wc_i2_map;cbn [i2_pixels];lia.
Qed.

Lemma wc2_unit_steps : forall s,wg_steps (wc_unit_shape s)=tg_steps s.
Proof. exact wc_unit_steps_im2col. Qed.

(** ** The loads are in the premise's class, and what their placement gives *)
(** The map and every load of the plan are in the class of the TMA im2col premise ([i2_map_validb], [i2_load_validb],
    the map's [256] pixels per column), so [i2_places] of [tma_im2col_conformance] applies to each. *)
Lemma wc2_i2_loads_in_class : forall s N grid base t st,
  wc_i2_shapeb s=true -> wc_im2colb s=true -> tg_shape_validb s=true -> wc2_base_validb base=true ->
  st<tg_steps s -> 128*t<N*tg_out_plane s ->
  i2_map_validb (wc_i2_map s N)=true /\ i2_load_validb (wc_i2_map s N) (wc2_i2_load s base grid t st)=true /\
  i2_pixels (wc_i2_map s N)=256%Z.
Proof.
  intros s N grid base t st Sh I V B St Tl.
  pose proof (wc_i2_facts_of s Sh I) as F.
  assert (Np:0<N) by (destruct N;lia).
  split;[exact (wc_i2_map_valid s N F V Np)|split;[exact (wc2_i2_load_valid s N grid base t st F V B St Tl)|reflexivity]].
Qed.

(** Load [st] of machine tile [t] has placed its box in [image]: the premise's [i2_places] for that load. *)
Definition wc2_i2_placed s N (base:Z) grid (x:nat->Z) t st (image:Z->Z) : Prop :=
  forall i c,(0<=i<256)%Z -> (0<=c<32)%Z ->
    image (i2_address (wc2_i2_load s base grid t st) i c)=i2_value (wc_i2_map s N) (wc_i2_words x) (wc2_i2_load s base grid t st) i c.

(** A placed load gives the machine's A operand at every address the step's A descriptor reads. *)
Theorem wc2_im2col_a_reads_placed : forall s N grid base rows x t half st image,
  wc_i2_shapeb s=true -> wc_im2colb s=true -> tg_shape_validb s=true -> wc2_base_validb base=true ->
  half<2 -> st<tg_steps s -> (forall e,N*tg_plane s<=e -> x e=0%Z) ->
  wc2_i2_placed s N base grid x t st image ->
  forall m kk,m<64 -> kk<8 -> wc_slot_liveb s wc_i2_geometry rows t (64*half+m)=true ->
  image (wg_k_address (wc2_a_descriptor s grid base (wc_unit_tile t half) st) m kk)=
  wc_unit_a s wc_i2_geometry rows x t half (wg_index (wc_unit_shape s) m (8*st+kk)).
Proof.
  intros s N grid base rows x t half st image Sh I V B H St Beyond Placed m kk M K Live.
  pose proof (wc_i2_facts_of s Sh I) as F.
  rewrite (wc2_i2_address s grid base t half st m kk (wc_i2_plan_of s F) B H M K).
  assert (Ri:(0<=Z.of_nat (64*(2*(t mod 2)+half)+m)<256)%Z)
    by (pose proof (Nat.mod_upper_bound t 2 ltac:(lia));lia).
  assert (Ci:(0<=Z.of_nat (8*(st mod 4)+kk)<32)%Z) by (pose proof (Nat.mod_upper_bound st 4 ltac:(lia));lia).
  rewrite (Placed _ _ Ri Ci),wc2_i2_value.
  exact (wc_i2_value s N grid 0 rows x t half st m kk F V H M K St Live Beyond).
Qed.

(** The two-tile plan reads its A operands through [wc2_a_descriptor]. *)
Lemma wc2_plan_a : forall s grid base ut st,
  wg_plan_a (wc_unit_plan (wc2_plan s grid base) ut) 0 st=wc2_a_descriptor s grid base ut st.
Proof. reflexivity. Qed.

(** ** The machine's image: the device's, with [+0] at the A addresses of the dead slots *)
Definition wc2_i2_dead_addressb s grid base rows t half st (address:Z) : bool :=
  existsb (fun m=>negb (wc_slot_liveb s wc_i2_geometry rows t (64*half+m)) &&
    existsb (fun kk=>Z.eqb address (wg_k_address (wc2_a_descriptor s grid base (wc_unit_tile t half) st) m kk)) (seq 0 8))
    (seq 0 64).
Definition wc2_i2_patched s grid base rows t half (image_a:nat->Z->Z) st (address:Z) : Z :=
  if wc2_i2_dead_addressb s grid base rows t half st address then 0%Z else image_a st address.

Lemma wc2_i2_address_rows : forall s grid base t half st m kk m' kk',wc_i2_plan_facts s -> wc2_base_validb base=true ->
  half<2 -> m<64 -> kk<8 -> m'<64 -> kk'<8 ->
  wg_k_address (wc2_a_descriptor s grid base (wc_unit_tile t half) st) m kk=
  wg_k_address (wc2_a_descriptor s grid base (wc_unit_tile t half) st) m' kk' -> m=m'.
Proof.
  intros s grid base t half st m kk m' kk' F B H M K M' K' E.
  rewrite (wc2_i2_address s grid base t half st m kk F B H M K),(wc2_i2_address s grid base t half st m' kk' F B H M' K') in E.
  unfold i2_address in E.
  destruct (wc2_box_base_facts s grid base t st B) as [D0 _].
  assert (D0':(0<=i2_dst (wc2_i2_load s base grid t st))%Z) by exact D0.
  apply wg_xor_swizzle_injective in E;[|lia|lia|lia].
  pose proof (Nat.mod_upper_bound st 4 ltac:(lia)).
  lia.
Qed.

Lemma wc2_i2_patched_live : forall s grid base rows t half image_a st m kk,wc_i2_plan_facts s -> wc2_base_validb base=true ->
  half<2 -> m<64 -> kk<8 -> wc_slot_liveb s wc_i2_geometry rows t (64*half+m)=true ->
  let address:=wg_k_address (wc2_a_descriptor s grid base (wc_unit_tile t half) st) m kk in
  wc2_i2_patched s grid base rows t half image_a st address=image_a st address.
Proof.
  intros s grid base rows t half image_a st m kk F B H M K Live address.
  unfold wc2_i2_patched.
  destruct (wc2_i2_dead_addressb s grid base rows t half st address) eqn:Dead;[|reflexivity].
  exfalso;unfold wc2_i2_dead_addressb in Dead;apply existsb_exists in Dead as (m'&Hm'&Dead).
  apply andb_true_iff in Dead as (NL&Dead);apply existsb_exists in Dead as (kk'&Hkk'&Dead).
  apply in_seq in Hm',Hkk';apply Z.eqb_eq in Dead.
  pose proof (wc2_i2_address_rows s grid base t half st m kk m' kk' F B H M K ltac:(lia) ltac:(lia) Dead) as E.
  subst m';rewrite Live in NL;discriminate.
Qed.

Lemma wc2_i2_patched_dead : forall s grid base rows t half image_a st m kk,m<64 -> kk<8 ->
  wc_slot_liveb s wc_i2_geometry rows t (64*half+m)=false ->
  wc2_i2_patched s grid base rows t half image_a st
    (wg_k_address (wc2_a_descriptor s grid base (wc_unit_tile t half) st) m kk)=0%Z.
Proof.
  intros s grid base rows t half image_a st m kk M K Dead.
  unfold wc2_i2_patched.
  replace (wc2_i2_dead_addressb _ _ _ _ _ _ _ _) with true;[reflexivity|].
  symmetry;unfold wc2_i2_dead_addressb;apply existsb_exists;exists m;split;[apply in_seq;lia|].
  rewrite Dead;cbn [negb andb];apply existsb_exists;exists kk;split;[apply in_seq;lia|apply Z.eqb_refl].
Qed.

(** So, when every load of the tile has placed its box, the patched images of the loads are the A part of the
    guard-free machine's staged image of the unit ([wcv_staged_with] over the raw unit words [wc_unit_a],
    spec/machine/WgmmaConvUnguarded.v [wcf_staged]). *)
Theorem wc2_im2col_a_staged_placed : forall s N grid base rows x t half (image_a:nat->Z->Z),
  wc_i2_shapeb s=true -> wc_im2colb s=true -> tg_shape_validb s=true -> wc2_base_validb base=true ->
  half<2 -> (forall e,N*tg_plane s<=e -> x e=0%Z) ->
  (forall st,st<tg_steps s -> wc2_i2_placed s N base grid x t st (image_a st)) ->
  forall st,st<tg_steps s -> forall m k,m<64 -> k<8 ->
    wc2_i2_patched s grid base rows t half image_a st
      (wg_k_address (wg_plan_a (wc_unit_plan (wc2_plan s grid base) (wc_unit_tile t half)) 0 st) m k)=
    wc_unit_a s wc_i2_geometry rows x t half (wg_index (wc_unit_shape s) m (8*st+k)).
Proof.
  intros s N grid base rows x t half image_a Sh I V B H Beyond Placed st St m k M K.
  pose proof (wc_i2_facts_of s Sh I) as F.
  rewrite wc2_plan_a.
  assert (KD:8*st+k<wc_depth s) by (unfold wc_depth;lia).
  destruct (wc_slot_liveb s wc_i2_geometry rows t (64*half+m)) eqn:Live.
  2:{ rewrite (wc2_i2_patched_dead s grid base rows t half image_a st m k M K Live).
      destruct (wc_index_split s m (8*st+k) ltac:(lia) KD) as [Q R].
      unfold wc_unit_a;rewrite Q,R,Live;reflexivity. }
  rewrite (wc2_i2_patched_live s grid base rows t half image_a st m k (wc_i2_plan_of s F) B H M K Live).
  exact (wc2_im2col_a_reads_placed s N grid base rows x t half st (image_a st) Sh I V B H St Beyond (Placed st St)
    m k M K Live).
Qed.
