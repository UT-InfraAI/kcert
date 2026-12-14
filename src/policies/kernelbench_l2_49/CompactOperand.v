(** The normalized im2col producer supplies the same input operand as the
    existing padded phase at each live position. This binds the geometry
    change to the established TF32 source word relation. *)
From Stdlib Require Import ZArith.ZArith Arith.PeanoNat Bool.Bool setoid_ring.ArithRing Lia.
From Kcert.Spec.machine Require Import Tf32ConvContraction WgmmaConvVolume.
From Kcert.Spec.target Require Import TmaIm2col5.
From Kcert.Analyses.numerics Require Import WgmmaVolumeWord WgmmaPhaseConv PhaseTailLayout.
From Kcert.Policies.kernelbench_l2_49 Require Import CompactIm2col.

Open Scope nat_scope.

Definition l49_phase_shape pd ph pw :=
  wp3_shape 32 64 16 32 32 (S pd) (S ph) (S pw).

Definition l49_padded_position pd ph pw d h w :=
  wp3_pos 32 32 (S ph) (S pw) (d+pd) (h+ph) (w+pw).

Definition l49_compact_input b d h w channel :=
  (((b*16+d)*32+h)*32+w)*32+channel.

Definition l49_compact_pixel b d h w := ((b*16+d)*32+h)*32+w.

Lemma l49_padded_operand :
  forall pd ph pw b d h w kd kh kw channel source,
  pd < 2 -> ph < 2 -> pw < 2 ->
  d < 16 -> h < 32 -> w < 32 ->
  kd < S pd -> kh < S ph -> kw < S pw -> channel < 32 ->
  let shape := l49_phase_shape pd ph pw in
  let pos := l49_padded_position pd ph pw d h w in
  let term := wp3_index (S ph) (S pw) 32 kd kh kw channel in
  (if tg_insideb shape pos term then source (tg_input_index shape b pos term) else 0%Z) =
  if (d+kd <? 16) && (h+kh <? 32) && (w+kw <? 32)
  then source (l49_compact_input b (d+kd) (h+kh) (w+kw) channel)
  else 0%Z.
Proof.
  intros pd ph pw b d h w kd kh kw channel source D H W RowD RowH RowW KD KH KW C shape pos term.
  destruct (wp3_decode 32 64 16 32 32 (S pd) (S ph) (S pw)
    (d+pd) (h+ph) (w+pw) kd kh kw channel b 0
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) KD KH KW C)
    as [Inside [_ Input]].
  unfold shape, pos, l49_phase_shape, l49_padded_position.
  fold term in Inside, Input.
  rewrite Inside.
  assert (Axis : forall extent phase position tap, phase < 2 ->
    wpc_inside extent (S phase) (position+phase) tap = (position+tap <? extent)).
  { intros. destruct (l49_phase_axis_taps phase H0) as [Taps Offset].
    pose proof (proj1 (l49_phase_axis_crop extent phase position tap H0)) as Crop.
    now rewrite Taps, Offset in Crop. }
  rewrite !Axis by assumption.
  destruct ((d+kd <? 16) && (h+kh <? 32) && (w+kw <? 32)) eqn:Live; [|reflexivity].
  apply andb_true_iff in Live as [_ Last].
  rewrite Input by (rewrite Axis by assumption; exact Last).
  unfold l49_compact_input, wp3_input_coord.
  replace (d + pd + kd - (S pd - 1)) with (d+kd) by lia.
  replace (h + ph + kh - (S ph - 1)) with (h+kh) by lia.
  replace (w + pw + kw - (S pw - 1)) with (w+kw) by lia.
  reflexivity.
Qed.

Lemma l49_compact_pixel_digits :
  forall b d h w, d < 16 -> h < 32 -> w < 32 ->
  let p := l49_compact_pixel b d h w in
  p / 16384 = b /\ (p / 1024) mod 16 = d /\
  (p / 32) mod 32 = h /\ p mod 32 = w.
Proof.
  intros b d h w D H W p.
  unfold p, l49_compact_pixel.
  destruct (pt_divmod ((b*16+d)*32+h) 32 w W) as [Wd Wr].
  destruct (pt_divmod (b*16+d) 32 h H) as [Hd Hr].
  destruct (pt_divmod b 16 d D) as [Bd Br].
  assert (Hstep : (((b*16+d)*32+h)*32+w)/1024 = b*16+d).
  { change 1024 with (32*32). rewrite <- Nat.Div0.div_div, Wd. exact Hd. }
  assert (Dstep : (((b*16+d)*32+h)*32+w)/16384 = b).
  { change 16384 with (1024*16). rewrite <- Nat.Div0.div_div, Hstep. exact Bd. }
  now rewrite Wd, Wr, Hr, Hstep, Dstep, Br.
Qed.

(** Byte/element arithmetic is read through the existing rank-five map.
    The caller's input and output views are separate from these coordinates. *)
Theorem l49_im2col_reads_source_operand :
  forall volumes destination first row pd ph pw b d h w kd kh kw channel source,
  b < volumes -> pd < 2 -> ph < 2 -> pw < 2 ->
  d < 16 -> h < 32 -> w < 32 ->
  kd < S pd -> kh < S ph -> kw < S pw -> channel < 32 ->
  (first + row = Z.of_nat (l49_compact_pixel b d h w))%Z ->
  let shape := l49_phase_shape pd ph pw in
  let pos := l49_padded_position pd ph pw d h w in
  let term := wp3_index (S ph) (S pw) 32 kd kh kw channel in
  i5_value (l49_im2col_map (Z.of_nat volumes)) (fun word => source (Z.to_nat word))
    (l49_im2col_load destination first (Z.of_nat kw) (Z.of_nat kh) (Z.of_nat kd))
    row (Z.of_nat channel) =
  if tg_insideb shape pos term then source (tg_input_index shape b pos term) else 0%Z.
Proof.
  intros volumes destination first row pd ph pw b d h w kd kh kw channel source
    B D H W RowD RowH RowW KD KH KW C Location shape pos term.
  unfold shape, pos, term.
  rewrite (l49_padded_operand pd ph pw b d h w kd kh kw channel source
    D H W RowD RowH RowW KD KH KW C).
  unfold i5_value. rewrite l49_im2col_element. cbv zeta. rewrite Location.
  destruct (l49_compact_pixel_digits b d h w RowD RowH RowW) as [Batch [Depth [Height Width]]].
  cbv zeta in Batch, Depth, Height, Width.
  change 16384%Z with (Z.of_nat 16384); change 1024%Z with (Z.of_nat 1024).
  change 16%Z with (Z.of_nat 16); change 32%Z with (Z.of_nat 32).
  rewrite <-!Nat2Z.inj_div, <-!Nat2Z.inj_mod.
  rewrite Batch, Depth, Height, Width.
  assert (Volume : (Z.of_nat b <? Z.of_nat volumes)%Z = true) by (apply Z.ltb_lt;lia).
  rewrite Volume, <-!Nat2Z.inj_add.
  assert (Nonnegative : forall n, (0 <=? Z.of_nat n)%Z = true) by
    (intros;apply Z.leb_le;lia).
  rewrite !Nonnegative. cbn [andb].
  assert (Ltb : forall a b, (Z.of_nat a <? Z.of_nat b)%Z = (a <? b)%nat).
  { intros lhs rhs. destruct (Nat.ltb_spec lhs rhs); [apply Z.ltb_lt|apply Z.ltb_ge]; lia. }
  rewrite !Ltb, !Bool.andb_true_r.
  destruct (_ && _ && _) eqn:Inside; [|reflexivity].
  unfold l49_compact_input.
  change 16%Z with (Z.of_nat 16); change 32%Z with (Z.of_nat 32).
  repeat first [ rewrite <- Nat2Z.inj_mul | rewrite <- Nat2Z.inj_add ].
  rewrite Nat2Z.id. reflexivity.
Qed.

Definition l49_term_count pd ph pw := S pd*S ph*S pw*32.

Lemma l49_term_count_is_contraction : forall pd ph pw,
  tg_terms (l49_phase_shape pd ph pw)=l49_term_count pd ph pw.
Proof.
  intros. change (1*(S pd*S ph*(S pw*32)) = S pd*S ph*S pw*32). nia.
Qed.

Lemma l49_term_digits : forall pd ph pw term,
  term<l49_term_count pd ph pw ->
  let t:=term/32 in let channel:=term mod 32 in
  let w:=t mod S pw in let q:=t/S pw in let h:=q mod S ph in let d:=q/S ph in
  d<S pd /\ h<S ph /\ w<S pw /\ channel<32 /\
    term=wp3_index (S ph) (S pw) 32 d h w channel.
Proof.
  intros pd ph pw term Range t channel w q h d.
  assert (Tap:t<S pd*S ph*S pw) by (unfold t;apply Nat.Div0.div_lt_upper_bound;unfold l49_term_count in Range;nia).
  assert (Row:q<S pd*S ph).
  { unfold q. apply Nat.Div0.div_lt_upper_bound. nia. }
  split; [unfold d;apply Nat.Div0.div_lt_upper_bound;nia|].
  split; [apply Nat.mod_upper_bound;lia|]. split; [apply Nat.mod_upper_bound;lia|].
  split; [apply Nat.mod_upper_bound;lia|].
  pose proof (Nat.div_mod_eq term 32) as T. fold t channel in T.
  pose proof (Nat.div_mod_eq t (S pw)) as W. fold q w in W.
  pose proof (Nat.div_mod_eq q (S ph)) as H. fold d h in H.
  unfold wp3_index. nia.
Qed.

Theorem l49_flat_im2col_load_is_padded_source :
  forall volumes destination first row pd ph pw batch d h w term source,
  batch<volumes -> pd<2 -> ph<2 -> pw<2 -> d<16 -> h<32 -> w<32 ->
  term<tg_terms (l49_phase_shape pd ph pw) ->
  (first+row=Z.of_nat (l49_compact_pixel batch d h w))%Z ->
  let tap:=term/32 in let channel:=term mod 32 in
  let kw:=tap mod S pw in let kh:=tap/S pw mod S ph in let kd:=tap/S pw/S ph in
  i5_value (l49_im2col_map (Z.of_nat volumes)) (fun word=>source (Z.to_nat word))
    (l49_im2col_load destination first (Z.of_nat kw) (Z.of_nat kh) (Z.of_nat kd))
    row (Z.of_nat channel) =
  wcv_raw (l49_phase_shape pd ph pw) source batch (l49_padded_position pd ph pw d h w) term.
Proof.
  intros volumes destination first row pd ph pw batch d h w term source
    B PD PH PW D H W K Location tap channel kw kh kd.
  assert (Bound:term<l49_term_count pd ph pw) by (rewrite <-l49_term_count_is_contraction;exact K).
  destruct (l49_term_digits pd ph pw term Bound) as [KD [KH [KW [C Index]]]].
  cbv zeta in KD,KH,KW,C,Index. fold tap channel kw kh kd in KD,KH,KW,C,Index.
  unfold wcv_raw. rewrite (proj2 (Nat.ltb_lt _ _) K). cbn [andb].
  rewrite Index. now apply l49_im2col_reads_source_operand.
Qed.

Definition l49_source_position pd ph pw position :=
  l49_padded_position pd ph pw (position/1024) ((position/32) mod 32) (position mod 32).

Lemma l49_source_position_in_plane : forall pd ph pw position,
  pd<2 -> ph<2 -> pw<2 -> position<16384 ->
  l49_source_position pd ph pw position<tg_out_plane (l49_phase_shape pd ph pw).
Proof.
  intros pd ph pw position PD PH PW P.
  assert (Plane : tg_out_plane (l49_phase_shape pd ph pw)=(16+pd)*(32+ph)*(32+pw)).
  { destruct pd as [|[|pd]], ph as [|[|ph]], pw as [|[|pw]]; try lia; vm_compute; reflexivity. }
  rewrite Plane. unfold l49_source_position,l49_padded_position,wp3_pos.
  replace (32+S ph-1) with (32+ph) by lia.
  replace (32+S pw-1) with (32+pw) by lia.
  assert (D:position/1024<16).
  { apply Nat.Div0.div_lt_upper_bound. exact P. }
  apply pt_digit_bound; [apply pt_digit_bound|].
  - lia.
  - pose proof (Nat.mod_upper_bound (position/32) 32 ltac:(lia)). lia.
  - pose proof (Nat.mod_upper_bound position 32 ltac:(lia)). lia.
Qed.

Lemma l49_pixel_coordinates : forall pixel,
  let local:=pixel mod 16384 in
  l49_compact_pixel (pixel/16384) (local/1024) ((local/32) mod 32) (local mod 32)=pixel.
Proof.
  intros pixel local.
  assert (Local:local<16384) by (apply Nat.mod_upper_bound;vm_compute;discriminate).
  change (local < pt_volume (pt_coords 16 32 32)) in Local.
  destruct (pt_decode (pt_coords 16 32 32) local Local) as [_ Packed].
  unfold pt_pack,pt_unpack in Packed. cbn [pt_d pt_h pt_w] in Packed.
  rewrite Nat.Div0.div_div in Packed.
  change ((local/1024*32+(local/32 mod 32))*32+local mod 32=local) in Packed.
  unfold l49_compact_pixel.
  pose proof (Nat.div_mod_eq pixel 16384) as Decomposed. fold local in Decomposed.
  replace (((pixel/16384*16+local/1024)*32+(local/32) mod 32)*32+local mod 32) with
    ((16*32*32)*(pixel/16384)+((local/1024*32+(local/32) mod 32)*32+local mod 32)) by ring.
  rewrite Packed. exact (eq_sym Decomposed).
Qed.

Lemma l49_contraction_steps_exact : forall pd ph pw,
  pd<2 -> ph<2 -> pw<2 ->
  8*tg_steps (l49_phase_shape pd ph pw)=tg_terms (l49_phase_shape pd ph pw).
Proof.
  intros pd ph pw PD PH PW.
  destruct pd as [|[|pd]], ph as [|[|ph]], pw as [|[|pw]]; try lia; vm_compute; reflexivity.
Qed.
