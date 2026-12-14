(** Two adjacent output columns share a stripe of K + stride NHWC packets.
    Each active channel of the four-word packet performs the original tap-order
    fold. Out-of-image taps supply positive zero to the FMA, including when the
    corresponding weight is non-finite. *)
From Stdlib Require Import ZArith List Bool Lia.
Import ListNotations.
Open Scope Z_scope.

Record dw_shape := {
  dw_batch : Z; dw_height : Z; dw_width : Z; dw_channels : Z;
  dw_kernel : Z; dw_stride : Z; dw_pad_h : Z; dw_pad_w : Z
}.

Definition dw_extent (input k stride pad : Z) :=
  (input + 2 * pad - k) / stride + 1.

Definition dw_validb s :=
  (0 <? dw_batch s) && (0 <? dw_height s) && (0 <? dw_width s) &&
  (0 <? dw_channels s) && (0 <=? dw_pad_h s) && (0 <=? dw_pad_w s) &&
  ((dw_kernel s =? 3) || (dw_kernel s =? 5)) &&
  ((dw_stride s =? 1) || (dw_stride s =? 2)) &&
  (0 <? dw_extent (dw_height s) (dw_kernel s) (dw_stride s) (dw_pad_h s)) &&
  (0 <? dw_extent (dw_width s) (dw_kernel s) (dw_stride s) (dw_pad_w s)).

Definition dw_nhwc h w channels b y x c := ((b*h+y)*w+x)*channels+c.
Definition dw_nchw h w channels b y x c := ((b*channels+c)*h+y)*w+x.

Lemma dw_nhwc_bounds : forall h w channels batch b y x c,
  0 <= b < batch -> 0 <= y < h -> 0 <= x < w -> 0 <= c < channels ->
  0 <= dw_nhwc h w channels b y x c < batch*h*w*channels.
Proof.
  intros. unfold dw_nhwc.
  assert (0 <= b*h+y < batch*h) by nia.
  assert (0 <= (b*h+y)*w+x < batch*h*w) by nia.
  nia.
Qed.

Lemma dw_packet_aligned : forall h w channels b y x packet,
  channels mod 4 = 0 ->
  dw_nhwc h w channels b y x (4*packet) mod 4 = 0.
Proof.
  intros. apply Z.mod_divide in H; [|lia].
  destruct H as [q ->]. unfold dw_nhwc.
  apply Z.mod_divide; [lia|]. exists (((b*h+y)*w+x)*q+packet). ring.
Qed.

(** Every output (x,c) has a unique worker (column pair, channel packet)
    and a unique position inside its worker, including short final tiles. *)
Theorem dw_owner : forall x c, 0 <= x -> 0 <= c ->
  2*(x/2) + x mod 2 = x /\ 4*(c/4) + c mod 4 = c /\
  0 <= x mod 2 < 2 /\ 0 <= c mod 4 < 4 /\
  forall pair packet side lane,
    0 <= side < 2 -> 0 <= lane < 4 ->
    2*pair+side = x -> 4*packet+lane = c ->
    pair = x/2 /\ packet = c/4 /\ side = x mod 2 /\ lane = c mod 4.
Proof.
  intros x c Hx Hc.
  pose proof (Z.div_mod x 2 ltac:(lia)).
  pose proof (Z.div_mod c 4 ltac:(lia)).
  pose proof (Z.mod_pos_bound x 2 ltac:(lia)).
  pose proof (Z.mod_pos_bound c 4 ltac:(lia)).
  repeat split; try lia.
Qed.

Lemma dw_stripe_bounds : forall k stride side kw,
  0 < stride -> 0 <= side < 2 -> 0 <= kw < k ->
  0 <= side*stride+kw < k+stride.
Proof. intros; nia. Qed.

(** The packet and lane decoder used for channels divisible by four. *)
Lemma dw_packet_decode : forall pixel packets packet lane,
  0 < packets -> 0 <= packet < packets -> 0 <= lane < 4 ->
  let i := pixel*(4*packets)+4*packet+lane in
  i / 4 / packets = pixel /\ i / 4 mod packets = packet /\
  4*(i / 4 mod packets) + i mod 4 = 4*packet+lane.
Proof.
  intros pixel packets packet lane P C L i.
  assert (Group : i/4 = pixel*packets+packet).
  { symmetry. apply Z.div_unique with (r:=lane); [left; lia|unfold i; ring]. }
  assert (Lane : i mod 4 = lane).
  { symmetry. apply Z.mod_unique with (q:=pixel*packets+packet); [left; lia|unfold i; ring]. }
  rewrite Group, Lane.
  assert (Site : (pixel*packets+packet)/packets = pixel).
  { symmetry. apply Z.div_unique with (r:=packet); [left; lia|ring]. }
  assert (Channel : (pixel*packets+packet) mod packets = packet).
  { symmetry. apply Z.mod_unique with (q:=pixel); [left; lia|ring]. }
  rewrite Site, Channel. auto.
Qed.

(** All halo loads have a valid wrapped address, even when padding exceeds
    the image extent. On a live tap that address is the requested coordinate. *)
Lemma dw_wrapped_axis : forall u pad extent,
  0 < extent ->
  let index := (u + (-pad mod extent)) mod extent in
  0 <= index < extent /\
  (pad <= u < pad + extent -> index = u-pad).
Proof.
  intros u pad extent E index. split.
  - apply Z.mod_pos_bound; lia.
  - intros Live. unfold index. rewrite Z.add_mod_idemp_r by lia.
    apply Z.mod_small. lia.
Qed.

(** The NCHW gather reads one word from each private pair buffer at a valid
    offset, including the final pair of odd-width images. Its low bit picks
    the active side at that offset. *)
Lemma dw_pair_gather : forall batch h w channels b y x c,
  0 <= b < batch -> 0 <= y < h -> 0 <= x < w -> 0 <= c < channels ->
  let pairs := (w+1)/2 in
  let offset := ((b*h+y)*pairs+x/2)*channels+c in
  0 <= offset < batch*h*pairs*channels /\ 2*(x/2)+x mod 2=x.
Proof.
  intros batch h w channels b y x c B Y X C pairs offset.
  pose proof (Z.div_mod w 2 ltac:(lia)).
  pose proof (Z.div_mod (w+1) 2 ltac:(lia)).
  pose proof (Z.div_mod x 2 ltac:(lia)).
  pose proof (Z.mod_pos_bound (w+1) 2 ltac:(lia)).
  pose proof (Z.mod_pos_bound x 2 ltac:(lia)).
  assert (0 <= x/2 < pairs) by (unfold pairs; lia).
  split; [apply dw_nhwc_bounds; lia | lia].
Qed.

Section Values.
Context {word : Type}.
Variable zero : word.
Variable fma : word -> word -> word -> word.
Variables input_nchw input_nhwc weight : Z -> word.
Variable epilogue : Z -> word -> word.
Variable s : dw_shape.

Definition dw_sample (layout : Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z)
    (input : Z -> word) b y x c :=
  if (0 <=? y) && (y <? dw_height s) && (0 <=? x) && (x <? dw_width s)
  then input (layout (dw_height s) (dw_width s) (dw_channels s) b y x c)
  else zero.

Definition dw_taps := seq 0 (Z.to_nat (dw_kernel s * dw_kernel s)).
Definition dw_evaluate (sample : Z -> Z -> word) c :=
  epilogue c (fold_left (fun acc tap =>
    let t := Z.of_nat tap in
    fma (sample (t / dw_kernel s) (t mod dw_kernel s))
        (weight (c * (dw_kernel s * dw_kernel s) + t)) acc) dw_taps zero).

Definition dw_scalar b oy ox c :=
  dw_evaluate (fun kh kw =>
    dw_sample dw_nchw input_nchw b
      (oy*dw_stride s + kh - dw_pad_h s)
      (ox*dw_stride s + kw - dw_pad_w s) c) c.

Definition dw_stripe b oy pair packet kh column lane :=
  dw_sample dw_nhwc input_nhwc b
    (oy*dw_stride s + kh - dw_pad_h s)
    (2*pair*dw_stride s + column - dw_pad_w s) (4*packet+lane).

Definition dw_tile b oy pair packet side lane :=
  dw_evaluate (fun kh kw =>
    dw_stripe b oy pair packet kh (side * dw_stride s + kw) lane)
    (4*packet+lane).

Hypothesis same_input : forall b y x c,
  0 <= b < dw_batch s -> 0 <= y < dw_height s -> 0 <= x < dw_width s ->
  0 <= c < dw_channels s ->
  input_nhwc (dw_nhwc (dw_height s) (dw_width s) (dw_channels s) b y x c) =
  input_nchw (dw_nchw (dw_height s) (dw_width s) (dw_channels s) b y x c).

Theorem dw_tile_exact : forall b oy ox c,
  0 <= b < dw_batch s -> 0 <= c < dw_channels s ->
  dw_tile b oy (ox/2) (c/4) (ox mod 2) (c mod 4) = dw_scalar b oy ox c.
Proof.
  intros b oy ox c Hb Hc.
  pose proof (Z.div_mod ox 2 ltac:(lia)).
  pose proof (Z.div_mod c 4 ltac:(lia)).
  unfold dw_tile, dw_scalar, dw_stripe, dw_evaluate.
  replace (4*(c/4)+c mod 4) with c by lia.
  f_equal.
  assert (Fold : forall (ts : list nat) (a : word) (f g : word -> nat -> word),
            (forall acc t, f acc t = g acc t) ->
            fold_left f ts a = fold_left g ts a).
  { induction ts; intros; simpl; [reflexivity|].
    rewrite H1; apply IHts; assumption. }
  apply Fold. intros acc tap. f_equal.
  replace (2*(ox/2)*dw_stride s + (ox mod 2 * dw_stride s + Z.of_nat tap mod dw_kernel s) -
           dw_pad_w s) with (ox*dw_stride s + Z.of_nat tap mod dw_kernel s - dw_pad_w s) by nia.
  unfold dw_sample.
  destruct (_ && _ && _ && _)%bool eqn:Inside; [|reflexivity].
  repeat rewrite Bool.andb_true_iff in Inside.
  destruct Inside as [[[Ylo Yhi] Xlo] Xhi].
  apply Z.leb_le in Ylo, Xlo. apply Z.ltb_lt in Yhi, Xhi.
  apply same_input; lia.
Qed.
End Values.
