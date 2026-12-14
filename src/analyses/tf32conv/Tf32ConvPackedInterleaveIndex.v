(** A stride-two scatter from padded paired row-run planes, with the same
    phase, row and position selection as the flat gather. *)
From Stdlib Require Import ZArith.ZArith Bool.Bool Lia.
From Kcert.Analyses.tf32conv Require Import Tf32ConvInterleaveIndex.
Open Scope Z_scope.

Section PackedInterleave.
Variables channels height width phase_width : Z.

Definition packed_interleave_store (phase row position : Z) : option Z :=
  let ch := row mod (2 * channels) in
  let n := row / (2 * channels) * channels + ch mod channels in
  let h := 2 * (position / phase_width) + phase in
  let w := 2 * (position mod phase_width) + ch / channels in
  if (h <? height) && (w <? width) then Some ((n * height + h) * width + w) else None.

Definition packed_interleave_gather (address : Z) : Z * Z * Z :=
  let n := address / width / height in
  let h := address / width mod height in
  let w := address mod width in
  (h mod 2, n / channels * (2 * channels) + (w mod 2 * channels + n mod channels),
   h / 2 * phase_width + w / 2).

Hypotheses (Channels : 0 < channels) (Height : 0 < height) (Width : 0 < width)
           (PhaseWidth : 0 < phase_width).

Theorem packed_interleave_store_gather : forall images phase row position address,
  0 <= phase < 2 -> 0 <= row < images * (2 * channels) -> 0 <= position ->
  packed_interleave_store phase row position = Some address ->
  0 <= address < images * channels * height * width /\
  packed_interleave_gather address = (phase, row, position).
Proof.
  intros images phase row position address Phase Row Position Store.
  unfold packed_interleave_store in Store.
  set (ch := row mod (2 * channels)) in *.
  set (n := row / (2 * channels) * channels + ch mod channels) in *.
  set (h := 2 * (position / phase_width) + phase) in *.
  set (w := 2 * (position mod phase_width) + ch / channels) in *.
  destruct (h <? height) eqn:H, (w <? width) eqn:W; try discriminate.
  injection Store as <-.
  apply Z.ltb_lt in H, W.
  assert (Ch : 0 <= ch < 2 * channels) by (apply Z.mod_pos_bound; lia).
  assert (C : 0 <= ch mod channels < channels) by (apply Z.mod_pos_bound; lia).
  assert (Wp : 0 <= ch / channels < 2) by
    (split; [apply Z.div_pos | apply Z.div_lt_upper_bound]; lia).
  assert (Qh : 0 <= position / phase_width) by (apply Z.div_pos; lia).
  assert (Qw : 0 <= position mod phase_width) by (pose proof (Z.mod_pos_bound position phase_width); lia).
  assert (B : 0 <= row / (2 * channels) < images) by
    (split; [apply Z.div_pos | apply Z.div_lt_upper_bound]; lia).
  assert (N : 0 <= n < images * channels) by
    (unfold n; split; [nia | apply tgi_step_lt; lia]).
  assert (H0 : 0 <= h) by (unfold h; lia).
  assert (W0 : 0 <= w) by (unfold w; lia).
  split.
  { split; [nia |]. apply tgi_step_lt; nia. }
  unfold packed_interleave_gather.
  destruct (tgi_digit (n * height + h) w width ltac:(lia)) as [DW MW].
  destruct (tgi_digit n h height ltac:(lia)) as [DH MH].
  destruct (tgi_digit (row / (2 * channels)) (ch mod channels) channels C) as [DN MN].
  rewrite DW, MW, DH, MH.
  unfold n; rewrite DN, MN.
  unfold h, w; rewrite (Z.mul_comm 2 (position / phase_width)), (Z.mul_comm 2 (position mod phase_width)).
  destruct (tgi_digit (position / phase_width) phase 2 Phase) as [DP MP].
  destruct (tgi_digit (position mod phase_width) (ch / channels) 2 Wp) as [DQ MQ].
  rewrite DP, MP, DQ, MQ.
  pose proof (Z.div_mod row (2 * channels) ltac:(lia)) as R.
  pose proof (Z.div_mod ch channels ltac:(lia)) as ChValue.
  pose proof (Z.div_mod position phase_width ltac:(lia)) as J.
  fold ch in R.
  replace (row / (2 * channels) * (2 * channels) + (ch / channels * channels + ch mod channels))
    with row by nia.
  replace (position / phase_width * phase_width + position mod phase_width) with position by nia.
  reflexivity.
Qed.

Theorem packed_interleave_gather_store : forall images phase_height address,
  0 < phase_height -> height <= 2 * phase_height -> width <= 2 * phase_width ->
  0 <= address < images * channels * height * width ->
  let '(phase, row, position) := packed_interleave_gather address in
  0 <= phase < 2 /\ 0 <= row < images * (2 * channels) /\
  0 <= position < phase_height * phase_width /\
  packed_interleave_store phase row position = Some address.
Proof.
  intros images phase_height address PhaseHeight HeightFit WidthFit Address.
  unfold packed_interleave_gather.
  set (n := address / width / height).
  set (h := address / width mod height).
  set (w := address mod width).
  set (b := n / channels).
  set (c := n mod channels).
  set (hp := h mod 2).
  set (wp := w mod 2).
  set (qh := h / 2).
  set (qw := w / 2).
  set (row := b * (2 * channels) + (wp * channels + c)).
  set (position := qh * phase_width + qw).
  assert (N : 0 <= n < images * channels) by
    (unfold n; split; [apply Z.div_pos; [apply Z.div_pos |]; lia |
      apply Z.div_lt_upper_bound; [lia | apply Z.div_lt_upper_bound; lia]]).
  assert (H : 0 <= h < height) by (apply Z.mod_pos_bound; lia).
  assert (W : 0 <= w < width) by (apply Z.mod_pos_bound; lia).
  assert (B : 0 <= b < images) by (split; [apply Z.div_pos | apply Z.div_lt_upper_bound]; lia).
  assert (C : 0 <= c < channels) by (apply Z.mod_pos_bound; lia).
  assert (Hp : 0 <= hp < 2) by (apply Z.mod_pos_bound; lia).
  assert (Wp : 0 <= wp < 2) by (apply Z.mod_pos_bound; lia).
  assert (Qh : 0 <= qh < phase_height) by (split; [apply Z.div_pos | apply Z.div_lt_upper_bound]; lia).
  assert (Qw : 0 <= qw < phase_width) by (split; [apply Z.div_pos | apply Z.div_lt_upper_bound]; lia).
  assert (Ch : 0 <= wp * channels + c < 2 * channels) by nia.
  split; [exact Hp |].
  split; [unfold row; split; [nia | apply tgi_step_lt; lia] |].
  split; [unfold position; split; [nia | apply tgi_step_lt; lia] |].
  unfold packed_interleave_store, row, position.
  destruct (tgi_digit b (wp * channels + c) (2 * channels) Ch) as [DR MR].
  destruct (tgi_digit wp c channels C) as [DC MC].
  destruct (tgi_digit qh qw phase_width Qw) as [DJ MJ].
  rewrite DR, MR, DC, MC, DJ, MJ.
  assert (Heq : 2 * qh + hp = h) by (symmetry; apply Z.div_mod; lia).
  assert (Weq : 2 * qw + wp = w) by (symmetry; apply Z.div_mod; lia).
  rewrite Heq, Weq, (proj2 (Z.ltb_lt h height) ltac:(lia)), (proj2 (Z.ltb_lt w width) ltac:(lia)).
  assert (Neq : b * channels + c = n) by (unfold b, c; rewrite Z.mul_comm; symmetry; apply Z.div_mod; lia).
  rewrite Neq; cbn [andb]; f_equal.
  assert (P : address / width = n * height + h).
  { unfold n, h; rewrite (Z.mul_comm _ height); apply Z.div_mod; lia. }
  rewrite <- P, (Z.mul_comm _ width).
  symmetry; apply Z.div_mod; lia.
Qed.

Corollary packed_interleave_writes_once : forall images phase_height address,
  0 < phase_height -> height <= 2 * phase_height -> width <= 2 * phase_width ->
  0 <= address < images * channels * height * width ->
  exists! slot : Z * Z * Z,
    let '(phase, row, position) := slot in
    0 <= phase < 2 /\ 0 <= row < images * (2 * channels) /\
    0 <= position < phase_height * phase_width /\
    packed_interleave_store phase row position = Some address.
Proof.
  intros images phase_height address PhaseHeight HeightFit WidthFit Address.
  pose proof (packed_interleave_gather_store images phase_height address PhaseHeight HeightFit WidthFit Address) as Hit.
  exists (packed_interleave_gather address); split; [exact Hit |].
  intros [[phase row] position] [Phase [Row [Position Store]]].
  exact (proj2 (packed_interleave_store_gather images phase row position address Phase Row ltac:(lia) Store)).
Qed.

End PackedInterleave.
