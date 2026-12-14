(** A checked endpoint test for both parity classes of a stride-two axis. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From Kcert.Analyses.numerics Require Import WgmmaPhaseConv.
Import ListNotations.
Open Scope nat_scope.

Definition wpc_live_count extent parity := (extent + 1 - parity) / 2.

Lemma wpc_live_count_exact extent parity index :
  parity < 2 -> (2 * index + parity < extent <-> index < wpc_live_count extent parity).
Proof.
  intros P; unfold wpc_live_count.
  destruct parity as [|[|parity]]; [| |lia].
  - rewrite Nat.sub_0_r.
    pose proof (Nat.div_mod_eq (extent + 1) 2).
    pose proof (Nat.mod_upper_bound (extent + 1) 2 ltac:(lia)); lia.
  - replace (extent + 1 - 1) with extent by lia.
    pose proof (Nat.div_mod_eq extent 2).
    pose proof (Nat.mod_upper_bound extent 2 ltac:(lia)); lia.
Qed.

Definition wpc_parity_coversb n k p op parity :=
  let live := wpc_live_count (wpc_out n k p op) parity in
  let taps := wpc_taps k parity p in
  (live =? 0) || ((0 <? taps) && (wpc_offset parity p + live <=? n + taps - 1)).

Definition wpc_endpoint_coversb n k p op :=
  forallb (wpc_parity_coversb n k p op) [0;1].

Lemma wpc_parity_covers_iff n k p op parity :
  parity < 2 ->
  wpc_parity_coversb n k p op parity = true <->
  (forall index, 2 * index + parity < wpc_out n k p op ->
    0 < wpc_taps k parity p /\ index + wpc_offset parity p < n + wpc_taps k parity p - 1).
Proof.
  intros P; unfold wpc_parity_coversb; cbn zeta.
  set (live := wpc_live_count (wpc_out n k p op) parity).
  rewrite orb_true_iff, Nat.eqb_eq, andb_true_iff, Nat.ltb_lt, Nat.leb_le.
  split.
  - intros Bounds index Index.
    apply wpc_live_count_exact in Index; [|exact P].
    change (index < live) in Index; destruct Bounds as [Empty|[Taps Last]]; [lia|].
    split; lia.
  - intros Covered; destruct (Nat.eq_dec live 0) as [Empty|Nonempty]; [now left|right].
    assert (Active : 2 * (live - 1) + parity < wpc_out n k p op).
    { apply wpc_live_count_exact; [exact P|fold live; lia]. }
    specialize (Covered (live - 1) Active); lia.
Qed.

Theorem wpc_endpoint_coverage_exact n k p op :
  wpc_endpoint_coversb n k p op = wpc_coversb n k p op.
Proof.
  assert (Both : wpc_endpoint_coversb n k p op = true <-> wpc_coversb n k p op = true).
  { unfold wpc_endpoint_coversb,wpc_coversb; rewrite !forallb_forall; split.
    - intros Endpoints o Member; apply in_seq in Member.
      set (a := o mod 2).
      assert (Parity : a < 2) by (unfold a; apply Nat.mod_upper_bound; lia).
      assert (Class : In a [0;1]) by (destruct a as [|[|a]]; [now left|now right; left|lia]).
      assert (Assembled : 2 * (o / 2) + a = o) by (unfold a; symmetry; apply Nat.div_mod_eq).
      pose proof (proj1 (wpc_parity_covers_iff n k p op a Parity)
        (Endpoints a Class) (o / 2) ltac:(rewrite Assembled; lia)) as [Taps InBounds].
      apply andb_true_iff; split; [apply Nat.ltb_lt|apply Nat.ltb_lt]; assumption.
    - intros All parity Member.
      assert (P : parity < 2) by (cbn in Member; destruct Member as [<-|[<-|[]]]; lia).
      apply (proj2 (wpc_parity_covers_iff n k p op parity P)).
      intros index Active.
      specialize (All (2 * index + parity) ltac:(apply in_seq; lia)).
      replace (2 * index + parity) with (parity + index * 2) in All by lia.
      replace ((parity + index * 2) / 2) with index in All
        by (rewrite Nat.div_add, Nat.div_small by lia; lia).
      rewrite Nat.Div0.mod_add, (Nat.mod_small parity 2 P) in All.
      now rewrite andb_true_iff, !Nat.ltb_lt in All. }
  destruct (wpc_endpoint_coversb n k p op), (wpc_coversb n k p op); try reflexivity.
  - symmetry; exact (proj1 Both eq_refl).
  - exact (proj2 Both eq_refl).
Qed.

Definition wpc_nhwc_address plane channels image position channel :=
  (image * plane + position) * channels + channel.

Definition wpc_nhwc_site plane channels address :=
  let pixel := address / channels in
  (pixel / plane, pixel mod plane, address mod channels).

Theorem wpc_nhwc_site_exact plane channels image position channel :
  position < plane -> channel < channels ->
  wpc_nhwc_site plane channels (wpc_nhwc_address plane channels image position channel) =
    (image, position, channel).
Proof.
  intros Position Channel; unfold wpc_nhwc_site,wpc_nhwc_address; cbn zeta.
  replace ((image * plane + position) * channels + channel)
    with (channel + (image * plane + position) * channels) by lia.
  assert (Pixel : ((channel + (image * plane + position) * channels) / channels) = image * plane + position).
  { rewrite Nat.div_add, Nat.div_small by lia; lia. }
  rewrite Pixel, Nat.Div0.mod_add, (Nat.mod_small channel channels Channel).
  rewrite (Nat.add_comm (image * plane) position).
  assert (Image : (position + image * plane) / plane = image).
  { rewrite Nat.div_add, Nat.div_small by lia; lia. }
  rewrite Image, Nat.Div0.mod_add, (Nat.mod_small position plane Position).
  reflexivity.
Qed.

Example wpc_endpoint_rectangular_h : wpc_endpoint_coversb 16 3 1 0 = true.
Proof. reflexivity. Qed.

Example wpc_endpoint_asymmetric_w : wpc_endpoint_coversb 32 3 1 1 = true.
Proof. reflexivity. Qed.

Example wpc_endpoint_refuses_uncovered_padding : wpc_endpoint_coversb 2 2 0 1 = false.
Proof. reflexivity. Qed.
