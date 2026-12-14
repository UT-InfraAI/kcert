(** K4 stride-two transposed convolution, pairing width residues into channels.
    A two-by-three direct window has one zero-weight width endpoint per
    residue. The identities apply to products and to absolute product masses. *)
From Stdlib Require Import ZArith.ZArith Reals.Reals Bool.Bool Lia Lra.
From Flocq.Core Require Import Core.
From Kcert.Spec.numerics Require Import FloatingExpInput PolicyOperations PolicySums.
From Kcert.Spec.machine Require Import Tf32ConvContraction.
From Kcert.Analyses.tf32mma Require Import Tf32MmaOutput.
From Kcert.Analyses.tf32conv Require Import Tf32ConvDischarge.
From Kcert.Analyses.numerics Require Import Tf32MmaNumerics Tf32ConvExact Tf32ConvNumerics.
From Kcert.Policies.kernelbench_l2_phase_activations Require Import ChainPolicy.
Open Scope R_scope.

Lemma l2p5_height_axis : forall q r i t:Z,
  (0<=r<2)%Z -> (0<=t<4)%Z ->
  ((2*i+t-1=2*q+r)%Z <->
   (0<=i-q+1-r<2 /\ t=3-r-2*(i-q+1-r))%Z).
Proof. intros;split;intros;lia. Qed.

Lemma l2p5_width_axis : forall q r i t:Z,
  (0<=r<2)%Z -> (0<=t<4)%Z ->
  ((2*i+t-1=2*q+r)%Z <->
   (r<=i-q+1<=r+1 /\ t=3+r-2*(i-q+1))%Z).
Proof. intros;split;intros;lia. Qed.

Definition l2p5_height_tap r k := (1-r+2*((k+1) mod 2))%nat.
Definition l2p5_width_tap r k := ((3+r+2*k) mod 4)%nat.
Definition l2p5_width_live r k := Nat.leb r k && Nat.leb k (S r).

Lemma l2p5_height_sum : forall r (f:nat->R),(r<2)%nat ->
  policy_sum 4 (fun t=>if l2ph16_live r (3-t)%nat then f (3-t)%nat else 0)=
  policy_sum 2 (fun k=>f (l2p5_height_tap r k)).
Proof.
  intros [|[|r]] f R;try lia.
  - change (0+f 3%nat+0+f 1%nat+0=0+f 3%nat+f 1%nat);ring.
  - change (0+0+f 2%nat+0+f 0%nat=0+f 2%nat+f 0%nat);ring.
Qed.

Lemma l2p5_width_sum : forall r (f:nat->R),(r<2)%nat ->
  policy_sum 4 (fun t=>if l2ph16_live r (3-t)%nat then f (3-t)%nat else 0)=
  policy_sum 3 (fun k=>if l2p5_width_live r k then f (l2p5_width_tap r k) else 0).
Proof.
  intros [|[|r]] f R;try lia.
  - change (0+f 3%nat+0+f 1%nat+0=0+f 3%nat+f 1%nat+0);ring.
  - change (0+0+f 2%nat+0+f 0%nat=0+0+f 2%nat+f 0%nat);ring.
Qed.

Theorem l2p5_paired_terms : forall C h w (term:nat->nat->nat->R),
  (h<2)%nat -> (w<2)%nat ->
  policy_sum C (fun c=>policy_sum 4 (fun th=>if l2ph16_live h (3-th)%nat then
    policy_sum 4 (fun tw=>if l2ph16_live w (3-tw)%nat then term c (3-th)%nat (3-tw)%nat else 0)
    else 0)) =
  policy_sum 2 (fun kh=>policy_sum 3 (fun kw=>if l2p5_width_live w kw then
    policy_sum C (fun c=>term c (l2p5_height_tap h kh) (l2p5_width_tap w kw)) else 0)).
Proof.
  intros C h w term H W.
  transitivity (policy_sum C (fun c=>policy_sum 2 (fun kh=>policy_sum 3 (fun kw=>
    if l2p5_width_live w kw then term c (l2p5_height_tap h kh) (l2p5_width_tap w kw) else 0)))).
  - apply policy_sum_ext;intros c _.
    transitivity (policy_sum 2 (fun kh=>policy_sum 4 (fun tw=>
      if l2ph16_live w (3-tw)%nat then term c (l2p5_height_tap h kh) (3-tw)%nat else 0))).
    + exact (l2p5_height_sum h (fun th=>policy_sum 4 (fun tw=>
        if l2ph16_live w (3-tw)%nat then term c th (3-tw)%nat else 0)) H).
    + apply policy_sum_ext;intros kh _.
      exact (l2p5_width_sum w (fun tw=>term c (l2p5_height_tap h kh) tw) W).
  - rewrite policy_sum_swap;apply policy_sum_ext;intros kh _.
    rewrite policy_sum_swap;apply policy_sum_ext;intros kw _;destruct (l2p5_width_live w kw);[reflexivity|].
    rewrite policy_sum_const;ring.
Qed.

Theorem l2ph5_aligned_original : forall s w x b oc p c bias offset X,
  (tg_terms s<=4096)%nat -> tc_words_valid w -> tc_words_valid x -> tc_words_small w -> tc_words_small x ->
  tc_output_related (tg_output_budget s w x b oc p) (tg_source_chain s w x b oc p) c ->
  tg_exact s w x b oc p=X -> l2ph5_room c bias offset ->
  policy_finite (l2ph5_word c bias offset) /\
  Rabs (fp32_word_real (l2ph5_word c bias offset)-l2ph5_exact X bias offset)<=
  l2ph5_bound c bias offset (tg_exact_factor (tg_terms s)*tg_magnitude s w x b oc p+bpow radix2 (-60)).
Proof.
  intros s w x b oc p c bias offset X K WV XV WS XS Related <- Room.
  destruct (tg_published_exact _ _ _ _ _ _ _ K WV XV WS XS Related) as [CF Close].
  exact (l2ph5_tail _ _ _ _ _ CF Room Close).
Qed.

(** Direct NHWC staging uses the existing symmetric padded convolution.
    Its width window starts one slot earlier, and the odd-height window
    starts one slot earlier. The added taps have zero weights. *)
Definition l2p5_predicated_h_tap h k := ((1+h+2*((k+1) mod 2)) mod 4)%nat.
Definition l2p5_predicated_w_tap w k := ((1+w+2*k) mod 4)%nat.
Definition l2p5_predicated_w_live w k := Nat.leb (S w) k && Nat.leb k (w+2).
Definition l2p5_predicated_terms C h w (term:nat->nat->nat->R) :=
  policy_sum (2+h) (fun kh=>if Nat.leb h kh then
    policy_sum 4 (fun kw=>if l2p5_predicated_w_live w kw then
      policy_sum C (fun c=>term c (l2p5_predicated_h_tap h kh) (l2p5_predicated_w_tap w kw))
      else 0) else 0).

Theorem l2p5_predicated_terms_equal : forall C h w (term:nat->nat->nat->R),
  (h<2)%nat -> (w<2)%nat ->
  l2p5_predicated_terms C h w term =
  policy_sum C (fun c=>policy_sum 4 (fun th=>if l2ph16_live h (3-th)%nat then
    policy_sum 4 (fun tw=>if l2ph16_live w (3-tw)%nat then term c (3-th)%nat (3-tw)%nat else 0)
    else 0)).
Proof.
  intros C h w term H W.
  rewrite (l2p5_paired_terms C h w term H W).
  set (T:=fun th tw=>policy_sum C (fun c=>term c th tw)).
  destruct h as [|[|h]], w as [|[|w]]; try lia.
  - change (0+(0+0+T 3%nat 3%nat+T 3%nat 1%nat+0)+(0+0+T 1%nat 3%nat+T 1%nat 1%nat+0)=
            0+(0+T 3%nat 3%nat+T 3%nat 1%nat+0)+(0+T 1%nat 3%nat+T 1%nat 1%nat+0)).
    ring.
  - change (0+(0+0+0+T 3%nat 2%nat+T 3%nat 0%nat)+(0+0+0+T 1%nat 2%nat+T 1%nat 0%nat)=
            0+(0+0+T 3%nat 2%nat+T 3%nat 0%nat)+(0+0+T 1%nat 2%nat+T 1%nat 0%nat)).
    ring.
  - change (0+0+(0+0+T 2%nat 3%nat+T 2%nat 1%nat+0)+(0+0+T 0%nat 3%nat+T 0%nat 1%nat+0)=
            0+(0+T 2%nat 3%nat+T 2%nat 1%nat+0)+(0+T 0%nat 3%nat+T 0%nat 1%nat+0)).
    ring.
  - change (0+0+(0+0+0+T 2%nat 2%nat+T 2%nat 0%nat)+(0+0+0+T 0%nat 2%nat+T 0%nat 0%nat)=
            0+(0+0+T 2%nat 2%nat+T 2%nat 0%nat)+(0+0+T 0%nat 2%nat+T 0%nat 0%nat)).
    ring.
Qed.

(** On live taps the original transposed-convolution source reads these
    coordinates. Applying the same bounds makes both terms zero off-image. *)
Theorem l2p5_predicated_coordinates : forall h w q p i j th tw : Z,
  (0<=h<2 /\ 0<=w<2 /\ 0<=th<4 /\ 0<=tw<4)%Z ->
  ((2*i+th-1=2*q+h /\ 2*j+tw-1=2*p+w)%Z <->
   (h<=i-q+1<2+h /\ w+1<=j-p+2<=w+2 /\
      th=3+h-2*(i-q+1) /\ tw=5+w-2*(j-p+2))%Z).
Proof.
  intros h w q p i j th tw [H [W [TH TW]]].
  rewrite (l2p5_height_axis q h i th H TH), (l2p5_width_axis p w j tw W TW).
  lia.
Qed.

(** The shared layout is indexed by [channel within the MMA tile, slot,
    width residue]. Adjacent publishing lanes read the two residues of a
    slot from adjacent addresses. The unused word at the end of each
    scratch row changes the bank alignment of the next row. *)
Definition l2p5_scratch (channel slot residue:Z) := (257*channel+2*slot+residue)%Z.

Theorem l2p5_scratch_mma_to_store :
  forall wm wn group pair block word c half tid : Z,
  (0<=wm<2 /\ 0<=wn<2 /\ 0<=group<8 /\ 0<=pair<4 /\
   0<=block<8 /\ 0<=word<4 /\ 0<=c<16 /\ 0<=half<2 /\ 0<=tid<128)%Z ->
  let write := (257*group+2*(64*wn+2*pair)+wm+
                (16*block+2056*(word/2)+2*(word mod 2)))%Z in
  let read := (257*c+128*half+tid)%Z in
  (0<=write<4112 /\ 0<=read<4112)%Z /\
  (write=read <-> c=(group+8*(word/2))%Z /\
    (64*half+tid/2=64*wn+8*block+2*pair+word mod 2 /\ tid mod 2=wm)%Z).
Proof.
  intros wm wn group pair block word c half tid Bounds; cbv zeta.
  pose proof (Z.div_mod word 2 ltac:(lia)).
  pose proof (Z.mod_pos_bound word 2 ltac:(lia)).
  pose proof (Z.div_mod tid 2 ltac:(lia)).
  pose proof (Z.mod_pos_bound tid 2 ltac:(lia)).
  split; [lia |]. split; [intros E; lia | intros [E [F G]]; lia].
Qed.

(** Shifted windows (paired5.shifted_pair, #1051): both phases read the
    unpadded input through the control's two-by-three window with symmetric
    padding (1, 3), so plane word (q', p') of tap (kh, kw) reads input
    (q'+kh-1, p'+kw-3). Output (2q+h, 2p+w) is plane word (q+h, p+2). Its
    live taps are the control's [l2p5_height_tap h kh] and
    [l2p5_width_tap w kw] with [l2p5_width_live w kw], so [l2p5_paired_terms]
    applies with the control weight packs and no zero-weight padding taps. *)
Theorem l2p5_shifted_coordinates : forall h w q p i j th tw : Z,
  (0<=h<2 /\ 0<=w<2 /\ 0<=th<4 /\ 0<=tw<4)%Z ->
  ((2*i+th-1=2*q+h /\ 2*j+tw-1=2*p+w)%Z <->
   (0<=i-(q+h)+1<2 /\ w<=j-(p+2)+3<=w+1 /\
      th=3-h-2*(i-(q+h)+1) /\ tw=3+w-2*(j-(p+2)+3))%Z).
Proof.
  intros h w q p i j th tw [H [W [TH TW]]].
  rewrite (l2p5_height_axis q h i th H TH), (l2p5_width_axis p w j tw W TW).
  lia.
Qed.
