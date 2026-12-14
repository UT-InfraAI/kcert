(** * FP32 error coefficients for at most 256 tiles and 16,384 keys. *)
From Stdlib Require Import Reals.Reals ZArith.ZArith Lra Lia Psatz.
From Flocq.Core Require Import Core.
From Kcert.Spec.numerics Require Import FloatingExpInput FloatingApproxRounding
 PolicyOperations PolicySums PolicyBracket PolicyChains PolicySelection PolicySoftmaxWords.
From Kcert.Numerics.online Require Import RescaledSum.
From Kcert.Numerics.attention Require Import SignedAccumulator.
Open Scope R_scope.

Definition attention_growth tiles ops :=
 (1+attention_weight_error)^tiles * (1+fp32_u)^ops.
Definition attention_floor tiles ops := INR ops * attention_growth tiles ops * policy_tiny.

Lemma attention_growth_bounds : forall tiles ops, (tiles<=256)%nat -> (ops<=16640)%nat ->
 1<=attention_growth tiles ops<=1+18/10000.
Proof.
 intros tiles ops T O.
 assert (W:0<=attention_weight_error) by (unfold attention_weight_error;lra).
 pose proof policy_u_range as U.
 pose proof (policy_pow_ge_one attention_weight_error tiles W).
 pose proof (policy_pow_ge_one fp32_u ops ltac:(lra)).
 unfold attention_growth;split;[nra|].
 pose proof (policy_pow_monotone attention_weight_error tiles 256 W T) as A.
 pose proof (policy_pow_monotone fp32_u ops 16640 ltac:(lra) O) as B.
 assert (N:INR 16640=16640) by (rewrite INR_IZR_INZ;vm_compute;reflexivity).
 assert (M:INR 256=256) by (rewrite INR_IZR_INZ;vm_compute;reflexivity).
 pose proof (policy_gamma_bound attention_weight_error 256 W
   ltac:(rewrite M;unfold attention_weight_error;lra)) as C.
 pose proof (policy_gamma_bound fp32_u 16640 ltac:(lra) ltac:(rewrite N,fp32_u_value;lra)) as D.
 rewrite M in C;rewrite N in D.
 unfold attention_weight_error in *;rewrite fp32_u_value in *.
 apply Rle_trans with ((1+256*(3/1000000)/(1-256*(3/1000000)))*
                       (1+16640*/16777216/(1-16640*/16777216)));[apply Rmult_le_compat;lra|lra].
Qed.

Lemma attention_floor_bounds : forall tiles ops,(tiles<=256)%nat -> (ops<=16640)%nat ->
 0<=attention_floor tiles ops<=1/10^40.
Proof.
 intros tiles ops T O. pose proof (attention_growth_bounds tiles ops T O) as Growth.
 pose proof (pos_INR ops) as Nonneg;pose proof (le_INR _ _ O) as H.
 replace (INR 16640) with 16640 in H by (rewrite INR_IZR_INZ;vm_compute;reflexivity).
 unfold attention_floor;rewrite policy_tiny_value.
 assert (INR ops * attention_growth tiles ops <= 16640*(1+18/10000)) by (apply Rmult_le_compat;lra).
 split.
 - apply Rmult_le_pos;[apply Rmult_le_pos;lra|lra].
 - eapply Rle_trans;[apply Rmult_le_compat_r;[lra|eassumption]|].
   cbn [pow];lra.
Qed.

Lemma attention_growth_shift : forall tiles ops,
 attention_growth (S tiles) (S ops)=attention_rescale_growth*attention_growth tiles ops.
Proof. intros;unfold attention_growth,attention_rescale_growth;cbn [pow];ring. Qed.
Lemma attention_growth_sample : forall tiles ops,
 attention_growth tiles (S ops)=attention_add_growth*attention_growth tiles ops.
Proof. intros;unfold attention_growth,attention_add_growth;cbn [pow];ring. Qed.
