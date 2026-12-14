(** The PTX m16n8k8 fragment layout delivers, to every scalar output, the
    eight weights of its own channel and the eight staged inputs of its own
    position for the instruction step. *)
From Stdlib Require Import ZArith.ZArith Lists.List Arith.PeanoNat Lia.
From Kcert.Spec.target Require Import Tf32Numerics.
From Kcert.Spec.machine Require Import Tf32MmaContraction.
Import ListNotations.
Open Scope nat_scope.

Lemma tc_div_eq : forall a b q r,r<b -> a=b*q+r -> a/b=q.
Proof. intros;symmetry;eapply Nat.div_unique;eassumption. Qed.
Lemma tc_mod_eq : forall a b q r,r<b -> a=b*q+r -> a mod b=r.
Proof. intros;symmetry;eapply Nat.mod_unique;eassumption. Qed.

Definition tc_left_words s (w:nat->Z) wp st row :=
  map (fun c=>tf32_rna_word (w (tc_weight_index s (16*wp+row) (tc_step_channel s st c) (tc_step_tap s st)))) (seq 0 8).
Definition tc_right_words s (x:nat->Z) b n0 st q col :=
  map (fun k=>tc_staged s x b n0 (tc_step_channel s st k) (q*8+col+tc_step_tap s st)) (seq 0 8).

Theorem tc_step_input_left : forall s w x b n0 wp st q seed row col,row<16 ->
  mma_tf32_left (tc_step_input s w x b n0 wp st q seed row col)=tc_left_words s w wp st row.
Proof.
  intros s w x b n0 wp st q seed row col Row;unfold tc_step_input,ptx_mma_input,tc_left_words;cbn [mma_tf32_left].
  apply map_ext_in;intros c Hc;apply in_seq in Hc.
  unfold tc_a_register,ptx_a_lane,ptx_a_register.
  pose proof (Nat.div_mod row 8 ltac:(lia)) as Dr;pose proof (Nat.mod_upper_bound row 8 ltac:(lia)).
  pose proof (Nat.div_mod c 4 ltac:(lia)) as Dc;pose proof (Nat.mod_upper_bound c 4 ltac:(lia)).
  assert (Hr:row/8<2) by (apply Nat.Div0.div_lt_upper_bound;lia).
  assert (Hc4:c/4<2) by (apply Nat.Div0.div_lt_upper_bound;lia).
  rewrite (tc_div_eq ((row mod 8)*4+c mod 4) 4 (row mod 8) (c mod 4)) by lia.
  rewrite (tc_mod_eq ((row mod 8)*4+c mod 4) 4 (row mod 8) (c mod 4)) by lia.
  rewrite (tc_mod_eq (row/8+2*(c/4)) 2 (c/4) (row/8)) by lia.
  rewrite (tc_div_eq (row/8+2*(c/4)) 2 (c/4) (row/8)) by lia.
  do 3 f_equal;[lia|f_equal;lia].
Qed.
Theorem tc_step_input_right : forall s w x b n0 wp st q seed row col,col<8 ->
  mma_tf32_right (tc_step_input s w x b n0 wp st q seed row col)=tc_right_words s x b n0 st q col.
Proof.
  intros s w x b n0 wp st q seed row col Col;unfold tc_step_input,ptx_mma_input,tc_right_words;cbn [mma_tf32_right].
  apply map_ext_in;intros k Hk;apply in_seq in Hk.
  unfold tc_b_register,ptx_b_lane,ptx_b_register.
  pose proof (Nat.div_mod k 4 ltac:(lia));pose proof (Nat.mod_upper_bound k 4 ltac:(lia)).
  rewrite (tc_div_eq (col*4+k mod 4) 4 col (k mod 4)) by lia.
  rewrite (tc_mod_eq (col*4+k mod 4) 4 col (k mod 4)) by lia.
  f_equal;f_equal;lia.
Qed.
Theorem tc_step_input_exact : forall s w x b n0 wp st q seed row col,row<16 -> col<8 ->
  tc_step_input s w x b n0 wp st q seed row col=
  {|mma_tf32_left:=tc_left_words s w wp st row;mma_tf32_right:=tc_right_words s x b n0 st q col;
    mma_tf32_accumulator:=seed|}.
Proof.
  intros;rewrite <-(tc_step_input_left s w x b n0 wp st q seed row col),
    <-(tc_step_input_right s w x b n0 wp st q seed row col) by assumption.
  unfold tc_step_input,ptx_mma_input;reflexivity.
Qed.

(** The output a lane receives in D register [i] is the output of its own
    tile row and column (PTX D layout). *)
Theorem ptx_d_layout : forall l i,l<32 -> i<4 ->
  ptx_d_lane (l/4+8*(i/2)) (2*(l mod 4)+i mod 2)=l /\ ptx_d_register (l/4+8*(i/2)) (2*(l mod 4)+i mod 2)=i.
Proof.
  intros l i Hl Hi;unfold ptx_d_lane,ptx_d_register.
  assert (l/4<8) by (apply Nat.Div0.div_lt_upper_bound;lia).
  assert (i/2<2) by (apply Nat.Div0.div_lt_upper_bound;lia).
  pose proof (Nat.mod_upper_bound l 4 ltac:(lia));pose proof (Nat.mod_upper_bound i 2 ltac:(lia)).
  pose proof (Nat.div_mod l 4 ltac:(lia));pose proof (Nat.div_mod i 2 ltac:(lia)).
  rewrite (tc_mod_eq (l/4+8*(i/2)) 8 (i/2) (l/4)) by lia.
  rewrite (tc_div_eq (2*(l mod 4)+i mod 2) 2 (l mod 4) (i mod 2)) by lia.
  rewrite (tc_div_eq (l/4+8*(i/2)) 8 (i/2) (l/4)) by lia.
  rewrite (tc_mod_eq (2*(l mod 4)+i mod 2) 2 (l mod 4) (i mod 2)) by lia.
  split;lia.
Qed.
