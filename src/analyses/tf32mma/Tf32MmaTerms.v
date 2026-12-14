(** Finite sums over the instruction K order and the source term order.
    The instruction steps enumerate (tap, channel block, column) and the source
    enumerates (channel, tap); both cover every (channel, tap) pair once, so
    exact sums and norms agree. *)
From Stdlib Require Import ZArith.ZArith Lists.List Arith.PeanoNat Lia.
From Kcert.Spec.target Require Import Tf32Numerics.
From Kcert.Spec.machine Require Import Tf32MmaContraction.
From Kcert.Analyses.tf32mma Require Import Tf32MmaLayout.
Import ListNotations.
Open Scope Z_scope.

Definition zsum (n:nat) (f:nat->Z) := fold_right Z.add 0 (map f (seq 0 n)).

Lemma map_seq_shift : forall (f:nat->Z) n start,map f (seq start n)=map (fun i=>f (start+i)%nat) (seq 0 n).
Proof.
  induction n;intros start;[reflexivity|].
  cbn [seq map];rewrite Nat.add_0_r,IHn;f_equal.
  rewrite <-seq_shift,map_map;apply map_ext;intros;f_equal;lia.
Qed.
Lemma zsum_seq_shift : forall n start f,
  fold_right Z.add 0 (map f (seq start n))=zsum n (fun i=>f (start+i)%nat).
Proof. intros;unfold zsum;rewrite map_seq_shift;reflexivity. Qed.
Lemma zsum_ext : forall n f g,(forall i,(i<n)%nat -> f i=g i) -> zsum n f=zsum n g.
Proof.
  intros n f g H;unfold zsum;f_equal;apply map_ext_in;intros i Hi;apply in_seq in Hi;apply H;lia.
Qed.
Lemma fold_right_add_init : forall (l:list Z) z,fold_right Z.add z l=fold_right Z.add 0 l+z.
Proof. induction l;intros;cbn;[lia|rewrite IHl;lia]. Qed.
Lemma zsum_add : forall a b f,zsum (a+b) f=zsum a f+zsum b (fun i=>f (a+i)%nat).
Proof.
  intros;unfold zsum at 1;rewrite seq_app,map_app,fold_right_app.
  rewrite <-zsum_seq_shift.
  rewrite fold_right_add_init;reflexivity.
Qed.
Lemma zsum_succ : forall n f,zsum (S n) f=zsum n f+f n.
Proof. intros;replace (S n) with (n+1)%nat by lia;rewrite zsum_add;unfold zsum at 2;cbn;rewrite Nat.add_0_r;lia. Qed.
Lemma zsum_zero : forall n,zsum n (fun _=>0)=0.
Proof. induction n;[reflexivity|rewrite zsum_succ,IHn;reflexivity]. Qed.
Lemma zsum_plus : forall n f g,zsum n (fun i=>f i+g i)=zsum n f+zsum n g.
Proof. induction n;intros;[reflexivity|rewrite !zsum_succ,IHn;lia]. Qed.
Lemma zsum_mul : forall a b f,zsum (a*b) f=zsum a (fun i=>zsum b (fun j=>f (i*b+j)%nat)).
Proof.
  induction a;intros;[reflexivity|].
  replace (S a*b)%nat with (a*b+b)%nat by lia;rewrite zsum_add,zsum_succ,IHa;f_equal;try (apply zsum_ext;intros;f_equal;lia).
Qed.
Lemma zsum_swap : forall a b g,zsum a (fun i=>zsum b (g i))=zsum b (fun j=>zsum a (fun i=>g i j)).
Proof.
  induction a;intros;[rewrite zsum_zero;reflexivity|].
  rewrite zsum_succ,IHa,<-zsum_plus;apply zsum_ext;intros;rewrite zsum_succ;reflexivity.
Qed.
Lemma zsum_abs : forall n f,Z.abs (zsum n f)<=zsum n (fun i=>Z.abs (f i)).
Proof. induction n;intros;[cbn;lia|rewrite !zsum_succ;specialize (IHn f);pose proof (Z.abs_triangle (zsum n f) (f n));lia]. Qed.
Lemma zsum_nonnegative : forall n f,(forall i,(i<n)%nat -> 0<=f i) -> 0<=zsum n f.
Proof. induction n;intros f H;[cbn;lia|rewrite zsum_succ;pose proof (H n ltac:(lia));pose proof (IHn f ltac:(intros;apply H;lia));lia]. Qed.
Lemma zsum_le : forall n f g,(forall i,(i<n)%nat -> f i<=g i) -> zsum n f<=zsum n g.
Proof. induction n;intros f g H;[cbn;lia|rewrite !zsum_succ;pose proof (H n ltac:(lia));pose proof (IHn f g ltac:(intros;apply H;lia));lia]. Qed.

Lemma mma_tf32_sum_map : forall n f,mma_tf32_sum (map f (seq 0 n))=zsum n f.
Proof. reflexivity. Qed.
Lemma mma_tf32_abs_sum_map : forall n f,mma_tf32_abs_sum (map f (seq 0 n))=zsum n (fun i=>Z.abs (f i)).
Proof. intros;unfold mma_tf32_abs_sum,zsum;induction (seq 0 n);cbn;[reflexivity|rewrite IHl;reflexivity]. Qed.
Lemma mma_tf32_sum_concat : forall n (g:nat->list Z),
  mma_tf32_sum (concat (map g (seq 0 n)))=zsum n (fun i=>mma_tf32_sum (g i)).
Proof.
  induction n;intros;[reflexivity|].
  rewrite seq_S,map_app,concat_app,mma_tf32_sum_app,IHn,zsum_succ;cbn;rewrite app_nil_r;reflexivity.
Qed.
Lemma mma_tf32_abs_sum_concat : forall n (g:nat->list Z),
  mma_tf32_abs_sum (concat (map g (seq 0 n)))=zsum n (fun i=>mma_tf32_abs_sum (g i)).
Proof.
  induction n;intros;[reflexivity|].
  rewrite seq_S,map_app,concat_app,mma_tf32_abs_sum_app,IHn,zsum_succ;cbn;rewrite app_nil_r;reflexivity.
Qed.

(** Term order identity. [f ic k] is the exact product of channel [ic] and tap [k]. *)
Theorem tc_steps_sum : forall s (f:nat->nat->Z),
  tc_shape_validb s=true ->
  zsum (tc_steps s) (fun st=>zsum 8 (fun c=>f (tc_step_channel s st c) (tc_step_tap s st)))=
  zsum (tc_terms s) (fun t=>f (t/tc_kernel s)%nat (t mod tc_kernel s)%nat).
Proof.
  intros s f Valid;unfold tc_shape_validb in Valid;repeat rewrite Bool.andb_true_iff in Valid.
  destruct Valid as [[[[[[[[[O16 Opos] Omax] I8] Ipos] Kpos] Kmax] Klen] Tile] Terms].
  apply Nat.eqb_eq in I8;apply Nat.ltb_lt in Kpos,Ipos.
  set (cb:=tc_channel_blocks s);set (kw:=tc_kernel s);set (ic:=tc_in_channels s).
  assert (Hic:ic=(cb*8)%nat).
  { unfold cb,tc_channel_blocks,ic;pose proof (Nat.div_mod (tc_in_channels s) 8 ltac:(lia));lia. }
  unfold tc_steps,tc_terms;fold cb kw ic.
  rewrite (Nat.mul_comm cb kw),(zsum_mul kw cb).
  rewrite Hic,(zsum_mul (cb*8) kw),(zsum_swap (cb*8) kw).
  apply zsum_ext;intros k Hk.
  rewrite (zsum_mul cb 8).
  apply zsum_ext;intros b Hb;apply zsum_ext;intros c Hc.
  unfold tc_step_channel,tc_step_tap;fold cb kw.
  rewrite (tc_mod_eq (k*cb+b) cb k b),(tc_div_eq (k*cb+b) cb k b) by lia.
  rewrite (tc_div_eq ((b*8+c)*kw+k) kw (b*8+c) k),(tc_mod_eq ((b*8+c)*kw+k) kw (b*8+c) k) by lia.
  reflexivity.
Qed.
