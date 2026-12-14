(** Real identity for L2 #13's depth collapse.  The input and weights are arbitrary
    real functions.  This file concerns the algorithm, independently of rounding;
    ChainPolicy bounds the separately implemented FP32 sums and convolution. *)
From Stdlib Require Import Reals.Reals Bool.Bool Lia Lra Psatz.
From Kcert.Spec.numerics Require Import PolicySums.
Open Scope R_scope.

(** A stride-one, padding-one transposed-convolution tap at an output
    coordinate.  The guard precedes the truncated natural subtraction. *)
Definition d13_tap n k p (f:nat->R) : R :=
 if ((k <=? S p) && (S p <? k+n))%nat then f (S p-k)%nat else 0.

Definition d13_plane n k (f:nat->R) : R :=
 match k with
 | O => policy_sum n f-f 0%nat
 | S O => policy_sum n f
 | _ => policy_sum n f-f (n-1)%nat
 end.

Lemma d13_tap_zero : forall n p f,
 d13_tap n 0 p f=if (S p <? n)%nat then f (S p) else 0.
Proof. intros;unfold d13_tap;cbn;reflexivity. Qed.

Lemma d13_tap_middle : forall n p f,(p<n)%nat -> d13_tap n 1 p f=f p.
Proof.
 intros n p f P;unfold d13_tap.
 assert (A:(1<=?S p)%nat=true) by (apply Nat.leb_le;lia).
 assert (B:(S p<?1+n)%nat=true) by (apply Nat.ltb_lt;lia).
 rewrite A,B;cbn;f_equal;lia.
Qed.

Lemma d13_tap_last_start : forall n f,d13_tap n 2 0 f=0.
Proof. intros;reflexivity. Qed.

Lemma d13_tap_last_next : forall n p f,(S p<n)%nat -> d13_tap n 2 (S p) f=f p.
Proof.
 intros n p f P;unfold d13_tap.
 assert (A:(2<=?S (S p))%nat=true) by (apply Nat.leb_le;lia).
 assert (B:(S (S p)<?2+n)%nat=true) by (apply Nat.ltb_lt;lia).
 rewrite A,B;cbn;f_equal;lia.
Qed.

Theorem d13_depth_sum : forall n k f,(0<n)%nat -> (k<3)%nat ->
 policy_sum n (fun p=>d13_tap n k p f)=d13_plane n k f.
Proof.
 intros [|m] [|[|[|k]]] f N K;try lia.
 - change (policy_sum m (fun p=>d13_tap (S m) 0 p f)+d13_tap (S m) 0 m f=
     policy_sum (S m) f-f 0%nat).
   rewrite d13_tap_zero,Nat.ltb_irrefl;cbn -[policy_sum].
   assert (E:policy_sum m (fun p=>d13_tap (S m) 0 p f)=policy_sum m (fun p=>f (S p))).
   { apply policy_sum_ext;intros p P;rewrite d13_tap_zero.
     assert (B:(S p<?S m)%nat=true) by (apply Nat.ltb_lt;lia);rewrite B;reflexivity. }
   rewrite E,policy_sum_shift;ring.
 - unfold d13_plane;apply policy_sum_ext;intros p P;apply d13_tap_middle;exact P.
 - rewrite policy_sum_shift,d13_tap_last_start;unfold d13_plane.
   replace (S m-1)%nat with m by lia.
   assert (E:policy_sum m (fun p=>d13_tap (S m) 2 (S p) f)=policy_sum m f).
   { apply policy_sum_ext;intros p P;apply d13_tap_last_next;lia. }
   rewrite E;cbn [policy_sum];ring.
Qed.

Lemma d13_plane_tap : forall n k m j p (f:nat->nat->R),
 d13_plane n k (fun d=>d13_tap m j p (f d))=
 d13_tap m j p (fun q=>d13_plane n k (fun d=>f d q)).
Proof.
 intros;unfold d13_tap;destruct ((j<=?S p)&&(S p<?j+m))%nat;[reflexivity|].
 unfold d13_plane;destruct k as [|[|k]];rewrite policy_sum_const;ring.
Qed.

(** Padding in the prepared direct convolution: index zero and index n+1
    are explicit zeros; the interior index q reads input q-1. *)
Definition d13_pad n q (f:nat->R) : R :=
 if ((1<=?q)&&(q<?n+1))%nat then f (q-1)%nat else 0.

Lemma d13_spatial_reverse : forall n a p f,(a<3)%nat ->
 d13_tap n (2-a) p f=d13_pad n (p+a) f.
Proof.
 intros n a p f A;unfold d13_tap,d13_pad.
 destruct ((2-a<=?S p)&&(S p<?2-a+n))%nat eqn:L;
 destruct ((1<=?p+a)&&(p+a<?n+1))%nat eqn:R;try reflexivity.
 - f_equal;apply andb_true_iff in L;apply andb_true_iff in R.
   destruct L as [L1 L2];destruct R as [R1 R2].
   apply Nat.leb_le in L1;apply Nat.ltb_lt in L2;
   apply Nat.leb_le in R1;apply Nat.ltb_lt in R2;lia.
 - apply andb_true_iff in L;apply andb_false_iff in R.
   destruct L as [L1 L2];apply Nat.leb_le in L1;apply Nat.ltb_lt in L2.
   destruct R as [R|R];[apply Nat.leb_gt in R|apply Nat.ltb_ge in R];lia.
 - apply andb_false_iff in L;apply andb_true_iff in R.
   destruct R as [R1 R2];apply Nat.leb_le in R1;apply Nat.ltb_lt in R2.
   destruct L as [L|L];[apply Nat.leb_gt in L|apply Nat.ltb_ge in L];lia.
Qed.

Lemma d13_sum3_reverse : forall f,
 policy_sum 3 f=policy_sum 3 (fun a=>f (2-a)%nat).
Proof. intros;cbn;ring. Qed.

Definition d13_convolution D H W IC
 (x:nat->nat->nat->nat->R) (weight:nat->nat->nat->nat->R)
 (bias:R) pd ph pw : R :=
 bias+policy_sum IC (fun i=>policy_sum 3 (fun kd=>policy_sum 3 (fun kh=>policy_sum 3 (fun kw=>
 weight i kd kh kw*d13_tap D kd pd (fun d=>
 d13_tap H kh ph (fun h=>d13_tap W kw pw (fun w=>x i d h w))))))).

Definition d13_prepared D H W IC
 (x:nat->nat->nat->nat->R) (weight:nat->nat->nat->nat->R) ph pw : R :=
 policy_sum IC (fun i=>policy_sum 3 (fun kd=>policy_sum 3 (fun a=>policy_sum 3 (fun c=>
 weight i kd (2-a)%nat (2-c)%nat*
 d13_pad H (ph+a) (fun h=>d13_pad W (pw+c) (fun w=>d13_plane D kd (fun d=>x i d h w))))))).

Theorem d13_regroup : forall D H W IC x weight ph pw,(0<D)%nat ->
 policy_sum D (fun pd=>d13_convolution D H W IC x weight 0 pd ph pw)=
 d13_prepared D H W IC x weight ph pw.
Proof.
 intros D H W IC x weight ph pw D0;unfold d13_convolution,d13_prepared.
 rewrite policy_sum_plus,policy_sum_const,Rmult_0_r,Rplus_0_l.
 rewrite policy_sum_swap;apply policy_sum_ext;intros i I.
 rewrite policy_sum_swap;apply policy_sum_ext;intros kd Kd.
 rewrite policy_sum_swap.
 rewrite d13_sum3_reverse at 1.
 apply policy_sum_ext;intros a A.
 rewrite policy_sum_swap.
 rewrite d13_sum3_reverse at 1.
 apply policy_sum_ext;intros c C.
 rewrite policy_sum_scale,d13_depth_sum by assumption.
 rewrite d13_plane_tap;cbn beta.
 rewrite d13_spatial_reverse by assumption.
 f_equal;unfold d13_pad;destruct ((1<=?ph+a)&&(ph+a<?H+1))%nat;[|reflexivity].
 rewrite d13_plane_tap.
 apply d13_spatial_reverse;assumption.
Qed.

Theorem d13_model_identity : forall D H W IC x weight bias ph pw,(0<D)%nat ->
 policy_sum D (fun pd=>d13_convolution D H W IC x weight bias pd ph pw)/INR D=
 bias+d13_prepared D H W IC x weight ph pw/INR D.
Proof.
 intros D H W IC x weight bias ph pw D0.
 assert (E:policy_sum D (fun pd=>d13_convolution D H W IC x weight bias pd ph pw)=
   INR D*bias+policy_sum D (fun pd=>d13_convolution D H W IC x weight 0 pd ph pw)).
 { unfold d13_convolution;rewrite policy_sum_plus,policy_sum_const.
   rewrite policy_sum_plus,policy_sum_const,Rmult_0_r,Rplus_0_l;reflexivity. }
 rewrite E,d13_regroup by assumption.
 assert (NZ:INR D<>0) by (apply not_0_INR;lia).
 field;assumption.
Qed.

(** The scalar convolution consumes exactly this flattened order: input
    channel, depth tap, height tap, width tap.  This bridges the nested real
    identity to ChainPolicy's finite product sum without reassociation claims
    about the FP32 implementation. *)
Lemma d13_flat_sum : forall IC f,
 policy_sum (IC*27) f=
 policy_sum IC (fun i=>policy_sum 3 (fun kd=>policy_sum 3 (fun a=>policy_sum 3 (fun c=>
 f (i*27+kd*9+a*3+c)%nat)))).
Proof.
 intros IC f;rewrite policy_sum_split;apply policy_sum_ext;intros i I.
 change (policy_sum (3*9) (fun j=>f (i*27+j)%nat)=
   policy_sum 3 (fun kd=>policy_sum 3 (fun a=>policy_sum 3 (fun c=>f (i*27+kd*9+a*3+c)%nat)))).
 rewrite policy_sum_split;apply policy_sum_ext;intros kd Kd.
 change (policy_sum (3*3) (fun j=>f (i*27+(kd*9+j))%nat)=
   policy_sum 3 (fun a=>policy_sum 3 (fun c=>f (i*27+kd*9+a*3+c)%nat))).
 rewrite policy_sum_split;apply policy_sum_ext;intros a A.
 apply policy_sum_ext;intros c C;f_equal;lia.
Qed.

Theorem d13_prepared_products : forall D H W IC x weight ph pw
 (inputs weights:nat->R),
 (forall i kd a c,(i<IC)%nat -> (kd<3)%nat -> (a<3)%nat -> (c<3)%nat ->
   inputs (i*27+kd*9+a*3+c)%nat=
    d13_pad H (ph+a) (fun h=>d13_pad W (pw+c) (fun w=>d13_plane D kd (fun d=>x i d h w)))) ->
 (forall i kd a c,(i<IC)%nat -> (kd<3)%nat -> (a<3)%nat -> (c<3)%nat ->
   weights (i*27+kd*9+a*3+c)%nat=weight i kd (2-a)%nat (2-c)%nat) ->
 policy_sum (IC*27) (fun k=>inputs k*weights k)=d13_prepared D H W IC x weight ph pw.
Proof.
 intros D H W IC x weight ph pw inputs weights X Wt.
 rewrite d13_flat_sum;unfold d13_prepared.
 apply policy_sum_ext;intros i I;apply policy_sum_ext;intros kd Kd.
 apply policy_sum_ext;intros a A;apply policy_sum_ext;intros c C.
 rewrite X,Wt by assumption;ring.
Qed.

