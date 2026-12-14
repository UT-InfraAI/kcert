(** * Numerical-policy library (#466): FP32 Winograd F(2x2, 3x3).

    The value function [wg_output] is the strict FP32 Winograd F(2x2, 3x3)
    computation of one output of a 3x3 correlation, operation by operation:
    the input transform [B^T d B] (two roundings per entry), the weight
    transform [G g G^T] (at most four additions and two halvings per entry),
    one ascending FMA chain over the [n] input channels per transform entry
    from [+0], and the output transform [A^T M A] (four roundings).

    - [winograd_identity]: in real arithmetic the transforms compose to the
      correlation, [A^T ((G g G^T) . (B^T d B)) A = sum_{k,l} d(p+k)(q+l) g(k)(l)],
      for every channel count;
    - [policy_fma_chain_partial]: an FMA chain over approximate terms is
      within [(1+u)^n sum_k (D_k + u |s_(k+1)| + 2^-150)] of the exact sum,
      where [s_(k+1)] are the exact partial sums and [D_k] the term errors;
    - [winograd_output_error]: for finite words of magnitude at most [2^20]
      and [n <= 2^20], the computed output is finite and within

        ((1+u)^4 - 1) sum_fp |M_ab| + (1+u)^4 sum_fp E_ab

      of the exact correlation, where [fp] is the 3x3 footprint of output
      [(p, q)], [M_ab] the exact channel sums, and
      [E_ab = (1+u)^n sum_ic (((1+u)^8 - 1) Vbar Ubar + (1+u)^2 4 2^-150 Vbar
              + u |s_(ic+1)| + 2^-150)]
      with [Vbar = |B^T| |d| |B|] and [Ubar = |G| |g| |G^T|].

    The bound depends on the data only through these exact sums. *)
From Stdlib Require Import ZArith.ZArith Reals.Reals Lia Lra Psatz.
From Flocq.Core Require Import Core.
From Kcert.Spec.ir Require Import FloatingBits FloatingCompute.
From Kcert.Spec.numerics Require Import FloatingArithmetic FlocqBridge FloatingComputeBridge FloatingExpInput
 FloatingApproxRounding FloatingSubtraction FloatingExpApproxBound PolicySums PolicyOperations PolicyBracket
 PolicyChains.
Open Scope R_scope.

(** ** One strict subtraction of finite words *)
Theorem policy_subtract_relative : forall x y,policy_finite x -> policy_finite y ->
 Rabs (fp32_word_real x-fp32_word_real y)<=policy_overflow ->
 policy_finite (policy_subtract x y) /\
 fp32_word_real (policy_subtract x y)=fp32_round (fp32_word_real x-fp32_word_real y) /\
 Rabs (fp32_word_real (policy_subtract x y)-(fp32_word_real x-fp32_word_real y))<=
  fp32_u*Rabs (fp32_word_real x-fp32_word_real y).
Proof.
 intros x y X Y Bound;unfold policy_subtract.
 pose proof (policy_binary_some ComputeSubtract x y X Y) as Computed.
 destruct (compute_subtract_finite_rounded Binary32 NearestEven x y _ (proj2 X) (proj2 Y)
   (fp32_below_overflow _ Bound) Computed) as [Value [Finite _]].
 change (fp32_word_real (policy_binary ComputeSubtract x y)=fp32_round (fp32_word_real x-fp32_word_real y)) in Value.
 split;[split;[apply policy_binary_valid;assumption|exact Finite]|].
 split;[exact Value|].
 pose proof (policy_round_sum_relative (fp32_word_real x) (-fp32_word_real y) (policy_word_format x)
  (generic_format_opp _ _ _ (policy_word_format y))) as Error.
 unfold Rminus in Value|-*;rewrite Value;exact Error.
Qed.

(** ** The word [0.5] *)
Definition policy_half : Z := 1056964608.
Lemma policy_half_finite : policy_finite policy_half /\ fp32_word_real policy_half=/2.
Proof.
 split;[split;[unfold floating_raw_valid,policy_half;cbn;lia|apply expa_constant_finite;unfold policy_half;lia]|].
 unfold policy_half;fp32_constant_value 8388608 16777216.
Qed.

Lemma wg_u_facts : 0<fp32_u /\ fp32_u<1/1000 /\ 0<policy_tiny /\ policy_tiny<1/1000.
Proof.
 pose proof policy_u_range;pose proof policy_tiny_value as T;rewrite T;split;[lra|split;[lra|split;[|]]].
 - apply Rinv_0_lt_compat;lra.
 - unfold Rdiv;rewrite Rmult_1_l;apply Rinv_lt_contravar;[apply Rmult_lt_0_compat|];lra.
Qed.

(** ** Approximations

    [wg_approx w X Xb alpha beta]: [w] is a finite word within [alpha Xb + beta]
    of the exact value [X], and [|X| <= Xb]. *)
Definition wg_approx (w:Z) (X Xb alpha beta:R) :=
 policy_finite w /\ Rabs (fp32_word_real w-X)<=alpha*Xb+beta /\ Rabs X<=Xb.

Lemma wg_approx_word : forall w,policy_finite w -> wg_approx w (fp32_word_real w) (Rabs (fp32_word_real w)) 0 0.
Proof. intros w W;split;[exact W|rewrite Rminus_diag,Rabs_R0;lra]. Qed.

Lemma wg_approx_weaken : forall w X Xb alpha beta alpha' beta',0<=Xb -> alpha<=alpha' -> beta<=beta' ->
 wg_approx w X Xb alpha beta -> wg_approx w X Xb alpha' beta'.
Proof.
 intros w X Xb alpha beta alpha' beta' P A B [F [E M]];split;[exact F|split;[|exact M]].
 assert (alpha*Xb<=alpha'*Xb) by (apply Rmult_le_compat_r;lra);lra.
Qed.

Lemma wg_approx_magnitude : forall w X Xb alpha beta,wg_approx w X Xb alpha beta ->
 Rabs (fp32_word_real w)<=(1+alpha)*Xb+beta.
Proof.
 intros w X Xb alpha beta [_ [E M]].
 pose proof (Rabs_triang (fp32_word_real w-X) X);replace (fp32_word_real w-X+X) with (fp32_word_real w) in * by ring.
 lra.
Qed.

Definition wg_op (sub:bool) x y := if sub then policy_subtract x y else policy_add x y.
Definition wr_op (sub:bool) (x y:R) := if sub then x-y else x+y.

Theorem wg_approx_op : forall sub x y X Y Xb Yb alpha bx byy,0<=alpha -> 0<=bx -> 0<=byy ->
 wg_approx x X Xb alpha bx -> wg_approx y Y Yb alpha byy ->
 (1+alpha)*(Xb+Yb)+bx+byy<=policy_overflow ->
 wg_approx (wg_op sub x y) (wr_op sub X Y) (Xb+Yb) ((1+fp32_u)*(1+alpha)-1) ((1+fp32_u)*(bx+byy)).
Proof.
 intros sub x y X Y Xb Yb alpha bx byy A0 B0 C0 AX AY Room.
 pose proof (wg_approx_magnitude _ _ _ _ _ AX) as MX;pose proof (wg_approx_magnitude _ _ _ _ _ AY) as MY.
 destruct AX as [FX [EX BX]];destruct AY as [FY [EY BY]].
 pose proof (proj1 wg_u_facts) as U.
 assert (XbN:0<=Xb) by (pose proof (Rabs_pos X);lra);assert (YbN:0<=Yb) by (pose proof (Rabs_pos Y);lra).
 destruct sub;unfold wg_op,wr_op.
 - assert (S:Rabs (fp32_word_real x-fp32_word_real y)<=(1+alpha)*(Xb+Yb)+bx+byy).
   { unfold Rminus;pose proof (Rabs_triang (fp32_word_real x) (-fp32_word_real y));rewrite Rabs_Ropp in *;lra. }
   destruct (policy_subtract_relative x y FX FY ltac:(lra)) as [F [_ E]].
   split;[exact F|split].
   + replace (fp32_word_real (policy_subtract x y)-(X-Y)) with
      ((fp32_word_real (policy_subtract x y)-(fp32_word_real x-fp32_word_real y))+
       ((fp32_word_real x-X)-(fp32_word_real y-Y))) by ring.
     pose proof (Rabs_triang (fp32_word_real (policy_subtract x y)-(fp32_word_real x-fp32_word_real y))
      ((fp32_word_real x-X)-(fp32_word_real y-Y))).
     unfold Rminus at 3;pose proof (Rabs_triang (fp32_word_real x-X) (-(fp32_word_real y-Y)));rewrite Rabs_Ropp in *.
     assert (fp32_u*Rabs (fp32_word_real x-fp32_word_real y)<=fp32_u*((1+alpha)*(Xb+Yb)+bx+byy))
      by (apply Rmult_le_compat_l;lra).
     unfold Rminus in *;nra.
   + unfold Rminus;pose proof (Rabs_triang X (-Y));rewrite Rabs_Ropp in *;lra.
 - assert (S:Rabs (fp32_word_real x+fp32_word_real y)<=(1+alpha)*(Xb+Yb)+bx+byy).
   { pose proof (Rabs_triang (fp32_word_real x) (fp32_word_real y));lra. }
   destruct (policy_add_relative x y FX FY ltac:(lra)) as [F [_ E]].
   split;[exact F|split].
   + replace (fp32_word_real (policy_add x y)-(X+Y)) with
      ((fp32_word_real (policy_add x y)-(fp32_word_real x+fp32_word_real y))+
       ((fp32_word_real x-X)+(fp32_word_real y-Y))) by ring.
     pose proof (Rabs_triang (fp32_word_real (policy_add x y)-(fp32_word_real x+fp32_word_real y))
      ((fp32_word_real x-X)+(fp32_word_real y-Y))).
     pose proof (Rabs_triang (fp32_word_real x-X) (fp32_word_real y-Y)).
     assert (fp32_u*Rabs (fp32_word_real x+fp32_word_real y)<=fp32_u*((1+alpha)*(Xb+Yb)+bx+byy))
      by (apply Rmult_le_compat_l;lra).
     nra.
   + pose proof (Rabs_triang X Y);lra.
Qed.

Theorem wg_approx_half : forall x X Xb alpha bx,0<=alpha -> 0<=bx -> wg_approx x X Xb alpha bx ->
 (1+alpha)*Xb+bx<=policy_overflow ->
 wg_approx (policy_multiply x policy_half) (X*/2) (Xb*/2) ((1+fp32_u)*(1+alpha)-1)
  ((1+fp32_u)*(bx*/2)+policy_tiny).
Proof.
 intros x X Xb alpha bx A0 B0 AX Room.
 pose proof (wg_approx_magnitude _ _ _ _ _ AX) as MX;destruct AX as [FX [EX BX]].
 destruct policy_half_finite as [FH VH].
 pose proof (proj1 wg_u_facts) as U.
 assert (XbN:0<=Xb) by (pose proof (Rabs_pos X);lra).
 assert (Prod:Rabs (fp32_word_real x*fp32_word_real policy_half)=Rabs (fp32_word_real x)*/2).
 { rewrite VH,Rabs_mult,(Rabs_right (/2)) by lra;reflexivity. }
 destruct (policy_multiply_error x policy_half FX FH ltac:(rewrite Prod;pose proof (Rabs_pos (fp32_word_real x));lra)) as [F [_ E]].
 rewrite Prod in E;rewrite VH in E.
 split;[exact F|split].
 - replace (fp32_word_real (policy_multiply x policy_half)-X*/2) with
    ((fp32_word_real (policy_multiply x policy_half)-fp32_word_real x*/2)+(fp32_word_real x-X)*/2) by ring.
   pose proof (Rabs_triang (fp32_word_real (policy_multiply x policy_half)-fp32_word_real x*/2) ((fp32_word_real x-X)*/2)).
   rewrite (Rabs_mult (fp32_word_real x-X)),(Rabs_right (/2)) in * by lra.
   assert (fp32_u*(Rabs (fp32_word_real x)*/2)<=fp32_u*(((1+alpha)*Xb+bx)*/2)) by (apply Rmult_le_compat_l;lra).
   nra.
 - rewrite Rabs_mult,(Rabs_right (/2)) by lra;lra.
Qed.

(** ** FMA chains with exact partial sums *)
Theorem policy_fma_chain_partial : forall (a b:nat->Z) (P Pb D:nat->R) n,
 (forall k,(k<n)%nat -> policy_finite (a k) /\ policy_finite (b k)) ->
 (forall k,(k<n)%nat -> Rabs (fp32_word_real (a k)*fp32_word_real (b k)-P k)<=D k) ->
 (forall k,(k<n)%nat -> Rabs (P k)<=Pb k) ->
 (1+fp32_u)^n*(policy_sum n Pb+policy_sum n D+policy_sum n (fun k=>D k+fp32_u*policy_sum n Pb+policy_tiny))
  <=policy_overflow ->
 policy_finite (policy_fma_chain a b n) /\
 Rabs (fp32_word_real (policy_fma_chain a b n)-policy_sum n P)<=
  (1+fp32_u)^n*policy_sum n (fun k=>D k+fp32_u*Rabs (policy_sum (S k) P)+policy_tiny).
Proof.
 intros a b P Pb D n Words Terms Bars Room.
 pose proof wg_u_facts as [U0 [U1 [T0 _]]].
 assert (DN:forall k,(k<n)%nat -> 0<=D k).
 { intros k K;pose proof (Terms k K);pose proof (Rabs_pos (fp32_word_real (a k)*fp32_word_real (b k)-P k));lra. }
 assert (PbN:forall k,(k<n)%nat -> 0<=Pb k) by (intros k K;pose proof (Bars k K);pose proof (Rabs_pos (P k));lra).
 pose proof (policy_sum_nonneg n Pb PbN) as SPb.
 pose proof (policy_sum_nonneg n D DN) as SD.
 set (F:=fun k=>D k+fp32_u*Rabs (policy_sum (S k) P)+policy_tiny).
 set (G:=fun k=>D k+fp32_u*policy_sum n Pb+policy_tiny).
 assert (Partial:forall k,(k<n)%nat -> Rabs (policy_sum (S k) P)<=policy_sum n Pb).
 { intros k K;apply Rle_trans with (policy_sum (S k) Pb);
    [apply policy_sum_abs_le;intros j J;apply Bars;lia|apply policy_sum_prefix;[lia|exact PbN]]. }
 assert (FN:forall k,(k<n)%nat -> 0<=F k).
 { intros k K;unfold F;pose proof (DN k K);pose proof (Rmult_le_pos _ _ (Rlt_le _ _ U0) (Rabs_pos (policy_sum (S k) P)));lra. }
 assert (GN:forall k,(k<n)%nat -> 0<=G k).
 { intros k K;unfold G;pose proof (DN k K);pose proof (Rmult_le_pos _ _ (Rlt_le _ _ U0) SPb);lra. }
 assert (FG:forall m,(m<=n)%nat -> 0<=policy_sum m F<=policy_sum n G).
 { intros m M;split;[apply policy_sum_nonneg;intros k K;apply FN;lia|].
   apply Rle_trans with (policy_sum m G).
   - apply policy_sum_le;intros k K;unfold F,G.
     assert (fp32_u*Rabs (policy_sum (S k) P)<=fp32_u*policy_sum n Pb) by (apply Rmult_le_compat_l;[lra|apply Partial;lia]).
     lra.
   - apply policy_sum_prefix;[exact M|exact GN]. }
 assert (Pn:forall m,(m<=n)%nat -> 1<=(1+fp32_u)^m<=(1+fp32_u)^n).
 { intros m M;split;[apply policy_pow_ge_one;lra|apply policy_pow_monotone;[lra|exact M]]. }
 assert (Inv:forall m,(m<=n)%nat -> policy_finite (policy_fma_chain a b m) /\
   Rabs (fp32_word_real (policy_fma_chain a b m)-policy_sum m P)<=(1+fp32_u)^m*policy_sum m F).
 { induction m as [|m IH];intros M.
   - unfold policy_fma_chain;cbn [policy_fold policy_sum pow].
     destruct policy_zero_finite as [Z0 ZV];rewrite ZV,Rminus_0_r,Rabs_R0;split;[exact Z0|lra].
   - destruct (IH ltac:(lia)) as [Fin Err];clear IH.
     unfold policy_fma_chain in *;cbn [policy_fold policy_sum pow] in *.
     set (z:=policy_fold (fun k acc=>policy_fma (a k) (b k) acc) 0%Z m) in *.
     set (pr:=fp32_word_real (a m)*fp32_word_real (b m)).
     set (e:=fp32_word_real z-policy_sum m P) in *.
     set (dl:=pr-P m).
     destruct (Words m ltac:(lia)) as [Am Bm].
     pose proof (Terms m ltac:(lia)) as Dm;fold pr dl in Dm.
     pose proof (DN m ltac:(lia)) as Dm0.
     pose proof (Partial m ltac:(lia)) as Sm;cbn [policy_sum] in Sm.
     pose proof (FG m ltac:(lia)) as [FGm0 FGm].
     pose proof (Pn m ltac:(lia)) as [Pm1 Pmn].
     assert (Em:Rabs e<=(1+fp32_u)^n*policy_sum n G).
     { apply Rle_trans with ((1+fp32_u)^m*policy_sum m F);[exact Err|].
       apply Rmult_le_compat;[lra|lra|exact Pmn|exact FGm]. }
     assert (D_le:D m<=policy_sum n D) by (apply policy_sum_term;[lia|exact DN]).
     assert (Split:pr+fp32_word_real z=(policy_sum m P+P m)+e+dl) by (unfold e,dl;ring).
     assert (Mag:Rabs (pr+fp32_word_real z)<=Rabs (policy_sum m P+P m)+Rabs e+Rabs dl).
     { rewrite Split;pose proof (Rabs_triang ((policy_sum m P+P m)+e) dl);
       pose proof (Rabs_triang (policy_sum m P+P m) e);lra. }
     assert (Range:Rabs (pr+fp32_word_real z)<=policy_overflow).
     { pose proof (Pn n (le_n n)) as [Pn1 _].
       assert (policy_sum n Pb+policy_sum n D<=(1+fp32_u)^n*(policy_sum n Pb+policy_sum n D)) by nra.
       assert (Rabs (pr+fp32_word_real z)<=(1+fp32_u)^n*(policy_sum n Pb+policy_sum n D+policy_sum n G)) by nra.
       unfold G in *;lra. }
     destruct (policy_fma_error (a m) (b m) z Am Bm Fin Range) as [Fnext [_ Enext]];fold pr in Enext.
     split;[exact Fnext|].
     set (w:=fp32_word_real (policy_fma (a m) (b m) z)) in *.
     assert (Diff:w-(policy_sum m P+P m)=(w-(pr+fp32_word_real z))+e+dl) by (unfold e,dl;ring).
     rewrite Diff.
     pose proof (Rabs_triang ((w-(pr+fp32_word_real z))+e) dl).
     pose proof (Rabs_triang (w-(pr+fp32_word_real z)) e).
     assert (Inner:fp32_u*Rabs (pr+fp32_word_real z)<=fp32_u*(Rabs (policy_sum m P+P m)+Rabs e+Rabs dl))
      by (apply Rmult_le_compat_l;lra).
     assert (Fm:F m=D m+fp32_u*Rabs (policy_sum m P+P m)+policy_tiny) by reflexivity.
     assert (Grow:(1+fp32_u)*D m+fp32_u*Rabs (policy_sum m P+P m)+policy_tiny<=(1+fp32_u)*(1+fp32_u)^m*F m).
     { rewrite Fm.
       assert (1+fp32_u<=(1+fp32_u)*(1+fp32_u)^m) by nra.
       pose proof (Rmult_le_pos _ _ (Rlt_le _ _ U0) (Rabs_pos (policy_sum m P+P m))).
       nra. }
     assert (Prev:(1+fp32_u)*Rabs e<=(1+fp32_u)*((1+fp32_u)^m*policy_sum m F)) by (apply Rmult_le_compat_l;lra).
     pose proof (Rabs_pos e);pose proof (Rabs_pos dl).
     nra. }
 exact (Inv n (le_n n)).
Qed.


(** ** The value function *)

(** Rows of [B^T]: entry [a] combines rows [i1] and [i2], subtracting when the flag is set. *)
Definition wg_bt (a:nat) : nat*nat*bool :=
 match a with O=>(0,2,true) | S O=>(1,2,false) | S (S O)=>(2,1,true) | _=>(1,3,true) end%nat.
Lemma wg_bt_range : forall a,let '(i1,i2,_):=wg_bt a in (i1<4 /\ i2<4)%nat.
Proof. intros [|[|[|a]]];cbn;lia. Qed.

(** The input transform of a 4x4 patch [d], the weight transform of a 3x3 filter [g],
    one FMA chain per entry and the output transform. *)
Definition wg_V (d:nat->nat->Z) a b :=
 let '(i1,i2,sa):=wg_bt a in let '(j1,j2,sb):=wg_bt b in
 wg_op sb (wg_op sa (d i1 j1) (d i2 j1)) (wg_op sa (d i1 j2) (d i2 j2)).
Definition wg_T (g:nat->nat->Z) a l :=
 match a with
 | O=>g 0%nat l
 | S O=>policy_multiply (policy_add (policy_add (g 0%nat l) (g 2%nat l)) (g 1%nat l)) policy_half
 | S (S O)=>policy_multiply (policy_subtract (policy_add (g 0%nat l) (g 2%nat l)) (g 1%nat l)) policy_half
 | _=>g 2%nat l end.
Definition wg_U (g:nat->nat->Z) a b :=
 match b with
 | O=>wg_T g a 0%nat
 | S O=>policy_multiply (policy_add (policy_add (wg_T g a 0%nat) (wg_T g a 2%nat)) (wg_T g a 1%nat)) policy_half
 | S (S O)=>policy_multiply (policy_subtract (policy_add (wg_T g a 0%nat) (wg_T g a 2%nat)) (wg_T g a 1%nat)) policy_half
 | _=>wg_T g a 2%nat end.
Definition wg_M (d:nat->nat->nat->Z) (g:nat->nat->nat->Z) n a b :=
 policy_fma_chain (fun ic=>wg_V (d ic) a b) (fun ic=>wg_U (g ic) a b) n.
Definition wg_R (m:nat->nat->Z) p j :=
 match p with
 | O=>policy_add (policy_add (m 0%nat j) (m 1%nat j)) (m 2%nat j)
 | _=>policy_subtract (policy_subtract (m 1%nat j) (m 2%nat j)) (m 3%nat j) end.
Definition wg_Y (m:nat->nat->Z) p q :=
 match q with
 | O=>policy_add (policy_add (wg_R m p 0%nat) (wg_R m p 1%nat)) (wg_R m p 2%nat)
 | _=>policy_subtract (policy_subtract (wg_R m p 1%nat) (wg_R m p 2%nat)) (wg_R m p 3%nat) end.
Definition wg_output d g n p q := wg_Y (wg_M d g n) p q.

(** The same computation in real arithmetic, and its absolute-value propagation. *)
Definition wr_V (d:nat->nat->R) a b :=
 let '(i1,i2,sa):=wg_bt a in let '(j1,j2,sb):=wg_bt b in
 wr_op sb (wr_op sa (d i1 j1) (d i2 j1)) (wr_op sa (d i1 j2) (d i2 j2)).
Definition wa_V (d:nat->nat->R) a b :=
 let '(i1,i2,_):=wg_bt a in let '(j1,j2,_):=wg_bt b in
 (Rabs (d i1 j1)+Rabs (d i2 j1))+(Rabs (d i1 j2)+Rabs (d i2 j2)).
Definition wr_T (g:nat->nat->R) a l :=
 match a with
 | O=>g 0%nat l | S O=>((g 0%nat l+g 2%nat l)+g 1%nat l)*/2 | S (S O)=>((g 0%nat l+g 2%nat l)-g 1%nat l)*/2
 | _=>g 2%nat l end.
Definition wa_T (g:nat->nat->R) a l :=
 match a with
 | O=>Rabs (g 0%nat l) | S O | S (S O)=>((Rabs (g 0%nat l)+Rabs (g 2%nat l))+Rabs (g 1%nat l))*/2
 | _=>Rabs (g 2%nat l) end.
Definition wr_U (g:nat->nat->R) a b :=
 match b with
 | O=>wr_T g a 0%nat | S O=>((wr_T g a 0%nat+wr_T g a 2%nat)+wr_T g a 1%nat)*/2
 | S (S O)=>((wr_T g a 0%nat+wr_T g a 2%nat)-wr_T g a 1%nat)*/2 | _=>wr_T g a 2%nat end.
Definition wa_U (g:nat->nat->R) a b :=
 match b with
 | O=>wa_T g a 0%nat | S O | S (S O)=>((wa_T g a 0%nat+wa_T g a 2%nat)+wa_T g a 1%nat)*/2
 | _=>wa_T g a 2%nat end.
Definition wr_M (d g:nat->nat->nat->R) n a b := policy_sum n (fun ic=>wr_V (d ic) a b*wr_U (g ic) a b).
Definition wr_R (m:nat->nat->R) p j :=
 match p with O=>(m 0%nat j+m 1%nat j)+m 2%nat j | _=>(m 1%nat j-m 2%nat j)-m 3%nat j end.
Definition wr_Y (m:nat->nat->R) p q :=
 match q with O=>(wr_R m p 0%nat+wr_R m p 1%nat)+wr_R m p 2%nat | _=>(wr_R m p 1%nat-wr_R m p 2%nat)-wr_R m p 3%nat end.

(** The 3x3 footprint of output [(p, q)] and the correlation. *)
Definition wg_footprint (f:nat->nat->R) p q :=
 policy_sum 3 (fun k=>policy_sum 3 (fun l=>f (p+k)%nat (q+l)%nat)).
Definition wr_correlation (d g:nat->nat->nat->R) n p q :=
 policy_sum n (fun ic=>wg_footprint (fun i j=>d ic i j*g ic (i-p)%nat (j-q)%nat) p q).

(** ** The real identity *)
Lemma wr_Y_linear : forall (f:nat->nat->nat->R) n p q,
 wr_Y (fun a b=>policy_sum n (fun ic=>f ic a b)) p q=policy_sum n (fun ic=>wr_Y (f ic) p q).
Proof.
 intros f n p q;induction n as [|n IH];cbn [policy_sum].
 - destruct p as [|p];destruct q as [|q];cbn;ring.
 - rewrite <-IH;destruct p as [|p];destruct q as [|q];cbn;ring.
Qed.

Lemma winograd_tile_identity : forall (d g:nat->nat->R) p q,(p<2)%nat -> (q<2)%nat ->
 wr_Y (fun a b=>wr_V d a b*wr_U g a b) p q=
 wg_footprint (fun i j=>d i j*g (i-p)%nat (j-q)%nat) p q.
Proof.
 intros d g p q P Q.
 destruct p as [|[|p]];try lia;destruct q as [|[|q]];try lia;
  unfold wg_footprint,wr_Y,wr_R,wr_V,wr_U,wr_T,wg_bt,wr_op;cbn -[Rinv];field.
Qed.

Theorem winograd_identity : forall (d g:nat->nat->nat->R) n p q,(p<2)%nat -> (q<2)%nat ->
 wr_Y (wr_M d g n) p q=wr_correlation d g n p q.
Proof.
 intros d g n p q P Q;unfold wr_M,wr_correlation.
 rewrite (wr_Y_linear (fun ic a b=>wr_V (d ic) a b*wr_U (g ic) a b)).
 apply policy_sum_ext;intros ic _;apply winograd_tile_identity;assumption.
Qed.

(** ** Error bounds of the transforms *)
Definition wg_L : R := 1048576.

Lemma wg_overflow_value : policy_overflow=170141183460469231731687303715884105728.
Proof. reflexivity. Qed.

Lemma wg_one_plus_u : 1<=1+fp32_u<=1001/1000.
Proof. pose proof wg_u_facts;lra. Qed.

Lemma wg_pow_range : forall k,(k<=8)%nat -> 1<=(1+fp32_u)^k<=2.
Proof.
 intros k K;pose proof wg_u_facts as [U0 [U1 _]];split;[apply policy_pow_ge_one;lra|].
 apply Rle_trans with ((1+fp32_u)^8);[apply policy_pow_monotone;[lra|exact K]|].
 assert (A:(1+fp32_u)^2<=1001/1000*(1001/1000)) by (cbn;nra).
 assert (B:(1+fp32_u)^4<=(1001/1000*(1001/1000))*(1001/1000*(1001/1000))).
 { replace ((1+fp32_u)^4) with ((1+fp32_u)^2*(1+fp32_u)^2) by ring.
   pose proof (pow_le (1+fp32_u) 2 ltac:(lra));apply Rmult_le_compat;lra. }
 replace ((1+fp32_u)^8) with ((1+fp32_u)^4*(1+fp32_u)^4) by ring.
 pose proof (pow_le (1+fp32_u) 4 ltac:(lra)).
 assert ((1+fp32_u)^4*(1+fp32_u)^4<=((1001/1000*(1001/1000))*(1001/1000*(1001/1000)))*
  ((1001/1000*(1001/1000))*(1001/1000*(1001/1000)))) by (apply Rmult_le_compat;lra).
 lra.
Qed.

Lemma wg_pow_channels : forall n,(INR n<=wg_L) -> 1<=(1+fp32_u)^n<=2.
Proof.
 intros n N;pose proof wg_u_facts as [U0 [U1 _]];split;[apply policy_pow_ge_one;lra|].
 pose proof (policy_pow_upper fp32_u n ltac:(lra)) as E.
 assert (Y:0<=INR n*fp32_u<=1/16).
 { rewrite fp32_u_value;unfold wg_L in N;pose proof (pos_INR n);split;[|];nra. }
 pose proof (policy_exp_small_upper (INR n*fp32_u) ltac:(lra)) as X.
 assert (/(1-INR n*fp32_u)<=2).
 { apply Rmult_le_reg_l with (1-INR n*fp32_u);[lra|];rewrite Rinv_r by lra;lra. }
 lra.
Qed.

Lemma wg_approx_op_same : forall sub x y X Y Xb Yb alpha bx byy,
 wg_approx x X Xb alpha bx -> wg_approx y Y Yb alpha byy -> 0<=alpha -> 0<=bx -> 0<=byy ->
 Xb+Yb<=2^90 -> alpha<=1 -> bx<=2^90 -> byy<=2^90 ->
 wg_approx (wg_op sub x y) (wr_op sub X Y) (Xb+Yb) ((1+fp32_u)*(1+alpha)-1) ((1+fp32_u)*(bx+byy)).
Proof.
 intros sub x y X Y Xb Yb alpha bx byy AX AY A0 B0 C0 S A1 BX BY.
 apply wg_approx_op;try assumption.
 assert (0<=Xb+Yb) by (destruct AX as [_ [_ MX]];destruct AY as [_ [_ MY]];
  pose proof (Rabs_pos X);pose proof (Rabs_pos Y);lra).
 rewrite wg_overflow_value;cbn in S,BX,BY|-*;nra.
Qed.

Lemma wg_half_step : forall x X Xb alpha bx,wg_approx x X Xb alpha bx -> 0<=alpha -> 0<=bx ->
 (1+alpha)*Xb+bx<=policy_overflow ->
 wg_approx (policy_multiply x policy_half) (X*/2) (Xb*/2) ((1+fp32_u)*(1+alpha)-1)
  ((1+fp32_u)*(bx*/2)+policy_tiny).
Proof. intros x X Xb alpha bx A B C R;apply wg_approx_half;assumption. Qed.

Lemma wg_approx_word_bound : forall w,policy_finite w -> Rabs (fp32_word_real w)<=wg_L ->
 forall alpha beta,0<=alpha -> 0<=beta -> wg_approx w (fp32_word_real w) (Rabs (fp32_word_real w)) alpha beta.
Proof.
 intros w W _ alpha beta A B;apply wg_approx_weaken with 0 0;
  [apply Rabs_pos|exact A|exact B|apply wg_approx_word;exact W].
Qed.

Definition wg_word_bounded (d:nat->nat->Z) (rows cols:nat) :=
 forall i j,(i<rows)%nat -> (j<cols)%nat -> policy_finite (d i j) /\ Rabs (fp32_word_real (d i j))<=wg_L.
Definition wg_real (d:nat->nat->Z) := fun i j=>fp32_word_real (d i j).

Theorem wg_V_error : forall d a b,wg_word_bounded d 4 4 ->
 wg_approx (wg_V d a b) (wr_V (wg_real d) a b) (wa_V (wg_real d) a b) ((1+fp32_u)^2-1) 0 /\
 0<=wa_V (wg_real d) a b<=4*wg_L.
Proof.
 intros d a b Words.
 pose proof wg_u_facts as [U0 [U1 _]].
 pose proof (wg_bt_range a) as RA;pose proof (wg_bt_range b) as RB.
 unfold wg_V,wr_V,wa_V,wg_real.
 destruct (wg_bt a) as [[i1 i2] sa];destruct (wg_bt b) as [[j1 j2] sb];destruct RA as [I1 I2];destruct RB as [J1 J2].
 destruct (Words i1 j1 I1 J1) as [F11 B11];destruct (Words i2 j1 I2 J1) as [F21 B21].
 destruct (Words i1 j2 I1 J2) as [F12 B12];destruct (Words i2 j2 I2 J2) as [F22 B22].
 unfold wg_L in *.
 pose proof (wg_approx_word_bound _ F11 B11 0 0 ltac:(lra) ltac:(lra)) as A11.
 pose proof (wg_approx_word_bound _ F21 B21 0 0 ltac:(lra) ltac:(lra)) as A21.
 pose proof (wg_approx_word_bound _ F12 B12 0 0 ltac:(lra) ltac:(lra)) as A12.
 pose proof (wg_approx_word_bound _ F22 B22 0 0 ltac:(lra) ltac:(lra)) as A22.
 pose proof (wg_approx_op_same sa _ _ _ _ _ _ 0 0 0 A11 A21
  ltac:(lra) ltac:(lra) ltac:(lra)
  ltac:(cbn;lra) ltac:(lra) ltac:(cbn;lra) ltac:(cbn;lra)) as S1.
 pose proof (wg_approx_op_same sa _ _ _ _ _ _ 0 0 0 A12 A22
  ltac:(lra) ltac:(lra) ltac:(lra)
  ltac:(cbn;lra) ltac:(lra) ltac:(cbn;lra) ltac:(cbn;lra)) as S2.
 pose proof (wg_approx_op_same sb _ _ _ _ _ _ _ _ _ S1 S2
  ltac:(nra) ltac:(nra) ltac:(nra)
  ltac:(cbn;lra) ltac:(nra) ltac:(cbn;nra) ltac:(cbn;nra)) as V.
 pose proof (Rabs_pos (fp32_word_real (d i1 j1)));pose proof (Rabs_pos (fp32_word_real (d i2 j1)));
 pose proof (Rabs_pos (fp32_word_real (d i1 j2)));pose proof (Rabs_pos (fp32_word_real (d i2 j2))).
 split;[|lra].
 apply wg_approx_weaken with ((1+fp32_u)*(1+((1+fp32_u)*(1+0)-1))-1) ((1+fp32_u)*((1+fp32_u)*(0+0)+(1+fp32_u)*(0+0)));
  [lra|cbn;nra|nra|exact V].
Qed.

Theorem wg_T_error : forall g a l,wg_word_bounded g 3 3 -> (l<3)%nat ->
 wg_approx (wg_T g a l) (wr_T (wg_real g) a l) (wa_T (wg_real g) a l) ((1+fp32_u)^3-1) policy_tiny /\
 0<=wa_T (wg_real g) a l<=2*wg_L.
Proof.
 intros g a l Words L3.
 pose proof wg_u_facts as [U0 [U1 [T0 T1]]].
 destruct (Words 0%nat l ltac:(lia) L3) as [F0 B0];destruct (Words 1%nat l ltac:(lia) L3) as [F1 B1];
 destruct (Words 2%nat l ltac:(lia) L3) as [F2 B2].
 pose proof (Rabs_pos (fp32_word_real (g 0%nat l)));pose proof (Rabs_pos (fp32_word_real (g 1%nat l)));
 pose proof (Rabs_pos (fp32_word_real (g 2%nat l))).
 assert (P3:1<=(1+fp32_u)^3<=2) by (apply wg_pow_range;lia).
 unfold wg_L in *.
 destruct a as [|[|[|a]]];unfold wg_T,wr_T,wa_T,wg_real.
 - split;[apply wg_approx_word_bound;[exact F0|exact B0|lra|lra]|lra].
 - pose proof (wg_approx_word_bound _ F0 B0 0 0 ltac:(lra) ltac:(lra)) as A0.
   pose proof (wg_approx_word_bound _ F2 B2 0 0 ltac:(lra) ltac:(lra)) as A2.
   pose proof (wg_approx_op_same false _ _ _ _ _ _ 0 0 0 A0 A2
  ltac:(lra) ltac:(lra) ltac:(lra)
    ltac:(cbn;lra) ltac:(lra) ltac:(cbn;lra) ltac:(cbn;lra)) as E.
   pose proof (wg_approx_word_bound _ F1 B1 ((1+fp32_u)*(1+0)-1) 0 ltac:(lra) ltac:(lra)) as A1.
   pose proof (wg_approx_op_same false _ _ _ _ _ _ _ _ _ E A1
  ltac:(nra) ltac:(nra) ltac:(lra)
    ltac:(cbn;lra) ltac:(nra) ltac:(cbn;nra) ltac:(cbn;lra)) as Fsum.
   pose proof (wg_half_step _ _ _ _ _ Fsum ltac:(nra) ltac:(nra) ltac:(rewrite wg_overflow_value;nra)) as Hf.
   cbn [wg_op wr_op] in Hf.
   split;[|lra].
   apply wg_approx_weaken with ((1+fp32_u)*(1+((1+fp32_u)*(1+((1+fp32_u)*(1+0)-1))-1))-1)
    ((1+fp32_u)*(((1+fp32_u)*((1+fp32_u)*(0+0)+0))*/2)+policy_tiny);[lra|cbn;nra|lra|exact Hf].
 - pose proof (wg_approx_word_bound _ F0 B0 0 0 ltac:(lra) ltac:(lra)) as A0.
   pose proof (wg_approx_word_bound _ F2 B2 0 0 ltac:(lra) ltac:(lra)) as A2.
   pose proof (wg_approx_op_same false _ _ _ _ _ _ 0 0 0 A0 A2
  ltac:(lra) ltac:(lra) ltac:(lra)
    ltac:(cbn;lra) ltac:(lra) ltac:(cbn;lra) ltac:(cbn;lra)) as E.
   pose proof (wg_approx_word_bound _ F1 B1 ((1+fp32_u)*(1+0)-1) 0 ltac:(lra) ltac:(lra)) as A1.
   pose proof (wg_approx_op_same true _ _ _ _ _ _ _ _ _ E A1
  ltac:(nra) ltac:(nra) ltac:(lra)
    ltac:(cbn;lra) ltac:(nra) ltac:(cbn;nra) ltac:(cbn;lra)) as Fsum.
   pose proof (wg_half_step _ _ _ _ _ Fsum ltac:(nra) ltac:(nra) ltac:(rewrite wg_overflow_value;nra)) as Hf.
   cbn [wg_op wr_op] in Hf.
   split;[|lra].
   apply wg_approx_weaken with ((1+fp32_u)*(1+((1+fp32_u)*(1+((1+fp32_u)*(1+0)-1))-1))-1)
    ((1+fp32_u)*(((1+fp32_u)*((1+fp32_u)*(0+0)+0))*/2)+policy_tiny);[lra|cbn;nra|lra|exact Hf].
 - split;[apply wg_approx_word_bound;[exact F2|exact B2|lra|lra]|lra].
Qed.

Theorem wg_U_error : forall g a b,wg_word_bounded g 3 3 ->
 wg_approx (wg_U g a b) (wr_U (wg_real g) a b) (wa_U (wg_real g) a b) ((1+fp32_u)^6-1) (4*policy_tiny) /\
 0<=wa_U (wg_real g) a b<=3*wg_L.
Proof.
 intros g a b Words.
 pose proof wg_u_facts as [U0 [U1 [T0 T1]]].
 destruct (wg_T_error g a 0 Words ltac:(lia)) as [A0 [N0 M0]].
 destruct (wg_T_error g a 1 Words ltac:(lia)) as [A1 [N1 M1]].
 destruct (wg_T_error g a 2 Words ltac:(lia)) as [A2 [N2 M2]].
 assert (P3:1<=(1+fp32_u)^3<=2) by (apply wg_pow_range;lia).
 assert (P6:1<=(1+fp32_u)^6<=2) by (apply wg_pow_range;lia).
 assert (P4:(1+fp32_u)^4=(1+fp32_u)*(1+((1+fp32_u)^3-1))) by ring.
 assert (P5:1<=(1+fp32_u)^5<=2) by (apply wg_pow_range;lia).
 unfold wg_L in *.
 destruct b as [|[|[|b]]];unfold wg_U,wr_U,wa_U.
 - split;[apply wg_approx_weaken with ((1+fp32_u)^3-1) policy_tiny;
     [lra|apply Rplus_le_compat_r,policy_pow_monotone;[lra|lia]|lra|exact A0]|lra].
 - pose proof (wg_approx_op_same false _ _ _ _ _ _ _ _ _ A0 A2
  ltac:(lra) ltac:(lra) ltac:(lra)
    ltac:(cbn;lra) ltac:(lra) ltac:(cbn;lra) ltac:(cbn;lra)) as E.
   pose proof (wg_approx_weaken _ _ _ ((1+fp32_u)^3-1) policy_tiny ((1+fp32_u)*(1+((1+fp32_u)^3-1))-1) policy_tiny N1 ltac:(nra) ltac:(lra) A1) as A1'.
   pose proof (wg_approx_op_same false _ _ _ _ _ _ _ _ _ E A1'
  ltac:(nra) ltac:(nra) ltac:(lra)
    ltac:(cbn;lra) ltac:(nra) ltac:(cbn;nra) ltac:(cbn;lra)) as Fsum.
   pose proof (wg_half_step _ _ _ _ _ Fsum ltac:(nra) ltac:(nra) ltac:(rewrite wg_overflow_value;nra)) as Hf.
   cbn [wg_op wr_op] in Hf.
   split;[|lra].
   apply wg_approx_weaken with ((1+fp32_u)*(1+((1+fp32_u)*(1+((1+fp32_u)*(1+((1+fp32_u)^3-1))-1))-1))-1)
    ((1+fp32_u)*(((1+fp32_u)*((1+fp32_u)*(policy_tiny+policy_tiny)+policy_tiny))*/2)+policy_tiny);
    [lra|cbn;nra|nra|exact Hf].
 - pose proof (wg_approx_op_same false _ _ _ _ _ _ _ _ _ A0 A2
  ltac:(lra) ltac:(lra) ltac:(lra)
    ltac:(cbn;lra) ltac:(lra) ltac:(cbn;lra) ltac:(cbn;lra)) as E.
   pose proof (wg_approx_weaken _ _ _ ((1+fp32_u)^3-1) policy_tiny ((1+fp32_u)*(1+((1+fp32_u)^3-1))-1) policy_tiny N1 ltac:(nra) ltac:(lra) A1) as A1'.
   pose proof (wg_approx_op_same true _ _ _ _ _ _ _ _ _ E A1'
  ltac:(nra) ltac:(nra) ltac:(lra)
    ltac:(cbn;lra) ltac:(nra) ltac:(cbn;nra) ltac:(cbn;lra)) as Fsum.
   pose proof (wg_half_step _ _ _ _ _ Fsum ltac:(nra) ltac:(nra) ltac:(rewrite wg_overflow_value;nra)) as Hf.
   cbn [wg_op wr_op] in Hf.
   split;[|lra].
   apply wg_approx_weaken with ((1+fp32_u)*(1+((1+fp32_u)*(1+((1+fp32_u)*(1+((1+fp32_u)^3-1))-1))-1))-1)
    ((1+fp32_u)*(((1+fp32_u)*((1+fp32_u)*(policy_tiny+policy_tiny)+policy_tiny))*/2)+policy_tiny);
    [lra|cbn;nra|nra|exact Hf].
 - split;[apply wg_approx_weaken with ((1+fp32_u)^3-1) policy_tiny;
     [lra|apply Rplus_le_compat_r,policy_pow_monotone;[lra|lia]|lra|exact A2]|lra].
Qed.

Lemma wg_approx_conv : forall w X Xb alpha beta X' Xb' alpha' beta',
 wg_approx w X Xb alpha beta -> X=X' -> Xb=Xb' -> 0<=Xb -> alpha<=alpha' -> beta<=beta' ->
 wg_approx w X' Xb' alpha' beta'.
Proof.
 intros w X Xb alpha beta X' Xb' alpha' beta' A EX EXb P Al Be;subst X' Xb'.
 apply wg_approx_weaken with alpha beta;assumption.
Qed.
Lemma wg_weaken_step : forall w X Xb alpha beta alpha' beta',wg_approx w X Xb alpha beta ->
 0<=Xb -> alpha<=alpha' -> beta<=beta' -> wg_approx w X Xb alpha' beta'.
Proof. intros w X Xb alpha beta alpha' beta' A P Al Be;apply wg_approx_weaken with alpha beta;assumption. Qed.
Lemma wg_pow_scale : forall k e,0<=e -> (1+fp32_u)^k*e<=(1+fp32_u)^(S k)*e.
Proof.
 intros k e E;pose proof (proj1 wg_u_facts);cbn [pow].
 pose proof (pow_le (1+fp32_u) k ltac:(lra));apply Rmult_le_compat_r;[exact E|nra].
Qed.

(** ** One channel term *)
Definition wg_term_error (Vb Ub:R) := ((1+fp32_u)^8-1)*Vb*Ub+(1+fp32_u)^2*(4*policy_tiny)*Vb.

Lemma wg_product_error : forall v u V U Vb Ub,
 wg_approx v V Vb ((1+fp32_u)^2-1) 0 -> wg_approx u U Ub ((1+fp32_u)^6-1) (4*policy_tiny) ->
 Rabs (fp32_word_real v*fp32_word_real u-V*U)<=wg_term_error Vb Ub.
Proof.
 intros v u V U Vb Ub AV AU.
 pose proof (wg_approx_magnitude _ _ _ _ _ AU) as MU.
 destruct AV as [FV [EV BV]];destruct AU as [FU [EU BU]].
 pose proof wg_u_facts as [U0 [U1 [T0 T1]]].
 assert (P2:1<=(1+fp32_u)^2<=2) by (apply wg_pow_range;lia).
 assert (P6:1<=(1+fp32_u)^6<=2) by (apply wg_pow_range;lia).
 assert (P8:(1+fp32_u)^8=(1+fp32_u)^2*(1+fp32_u)^6) by ring.
 assert (VbN:0<=Vb) by (pose proof (Rabs_pos V);lra);assert (UbN:0<=Ub) by (pose proof (Rabs_pos U);lra).
 replace (fp32_word_real v*fp32_word_real u-V*U) with
  ((fp32_word_real v-V)*fp32_word_real u+V*(fp32_word_real u-U)) by ring.
 pose proof (Rabs_triang ((fp32_word_real v-V)*fp32_word_real u) (V*(fp32_word_real u-U))) as Tri.
 rewrite !Rabs_mult in Tri.
 assert (A:Rabs (fp32_word_real v-V)*Rabs (fp32_word_real u)<=
  (((1+fp32_u)^2-1)*Vb+0)*((1+(1+fp32_u)^6-1)*Ub+4*policy_tiny)).
 { apply Rmult_le_compat;[apply Rabs_pos|apply Rabs_pos|exact EV|].
   replace (1+(1+fp32_u)^6-1) with (1+((1+fp32_u)^6-1)) by ring;exact MU. }
 assert (B:Rabs V*Rabs (fp32_word_real u-U)<=Vb*(((1+fp32_u)^6-1)*Ub+4*policy_tiny)).
 { apply Rmult_le_compat;[apply Rabs_pos|apply Rabs_pos|exact BV|exact EU]. }
 unfold wg_term_error;rewrite P8.
 nra.
Qed.

(** ** The channel chains *)
Definition wg_partial (dR gR:nat->nat->nat->R) a b k :=
 policy_sum (S k) (fun j=>wr_V (dR j) a b*wr_U (gR j) a b).
Definition wg_chain_error (dR gR:nat->nat->nat->R) n a b :=
 (1+fp32_u)^n*policy_sum n (fun ic=>wg_term_error (wa_V (dR ic) a b) (wa_U (gR ic) a b)+
  fp32_u*Rabs (wg_partial dR gR a b ic)+policy_tiny).

Theorem wg_M_error : forall d g n a b,INR n<=wg_L ->
 (forall ic,(ic<n)%nat -> wg_word_bounded (d ic) 4 4 /\ wg_word_bounded (g ic) 3 3) ->
 wg_approx (wg_M d g n a b) (wr_M (fun ic=>wg_real (d ic)) (fun ic=>wg_real (g ic)) n a b)
  (Rabs (wr_M (fun ic=>wg_real (d ic)) (fun ic=>wg_real (g ic)) n a b)) 0
  (wg_chain_error (fun ic=>wg_real (d ic)) (fun ic=>wg_real (g ic)) n a b) /\
 0<=wg_chain_error (fun ic=>wg_real (d ic)) (fun ic=>wg_real (g ic)) n a b<=2^80 /\
 Rabs (wr_M (fun ic=>wg_real (d ic)) (fun ic=>wg_real (g ic)) n a b)<=2^80.
Proof.
 intros d g n a b N Words.
 set (dR:=fun ic=>wg_real (d ic));set (gR:=fun ic=>wg_real (g ic)).
 pose proof wg_u_facts as [U0 [U1 [T0 T1]]].
 pose proof (wg_pow_channels n N) as [Pn1 Pn2].
 assert (P2:1<=(1+fp32_u)^2<=2) by (apply wg_pow_range;lia).
 assert (P8:1<=(1+fp32_u)^8<=2) by (apply wg_pow_range;lia).
 pose proof (pos_INR n) as N0.
 set (P:=fun ic=>wr_V (dR ic) a b*wr_U (gR ic) a b).
 set (Pb:=fun ic=>wa_V (dR ic) a b*wa_U (gR ic) a b).
 set (D:=fun ic=>wg_term_error (wa_V (dR ic) a b) (wa_U (gR ic) a b)).
 assert (Each:forall ic,(ic<n)%nat ->
   wg_approx (wg_V (d ic) a b) (wr_V (dR ic) a b) (wa_V (dR ic) a b) ((1+fp32_u)^2-1) 0 /\
   0<=wa_V (dR ic) a b<=4*wg_L /\
   wg_approx (wg_U (g ic) a b) (wr_U (gR ic) a b) (wa_U (gR ic) a b) ((1+fp32_u)^6-1) (4*policy_tiny) /\
   0<=wa_U (gR ic) a b<=3*wg_L).
 { intros ic I;destruct (Words ic I) as [Wd Wg].
   destruct (wg_V_error (d ic) a b Wd) as [AV MV];destruct (wg_U_error (g ic) a b Wg) as [AU MU].
   unfold dR,gR;cbv beta;split;[exact AV|split;[exact MV|split;[exact AU|exact MU]]]. }
 assert (PbB:forall ic,(ic<n)%nat -> 0<=Pb ic<=12*(wg_L*wg_L)).
 { intros ic I;destruct (Each ic I) as [_ [[V0 V1] [_ [U2 U3]]]];unfold Pb;split;[nra|].
   apply Rle_trans with ((4*wg_L)*(3*wg_L));[apply Rmult_le_compat;lra|lra]. }
 assert (DB:forall ic,(ic<n)%nat -> 0<=D ic<=13*(wg_L*wg_L)).
 { intros ic I;destruct (Each ic I) as [_ [[V0 V1] [_ [U2 U3]]]];pose proof (PbB ic I) as [B0 B1].
   unfold D,wg_term_error;unfold Pb in B0,B1.
   set (Vb:=wa_V (dR ic) a b) in *;set (Ub:=wa_U (gR ic) a b) in *.
   assert (A0:0<=(1+fp32_u)^8-1<=1) by lra.
   assert (X1:0<=((1+fp32_u)^8-1)*Vb*Ub<=1*(12*(wg_L*wg_L))).
   { rewrite Rmult_assoc;split;[apply Rmult_le_pos;lra|apply Rmult_le_compat;lra]. }
   assert (X2:0<=(1+fp32_u)^2*(4*policy_tiny)*Vb<=(2*(4*(1/1000)))*(4*wg_L)).
   { split;[apply Rmult_le_pos;[apply Rmult_le_pos;lra|lra]|].
     apply Rmult_le_compat;[apply Rmult_le_pos;lra|lra|apply Rmult_le_compat;lra|lra]. }
   unfold wg_L in *;lra. }
 assert (SPb:0<=policy_sum n Pb<=wg_L*(12*(wg_L*wg_L))).
 { split;[apply policy_sum_nonneg;intros ic I;apply PbB,I|].
   apply Rle_trans with (INR n*(12*(wg_L*wg_L)));
    [apply policy_sum_bounded;intros ic I;apply PbB,I|apply Rmult_le_compat_r;[unfold wg_L;lra|exact N]]. }
 assert (SD:0<=policy_sum n D<=wg_L*(13*(wg_L*wg_L))).
 { split;[apply policy_sum_nonneg;intros ic I;apply DB,I|].
   apply Rle_trans with (INR n*(13*(wg_L*wg_L)));
    [apply policy_sum_bounded;intros ic I;apply DB,I|apply Rmult_le_compat_r;[unfold wg_L;lra|exact N]]. }
 assert (SG:0<=policy_sum n (fun k=>D k+fp32_u*policy_sum n Pb+policy_tiny)<=
   wg_L*(13*(wg_L*wg_L)+(1/1000)*(wg_L*(12*(wg_L*wg_L)))+1/1000)).
 { split;[apply policy_sum_nonneg;intros ic I;pose proof (DB ic I);nra|].
   apply Rle_trans with (INR n*(13*(wg_L*wg_L)+(1/1000)*(wg_L*(12*(wg_L*wg_L)))+1/1000)).
   - apply policy_sum_bounded;intros ic I;pose proof (DB ic I);nra.
   - apply Rmult_le_compat_r;[unfold wg_L;lra|exact N]. }
 destruct (policy_fma_chain_partial (fun ic=>wg_V (d ic) a b) (fun ic=>wg_U (g ic) a b) P Pb D n)
  as [Fin Err].
 - intros ic I;destruct (Each ic I) as [[F _] [_ [[F' _] _]]];split;assumption.
 - intros ic I;destruct (Each ic I) as [AV [_ [AU _]]];unfold P,D;apply wg_product_error;assumption.
 - intros ic I;destruct (Each ic I) as [[_ [_ BV]] [_ [[_ [_ BU]] _]]];unfold P,Pb;rewrite Rabs_mult.
   apply Rmult_le_compat;[apply Rabs_pos|apply Rabs_pos|exact BV|exact BU].
 - rewrite wg_overflow_value;unfold wg_L in *;nra.
 - assert (Chain:wg_M d g n a b=policy_fma_chain (fun ic=>wg_V (d ic) a b) (fun ic=>wg_U (g ic) a b) n) by reflexivity.
   assert (Sum:wr_M dR gR n a b=policy_sum n P) by reflexivity.
   assert (Ebound:wg_chain_error dR gR n a b=(1+fp32_u)^n*policy_sum n (fun k=>D k+fp32_u*Rabs (policy_sum (S k) P)+policy_tiny))
    by reflexivity.
   assert (EB:0<=policy_sum n (fun k=>D k+fp32_u*Rabs (policy_sum (S k) P)+policy_tiny)<=
     wg_L*(13*(wg_L*wg_L)+(1/1000)*(wg_L*(12*(wg_L*wg_L)))+1/1000)).
   { split.
     - apply policy_sum_nonneg;intros ic I;pose proof (DB ic I);
       pose proof (Rmult_le_pos _ _ (Rlt_le _ _ U0) (Rabs_pos (policy_sum (S ic) P)));lra.
     - apply Rle_trans with (INR n*(13*(wg_L*wg_L)+(1/1000)*(wg_L*(12*(wg_L*wg_L)))+1/1000)).
       + apply policy_sum_bounded;intros ic I;pose proof (DB ic I).
         assert (Rabs (policy_sum (S ic) P)<=policy_sum n Pb).
         { apply Rle_trans with (policy_sum (S ic) Pb).
           - apply policy_sum_abs_le;intros j J;destruct (Each j ltac:(lia)) as [[_ [_ BV]] [_ [[_ [_ BU]] _]]].
             unfold P,Pb;rewrite Rabs_mult;apply Rmult_le_compat;[apply Rabs_pos|apply Rabs_pos|exact BV|exact BU].
           - apply policy_sum_prefix;[lia|intros j J;apply PbB,J]. }
         assert (fp32_u*Rabs (policy_sum (S ic) P)<=(1/1000)*(wg_L*(12*(wg_L*wg_L)))).
         { apply Rmult_le_compat;[lra|apply Rabs_pos|lra|lra]. }
         lra.
       + apply Rmult_le_compat_r;[unfold wg_L;lra|exact N]. }
   rewrite Chain,Sum,Ebound.
   split;[split;[exact Fin|split;[rewrite Rmult_0_l,Rplus_0_l;exact Err|lra]]|].
   split;[split;[nra|unfold wg_L in *;nra]|].
   assert (Rabs (policy_sum n P)<=policy_sum n Pb).
   { apply policy_sum_abs_le;intros j J;destruct (Each j J) as [[_ [_ BV]] [_ [[_ [_ BU]] _]]].
     unfold P,Pb;rewrite Rabs_mult;apply Rmult_le_compat;[apply Rabs_pos|apply Rabs_pos|exact BV|exact BU]. }
   unfold wg_L in *;lra.
Qed.

(** ** The output transform *)
Definition wg_entry_hyp (m:nat->nat->Z) (Mx E:nat->nat->R) :=
 forall a b,(a<4)%nat -> (b<4)%nat ->
 wg_approx (m a b) (Mx a b) (Rabs (Mx a b)) 0 (E a b) /\ 0<=E a b<=2^80 /\ Rabs (Mx a b)<=2^80.

Definition wg_column_sum (f:nat->nat->R) p j := policy_sum 3 (fun k=>f (p+k)%nat j).

Lemma wg_R_error : forall m Mx E p j,(p<2)%nat -> (j<4)%nat -> wg_entry_hyp m Mx E ->
 wg_approx (wg_R m p j) (wr_R Mx p j) (wg_column_sum (fun a b=>Rabs (Mx a b)) p j) ((1+fp32_u)^2-1)
  ((1+fp32_u)^2*wg_column_sum E p j) /\
 0<=(1+fp32_u)^2*wg_column_sum E p j<=2^83 /\ wg_column_sum (fun a b=>Rabs (Mx a b)) p j<=2^83.
Proof.
 intros m Mx E p j P J H.
 pose proof wg_u_facts as [U0 [U1 [T0 T1]]].
 assert (P2:1<=(1+fp32_u)^2<=2) by (apply wg_pow_range;lia).
 assert (Shape:forall r0 r1 r2,(r0<4)%nat -> (r1<4)%nat -> (r2<4)%nat -> forall s1 s2,
   wg_approx (wg_op s2 (wg_op s1 (m r0 j) (m r1 j)) (m r2 j)) (wr_op s2 (wr_op s1 (Mx r0 j) (Mx r1 j)) (Mx r2 j))
    ((Rabs (Mx r0 j)+Rabs (Mx r1 j))+Rabs (Mx r2 j)) ((1+fp32_u)^2-1) ((1+fp32_u)^2*((E r0 j+E r1 j)+E r2 j))).
 { intros r0 r1 r2 R0 R1 R2 s1 s2.
   destruct (H r0 j R0 J) as [A0 [[E0 E0'] M0]];destruct (H r1 j R1 J) as [A1 [[E1 E1'] M1]];
   destruct (H r2 j R2 J) as [A2 [[E2 E2'] M2]].
   pose proof (wg_approx_op_same s1 _ _ _ _ _ _ 0 _ _ A0 A1 ltac:(lra) E0 E1 ltac:(lra) ltac:(lra) ltac:(lra) ltac:(lra)) as S1.
   pose proof (wg_approx_weaken _ _ _ 0 (E r2 j) ((1+fp32_u)*(1+0)-1) ((1+fp32_u)*E r2 j) (Rabs_pos _) ltac:(lra) ltac:(nra) A2) as A2'.
   pose proof (wg_approx_op_same s2 _ _ _ _ _ _ _ _ _ S1 A2' ltac:(lra) ltac:(nra) ltac:(nra)
     ltac:(pose proof (Rabs_pos (Mx r0 j));pose proof (Rabs_pos (Mx r1 j));lra) ltac:(lra) ltac:(nra) ltac:(nra)) as S2.
   apply wg_approx_conv with (1:=S2);[reflexivity|reflexivity|
    pose proof (Rabs_pos (Mx r0 j));pose proof (Rabs_pos (Mx r1 j));pose proof (Rabs_pos (Mx r2 j));lra|cbn;nra|cbn;nra]. }
 destruct (H p j ltac:(lia) J) as [_ [[F0 F0'] G0]];destruct (H (p+1)%nat j ltac:(lia) J) as [_ [[F1 F1'] G1]];
 destruct (H (p+2)%nat j ltac:(lia) J) as [_ [[F2 F2'] G2]].
 unfold wg_column_sum;cbn [policy_sum];rewrite !Nat.add_0_r in *.
 split;[|split;[nra|lra]].
 destruct p as [|[|p]];[|replace (1+1)%nat with 2%nat in * by lia;replace (1+2)%nat with 3%nat in * by lia|lia].
 - pose proof (Shape 0%nat 1%nat 2%nat ltac:(lia) ltac:(lia) ltac:(lia) false false) as S.
   apply wg_approx_conv with (1:=S);[reflexivity|cbn;ring|
    pose proof (Rabs_pos (Mx 0%nat j));pose proof (Rabs_pos (Mx 1%nat j));pose proof (Rabs_pos (Mx 2%nat j));lra|lra|
    cbn;nra].
 - pose proof (Shape 1%nat 2%nat 3%nat ltac:(lia) ltac:(lia) ltac:(lia) true true) as S.
   apply wg_approx_conv with (1:=S);[reflexivity|cbn;ring|
    pose proof (Rabs_pos (Mx 1%nat j));pose proof (Rabs_pos (Mx 2%nat j));pose proof (Rabs_pos (Mx 3%nat j));lra|lra|
    cbn;nra].
Qed.

Theorem wg_Y_error : forall m Mx E p q,(p<2)%nat -> (q<2)%nat -> wg_entry_hyp m Mx E ->
 wg_approx (wg_Y m p q) (wr_Y Mx p q) (wg_footprint (fun a b=>Rabs (Mx a b)) p q) ((1+fp32_u)^4-1)
  ((1+fp32_u)^4*wg_footprint E p q).
Proof.
 intros m Mx E p q P Q H.
 pose proof wg_u_facts as [U0 [U1 [T0 T1]]].
 assert (P2:1<=(1+fp32_u)^2<=2) by (apply wg_pow_range;lia).
 assert (P3:1<=(1+fp32_u)^3<=2) by (apply wg_pow_range;lia).
 assert (P4:1<=(1+fp32_u)^4<=2) by (apply wg_pow_range;lia).
 set (Cb:=fun j=>wg_column_sum (fun a b=>Rabs (Mx a b)) p j).
 set (Ce:=fun j=>wg_column_sum E p j).
 assert (Ce0:forall j,(j<4)%nat -> 0<=Ce j).
 { intros j J;unfold Ce,wg_column_sum;cbn [policy_sum].
   destruct (H (p+0)%nat j ltac:(lia) J) as [_ [[A _] _]];destruct (H (p+1)%nat j ltac:(lia) J) as [_ [[B _] _]];
   destruct (H (p+2)%nat j ltac:(lia) J) as [_ [[C _] _]];lra. }
 assert (Cb0:forall j,(j<4)%nat -> 0<=Cb j).
 { intros j J;unfold Cb,wg_column_sum;cbn [policy_sum].
   pose proof (Rabs_pos (Mx (p+0)%nat j));pose proof (Rabs_pos (Mx (p+1)%nat j));pose proof (Rabs_pos (Mx (p+2)%nat j));lra. }
 assert (Shape:forall c0 c1 c2,(c0<4)%nat -> (c1<4)%nat -> (c2<4)%nat -> forall s1 s2,
   wg_approx (wg_op s2 (wg_op s1 (wg_R m p c0) (wg_R m p c1)) (wg_R m p c2))
    (wr_op s2 (wr_op s1 (wr_R Mx p c0) (wr_R Mx p c1)) (wr_R Mx p c2))
    ((Cb c0+Cb c1)+Cb c2) ((1+fp32_u)^4-1) ((1+fp32_u)^4*((Ce c0+Ce c1)+Ce c2))).
 { intros c0 c1 c2 C0 C1 C2 s1 s2.
   destruct (wg_R_error m Mx E p c0 P C0 H) as [A0 [[E0 E0'] M0]];
   destruct (wg_R_error m Mx E p c1 P C1 H) as [A1 [[E1 E1'] M1]];
   destruct (wg_R_error m Mx E p c2 P C2 H) as [A2 [[E2 E2'] M2]].
   fold (Cb c0) (Cb c1) (Cb c2) (Ce c0) (Ce c1) (Ce c2) in *.
   pose proof (Cb0 c0 C0);pose proof (Cb0 c1 C1);pose proof (Cb0 c2 C2).
   pose proof (Ce0 c0 C0);pose proof (Ce0 c1 C1);pose proof (Ce0 c2 C2).
   pose proof (wg_approx_op_same s1 _ _ _ _ _ _ _ _ _ A0 A1 ltac:(lra) ltac:(lra) ltac:(lra)
    ltac:(lra) ltac:(lra) ltac:(lra) ltac:(lra)) as S1.
   pose proof (wg_weaken_step _ _ _ _ _ ((1+fp32_u)*(1+((1+fp32_u)^2-1))-1) ((1+fp32_u)^3*Ce c2) A2 ltac:(lra) ltac:(cbn;nra) ltac:(apply wg_pow_scale;lra)) as A2'.

   pose proof (wg_approx_op_same s2 _ _ _ _ _ _ _ _ _ S1 A2' ltac:(nra) ltac:(nra) ltac:(nra)
    ltac:(lra) ltac:(cbn;nra) ltac:(nra) ltac:(nra)) as S2.
   apply wg_approx_conv with (1:=S2);[reflexivity|reflexivity|lra|cbn;nra|cbn;nra]. }
 assert (Fb:wg_footprint (fun a b=>Rabs (Mx a b)) p q=(Cb q+Cb (q+1)%nat)+Cb (q+2)%nat).
 { unfold wg_footprint,Cb,wg_column_sum;cbn [policy_sum];rewrite !Nat.add_0_r;ring. }
 assert (Fe:wg_footprint E p q=(Ce q+Ce (q+1)%nat)+Ce (q+2)%nat).
 { unfold wg_footprint,Ce,wg_column_sum;cbn [policy_sum];rewrite !Nat.add_0_r;ring. }
 rewrite Fb,Fe.
 destruct q as [|[|q]];[|replace (1+1)%nat with 2%nat by lia;replace (1+2)%nat with 3%nat by lia|lia].
 - exact (Shape 0%nat 1%nat 2%nat ltac:(lia) ltac:(lia) ltac:(lia) false false).
 - exact (Shape 1%nat 2%nat 3%nat ltac:(lia) ltac:(lia) ltac:(lia) true true).
Qed.

(** ** The output *)
Theorem winograd_output_error : forall d g n p q,(p<2)%nat -> (q<2)%nat -> INR n<=wg_L ->
 (forall ic,(ic<n)%nat -> wg_word_bounded (d ic) 4 4 /\ wg_word_bounded (g ic) 3 3) ->
 policy_finite (wg_output d g n p q) /\
 Rabs (fp32_word_real (wg_output d g n p q)-
   wr_correlation (fun ic=>wg_real (d ic)) (fun ic=>wg_real (g ic)) n p q)<=
  ((1+fp32_u)^4-1)*wg_footprint (fun a b=>Rabs (wr_M (fun ic=>wg_real (d ic)) (fun ic=>wg_real (g ic)) n a b)) p q+
  (1+fp32_u)^4*wg_footprint (wg_chain_error (fun ic=>wg_real (d ic)) (fun ic=>wg_real (g ic)) n) p q.
Proof.
 intros d g n p q P Q N Words.
 destruct (wg_Y_error (wg_M d g n) (wr_M (fun ic=>wg_real (d ic)) (fun ic=>wg_real (g ic)) n)
   (wg_chain_error (fun ic=>wg_real (d ic)) (fun ic=>wg_real (g ic)) n) p q P Q) as [F [E _]].
 - intros a b A B;exact (wg_M_error d g n a b N Words).
 - split;[exact F|].
   rewrite <-(winograd_identity _ _ n p q P Q);exact E.
Qed.
