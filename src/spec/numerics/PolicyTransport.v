(** * Numerical-policy library (#482): error transport through FP32 operations, and stage composition.

    The other policy modules bound one computation against its own exact value. This module carries
    an error that is already present in the operands through later operations, and composes stages.

    An envelope [E] of a computed vector [y] around an exact vector [ystar] is
    [forall i, |y i - ystar i| <= E i] ([policy_envelope]). A function is [L]-Lipschitz
    ([policy_lipschitz f L]) if [|f a - f b| <= L |a - b|].

    (a) Transport. [policy_transport_step]: if [f] is [L]-Lipschitz, [|x' - x| <= e], and the computed
    [y'] satisfies its own rounding law [|y' - f x'| <= rel |f x'| + abs], then
    [|y' - f x| <= L e + rel |f x'| + abs]. The word instances use the strict nearest-even FP32
    operations of [PolicyOperations], under the no-overflow premise [|.| <= 2^127]:
    - [policy_transport_add]: the sum of two perturbed words (a bias or constant word is the case
      [e2 = 0]) carries [e1 + e2 + u |x1 + x2|];
    - [policy_transport_multiply]: the product of two perturbed words carries
      [|x| e2 + |y| e1 + e1 e2 + u |x y| + 2^-150]; [policy_transport_scale] is the exact-constant case
      [|c| e + u |c x| + 2^-150];
    - [policy_transport_divide]: the quotient by an exact word [c <> 0] carries [e / |c| + u |x / c| + 2^-150];
    - [policy_transport_max], [policy_transport_min]: a word whose real value is [Rmax] or [Rmin] of its
      operands (ReLU, maximum and minimum, the [cmpf] and [select] sources on non-NaN operands)
      carries [Rmax e1 e2]; [policy_transport_clamp] (clamp, hardtanh) carries [e];
    - [policy_transport_leaky]: leaky ReLU with slope [0 <= s] is [Rmax 1 s]-Lipschitz, and its word
      (the operand, or its product with the slope word) adds [u |.| + 2^-150];
    - [policy_transport_max_fold], [policy_transport_min_fold]: max and min pooling or reductions over
      [n+1] operands within [e] carry [e];
    - [policy_transport_sum]: a fold of words by FP32 additions from [+0] (sum, mean and average
      pooling before their scale) is [policy_add_fold_error] with absolute envelopes.

    (c) Composition. A stage ([policy_stage]) is an exact map and a carry, a map of envelopes.
    [policy_stage_carries s x y] says that for every exact input [xstar] and envelope [E] of [x] around
    [xstar], [carry E] is an envelope of [y] around [exact xstar].
    - [policy_chain_error]: a chain of stages, each carrying from its computed input to its computed
      output, ends within [policy_chain_carry stages E] of [policy_chain_exact stages xstar]. Any mix of
      exact and budget stages composes, including a budget stage fed by another budget stage.
    - [policy_budget_stage]: a stage whose result is within [B] of its own source run on the computed
      input it read (the form of every stage relation of framework/SourceMixedPipeline.v), and whose
      source carries [T], carries [T E + B]. An exact stage is the case [B = 0]
      ([policy_exact_stage]).
    - [policy_affine_chain]: with affine carries [E -> L_k E + c_k], the end-to-end envelope is
      [policy_affine_gain stages * e0 + policy_affine_offset stages], that is
      [prod_k L_k e0 + sum_k c_k prod_(m>k) L_m]. *)
From Stdlib Require Import ZArith.ZArith Reals.Reals Lists.List Lia Lra Psatz.
From Flocq.Core Require Import Core.
From Kcert.Spec.ir Require Import FloatingBits FloatingCompute.
From Kcert.Spec.numerics Require Import FloatingArithmetic FlocqBridge FloatingComputeBridge FloatingExpInput FloatingApproxRounding
 PolicySums PolicyOperations PolicyBracket PolicyChains.
Import ListNotations.
Open Scope R_scope.

(** ** Lipschitz functions and one transport step *)
Definition policy_lipschitz (f:R->R) (L:R) := forall a b,Rabs (f a-f b)<=L*Rabs (a-b).

Lemma policy_abs_bounds : forall a e,Rabs a<=e -> -e<=a<=e.
Proof.
 intros a e A;pose proof (Rle_abs a);pose proof (Rle_abs (-a)) as N;rewrite Rabs_Ropp in N;lra.
Qed.
Lemma policy_abs_sub_triangle : forall a b c,Rabs (a-c)<=Rabs (a-b)+Rabs (b-c).
Proof.
 intros a b c;replace (a-c) with ((a-b)+(b-c)) by ring;apply Rabs_triang.
Qed.

Theorem policy_transport_step : forall f L x x' e y' rel abs,
 0<=L -> policy_lipschitz f L -> Rabs (x'-x)<=e ->
 Rabs (y'-f x')<=rel*Rabs (f x')+abs ->
 Rabs (y'-f x)<=L*e+rel*Rabs (f x')+abs.
Proof.
 intros f L x x' e y' rel abs L0 Lip X Y.
 pose proof (Lip x' x) as F.
 assert (L*Rabs (x'-x)<=L*e) by (apply Rmult_le_compat_l;lra).
 pose proof (policy_abs_sub_triangle y' (f x') (f x));lra.
Qed.

Lemma policy_lipschitz_id : policy_lipschitz (fun x=>x) 1.
Proof. intros a b;lra. Qed.
Lemma policy_lipschitz_shift : forall c,policy_lipschitz (fun x=>x+c) 1.
Proof. intros c a b;replace (a+c-(b+c)) with (a-b) by ring;lra. Qed.
Lemma policy_lipschitz_scale : forall c,policy_lipschitz (fun x=>c*x) (Rabs c).
Proof. intros c a b;replace (c*a-c*b) with (c*(a-b)) by ring;rewrite Rabs_mult;lra. Qed.
Lemma policy_lipschitz_compose : forall f g L M,0<=M -> policy_lipschitz f L -> policy_lipschitz g M ->
 policy_lipschitz (fun x=>g (f x)) (M*L).
Proof.
 intros f g L M M0 F G a b.
 pose proof (G (f a) (f b));pose proof (F a b).
 assert (M*Rabs (f a-f b)<=M*(L*Rabs (a-b))) by (apply Rmult_le_compat_l;lra);lra.
Qed.
Lemma policy_lipschitz_weaken : forall f L M,L<=M -> policy_lipschitz f L -> policy_lipschitz f M.
Proof.
 intros f L M LM F a b;pose proof (F a b);pose proof (Rabs_pos (a-b)).
 assert (L*Rabs (a-b)<=M*Rabs (a-b)) by (apply Rmult_le_compat_r;lra);lra.
Qed.

(** ** Exact selections: maximum, minimum, clamp *)
Theorem policy_transport_max : forall a b a0 b0 e1 e2,Rabs (a-a0)<=e1 -> Rabs (b-b0)<=e2 ->
 Rabs (Rmax a b-Rmax a0 b0)<=Rmax e1 e2.
Proof.
 intros a b a0 b0 e1 e2 A B.
 apply policy_abs_bounds in A;apply policy_abs_bounds in B.
 pose proof (Rmax_l e1 e2);pose proof (Rmax_r e1 e2).
 apply Rabs_le;destruct (Rle_dec a b);[rewrite (Rmax_right a b) by lra|rewrite (Rmax_left a b) by lra];
  (destruct (Rle_dec a0 b0);[rewrite (Rmax_right a0 b0) by lra|rewrite (Rmax_left a0 b0) by lra]);lra.
Qed.
Theorem policy_transport_min : forall a b a0 b0 e1 e2,Rabs (a-a0)<=e1 -> Rabs (b-b0)<=e2 ->
 Rabs (Rmin a b-Rmin a0 b0)<=Rmax e1 e2.
Proof.
 intros a b a0 b0 e1 e2 A B.
 apply policy_abs_bounds in A;apply policy_abs_bounds in B.
 pose proof (Rmax_l e1 e2);pose proof (Rmax_r e1 e2).
 apply Rabs_le;destruct (Rle_dec a b);[rewrite (Rmin_left a b) by lra|rewrite (Rmin_right a b) by lra];
  (destruct (Rle_dec a0 b0);[rewrite (Rmin_left a0 b0) by lra|rewrite (Rmin_right a0 b0) by lra]);lra.
Qed.
Lemma policy_rmax_zero_left : forall e,0<=e -> Rmax e 0=e.
Proof. intros e E;apply Rmax_left;lra. Qed.
(** ReLU, and the maximum or minimum with an exact constant, carry [e]. *)
Corollary policy_transport_relu : forall a a0 e,Rabs (a-a0)<=e -> Rabs (Rmax a 0-Rmax a0 0)<=e.
Proof.
 intros a a0 e A;pose proof (Rabs_pos (a-a0)).
 rewrite <-(policy_rmax_zero_left e) by lra;apply policy_transport_max;[exact A|rewrite Rminus_diag,Rabs_R0;lra].
Qed.
Corollary policy_transport_max_constant : forall a a0 c e,Rabs (a-a0)<=e -> Rabs (Rmax a c-Rmax a0 c)<=e.
Proof.
 intros a a0 c e A;pose proof (Rabs_pos (a-a0)).
 rewrite <-(policy_rmax_zero_left e) by lra;apply policy_transport_max;[exact A|rewrite Rminus_diag,Rabs_R0;lra].
Qed.
Corollary policy_transport_min_constant : forall a a0 c e,Rabs (a-a0)<=e -> Rabs (Rmin a c-Rmin a0 c)<=e.
Proof.
 intros a a0 c e A;pose proof (Rabs_pos (a-a0)).
 rewrite <-(policy_rmax_zero_left e) by lra;apply policy_transport_min;[exact A|rewrite Rminus_diag,Rabs_R0;lra].
Qed.
(** Clamp to [[lo, hi]] (hardtanh is [[-1, 1]]). *)
Definition policy_clamp lo hi x := Rmin (Rmax x lo) hi.
Corollary policy_transport_clamp : forall lo hi a a0 e,Rabs (a-a0)<=e ->
 Rabs (policy_clamp lo hi a-policy_clamp lo hi a0)<=e.
Proof.
 intros lo hi a a0 e A;unfold policy_clamp.
 apply policy_transport_min_constant,policy_transport_max_constant;exact A.
Qed.

(** ** Max and min folds (pooling and reductions) over [n+1] operands *)
Fixpoint policy_max_fold (n:nat) (f:nat->R) : R :=
 match n with O=>f O | S k=>Rmax (policy_max_fold k f) (f (S k)) end.
Fixpoint policy_min_fold (n:nat) (f:nat->R) : R :=
 match n with O=>f O | S k=>Rmin (policy_min_fold k f) (f (S k)) end.
Theorem policy_transport_max_fold : forall n f g e,(forall i,(i<=n)%nat -> Rabs (f i-g i)<=e) ->
 Rabs (policy_max_fold n f-policy_max_fold n g)<=e.
Proof.
 induction n as [|n IH];intros f g e Close;cbn [policy_max_fold];[apply Close;lia|].
 pose proof (IH f g e ltac:(intros;apply Close;lia)) as Rest.
 pose proof (Close (S n) (le_n _)) as Last.
 pose proof (policy_transport_max _ _ _ _ _ _ Rest Last) as M;rewrite (Rmax_left e e) in M by lra;exact M.
Qed.
Theorem policy_transport_min_fold : forall n f g e,(forall i,(i<=n)%nat -> Rabs (f i-g i)<=e) ->
 Rabs (policy_min_fold n f-policy_min_fold n g)<=e.
Proof.
 induction n as [|n IH];intros f g e Close;cbn [policy_min_fold];[apply Close;lia|].
 pose proof (IH f g e ltac:(intros;apply Close;lia)) as Rest.
 pose proof (Close (S n) (le_n _)) as Last.
 pose proof (policy_transport_min _ _ _ _ _ _ Rest Last) as M;rewrite (Rmax_left e e) in M by lra;exact M.
Qed.

(** ** Leaky ReLU *)
Definition policy_leaky (s x:R) : R := if Rle_dec 0 x then x else s*x.
Theorem policy_leaky_lipschitz : forall s,0<=s -> policy_lipschitz (policy_leaky s) (Rmax 1 s).
Proof.
 intros s S a b;unfold policy_leaky.
 pose proof (Rmax_l 1 s) as M1;pose proof (Rmax_r 1 s) as Ms.
 destruct (Rle_dec 0 a),(Rle_dec 0 b).
 - pose proof (Rabs_pos (a-b));nra.
 - rewrite (Rabs_pos_eq (a-b)) by lra;apply Rabs_le;nra.
 - rewrite (Rabs_left (a-b)) by lra;apply Rabs_le;nra.
 - replace (s*a-s*b) with (s*(a-b)) by ring;rewrite Rabs_mult,(Rabs_pos_eq s) by lra.
   pose proof (Rabs_pos (a-b));nra.
Qed.

(** ** Word instances *)
Theorem policy_transport_add : forall x y x0 y0 e1 e2,policy_finite x -> policy_finite y ->
 Rabs (fp32_word_real x+fp32_word_real y)<=policy_overflow ->
 Rabs (fp32_word_real x-x0)<=e1 -> Rabs (fp32_word_real y-y0)<=e2 ->
 policy_finite (policy_add x y) /\
 Rabs (fp32_word_real (policy_add x y)-(x0+y0))<=e1+e2+fp32_u*Rabs (fp32_word_real x+fp32_word_real y).
Proof.
 intros x y x0 y0 e1 e2 X Y Bound E1 E2.
 destruct (policy_add_relative x y X Y Bound) as [Finite [_ Error]].
 split;[exact Finite|].
 pose proof (policy_abs_sub_triangle (fp32_word_real (policy_add x y)) (fp32_word_real x+fp32_word_real y) (x0+y0)).
 replace (fp32_word_real x+fp32_word_real y-(x0+y0)) with ((fp32_word_real x-x0)+(fp32_word_real y-y0)) in * by ring.
 pose proof (Rabs_triang (fp32_word_real x-x0) (fp32_word_real y-y0));lra.
Qed.
(** A bias or constant word. *)
Corollary policy_transport_add_word : forall x c x0 e,policy_finite x -> policy_finite c ->
 Rabs (fp32_word_real x+fp32_word_real c)<=policy_overflow -> Rabs (fp32_word_real x-x0)<=e ->
 policy_finite (policy_add x c) /\
 Rabs (fp32_word_real (policy_add x c)-(x0+fp32_word_real c))<=e+fp32_u*Rabs (fp32_word_real x+fp32_word_real c).
Proof.
 intros x c x0 e X C Bound E.
 destruct (policy_transport_add x c x0 (fp32_word_real c) e 0 X C Bound E ltac:(rewrite Rminus_diag,Rabs_R0;lra))
  as [Finite Error].
 split;[exact Finite|lra].
Qed.

Theorem policy_transport_multiply : forall x y x0 y0 e1 e2,policy_finite x -> policy_finite y ->
 Rabs (fp32_word_real x*fp32_word_real y)<=policy_overflow ->
 Rabs (fp32_word_real x-x0)<=e1 -> Rabs (fp32_word_real y-y0)<=e2 ->
 policy_finite (policy_multiply x y) /\
 Rabs (fp32_word_real (policy_multiply x y)-x0*y0)<=
  Rabs (fp32_word_real x)*e2+Rabs (fp32_word_real y)*e1+e1*e2+
  fp32_u*Rabs (fp32_word_real x*fp32_word_real y)+policy_tiny.
Proof.
 intros x y x0 y0 e1 e2 X Y Bound E1 E2.
 destruct (policy_multiply_error x y X Y Bound) as [Finite [_ Error]].
 split;[exact Finite|].
 set (a:=fp32_word_real x) in *;set (b:=fp32_word_real y) in *.
 pose proof (policy_abs_sub_triangle (fp32_word_real (policy_multiply x y)) (a*b) (x0*y0)).
 assert (Product:Rabs (a*b-x0*y0)<=Rabs a*e2+Rabs b*e1+e1*e2).
 { replace (a*b-x0*y0) with (a*(b-y0)+b*(a-x0)-(a-x0)*(b-y0)) by ring.
   pose proof (Rabs_triang (a*(b-y0)+b*(a-x0)) (-((a-x0)*(b-y0)))).
   pose proof (Rabs_triang (a*(b-y0)) (b*(a-x0))).
   rewrite Rabs_Ropp in *;rewrite !Rabs_mult in *.
   pose proof (Rabs_pos a);pose proof (Rabs_pos b);pose proof (Rabs_pos (a-x0));pose proof (Rabs_pos (b-y0)).
   replace (a*(b-y0)+b*(a-x0)+-((a-x0)*(b-y0))) with (a*(b-y0)+b*(a-x0)-(a-x0)*(b-y0)) in * by ring.
   assert (Rabs a*Rabs (b-y0)<=Rabs a*e2) by (apply Rmult_le_compat_l;lra).
   assert (Rabs b*Rabs (a-x0)<=Rabs b*e1) by (apply Rmult_le_compat_l;lra).
   assert (Rabs (a-x0)*Rabs (b-y0)<=e1*e2) by (apply Rmult_le_compat;lra).
   lra. }
 lra.
Qed.
(** The product with an exact constant word. *)
Corollary policy_transport_scale : forall x c x0 e,policy_finite x -> policy_finite c ->
 Rabs (fp32_word_real x*fp32_word_real c)<=policy_overflow -> Rabs (fp32_word_real x-x0)<=e ->
 policy_finite (policy_multiply x c) /\
 Rabs (fp32_word_real (policy_multiply x c)-x0*fp32_word_real c)<=
  Rabs (fp32_word_real c)*e+fp32_u*Rabs (fp32_word_real x*fp32_word_real c)+policy_tiny.
Proof.
 intros x c x0 e X C Bound E.
 destruct (policy_transport_multiply x c x0 (fp32_word_real c) e 0 X C Bound E ltac:(rewrite Rminus_diag,Rabs_R0;lra))
  as [Finite Error].
 split;[exact Finite|].
 rewrite Rmult_0_r,Rmult_0_r,Rplus_0_l,Rplus_0_r in Error;exact Error.
Qed.

Theorem policy_transport_divide : forall x c x0 e,policy_finite x -> policy_finite c -> fp32_word_real c<>0 ->
 Rabs (fp32_word_real x/fp32_word_real c)<=policy_overflow -> Rabs (fp32_word_real x-x0)<=e ->
 policy_finite (policy_divide x c) /\
 Rabs (fp32_word_real (policy_divide x c)-x0/fp32_word_real c)<=
  e/Rabs (fp32_word_real c)+fp32_u*Rabs (fp32_word_real x/fp32_word_real c)+policy_tiny.
Proof.
 intros x c x0 e X C Nonzero Bound E.
 destruct (policy_divide_error x c X C Nonzero Bound) as [Finite [_ Error]].
 split;[exact Finite|].
 set (a:=fp32_word_real x) in *;set (d:=fp32_word_real c) in *.
 pose proof (policy_abs_sub_triangle (fp32_word_real (policy_divide x c)) (a/d) (x0/d)).
 assert (Quotient:Rabs (a/d-x0/d)<=e/Rabs d).
 { replace (a/d-x0/d) with ((a-x0)*/d) by (field;exact Nonzero).
   rewrite Rabs_mult,Rabs_inv;unfold Rdiv;apply Rmult_le_compat_r;[|exact E].
   left;apply Rinv_0_lt_compat,Rabs_pos_lt;exact Nonzero. }
 lra.
Qed.

(** Leaky ReLU on words: the operand when it is nonnegative, its product with the slope word otherwise. *)
Definition policy_leaky_word (s x:Z) : Z := if Rle_dec 0 (fp32_word_real x) then x else policy_multiply x s.
Theorem policy_transport_leaky : forall s x x0 e,policy_finite s -> policy_finite x -> 0<=fp32_word_real s ->
 Rabs (fp32_word_real x*fp32_word_real s)<=policy_overflow -> Rabs (fp32_word_real x-x0)<=e ->
 policy_finite (policy_leaky_word s x) /\
 Rabs (fp32_word_real (policy_leaky_word s x)-policy_leaky (fp32_word_real s) x0)<=
  Rmax 1 (fp32_word_real s)*e+fp32_u*Rabs (policy_leaky (fp32_word_real s) (fp32_word_real x))+policy_tiny.
Proof.
 intros s x x0 e S X Positive Bound E.
 pose proof policy_constants_positive as [U0 [T0 _]].
 assert (Own:policy_finite (policy_leaky_word s x) /\
   Rabs (fp32_word_real (policy_leaky_word s x)-policy_leaky (fp32_word_real s) (fp32_word_real x))<=
    fp32_u*Rabs (policy_leaky (fp32_word_real s) (fp32_word_real x))+policy_tiny).
 { unfold policy_leaky_word,policy_leaky;destruct (Rle_dec 0 (fp32_word_real x)).
   - split;[exact X|rewrite Rminus_diag,Rabs_R0;pose proof (Rabs_pos (fp32_word_real x));nra].
   - destruct (policy_multiply_error x s X S Bound) as [Finite [_ Error]].
     split;[exact Finite|rewrite (Rmult_comm (fp32_word_real s));exact Error]. }
 destruct Own as [Finite Own];split;[exact Finite|].
 apply (policy_transport_step (policy_leaky (fp32_word_real s)) (Rmax 1 (fp32_word_real s)) x0 (fp32_word_real x) e
   _ fp32_u policy_tiny).
 - pose proof (Rmax_l 1 (fp32_word_real s));lra.
 - apply policy_leaky_lipschitz;exact Positive.
 - exact E.
 - exact Own.
Qed.

(** A fold of words by FP32 additions from [+0], with absolute envelopes [e] around exact terms. *)
Theorem policy_transport_sum : forall (w:nat->Z) (y:nat->R) e n,0<=e ->
 (forall j,(j<n)%nat -> policy_finite (w j)) ->
 (forall j,(j<n)%nat -> Rabs (fp32_word_real (w j)-y j)<=e) ->
 (1+fp32_u)^n*policy_sum n (fun j=>Rabs (y j))+(INR n+1)*(1+fp32_u)^n*e<=policy_overflow ->
 policy_finite (policy_fold (fun j acc=>policy_add acc (w j)) 0%Z n) /\
 Rabs (fp32_word_real (policy_fold (fun j acc=>policy_add acc (w j)) 0%Z n)-policy_sum n y)<=
  ((1+fp32_u)^n-1)*policy_sum n (fun j=>Rabs (y j))+INR n*(1+fp32_u)^n*e.
Proof.
 intros w y e n E0 Words Close Room.
 destruct (policy_add_fold_error w y (fun j=>Rabs (y j)) 0 e n ltac:(lra) E0 Words) as [Finite Error].
 - intros;lra.
 - intros j J;rewrite Rmult_0_l,Rplus_0_l;apply Close;exact J.
 - rewrite Rplus_0_r,Rmult_1_r;exact Room.
 - rewrite Rplus_0_r,Rmult_1_r in Error;split;[exact Finite|exact Error].
Qed.

(** ** Stages and their composition *)
Definition policy_envelope (y ystar E:nat->R) := forall i,Rabs (y i-ystar i)<=E i.
Record policy_stage := {
 policy_stage_exact:(nat->R)->(nat->R);
 policy_stage_carry:(nat->R)->(nat->R)
}.
Definition policy_stage_carries (s:policy_stage) (x y:nat->R) :=
 forall xstar E,policy_envelope x xstar E -> policy_envelope y (policy_stage_exact s xstar) (policy_stage_carry s E).

Fixpoint policy_chain_exact (stages:list policy_stage) (x:nat->R) : nat->R :=
 match stages with []=>x | s::rest=>policy_chain_exact rest (policy_stage_exact s x) end.
Fixpoint policy_chain_carry (stages:list policy_stage) (E:nat->R) : nat->R :=
 match stages with []=>E | s::rest=>policy_chain_carry rest (policy_stage_carry s E) end.
(** [policy_chain stages x y]: the stages, run in order from the computed input [x], end at the computed
    output [y], and each carries from the vector it read to the vector it produced. *)
Inductive policy_chain : list policy_stage -> (nat->R) -> (nat->R) -> Prop :=
 | PolicyChainEnd : forall x,policy_chain [] x x
 | PolicyChainStep : forall s rest x middle y,
     policy_stage_carries s x middle -> policy_chain rest middle y -> policy_chain (s::rest) x y.

Theorem policy_chain_error : forall stages x y,policy_chain stages x y ->
 forall xstar E,policy_envelope x xstar E ->
 policy_envelope y (policy_chain_exact stages xstar) (policy_chain_carry stages E).
Proof.
 intros stages x y Chain;induction Chain as [x|s rest x middle y Carries Rest IH];intros xstar E Envelope.
 - exact Envelope.
 - cbn [policy_chain_exact policy_chain_carry];apply IH,Carries,Envelope.
Qed.
Lemma policy_chain_app : forall first second x middle y,policy_chain first x middle -> policy_chain second middle y ->
 policy_chain (first++second) x y.
Proof.
 intros first second x middle y First;induction First as [x|s rest x m y' Carries Rest IH];intros Second;
  [exact Second|cbn;eapply PolicyChainStep;[exact Carries|apply IH;exact Second]].
Qed.

(** A budget stage: its result is within [B] of its own source run on the input it read. *)
Theorem policy_budget_stage : forall (source exact:(nat->R)->(nat->R)) (T:(nat->R)->(nat->R)) (B x y:nat->R),
 (forall xstar E,policy_envelope x xstar E -> policy_envelope (source x) (exact xstar) (T E)) ->
 policy_envelope y (source x) B ->
 policy_stage_carries {|policy_stage_exact:=exact;policy_stage_carry:=fun E i=>T E i+B i|} x y.
Proof.
 intros source exact T B x y Source Budget xstar E Envelope i;cbn.
 pose proof (Source xstar E Envelope i);pose proof (Budget i).
 pose proof (policy_abs_sub_triangle (y i) (source x i) (exact xstar i));lra.
Qed.
(** An exact stage (relation [bitwise/v1]): the result is the source run itself. *)
Corollary policy_exact_stage : forall (source exact:(nat->R)->(nat->R)) (T:(nat->R)->(nat->R)) (x:nat->R),
 (forall xstar E,policy_envelope x xstar E -> policy_envelope (source x) (exact xstar) (T E)) ->
 policy_stage_carries {|policy_stage_exact:=exact;policy_stage_carry:=T|} x (source x).
Proof. intros source exact T x Source xstar E Envelope;apply Source,Envelope. Qed.
(** The carry of a stage may be replaced by any larger one. *)
Lemma policy_stage_weaken : forall exact T T' x y,
 policy_stage_carries {|policy_stage_exact:=exact;policy_stage_carry:=T|} x y ->
 (forall E i,T E i<=T' E i) ->
 policy_stage_carries {|policy_stage_exact:=exact;policy_stage_carry:=T'|} x y.
Proof.
 intros exact T T' x y Carries Larger xstar E Envelope i;cbn.
 pose proof (Carries xstar E Envelope i) as C;cbn in C;pose proof (Larger E i);lra.
Qed.

(** ** Affine carries *)
Definition policy_affine_stage (exact:(nat->R)->(nat->R)) (L c:R) : policy_stage :=
 {|policy_stage_exact:=exact;policy_stage_carry:=fun E i=>L*E i+c|}.
Fixpoint policy_affine_gain (stages:list(((nat->R)->(nat->R))*R*R)) : R :=
 match stages with []=>1 | (_,L,_)::rest=>L*policy_affine_gain rest end.
Fixpoint policy_affine_offset (stages:list(((nat->R)->(nat->R))*R*R)) : R :=
 match stages with []=>0 | (_,_,c)::rest=>policy_affine_gain rest*c+policy_affine_offset rest end.
Definition policy_affine_stages (stages:list(((nat->R)->(nat->R))*R*R)) :=
 map (fun p=>match p with (exact,L,c)=>policy_affine_stage exact L c end) stages.

Lemma policy_affine_carry : forall stages e i,
 policy_chain_carry (policy_affine_stages stages) (fun _=>e) i=policy_affine_gain stages*e+policy_affine_offset stages.
Proof.
 induction stages as [|[[exact L] c] rest IH];intros e i;cbn [policy_affine_stages map policy_chain_carry].
 - cbn;ring.
 - change (policy_chain_carry (policy_affine_stages rest) (fun _=>L*e+c) i=
     policy_affine_gain ((exact,L,c)::rest)*e+policy_affine_offset ((exact,L,c)::rest)).
   rewrite IH;cbn [policy_affine_gain policy_affine_offset];ring.
Qed.
Theorem policy_affine_chain : forall stages x y e0 xstar,
 policy_chain (policy_affine_stages stages) x y -> policy_envelope x xstar (fun _=>e0) ->
 forall i,Rabs (y i-policy_chain_exact (policy_affine_stages stages) xstar i)<=
  policy_affine_gain stages*e0+policy_affine_offset stages.
Proof.
 intros stages x y e0 xstar Chain Envelope i.
 pose proof (policy_chain_error _ _ _ Chain xstar _ Envelope i) as E.
 rewrite policy_affine_carry in E;exact E.
Qed.
