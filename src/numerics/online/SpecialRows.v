(** * Rows whose maximum is not attained by a finite word (#1061, #542).
    The bounds of OnlineSoftmax.v and ThreePass.v cover finite rows, whose maximum word is finite and attained.
    A row of [-inf] words has no finite maximum: both forms compute [M = -inf] and then [-inf - (-inf)], so both
    give the canonical NaN at every output, as PyTorch does ([online_negative_infinity_row],
    [three_negative_infinity_row]). In the online form the term selection [t = (x <= -inf) ? +0 : ...] and the
    rescale selection keep every packet at [(-inf, +0)] until the combine, where [+0 * exp(NaN)] is NaN.
    Both statements hold for every tree, every width and either declared exponential of the reference. *)
From Stdlib Require Import ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import FloatingBits FloatingConversions FloatingCompute.
From Kcert.Spec.numerics Require Import PolicyOperations PolicySelection PolicyBracket.
From Kcert.Numerics.online Require Import ExpContract OnlineSoftmax ThreePass.
Open Scope Z_scope.

Definition special_nan : Z := 2143289344.

Lemma special_words :
 policy_max_step policy_negative_infinity policy_negative_infinity=policy_negative_infinity /\
 policy_subtract policy_negative_infinity policy_negative_infinity=special_nan /\
 policy_exp special_nan=special_nan /\ software_exp special_nan=special_nan /\
 policy_add 0 special_nan=special_nan /\ policy_add special_nan special_nan=special_nan /\
 policy_add 0 0=0 /\ policy_multiply 0 policy_one=0 /\ policy_multiply 0 special_nan=special_nan /\
 policy_multiply special_nan special_nan=special_nan /\ policy_divide policy_one special_nan=special_nan /\
 policy_compare FloatOrderedLessEqual policy_negative_infinity policy_negative_infinity=true.
Proof. vm_compute;repeat split. Qed.

Lemma special_max_fold : forall n (v:nat->Z),(forall j,(j<n)%nat->v j=policy_negative_infinity) ->
 policy_max_fold policy_negative_infinity n v=policy_negative_infinity.
Proof.
 induction n as [|n IH];intros v All;cbn [policy_max_fold];[reflexivity|].
 rewrite IH by (intros;apply All;lia);rewrite All by lia;apply special_words.
Qed.
Lemma special_add_zero : forall n (t:nat->Z),(forall j,(j<n)%nat->t j=0) -> policy_fold_add 0 n t=0.
Proof.
 induction n as [|n IH];intros t All;cbn [policy_fold_add];[reflexivity|].
 rewrite IH by (intros;apply All;lia);rewrite All by lia;apply special_words.
Qed.
Lemma special_add_nan : forall n (t:nat->Z),(0<n)%nat -> (forall j,(j<n)%nat->t j=special_nan) ->
 policy_fold_add 0 n t=special_nan.
Proof.
 induction n as [|n IH];intros t N All;[lia|cbn [policy_fold_add]].
 rewrite All by lia;destruct n as [|n].
 - cbn [policy_fold_add];apply special_words.
 - rewrite IH by (lia||(intros;apply All;lia));apply special_words.
Qed.

Definition special_negative_infinity_row W (x:nat->Z) := forall i,(i<W)%nat->x i=policy_negative_infinity.

Theorem three_negative_infinity_row : forall e W x i,(0<W)%nat -> special_negative_infinity_row W x -> (i<W)%nat ->
 three_output (match e with false=>policy_exp | true=>software_exp end) W x i=special_nan.
Proof.
 intros e W x i W0 All I.
 destruct special_words as [Max [Sub [ExpA [ExpS [Add0 [AddN [_ [_ [_ [MulN [Div _]]]]]]]]]]].
 assert (M:three_maximum W x=policy_negative_infinity) by (apply special_max_fold;exact All).
 assert (E:forall c,c=special_nan -> (match e with false=>policy_exp | true=>software_exp end) c=special_nan).
 { intros c ->;destruct e;assumption. }
 unfold three_output,three_inverse,three_total.
 rewrite M,All by exact I;rewrite Sub,E by reflexivity.
 rewrite (special_add_nan W) by (exact W0||(intros j J;unfold three_term;rewrite All by exact J;rewrite Sub;
  apply E;reflexivity)).
 rewrite Div;exact MulN.
Qed.

Lemma online_partial_negative_infinity : forall L C x p k,
 (forall j l,(j<k)%nat->(l<L)%nat->x (j*C+p*L+l)%nat=policy_negative_infinity) ->
 online_partial L C x p k=(policy_negative_infinity,0).
Proof.
 destruct special_words as [Max [Sub [_ [_ [_ [_ [Add00 [Mul01 [_ [_ [_ Same]]]]]]]]]]].
 intros L C x p k;induction k as [|k IH];intros All;[reflexivity|].
 cbn [online_partial];rewrite IH by (intros;apply All;lia).
 unfold online_step;cbn [fst snd].
 rewrite special_max_fold by (intros l Lane;apply All;lia).
 unfold online_rescale;rewrite Same,Mul01.
 rewrite special_add_zero;[reflexivity|].
 intros l Lane;unfold online_term;rewrite All by lia;rewrite Same;reflexivity.
Qed.

Theorem online_negative_infinity_row : forall T L R W2 x i,
 (0<T)%nat -> (0<L)%nat -> (0<R)%nat -> (0<W2)%nat ->
 special_negative_infinity_row (online_width T L R W2) x -> (i<online_width T L R W2)%nat ->
 online_output T L R W2 x i=special_nan.
Proof.
 intros T L R W2 x i T0 L0 R0 W0 All I.
 destruct special_words as [Max [Sub [ExpA [_ [Add0 [AddN [_ [_ [Mul0N [MulN [Div _]]]]]]]]]]].
 assert (Packet:forall p,(p<R*W2)%nat->online_partial L (online_columns L R W2) x p T=(policy_negative_infinity,0)).
 { intros p P;apply online_partial_negative_infinity;intros j l J Lane;apply All.
   apply online_index_bound;assumption. }
 assert (M:online_maximum T L R W2 x=policy_negative_infinity).
 { unfold online_maximum;apply special_max_fold;intros c Cc;unfold online_q;apply special_max_fold;intros r Rr.
   unfold online_pm;rewrite Packet by nia;reflexivity. }
 unfold online_output,online_inverse,online_total.
 rewrite M,All by exact I;rewrite Sub,ExpA.
 rewrite (special_add_nan W2);[rewrite Div;exact MulN|exact W0|].
 intros c Cc;unfold online_t;apply special_add_nan;[exact R0|].
 intros r Rr;unfold online_scaled,online_ps,online_pm;rewrite Packet by nia;cbn [fst snd].
 rewrite M,Sub,ExpA;exact Mul0N.
Qed.
