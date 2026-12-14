(** * Numerical evidence from actual ordered source dot executions.
    The scalar arithmetic law is an explicit theorem parameter. This module
    uses integer arithmetic and introduces no global mathematical axiom.
    Each term uses the finite FP16 values computed by the source prefix. *)
From Stdlib Require Import Lists.List ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import RuntimeBinding AccumulationBudget.
From Kcert.Analyses Require Import halfdot.HalfDotExecution halfdot.HalfDotFoldExecution.
Import ListNotations.
Open Scope Z_scope.

Fixpoint half_dot_terms (half_units:runtime_binding->option Z)
    (samples:list (Z*(runtime_binding*runtime_binding))) : option (list Z) :=
  match samples with
  | []=>Some []
  | (_, (lhs,rhs))::following=>
      match half_units lhs,half_units rhs,half_dot_terms half_units following with
      | Some lhs_units,Some rhs_units,Some terms=>Some ((lhs_units*rhs_units)::terms)
      | _,_,_=>None end
  end.

Fixpoint half_dot_term_sum (terms:list Z) : Z :=
  match terms with []=>0 | term::following=>term+half_dot_term_sum following end.
Fixpoint half_dot_term_norm (terms:list Z) : Z :=
  match terms with []=>0 | term::following=>Z.abs term+half_dot_term_norm following end.

Lemma half_dot_term_norm_nonnegative : forall terms,0<=half_dot_term_norm terms.
Proof. induction terms;cbn;[lia|pose proof (Z.abs_nonneg a);lia]. Qed.

Lemma half_dot_term_sum_bounded : forall terms,
  Z.abs (half_dot_term_sum terms)<=half_dot_term_norm terms.
Proof.
  induction terms;cbn;[lia|].
  pose proof (Z.abs_triangle a (half_dot_term_sum terms));lia.
Qed.

Lemma half_dot_term_sum_append : forall first second,
  half_dot_term_sum (first++second)=half_dot_term_sum first+half_dot_term_sum second.
Proof. induction first;intros;cbn;[lia|rewrite IHfirst;ring]. Qed.

Lemma half_dot_term_norm_append : forall first second,
  half_dot_term_norm (first++second)=half_dot_term_norm first+half_dot_term_norm second.
Proof. induction first;intros;cbn;[lia|rewrite IHfirst;ring]. Qed.

Lemma half_dot_terms_cons : forall half_units index lhs rhs following terms,
  half_dot_terms half_units ((index,(lhs,rhs))::following)=Some terms ->
  exists left right rest,half_units lhs=Some left /\ half_units rhs=Some right /\
    half_dot_terms half_units following=Some rest /\ terms=(left*right)::rest.
Proof.
  intros half_units index lhs rhs following terms Defined.
  cbn [half_dot_terms] in Defined.
  destruct (half_units lhs) as [left|] eqn:Left;
    destruct (half_units rhs) as [right|] eqn:Right;
    destruct (half_dot_terms half_units following) as [rest|] eqn:Rest;
    try discriminate;inversion Defined;exists left,right,rest;auto.
Qed.

Lemma half_dot_terms_length : forall samples half_units terms,
  half_dot_terms half_units samples=Some terms -> length terms=length samples.
Proof.
  induction samples as [|[index [lhs rhs]] following IH];intros half_units terms Defined.
  - cbn [half_dot_terms] in Defined;inversion Defined;reflexivity.
  - destruct (half_dot_terms_cons _ _ _ _ _ _ Defined) as [left [right [rest [_ [_ [Rest Terms]]]]]].
    subst terms;cbn [length];f_equal;eapply IH;exact Rest.
Qed.

Lemma half_dot_terms_reject_left : forall half_units index lhs rhs following,
  half_units lhs=None -> half_dot_terms half_units ((index,(lhs,rhs))::following)=None.
Proof. intros;cbn [half_dot_terms];rewrite H;reflexivity. Qed.

Lemma half_dot_terms_reject_right : forall half_units index lhs rhs following,
  half_units rhs=None -> half_dot_terms half_units ((index,(lhs,rhs))::following)=None.
Proof. intros;cbn [half_dot_terms];rewrite H;destruct (half_units lhs);reflexivity. Qed.

Lemma half_dot_fold_empty_preserves_seed : forall iw tail initial result,
  half_dot_fold_trace iw tail initial [] result -> result=initial.
Proof. intros iw tail initial result Trace;inversion Trace;reflexivity. Qed.

(** The law derives the actual result units. It requires no result decoder fact
    and no pre-existing numerical accumulation trace. The integer guard supplies
    addition headroom for the finite source carry and exact widened product. *)
Definition half_dot_scalar_numerical_law iw tail
    (half_units product_units:runtime_binding->option Z) (step_guard:Z->bool) :=
  forall lhs rhs initial result left right carry,
    half_dot_scalar_trace iw tail lhs rhs initial result ->
    half_units lhs=Some left -> half_units rhs=Some right ->
    product_units initial=Some carry -> step_guard (carry+left*right)=true ->
    exists next,product_units result=Some next /\
      16777216*Z.abs(next-(carry+left*right))<=Z.abs(carry+left*right).

(** A complete fold can discharge this condition with a checked global norm and
    count bound. The condition contains only integer bounds on a possible prefix;
    the consumer derives the prefix accumulation evidence from source execution. *)
Definition half_dot_prefix_headroom (step_guard:Z->bool) total norm :=
  forall count ideal actual term,
    (count<total)%nat -> Z.abs ideal+Z.abs term<=norm ->
    Z.abs(actual-ideal)<=accumulation_error_budget count 16777216 0 norm ->
    step_guard (actual+term)=true.

Theorem half_dot_fold_numerical_prefix : forall iw tail half_units product_units step_guard
    initial samples result,
  half_dot_fold_trace iw tail initial samples result ->
  half_dot_scalar_numerical_law iw tail half_units product_units step_guard ->
  forall terms total norm count ideal carry,
    half_dot_terms half_units samples=Some terms ->
    (count+length terms<=total)%nat ->
    Z.abs ideal+half_dot_term_norm terms<=norm ->
    half_dot_prefix_headroom step_guard total norm ->
    product_units initial=Some carry ->
    rounded_accumulation 16777216 0 norm count ideal carry ->
    exists final,product_units result=Some final /\
      rounded_accumulation 16777216 0 norm (count+length terms)
        (ideal+half_dot_term_sum terms) final.
Proof.
  intros iw tail half_units product_units step_guard initial samples result Trace Law.
  induction Trace as [initial|initial index lhs rhs next following result Step Trace IH];
    intros terms total norm count ideal carry Terms Count Norm Headroom Initial Prefix.
  - cbn [half_dot_terms] in Terms;inversion Terms;subst terms.
    exists carry;split;[exact Initial|].
    cbn [length half_dot_term_sum];rewrite Nat.add_0_r,Z.add_0_r;exact Prefix.
  - destruct (half_dot_terms_cons _ _ _ _ _ _ Terms) as [left [right [rest [Left [Right [Rest ExactTerms]]]]]].
    subst terms.
    assert (Guard:step_guard (carry+left*right)=true).
    { apply (Headroom count ideal carry (left*right)).
      - cbn [length] in Count;lia.
      - cbn [half_dot_term_norm] in Norm.
        pose proof (half_dot_term_norm_nonnegative rest);lia.
      - apply (rounded_accumulation_error 16777216 0 norm count ideal carry);
          [lia|lia| |exact Prefix].
        pose proof (Z.abs_nonneg ideal);pose proof (half_dot_term_norm_nonnegative ((left*right)::rest));lia. }
    destruct (Law _ _ _ _ _ _ _ Step Left Right Initial Guard) as [next_units [Next Error]].
    assert (NextPrefix:rounded_accumulation 16777216 0 norm (S count) (ideal+left*right) next_units).
    { apply RoundedAccumulationStep with (actual:=carry) (term:=left*right);
        [exact Prefix| |lia].
      cbn [half_dot_term_norm] in Norm.
      pose proof (Z.abs_triangle ideal (left*right));
        pose proof (half_dot_term_norm_nonnegative rest);lia. }
    destruct (IH rest total norm (S count) (ideal+left*right) next_units Rest
      ltac:(cbn [length] in Count;lia)
      ltac:(cbn [half_dot_term_norm] in Norm;pose proof (Z.abs_triangle ideal (left*right));lia)
      Headroom Next NextPrefix) as [final [Final Rounded]].
    exists final;split;[exact Final|].
    cbn [length half_dot_term_sum].
    replace (count+S (length rest))%nat with (S count+length rest)%nat by lia.
    replace (ideal+(left*right+half_dot_term_sum rest)) with
      ((ideal+left*right)+half_dot_term_sum rest) by ring.
    exact Rounded.
Qed.

Theorem half_dot_fold_numerical_trace : forall iw tail half_units product_units step_guard
    initial samples result terms,
  half_dot_fold_trace iw tail initial samples result ->
  half_dot_scalar_numerical_law iw tail half_units product_units step_guard ->
  half_dot_terms half_units samples=Some terms ->
  product_units initial=Some 0 ->
  half_dot_prefix_headroom step_guard (length terms) (half_dot_term_norm terms) ->
  exists final,product_units result=Some final /\
    length terms=length samples /\
    rounded_accumulation 16777216 0 (half_dot_term_norm terms) (length samples)
      (half_dot_term_sum terms) final /\
    Z.abs(final-half_dot_term_sum terms)<=
      accumulation_error_budget (length samples) 16777216 0 (half_dot_term_norm terms).
Proof.
  intros iw tail half_units product_units step_guard initial samples result terms Trace Law Terms Initial Headroom.
  pose proof (half_dot_terms_length _ _ _ Terms) as Length.
  destruct (half_dot_fold_numerical_prefix _ _ _ _ _ _ _ _ Trace Law terms
    (length terms) (half_dot_term_norm terms) 0 0 0 Terms ltac:(lia) ltac:(cbn;lia)
    Headroom Initial (RoundedAccumulationZero 16777216 0 (half_dot_term_norm terms)))
    as [final [Final Rounded]].
  cbn in Rounded;rewrite Length in Rounded.
  exists final;split;[exact Final|];split;[exact Length|];split;[exact Rounded|].
  apply (rounded_accumulation_error 16777216 0 (half_dot_term_norm terms)
    (length samples) (half_dot_term_sum terms) final);
    [lia|lia|apply half_dot_term_norm_nonnegative|exact Rounded].
Qed.
