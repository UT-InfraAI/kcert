(** A finite capacity check selects dyadic fast-path caps without changing the caller. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import FloatingBits.
From Kcert.Spec.problem Require Import NumericalProfiles.
From Kcert.Spec.numerics Require Import HalfDotGuards ParameterizedProductGuards.
From Kcert.Analyses Require Import base.RoundedReductionTree halfdot.CappedDotHeadroom.
From Kcert.Spec.ir Require Import AccumulationBudget.
Import ListNotations.
Open Scope Z_scope.
Definition capacity_product_guardb product_cap count:=
 dot_trace_guardb Binary16 DotFP32 count (Z.of_nat count*bounded_product_units product_cap).
Definition select_capacity_product_cap count:=
 find (fun cap=>capacity_product_guardb cap count)
 [ProductCap128;ProductCap64;ProductCap32;ProductCap16;ProductCap8;ProductCap4;ProductCap2;ProductCap1].
Theorem selected_capacity_product_cap_checked:forall count product_cap,
 select_capacity_product_cap count=Some product_cap ->capacity_product_guardb product_cap count=true.
Proof. intros count product_cap Selected;apply find_some in Selected;tauto. Qed.
Theorem capacity_product_terms_headroom:forall product_cap maximum terms,
 capacity_product_guardb product_cap maximum=true ->(length terms<=maximum)%nat ->
 Forall(fun term=>Z.abs term<=bounded_product_units product_cap)terms ->
 dot_trace_guardb Binary16 DotFP32(length terms)(reduction_terms_norm terms)=true /\
 dot_trace_guardb Binary32 DotFP32(length terms)(reduction_terms_norm terms)=true.
Proof.
 intros product_cap maximum terms Guard Count Caps.
 pose proof(capped_terms_norm_bound _ _ Caps)as Norm.
 pose proof(bounded_product_units_positive product_cap)as Positive.
 assert(Bound:reduction_terms_norm terms<=Z.of_nat maximum*bounded_product_units product_cap).
 { apply Nat2Z.inj_le in Count;nia. }
 assert(Half:dot_trace_guardb Binary16 DotFP32(length terms)(reduction_terms_norm terms)=true).
 { eapply dot_trace_guard_downward;[exact Count|apply reduction_terms_norm_nonnegative|exact Bound|exact Guard]. }
 split;[exact Half|].
 unfold dot_trace_guardb in *;apply andb_true_iff in Half as[Nonnegative Limit].
 apply andb_true_iff;split;[exact Nonnegative|].
 apply Z.leb_le in Limit;apply Z.leb_le.
 assert(product_grid_maximum Binary16<=product_grid_maximum Binary32)by(vm_compute;discriminate);lia.
Qed.

Theorem capacity_product_guard_downward:forall product_cap count maximum,
 (count<=maximum)%nat->capacity_product_guardb product_cap maximum=true->
 capacity_product_guardb product_cap count=true.
Proof.
 intros product_cap count maximum Count Guard;unfold capacity_product_guardb in *.
 eapply(dot_trace_guard_downward Binary16 DotFP32 count maximum
 (Z.of_nat count*bounded_product_units product_cap)(Z.of_nat maximum*bounded_product_units product_cap));[exact Count| | |exact Guard].
 - pose proof(bounded_product_units_positive product_cap);pose proof(Nat2Z.is_nonneg count);nia.
 - apply Nat2Z.inj_le in Count;pose proof(bounded_product_units_positive product_cap);nia.
Qed.
(** The finite cap table gives a cheap pass-only ceiling before unary conversion. *)
Definition select_capacity_product_cap_for_count(count:Z):=
 if (0<=?count)&&(count<=?65504) then select_capacity_product_cap(Z.to_nat count) else None.
Theorem selected_capacity_product_count_checked:forall count product_cap,
 select_capacity_product_cap_for_count count=Some product_cap ->
 0<=count<=65504 /\capacity_product_guardb product_cap(Z.to_nat count)=true.
Proof.
 intros count product_cap Selected;unfold select_capacity_product_cap_for_count in Selected.
 destruct((0<=?count)&&(count<=?65504))eqn:Range;[|discriminate].
 apply andb_true_iff in Range as[Lower Upper];apply Z.leb_le in Lower,Upper.
 split;[lia|eapply selected_capacity_product_cap_checked;exact Selected].
Qed.
Theorem capacity_product_guard_count_ceiling:forall product_cap count,
 capacity_product_guardb product_cap count=true->Z.of_nat count<=65504.
Proof.
 intros product_cap count Guard;unfold capacity_product_guardb,dot_trace_guardb in Guard.
 apply andb_true_iff in Guard as[Nonnegative Limit];apply Z.leb_le in Nonnegative,Limit.
 assert(Error:0<=dot_accumulation_budget DotFP32 count(Z.of_nat count*bounded_product_units product_cap)).
 { unfold dot_accumulation_budget;apply accumulation_error_nonnegative;[cbn;lia|cbn;lia|exact Nonnegative]. }
 assert(Minimum:2^48<=bounded_product_units product_cap)by(destruct product_cap;vm_compute;easy).
 change(product_grid_maximum Binary16)with(65504*2^48)in Limit.
 pose proof(Nat2Z.is_nonneg count).
 assert(Scale:0<2^48)by(vm_compute;reflexivity);nia.
Qed.
