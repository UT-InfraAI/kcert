(** Finite syntax for the actual leader reduction and lazy full original fallback. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From Kcert.Spec.ir Require Import Scalar StructuredIR RuntimeBinding FloatingOps FloatingCompute.
From Kcert.Analyses Require Import execution.StructuredEquality halfdot.HalfDotForm halfdot.LeaderFlags.
From Kcert.Domains.halfdot Require Import LeaderDecodedSyntax.
Import ListNotations.
Record canonical_output_ids:={
 output_leader_ids:leader_region_ids;
 output_lower_id:nat;output_upper_id:nat;output_stride_id:nat;
 output_zero_id:nat;output_one_word_id:nat;
 output_leader_result_id:nat;output_leader_flag_id:nat;output_condition_id:nat;
 output_half_id:nat;output_fast_half_id:nat;output_fallback_half_id:nat;output_original_sum_id:nat
}.
Definition canonical_output_fast ids:=
 RegionDo(FloatingInstruction(output_fast_half_id ids)(FloatTruncate NearestEven)[output_leader_result_id ids])
  (RegionEnd YieldExit[output_fast_half_id ids]).
Definition canonical_output_fallback ids original:=
 RegionDo original(RegionDo(FloatingInstruction(output_fallback_half_id ids)(FloatTruncate NearestEven)[output_original_sum_id ids])
  (RegionEnd YieldExit[output_fallback_half_id ids])).
Definition canonical_output_test ids:=ScalarInstruction(output_condition_id ids)leader_flag_test_operation
 [output_leader_flag_id ids;output_one_word_id ids].
Definition canonical_output_choice ids original:=IfInstruction(output_condition_id ids)[output_half_id ids][FloatingType Binary16]
 (canonical_output_fast ids)(canonical_output_fallback ids original).
Definition canonical_output_leader ids original following:=RegionDo
 (leader_decoded_for(output_lower_id ids)(output_upper_id ids)(output_stride_id ids)(output_zero_id ids)(output_one_word_id ids)
  (output_leader_result_id ids)(output_leader_flag_id ids)(output_leader_ids ids))
 (RegionDo(canonical_output_test ids)(RegionDo(canonical_output_choice ids original)following)).
Record checked_output_original_loop original result:={
 output_original_lower:nat;output_original_upper:nat;output_original_stride:nat;
 output_original_induction:nat;output_original_carry:nat;output_original_seed:nat;
 output_original_body:structured_region;output_original_form:half_dot_form;
 output_original_syntax:original=ForInstruction output_original_lower output_original_upper output_original_stride output_original_induction
  [output_original_carry][output_original_seed][result][FloatingType Binary32]output_original_body;
 output_original_described:describe_half_dot_body output_original_carry output_original_body=Some output_original_form;
 output_original_left_not_carry:half_dot_left(half_dot_suffix output_original_form)<>output_original_carry;
 output_original_extended_distinct:half_dot_left_extended(half_dot_suffix output_original_form)<>half_dot_right_extended(half_dot_suffix output_original_form);
 output_original_right_not_carry:half_dot_right(half_dot_suffix output_original_form)<>output_original_carry
}.
Definition certify_output_original_loop original result:option(checked_output_original_loop original result).
Proof.
 refine(match original as instruction return option(checked_output_original_loop instruction result)with
 |ForInstruction lower upper step induction arguments initial results types body=>_
 |_=>None end).
 destruct arguments as[|carry arguments];[exact None|].
 destruct arguments as[|extra arguments];[|exact None].
 destruct initial as[|seed initial];[exact None|].
 destruct initial as[|extra initial];[|exact None].
 destruct results as[|sum results];[exact None|].
 destruct results as[|extra results];[|exact None].
 destruct types as[|ty types];[exact None|].
 destruct types as[|extra types];[|exact None].
 destruct ty as[scalar|constraints|format|format constraints].
 - exact None.
 - exact None.
 - destruct format;[exact None| |exact None|exact None|exact None].
   destruct(Nat.eq_dec sum result)as[Sum|Different];[subst sum|exact None].
   destruct(describe_half_dot_body carry body)as[form|]eqn:Described;[|exact None].
   destruct(Nat.eq_dec(half_dot_left_extended(half_dot_suffix form))(half_dot_right_extended(half_dot_suffix form)))as[SameExtended|ExtendedDifferent];[exact None|].
   destruct(Nat.eq_dec(half_dot_left(half_dot_suffix form))carry)as[SameLeft|LeftDifferent];[exact None|].
   destruct(Nat.eq_dec(half_dot_right(half_dot_suffix form))carry)as[SameRight|RightDifferent];[exact None|].
   exact(Some{|output_original_lower:=lower;output_original_upper:=upper;output_original_stride:=step;
    output_original_induction:=induction;output_original_carry:=carry;output_original_seed:=seed;
    output_original_body:=body;output_original_form:=form;output_original_syntax:=eq_refl;output_original_described:=Described;output_original_left_not_carry:=LeftDifferent;output_original_extended_distinct:=ExtendedDifferent;output_original_right_not_carry:=RightDifferent|}).
 - exact None.
Defined.
Record checked_canonical_output_syntax ids original following actual:={
 output_checked_original:checked_output_original_loop original(output_original_sum_id ids);
 output_lower_agrees:output_original_lower _ _ output_checked_original=output_lower_id ids;
 output_stride_agrees:output_original_stride _ _ output_checked_original=output_stride_id ids;
 output_seed_agrees:output_original_seed _ _ output_checked_original=output_zero_id ids;
 output_actual_syntax:actual=canonical_output_leader ids original following
}.
Definition certify_canonical_output_syntax ids original following actual:option(checked_canonical_output_syntax ids original following actual).
Proof.
 destruct(certify_output_original_loop original(output_original_sum_id ids))as[source|];[|exact None].
 destruct(Nat.eq_dec(output_original_lower _ _ source)(output_lower_id ids))as[Lower|Different];[|exact None].
 destruct(Nat.eq_dec(output_original_stride _ _ source)(output_stride_id ids))as[Stride|Different];[|exact None].
 destruct(Nat.eq_dec(output_original_seed _ _ source)(output_zero_id ids))as[Seed|Different];[|exact None].
 destruct(structured_region_eq_dec actual(canonical_output_leader ids original following))as[Syntax|Different];[|exact None].
 exact(Some{|output_checked_original:=source;output_lower_agrees:=Lower;output_stride_agrees:=Stride;output_seed_agrees:=Seed;output_actual_syntax:=Syntax|}).
Defined.
