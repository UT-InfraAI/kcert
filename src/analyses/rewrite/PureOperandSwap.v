(** A closed one-time commutation law selects one decoded SSA result. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool.
From Kcert.Spec.ir Require Import ScalarOps StructuredIR.
From Kcert.Analyses Require Import rewrite.PureRewriteSyntax execution.RegionComparison execution.StructuredEquality.
Import ListNotations.
Definition selected_operand_rule selected selected_tail following id operation operands:=
 if structured_region_eq_dec following selected_tail then
 match operands with
 |[lhs;rhs]=>if Nat.eqb selected id && operand_commutation_check operation operands[rhs;lhs]
 then(operation,[rhs;lhs])else(operation,operands)
 |_ =>(operation,operands)end else(operation,operands).
Definition selected_operand_rewrite(selected:nat)(selected_tail:structured_region):pure_rewrite.
Proof.
 refine{|pure_map:={|pure_scalar_rule:=selected_operand_rule selected selected_tail;pure_float_rule:=fun _ _ operation operands=>(operation,operands)|}|}.
 - intros following operation operands iw cfg context fuel run id env memory;cbn[pure_scalar_rule];unfold selected_operand_rule;destruct(structured_region_eq_dec following selected_tail);[|reflexivity].
   destruct operands as[|lhs[|rhs tail]];try reflexivity;destruct tail;try reflexivity.
   destruct(_&&_)eqn:Check;[|reflexivity];apply Bool.andb_true_iff in Check as[_ Commute].
   symmetry;apply checked_operand_commutation;exact Commute.
 - reflexivity.
Defined.
Fixpoint pure_instruction_with_tail_at_path path region{struct region}:=match path,region with
 |0::[],RegionDo instruction following=>Some(instruction,following)
 |0::rest,RegionDo(ForInstruction _ _ _ _ _ _ _ _ body)_=>pure_instruction_with_tail_at_path rest body
 |0::0::rest,RegionDo(IfInstruction _ _ _ yes no)_=>pure_instruction_with_tail_at_path rest yes
 |0::1::rest,RegionDo(IfInstruction _ _ _ yes no)_=>pure_instruction_with_tail_at_path rest no
 |S position::rest,RegionDo _ following=>pure_instruction_with_tail_at_path(position::rest)following
 |_,_=>None end.

Definition pure_instruction_at_path path region:=option_map fst(pure_instruction_with_tail_at_path path region).
