(** Exact half-product FMA uses equations from the executed local prefix. *)
From Stdlib Require Import Lists.List Bool.Bool.
From Kcert.Spec.ir Require Import Scalar StructuredIR RuntimeStructured FloatingOps FloatingCompute ExecutionOutcome.
From Kcert.Spec.machine Require Import LaunchContext ByteMemory ThreadStep.
From Kcert.Analyses Require Import execution.StructuredEquality rewrite.PureRewriteSyntax rewrite.RewriteFactFlow base.FloatingDefinitionFacts halfdot.HalfDotForm halfdot.HalfDotExecution halfdot.HalfDotFmaExecution.
Import ListNotations.
Definition half_fma_source tail:=FloatingInstruction(half_dot_next tail)
 (FloatBinary Binary32 NearestEven ComputeAdd)(half_dot_add_operands tail).
Definition selected_half_fma_match tail selected_tail instruction following:=
 if structured_region_eq_dec following selected_tail then
 if structured_instruction_eq_dec instruction(half_fma_source tail)then true else false else false.
Lemma selected_half_fma_matches:forall tail selected_tail instruction following,
 selected_half_fma_match tail selected_tail instruction following=true->instruction=half_fma_source tail.
Proof.
 intros;unfold selected_half_fma_match in H;destruct(structured_region_eq_dec following selected_tail);[|discriminate].
 destruct(structured_instruction_eq_dec instruction(half_fma_source tail));[assumption|discriminate].
Qed.
Definition selected_half_fma_map tail selected_tail:pure_rewrite_map:=
 {|pure_scalar_rule:=fun _ _ operation operands=>(operation,operands);
 pure_float_rule:=fun following id operation operands=>
 if selected_half_fma_match tail selected_tail(FloatingInstruction id operation operands)following
 then(FloatFMA Binary32 NearestEven,half_dot_multiply_operands tail++[half_dot_carry tail])else(operation,operands)|}.
Definition selected_half_fma_check tail selected_tail facts instruction following:=
 if selected_half_fma_match tail selected_tail instruction following then
 half_dot_tail_check tail&&forallb(fun fact=>floating_definition_knownb fact facts)(half_dot_fma_common tail)else true.
Theorem half_fma_fact_equal:forall iw tail facts env cfg context memory,
 half_dot_tail_check tail=true->half_dot_fma_operation_law iw->
 forallb(fun fact=>floating_definition_knownb fact facts)(half_dot_fma_common tail)=true->
 floating_definitions_models iw facts env->
 eval_instruction_in_context iw cfg context 0 no_nested_runner(half_dot_fma_last tail)env memory=
 eval_instruction_in_context iw cfg context 0 no_nested_runner(half_fma_source tail)env memory.
Proof.
 intros iw tail facts env cfg context memory Checked Law Known Models.
 assert(Definitions:forall instruction,In instruction(half_dot_fma_common tail)->floating_definition_models iw instruction env).
 { intros instruction Member;eapply floating_definition_known;[|exact Models];eapply forallb_forall in Known;[exact Known|exact Member]. }
 pose proof(Definitions(FloatingInstruction(half_dot_left_extended tail)FloatExtend[half_dot_left tail])ltac:(unfold half_dot_fma_common;cbn;auto))as Left.
 pose proof(Definitions(FloatingInstruction(half_dot_right_extended tail)FloatExtend[half_dot_right tail])ltac:(unfold half_dot_fma_common;cbn;auto))as Right.
 pose proof(Definitions(FloatingInstruction(half_dot_product tail)(FloatBinary Binary32 NearestEven ComputeMultiply)(half_dot_multiply_operands tail))ltac:(unfold half_dot_fma_common;cbn;auto))as Product.
 destruct Left as[left_args[left[LeftLookup[ExtendLeft LeftBound]]]].
 destruct Right as[right_args[right[RightLookup[ExtendRight RightBound]]]].
 destruct Product as[multiply_args[product[ProductLookup[Multiply ProductBound]]]].
 destruct(lookup_one_binding _ _ _ LeftLookup)as[lhs[Lhs ArgsLeft]];subst left_args.
 destruct(lookup_one_binding _ _ _ RightLookup)as[rhs[Rhs ArgsRight]];subst right_args.
 assert(Pair:half_dot_binding_pair(half_dot_multiply_operands tail)(half_dot_left_extended tail)(half_dot_right_extended tail)left right multiply_args).
 { eapply checked_pair_bindings;[|exact LeftBound|exact RightBound|exact ProductLookup].
   unfold half_dot_tail_check in Checked;repeat rewrite andb_true_iff in Checked;tauto. }
 symmetry;exact(half_dot_fma_last_equal iw tail lhs rhs left right product multiply_args env cfg context 0 no_nested_runner memory Checked Law ExtendLeft ExtendRight Pair Multiply LeftBound RightBound ProductBound).
Qed.
Theorem selected_half_fma_sound:forall iw tail selected_tail,
 half_dot_fma_operation_law iw->forall facts instruction following cfg context env memory,
 selected_half_fma_check tail selected_tail facts instruction following=true->
 floating_definitions_models iw facts env->primitive_instruction instruction=true->
 eval_instruction_in_context iw cfg context 0 no_nested_runner
 (pure_instruction(selected_half_fma_map tail selected_tail)following instruction)env memory=
 eval_instruction_in_context iw cfg context 0 no_nested_runner instruction env memory.
Proof.
 intros iw tail selected_tail Law facts instruction following cfg context env memory Checked Models Primitive.
 destruct instruction;cbn[primitive_instruction]in Primitive;try discriminate;try reflexivity.
 cbn[pure_instruction selected_half_fma_map pure_float_rule].
 destruct(selected_half_fma_match tail selected_tail(FloatingInstruction result operation operands)following)eqn:Match;[|reflexivity].
 unfold selected_half_fma_check in Checked;rewrite Match in Checked;apply andb_true_iff in Checked as[Tail Known].
 apply selected_half_fma_matches in Match;unfold half_fma_source in Match;injection Match as Id Operation Operands;subst.
 apply(half_fma_fact_equal iw tail facts env cfg context memory Tail Law Known Models).
Qed.
Definition selected_half_fma_system iw tail selected_tail law:=
 floating_definition_fact_system(selected_half_fma_map tail selected_tail)iw
 (selected_half_fma_check tail selected_tail)(selected_half_fma_sound iw tail selected_tail law).
Definition selected_half_fma_flow_check tail selected_tail(laws:forall iw,half_dot_fma_operation_law iw)body:=
 rewrite_flow_check(selected_half_fma_system Index64 tail selected_tail(laws Index64))[]body.
Theorem selected_half_fma_flow_sound:forall tail selected_tail laws body iw,
 selected_half_fma_flow_check tail selected_tail laws body=true->
 rewrite_flow_check(selected_half_fma_system iw tail selected_tail(laws iw))[]body=true.
Proof. intros;exact H. Qed.
Fixpoint find_half_extension selected facts:=match facts with
 |FloatingInstruction id FloatExtend[input]::following=>if Nat.eqb selected id then Some input else find_half_extension selected following
 |_::following=>find_half_extension selected following|[]=>None end.
Fixpoint find_half_product carry product next add_operands facts:=match facts with
 |FloatingInstruction id(FloatBinary Binary32 NearestEven ComputeMultiply)[lhs;rhs]::following=>
 if Nat.eqb product id then match find_half_extension lhs facts,find_half_extension rhs facts with
 |Some left_input,Some right_input=>Some{|half_dot_carry:=carry;half_dot_left:=left_input;half_dot_right:=right_input;
 half_dot_left_extended:=lhs;half_dot_right_extended:=rhs;half_dot_product:=product;half_dot_next:=next;
 half_dot_multiply_operands:=[lhs;rhs];half_dot_add_operands:=add_operands|}|_,_=>None end
 else find_half_product carry product next add_operands following
 |_::following=>find_half_product carry product next add_operands following|[]=>None end.
Definition describe_contextual_half_fma facts instruction:=match instruction with
 |FloatingInstruction next(FloatBinary Binary32 NearestEven ComputeAdd)[lhs;rhs]=>
 match find_half_product lhs rhs next[lhs;rhs]facts with Some tail=>Some tail
 |None=>find_half_product rhs lhs next[lhs;rhs]facts end
 |_=>None end.
Fixpoint find_contextual_half_fma facts position body:=match body with
 |RegionDo instruction following=>match describe_contextual_half_fma facts instruction with
 |Some tail=>Some(tail,following,position)
 |None=>find_contextual_half_fma(floating_definitions_update facts instruction)(S position)following end
 |_=>None end.
