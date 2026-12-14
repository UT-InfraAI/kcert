(** Build a scope-combination plan from finite current-source syntax checks. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding StructuredIR.
From Kcert.Analyses Require Import rewrite.BodyCorrespondence base.BoundedEnvironment execution.StructuredBodyCorrespondence execution.StructuredEquality execution.RuntimeResultReadFrames vector.VectorScalarRenaming execution.ScopedRegionApplication execution.ScopedPairedRegion rewrite.ScalarReplayFacts readonly.ReadonlyScopeChecks memory.RenamedReadonlyChains.
Import ListNotations.
Record readonly_scope_member:={
 rsm_arguments:list nat;rsm_input_types:list runtime_type;rsm_operands:list nat;
 rsm_results:list nat;rsm_types:list runtime_type;rsm_instructions:list structured_instruction;
 rsm_outputs:list nat;rsm_fallback:list nat
}.
Definition readonly_scope_instruction condition member:=scoped_region_application condition
 (rsm_arguments member)(rsm_input_types member)(rsm_operands member)(rsm_results member)(rsm_types member)
 (fold_right RegionDo(RegionEnd YieldExit(rsm_outputs member))(rsm_instructions member))(rsm_fallback member).
Fixpoint readonly_scope_decode_chain body:option(list structured_instruction*list nat):=match body with
 |RegionEnd YieldExit outputs=>Some([],outputs)
 |RegionDo instruction following=>match readonly_scope_decode_chain following with
 |Some(instructions,outputs)=>Some(instruction::instructions,outputs)|None=>None end
 |_=>None end.
Definition decode_readonly_scope_member instruction:=match instruction with
 |IfInstruction condition results types
 (RegionDo(IfInstruction _ arguments input_types(RegionEnd YieldExit operands)_)following)
 (RegionEnd YieldExit fallback)=>match readonly_scope_decode_chain following with
 |Some(instructions,outputs)=>let member:={|rsm_arguments:=arguments;rsm_input_types:=input_types;rsm_operands:=operands;
 rsm_results:=results;rsm_types:=types;rsm_instructions:=instructions;rsm_outputs:=outputs;rsm_fallback:=fallback|}in
 if structured_instruction_eq_dec instruction(readonly_scope_instruction condition member)then Some(condition,member)else None
 |None=>None end|_=>None end.
Definition readonly_scope_pair_source condition first second:=scoped_paired_region condition
 (rsm_arguments first)(rsm_input_types first)(rsm_operands first)(rsm_results first)(rsm_types first)
 (fold_right RegionDo(RegionEnd YieldExit(rsm_outputs first))(rsm_instructions first))(rsm_fallback first)
 (rsm_arguments second)(rsm_input_types second)(rsm_operands second)(rsm_results second)(rsm_types second)
 (fold_right RegionDo(RegionEnd YieldExit(rsm_outputs second))(rsm_instructions second))(rsm_fallback second).
Definition readonly_scope_local_ids member:=rsm_arguments member++runtime_prefix_result_ids(rsm_instructions member).
Definition readonly_scope_member_ids member:=rsm_arguments member++rsm_outputs member++
 flat_map(fun instruction=>match elementwise_instruction_ids instruction with Some ids=>ids|None=>[]end)(rsm_instructions member).
Definition readonly_scope_pair_bound first second:=S(fold_right Nat.max 0(readonly_scope_member_ids first++readonly_scope_member_ids second)).
Section Plan.
Variable fresh:nat.
Variable source:structured_region.
Record checked_readonly_scope_pair:={
 rsp_condition:nat;rsp_first:readonly_scope_member;rsp_second:readonly_scope_member;
 rsp_exact:source=readonly_scope_pair_source rsp_condition rsp_first rsp_second;
 rsp_bound_fresh:(readonly_scope_pair_bound rsp_first rsp_second<=fresh)%nat;
 rsp_left_arguments:identities_below(readonly_scope_pair_bound rsp_first rsp_second)(rsm_arguments rsp_first);
 rsp_right_arguments:identities_below(readonly_scope_pair_bound rsp_first rsp_second)(rsm_arguments rsp_second);
 rsp_left_outputs:identities_below(readonly_scope_pair_bound rsp_first rsp_second)(rsm_outputs rsp_first);
 rsp_right_outputs:identities_below(readonly_scope_pair_bound rsp_first rsp_second)(rsm_outputs rsp_second);
 rsp_left_results:Forall(fun id=>(readonly_scope_pair_bound rsp_first rsp_second<=id)%nat)(rsm_results rsp_first);
 rsp_right_operands:forall id,In id(rsm_operands rsp_second)->~In id(rsm_results rsp_first);
 rsp_right_body:bounded_structured_regionb(readonly_scope_pair_bound rsp_first rsp_second)
 (fold_right RegionDo(RegionEnd YieldExit(rsm_outputs rsp_second))(rsm_instructions rsp_second))=true;
 rsp_left_mapped:list structured_instruction;rsp_right_mapped:list structured_instruction;
 rsp_left_checked:Forall2(checked_renamed_readonly_instruction(readonly_scope_pair_bound rsp_first rsp_second)
 (vector_lane_rename(readonly_scope_pair_bound rsp_first rsp_second)fresh 0(readonly_scope_local_ids rsp_first))
 (vector_lane_rename(readonly_scope_pair_bound rsp_first rsp_second)fresh 1(readonly_scope_local_ids rsp_second)))
 (rsm_instructions rsp_first)rsp_left_mapped;
 rsp_right_checked:Forall2(checked_renamed_readonly_instruction(readonly_scope_pair_bound rsp_first rsp_second)
 (vector_lane_rename(readonly_scope_pair_bound rsp_first rsp_second)fresh 1(readonly_scope_local_ids rsp_second))
 (vector_lane_rename(readonly_scope_pair_bound rsp_first rsp_second)fresh 0(readonly_scope_local_ids rsp_first)))
 (rsm_instructions rsp_second)rsp_right_mapped
}.
Definition certify_readonly_scope_pair:option checked_readonly_scope_pair.
Proof.
 destruct source as[exit outputs|first following]eqn:Shape;[exact None|].
 destruct following as[exit outputs|second following];[exact None|].
 destruct following as[exit outputs|third rest];[|exact None].
 destruct exit;[|exact None].
 destruct(decode_readonly_scope_member first)as[[condition left]|];[|exact None].
 destruct(decode_readonly_scope_member second)as[[other right]|];[|exact None].
 destruct(Nat.eq_dec condition other);[subst other|exact None].
 set(bound:=readonly_scope_pair_bound left right).
 destruct(structured_region_eq_dec(RegionDo first(RegionDo second(RegionEnd YieldExit outputs)))
 (readonly_scope_pair_source condition left right))as[Exact|];[|exact None].
 destruct(Nat.leb bound fresh)eqn:Fresh;[|exact None].
 destruct(bounded_identitiesb bound(rsm_arguments left))eqn:LeftArgs;[|exact None].
 destruct(bounded_identitiesb bound(rsm_arguments right))eqn:RightArgs;[|exact None].
 destruct(bounded_identitiesb bound(rsm_outputs left))eqn:LeftOutputs;[|exact None].
 destruct(bounded_identitiesb bound(rsm_outputs right))eqn:RightOutputs;[|exact None].
 destruct(forallb(fun id=>Nat.leb bound id)(rsm_results left))eqn:Results;[|exact None].
 destruct(result_ids_disjointb(rsm_operands right)(rsm_results left))eqn:Separate;[|exact None].
 destruct(bounded_structured_regionb bound(fold_right RegionDo(RegionEnd YieldExit(rsm_outputs right))(rsm_instructions right)))eqn:Body;[|exact None].
 destruct(certify_renamed_readonly_chain bound(vector_lane_rename bound fresh 0(readonly_scope_local_ids left))
 (vector_lane_rename bound fresh 1(readonly_scope_local_ids right))(rsm_instructions left))as[[mapped_left LeftChecked]|];[|exact None].
 destruct(certify_renamed_readonly_chain bound(vector_lane_rename bound fresh 1(readonly_scope_local_ids right))
 (vector_lane_rename bound fresh 0(readonly_scope_local_ids left))(rsm_instructions right))as[[mapped_right RightChecked]|];[|exact None].
 refine(Some{|rsp_condition:=condition;rsp_first:=left;rsp_second:=right;rsp_exact:=_;rsp_bound_fresh:=_;
 rsp_left_arguments:=_;rsp_right_arguments:=_;rsp_left_outputs:=_;rsp_right_outputs:=_;rsp_left_results:=_;
 rsp_right_operands:=_;rsp_right_body:=Body;rsp_left_mapped:=mapped_left;rsp_right_mapped:=mapped_right;
 rsp_left_checked:=LeftChecked;rsp_right_checked:=RightChecked|}).
 - rewrite Shape;exact Exact.
 - apply Nat.leb_le;exact Fresh.
 - apply bounded_identitiesb_sound;exact LeftArgs.
 - apply bounded_identitiesb_sound;exact RightArgs.
 - apply bounded_identitiesb_sound;exact LeftOutputs.
 - apply bounded_identitiesb_sound;exact RightOutputs.
 - apply Forall_forall;intros id Member;apply forallb_forall with(x:=id)in Results;[apply Nat.leb_le;exact Results|exact Member].
 - apply result_ids_disjointb_sound;exact Separate.
Defined.
End Plan.
