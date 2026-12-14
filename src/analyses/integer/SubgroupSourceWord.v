(** Executable source-body checks derive iteration summaries. The caller
    supplies no contribution function or arithmetic-correctness assertion. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar StaticTypes NormalizedPrimitive NormalizedVector NormalizedTernaryDot
 RuntimeBinding RuntimeStructured StructuredIR ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref LaunchContext.
From Kcert.Analyses Require Import execution.StructuredEquality halfdot.HalfDotForm
 integer.SourceI32Fold integer.SourceI32Form integer.SourceI32Load integer.SourceTernaryFold integer.SourceTernaryIteration
 integer.SubgroupSourceExecution integer.SubgroupSourceOutput integer.SubgroupIterationObservers.
Import ListNotations.
Fixpoint subgroup_source_last_load instructions:option(list structured_instruction*nat*nat*list nat):=match instructions with
 |instruction::following=>match following with
  |[]=>match instruction with LoadInstruction result view indices=>Some([],result,view,indices)|_=>None end
  |_::_=>match subgroup_source_last_load following with
   |Some(prefix,result,view,indices)=>Some(instruction::prefix,result,view,indices)|None=>None end end
 |_=>None end.
Lemma subgroup_source_last_load_checked:forall instructions prefix result view indices,
 subgroup_source_last_load instructions=Some(prefix,result,view,indices) ->
 instructions=prefix++[LoadInstruction result view indices].
Proof.
 induction instructions as[|instruction following IH];intros prefix result view indices Checked;[discriminate|].
 destruct following as[|next following].
 - destruct instruction;cbn[subgroup_source_last_load]in Checked;try discriminate;injection Checked as <- <- <- <-;reflexivity.
 - change(match subgroup_source_last_load(next::following)with
   |Some(before,id,input,args)=>Some(instruction::before,id,input,args)|None=>None end=Some(prefix,result,view,indices))in Checked.
   destruct(subgroup_source_last_load(next::following))as[[[[before id]input]args]|]eqn:Last;[|discriminate].
   injection Checked as <- <- <- <-;cbn;f_equal;eapply IH;reflexivity.
Qed.
Record subgroup_source_load_plan:={subgroup_load_form:source_i32_form;subgroup_load_before:list structured_instruction;
 subgroup_load_view:nat;subgroup_load_indices:list nat}.
Definition subgroup_check_source_load syntax:=match describe_source_i32_form(source_carry syntax)(source_word_region syntax)with
 |Some form=>match subgroup_source_last_load(source_i32_prefix form)with
  |Some(prefix,result,view,indices)=>if Nat.eqb result(source_i32_term form)then Some{|
    subgroup_load_form:=form;subgroup_load_before:=prefix;subgroup_load_view:=view;subgroup_load_indices:=indices|}else None
  |None=>None end
 |None=>None end.
Theorem subgroup_source_load_checked:forall syntax plan,
 subgroup_check_source_load syntax=Some plan ->
 source_word_region syntax=source_i32_form_region(subgroup_load_form plan) /\
 source_i32_formb(subgroup_load_form plan)=true /\source_i32_carry(subgroup_load_form plan)=source_carry syntax /\
 source_i32_prefix(subgroup_load_form plan)=subgroup_load_before plan++
  [LoadInstruction(source_i32_term(subgroup_load_form plan))(subgroup_load_view plan)(subgroup_load_indices plan)].
Proof.
 intros syntax plan Checked;unfold subgroup_check_source_load in Checked.
 destruct(describe_source_i32_form _ _)as[form|]eqn:Form;[|discriminate].
 destruct(subgroup_source_last_load _)as[[[[prefix result]view]indices]|]eqn:Load;[|discriminate].
 destruct(Nat.eqb result(source_i32_term form))eqn:Result;[|discriminate];injection Checked as <-.
 apply Nat.eqb_eq in Result;subst result;apply source_i32_form_checked in Form as[Body[Valid Carry]].
 cbn;repeat split;try assumption;eapply subgroup_source_last_load_checked;exact Load.
Qed.
Theorem subgroup_source_load_summary:forall syntax plan fuel cfg context parent count memory descriptor,
 subgroup_check_source_load syntax=Some plan ->parent(subgroup_load_view plan)=Some(MemrefBinding descriptor) ->
 view_element descriptor=Store32 ->
 source_i32_iteration_summary count(subgroup_source_fold_body syntax fuel cfg context parent)
  (source_i32_observed_value(subgroup_load_form plan)(List.length(source_i32_prefix(subgroup_load_form plan)))
   cfg context parent(source_induction syntax)memory)memory.
Proof.
 intros syntax plan fuel cfg context parent count memory descriptor Checked View Width.
 destruct(subgroup_source_load_checked _ _ Checked)as[Body[Valid[Carry Prefix]]].
 unfold subgroup_source_fold_body;rewrite Body,<-Carry.
 change(source_i32_iteration_summary count
  (source_i32_loop_body(subgroup_load_form plan)fuel cfg context parent(source_induction syntax))
  (source_i32_observed_value(subgroup_load_form plan)(List.length(source_i32_prefix(subgroup_load_form plan)))
   cfg context parent(source_induction syntax)memory)memory).
 eapply subgroup_i32_load_minimal_summary;[exact Valid|exact Prefix|exact View|exact Width].
Qed.

Record subgroup_source_dot_plan:={subgroup_dot_inputs:ternary_dot_inputs;subgroup_dot_lanes:list ternary_dot_lane;
 subgroup_dot_instructions:list structured_instruction;subgroup_dot_decoded:type_environment}.
Definition subgroup_dot_word_prefix syntax plan wordbase wordindex weights columns:=
 source_ternary_prefix(subgroup_dot_inputs plan)(source_induction syntax)wordbase wordindex weights columns.
Definition subgroup_dot_word_region syntax dot plan wordbase wordindex weights columns:=fold_right RegionDo
 (source_dot_region dot(subgroup_dot_instructions plan)(subgroup_dot_inputs plan)(subgroup_dot_lanes plan))
 (subgroup_dot_word_prefix syntax plan wordbase wordindex weights columns).
Definition subgroup_check_source_dot syntax dot types wordbase wordindex weights columns:=
 match decode_ternary_dot dot,decode_normalized_primitive_sequence Index64 types(ternary_dot_body dot)with
 |Some(inputs,lanes),Some(instructions,decoded)=>
  let plan:={|subgroup_dot_inputs:=inputs;subgroup_dot_lanes:=lanes;
   subgroup_dot_instructions:=instructions;subgroup_dot_decoded:=decoded|}in
  if structured_region_equalb(source_word_region syntax)(subgroup_dot_word_region syntax dot plan wordbase wordindex weights columns)&&
   Nat.eqb(source_carry syntax)(dot_accumulator inputs)&&
   forallb(half_dot_prefix_instructionb(dot_accumulator inputs))(subgroup_dot_word_prefix syntax plan wordbase wordindex weights columns)&&
   negb(Nat.eqb(dot_word inputs)(dot_accumulator inputs))&&negb(Nat.eqb(dot_index inputs)(dot_accumulator inputs))
  then Some plan else None
 |_,_=>None end.
Theorem subgroup_source_dot_checked:forall syntax dot types wordbase wordindex weights columns plan,
 subgroup_check_source_dot syntax dot types wordbase wordindex weights columns=Some plan ->
 decode_ternary_dot dot=Some(subgroup_dot_inputs plan,subgroup_dot_lanes plan) /\
 decode_normalized_primitive_sequence Index64 types(ternary_dot_body dot)=
  Some(subgroup_dot_instructions plan,subgroup_dot_decoded plan) /\
 source_word_region syntax=subgroup_dot_word_region syntax dot plan wordbase wordindex weights columns /\
 source_carry syntax=dot_accumulator(subgroup_dot_inputs plan) /\
 forallb(half_dot_prefix_instructionb(dot_accumulator(subgroup_dot_inputs plan)))
  (subgroup_dot_word_prefix syntax plan wordbase wordindex weights columns)=true /\
 dot_word(subgroup_dot_inputs plan)<>dot_accumulator(subgroup_dot_inputs plan) /\
 dot_index(subgroup_dot_inputs plan)<>dot_accumulator(subgroup_dot_inputs plan).
Proof.
 intros syntax dot types wordbase wordindex weights columns plan Checked;unfold subgroup_check_source_dot in Checked.
 destruct(decode_ternary_dot dot)as[[inputs lanes]|]eqn:Dot;[|discriminate].
 destruct(decode_normalized_primitive_sequence _ _ _)as[[instructions decoded]|]eqn:Decode;[|discriminate].
 destruct(_&&_)eqn:Valid;[|discriminate];injection Checked as <-.
 repeat rewrite Bool.andb_true_iff in Valid;destruct Valid as[[[[Body Carry]Prefix]Word]Index].
 apply structured_region_equalb_spec in Body;apply Nat.eqb_eq in Carry;
 apply Bool.negb_true_iff,Nat.eqb_neq in Word;apply Bool.negb_true_iff,Nat.eqb_neq in Index.
 cbn;repeat split;assumption.
Qed.
Theorem subgroup_source_dot_summary:forall syntax dot types wordbase wordindex weights columns plan fuel cfg context parent count memory activation wordview,
 subgroup_check_source_dot syntax dot types wordbase wordindex weights columns=Some plan ->
 parent(dot_view(subgroup_dot_inputs plan))=Some(MemrefBinding activation) ->view_element activation=Store8 ->
 parent weights=Some(MemrefBinding wordview) ->view_element wordview=Store32 ->
 parent columns=Some(ScalarBinding(Bits Index 16)) ->
 parent(dot_mask(subgroup_dot_inputs plan))=Some(source_i32_binding 3) ->
 parent(dot_bias(subgroup_dot_inputs plan))=Some(source_i32_binding 2) ->
 (16*Z.of_nat count<=9223372036854775808)%Z ->
 source_i32_iteration_summary count(subgroup_source_fold_body syntax fuel cfg context parent)
  (source_ternary_term(subgroup_dot_inputs plan)(subgroup_dot_word_prefix syntax plan wordbase wordindex weights columns)
   (List.length(subgroup_dot_word_prefix syntax plan wordbase wordindex weights columns))cfg context parent(source_induction syntax)activation memory)memory.
Proof.
 intros syntax dot types wordbase wordindex weights columns plan fuel cfg context parent count memory activation wordview
 Checked Activation ActivationWidth Weights WordWidth Columns Mask Bias Bounds.
 destruct(subgroup_source_dot_checked _ _ _ _ _ _ _ _ Checked)as[Dot[Decode[Body[Carry[Prefix[Word Index]]]]]].
 unfold subgroup_source_fold_body;rewrite Body,Carry.
 change(source_i32_iteration_summary count
  (source_ternary_loop_body dot(subgroup_dot_inputs plan)(subgroup_dot_lanes plan)(subgroup_dot_instructions plan)
   (subgroup_dot_word_prefix syntax plan wordbase wordindex weights columns)fuel cfg context parent(source_induction syntax))
  (source_ternary_term(subgroup_dot_inputs plan)(subgroup_dot_word_prefix syntax plan wordbase wordindex weights columns)
   (List.length(subgroup_dot_word_prefix syntax plan wordbase wordindex weights columns))cfg context parent(source_induction syntax)activation memory)memory).
 eapply subgroup_ternary_minimal_summary;[exact Dot|exact Decode|exact Prefix|exact Word|exact Index|
 exact Activation|exact ActivationWidth|exact Weights|exact WordWidth|exact Columns|exact Mask|exact Bias|exact Bounds].
Qed.
