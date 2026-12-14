(** Static typed loads bind the exact published partial sequence used by a tree. *)
From Stdlib Require Import Lists.List ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics RuntimeBinding RuntimeMemory RuntimeStructured StructuredIR ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext Memref.
From Kcert.Analyses Require Import prefix.PrefixExecution execution.StructuredBindingFrame.
From Kcert.Domains.halfdot Require Import ReductionTreeProgram.
From Kcert.Analyses Require Import execution.IterationFootprints.
Import ListNotations.
Open Scope Z_scope.
Record partial_read_code := {
 partial_read_instructions:list structured_instruction;
 partial_read_ids:list nat;
 partial_read_next:nat
}.
Definition partial_index_constant result index := ScalarInstruction result
 {|scalar_instruction:=Constant index;scalar_operands:=[];scalar_result:=Index;scalar_properties:=[]|}[].
Fixpoint compile_partial_reads view fresh index count : partial_read_code := match count with
 |O=>{|partial_read_instructions:=[];partial_read_ids:=[];partial_read_next:=fresh|}
 |S rest=>let following:=compile_partial_reads view (S(S fresh))(index+1)rest in
 {|partial_read_instructions:=partial_index_constant fresh index::LoadInstruction(S fresh)view[fresh]::partial_read_instructions following;
 partial_read_ids:=S fresh::partial_read_ids following;partial_read_next:=partial_read_next following|} end.
Lemma scalar_instruction_known_result:forall iw cfg context fuel run result operation operands env memory local final args value,
 check_execution_context iw context=Returned tt->lookup_scalars env operands=Returned args->eval_scalar iw operation args=Returned value->
 eval_instruction_in_context iw cfg context fuel run(ScalarInstruction result operation operands)env memory=Returned(local,final)->
 local result=Some(ScalarBinding value)/\final=memory.
Proof.
 intros iw cfg context fuel run result operation operands env memory local final args value Context Lookup Evaluated Run.
 unfold eval_instruction_in_context in Run;rewrite Context in Run;cbn[bind_execution]in Run;rewrite Lookup in Run;cbn[bind_execution]in Run.
 rewrite Evaluated in Run;cbn[bind_execution]in Run.
 destruct(bind_fresh env result(ScalarBinding value))as[after|reason| |reason|reason]eqn:Bind;cbn[bind_execution]in Run;try discriminate.
 injection Run as SameLocal SameMemory;subst;split;[eapply bind_fresh_lookup;exact Bind|reflexivity].
Qed.
Lemma load_instruction_known_result:forall iw cfg context fuel run result view_id index_id view index value env memory local final,
 check_execution_context iw context=Returned tt->env view_id=Some(FloatingMemrefBinding Binary32 view)->
 env index_id=Some(ScalarBinding index)->
 eval_runtime_memref_load iw cfg(execution_access_context context)memory(FloatingMemrefBinding Binary32 view)[index]=Returned value->
 eval_instruction_in_context iw cfg context fuel run(LoadInstruction result view_id[index_id])env memory=Returned(local,final)->
 local result=Some value/\final=memory.
Proof.
 intros iw cfg context fuel run result view_id index_id view index value env memory local final Context View Index Read Run.
 unfold eval_instruction_in_context in Run;rewrite Context in Run;cbn[bind_execution]in Run;unfold lookup_runtime_view in Run;rewrite View in Run;cbn[bind_execution lookup_scalars]in Run.
 rewrite Index in Run;cbn[bind_execution]in Run;rewrite Read in Run;cbn[bind_execution]in Run.
 destruct(bind_fresh env result value)as[after|reason| |reason|reason]eqn:Bind;cbn[bind_execution]in Run;try discriminate.
 injection Run as SameLocal SameMemory;subst;split;[eapply bind_fresh_lookup;exact Bind|reflexivity].
Qed.
Theorem compiled_partial_reads_actual_values:forall partials iw cfg context view_id view fresh index env memory fuel remaining after final,
 check_execution_context iw context=Returned tt->env view_id=Some(FloatingMemrefBinding Binary32 view)->
 (forall position value,nth_error partials position=Some value->
 eval_runtime_memref_load iw cfg(execution_access_context context)memory(FloatingMemrefBinding Binary32 view)
 [make_bits iw Index(index+Z.of_nat position)]=Returned value)->
 eval_instruction_prefix fuel iw cfg context(partial_read_instructions(compile_partial_reads view_id fresh index(length partials)))env memory=
 Returned(remaining,(after,final))->
 lookup_bindings after(partial_read_ids(compile_partial_reads view_id fresh index(length partials)))=Returned partials/\final=memory.
Proof.
 induction partials as[|value rest IH];intros iw cfg context view_id view fresh index env memory fuel remaining after final Context View Reads Run.
 - cbn[compile_partial_reads partial_read_instructions eval_instruction_prefix]in Run;injection Run as Fuel Env Memory;subst;split;reflexivity.
 - cbn[length compile_partial_reads partial_read_instructions]in Run.
   change(eval_instruction_prefix fuel iw cfg context
   ([partial_index_constant fresh index;LoadInstruction(S fresh)view_id[fresh]]++
   partial_read_instructions(compile_partial_reads view_id(S(S fresh))(index+1)(length rest)))env memory=Returned(remaining,(after,final)))in Run.
   destruct(instruction_prefix_append_result _ _ _ _ _ _ _ _ _ _ _ Run)as[head_fuel[head_env[head_memory[Header Tail]]]].
   change(eval_instruction_prefix fuel iw cfg context
   ([partial_index_constant fresh index]++[LoadInstruction(S fresh)view_id[fresh]])env memory=Returned(head_fuel,(head_env,head_memory)))in Header.
   destruct(instruction_prefix_append_result _ _ _ _ _ _ _ _ _ _ _ Header)as[index_fuel[index_env[index_memory[ConstantRun Loaded]]]].
   pose proof(single_instruction_prefix_result _ _ _ _ _ _ _ _ _ _ Context ConstantRun)as ConstantStep.
   assert(Evaluated:eval_scalar iw {|scalar_instruction:=Constant index;scalar_operands:=[];scalar_result:=Index;scalar_properties:=[]|}[]=Returned(make_bits iw Index index)).
   { unfold eval_scalar.
     destruct(validate_scalar_operation iw {|scalar_instruction:=Constant index;scalar_operands:=[];scalar_result:=Index;scalar_properties:=[]|})eqn:Validation;[reflexivity|].
     unfold partial_index_constant,eval_instruction_in_context in ConstantStep;rewrite Context in ConstantStep;
     cbn[bind_execution lookup_scalars]in ConstantStep;unfold eval_scalar in ConstantStep;
     rewrite Validation in ConstantStep;discriminate. }
   destruct(scalar_instruction_known_result iw cfg context index_fuel(eval_region_in_context index_fuel iw cfg context)
    fresh {|scalar_instruction:=Constant index;scalar_operands:=[];scalar_result:=Index;scalar_properties:=[]|}[]
    env memory index_env index_memory[](make_bits iw Index index) Context ltac:(reflexivity)Evaluated ConstantStep)as[IndexBinding Memory];subst index_memory.
   assert(ViewIndex:index_env view_id=Some(FloatingMemrefBinding Binary32 view)).
   { eapply instruction_prefix_preserves_existing;[exact ConstantRun|exact View]. }
   assert(Read:eval_runtime_memref_load iw cfg(execution_access_context context)memory(FloatingMemrefBinding Binary32 view)[make_bits iw Index index]=Returned value).
   { specialize(Reads 0%nat value ltac:(reflexivity));cbn[Z.of_nat]in Reads;rewrite Z.add_0_r in Reads;exact Reads. }
   pose proof(single_instruction_prefix_result _ _ _ _ _ _ _ _ _ _ Context Loaded)as LoadStep.
   destruct(load_instruction_known_result iw cfg context head_fuel(eval_region_in_context head_fuel iw cfg context)
    (S fresh)view_id fresh view(make_bits iw Index index)value index_env memory head_env head_memory Context ViewIndex IndexBinding Read LoadStep)as[Binding Memory];subst head_memory.
   assert(ViewHead:head_env view_id=Some(FloatingMemrefBinding Binary32 view)).
   { eapply instruction_prefix_preserves_existing;[exact Header|exact View]. }
   assert(Following:forall position item,nth_error rest position=Some item->
   eval_runtime_memref_load iw cfg(execution_access_context context)memory(FloatingMemrefBinding Binary32 view)
   [make_bits iw Index(index+1+Z.of_nat position)]=Returned item).
   { intros position item Known;specialize(Reads(S position)item Known);rewrite Nat2Z.inj_succ in Reads;
     replace(index+Z.succ(Z.of_nat position))with(index+1+Z.of_nat position)in Reads by lia;exact Reads. }
   destruct(IH iw cfg context view_id view(S(S fresh))(index+1)head_env memory head_fuel remaining after final Context ViewHead Following Tail)as[Lookup Memory].
   split;[|exact Memory].
   cbn[length compile_partial_reads partial_read_ids lookup_bindings].
   assert(Held:after(S fresh)=Some value).
   { eapply instruction_prefix_preserves_existing;[exact Tail|exact Binding]. }
   rewrite Held,Lookup;reflexivity.
Qed.
