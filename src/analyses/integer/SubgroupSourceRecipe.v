(** A source execution certificate starts from the actual decoded body.
    Parsing only proposes identities; reconstruction checks every instruction. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ScalarOps StructuredIR RuntimeStructured NormalizedDeclarations NormalizedStructured ExecutionOutcome.
From Kcert.Spec.machine Require Import LaunchContext.
From Kcert.Analyses Require Import execution.StructuredEquality prefix.PurePrefix
 integer.SubgroupSourceExecution integer.SubgroupSourceKernel integer.SubgroupSourceWrites integer.I32SubgroupEpilogue integer.SubgroupEmptyProperties vector.Fp16LoadRunExecution.
Import ListNotations.
Fixpoint subgroup_source_take_scalars body:=match body with
 |RegionDo(ScalarInstruction id operation operands)following=>
  let '(prefix,tail):=subgroup_source_take_scalars following in
  (ScalarInstruction id operation operands::prefix,tail)
 |_ =>([],body)end.
Definition subgroup_source_parse_epilogue body:option subgroup_epilogue_ids:=match body with
 |RegionDo(LoadInstruction scale0 scales[zero])
  (RegionDo(LoadInstruction scale1 _ [one])
   (RegionDo(FloatingInstruction converted _ [sum])
    (RegionDo(FloatingInstruction product0 _ _)
     (RegionDo(FloatingInstruction product1 _ _)
      (RegionDo(ScalarInstruction outputindex _ [outputbase;column])
       (RegionDo(StoreInstruction output _ _)(RegionEnd YieldExit[])))))))=>
  Some{|epi_scales:=scales;epi_zero:=zero;epi_one:=one;epi_sum:=sum;epi_scale0:=scale0;epi_scale1:=scale1;
  epi_converted:=converted;epi_product0:=product0;epi_product1:=product1;
  epi_output_base:=outputbase;epi_column:=column;epi_output_index:=outputindex;epi_output:=output|}
 |_=>None end.
Definition subgroup_source_parse body:option subgroup_source_syntax:=
 let '(root,tail):=subgroup_source_take_scalars body in
 match tail with
 |RegionDo(ForInstruction zero groups one group[][][][]row)(RegionEnd ReturnExit[])=>
  let '(rowprefix,rowtail):=subgroup_source_take_scalars row in
  match rowtail with
  |RegionDo(ForInstruction _ columns _ column[][][][]columnbody)(RegionEnd YieldExit[])=>
   let '(columnprefix,columntail):=subgroup_source_take_scalars columnbody in
   match columntail with
   |RegionDo(ForInstruction _ count _ induction[carry][initial][sum]_wordtypes wordbody)epilogue=>
    match subgroup_source_parse_epilogue epilogue with
    |Some ids=>Some{|source_root_prefix:=root;source_row_prefix:=rowprefix;source_column_prefix:=columnprefix;
      source_zero:=zero;source_one:=one;source_groups:=groups;source_columns:=columns;source_count:=count;source_initial:=initial;
      source_group:=group;source_column:=column;source_induction:=induction;source_carry:=carry;source_sum:=sum;
      source_word_region:=wordbody;source_epilogue:=ids|}
    |None=>None end
   |_=>None end
  |_=>None end
 |_=>None end.
Definition subgroup_source_constantb instruction:=match instruction with
 |ScalarInstruction _ operation[]=>match scalar_instruction operation with Constant _=>true|_=>false end
 |_=>false end.
Definition subgroup_source_describe body:=match subgroup_source_parse body with
 |Some syntax=>if structured_region_equalb body(subgroup_source_kernel syntax)&&
  forallb subgroup_source_constantb(source_root_prefix syntax)&&
  forallb pure_prefix_instruction(source_row_prefix syntax)&&forallb pure_prefix_instruction(source_column_prefix syntax)
  then Some syntax else None
 |None=>None end.
Theorem subgroup_source_describe_checked:forall body syntax,
 subgroup_source_describe body=Some syntax ->
 body=subgroup_source_kernel syntax /\forallb subgroup_source_constantb(source_root_prefix syntax)=true /\
 forallb pure_prefix_instruction(source_row_prefix syntax)=true /\
 forallb pure_prefix_instruction(source_column_prefix syntax)=true.
Proof.
 intros body syntax Checked;unfold subgroup_source_describe in Checked.
 destruct(subgroup_source_parse body)as[found|];[|discriminate].
 destruct(_&&_)eqn:Valid;[|discriminate];injection Checked as <-.
 repeat rewrite Bool.andb_true_iff in Valid;destruct Valid as[[[Body Root]Row]Column].
 apply structured_region_equalb_spec in Body;auto.
Qed.
Theorem subgroup_source_constants_pure:forall prefix,
 forallb subgroup_source_constantb prefix=true ->forallb pure_prefix_instruction prefix=true.
Proof.
 intros prefix Checked;apply forallb_forall;intros instruction Member.
 rewrite forallb_forall in Checked;specialize(Checked instruction Member).
 destruct instruction;cbn[subgroup_source_constantb]in Checked;try discriminate;first[reflexivity|pure_prefix_floating].
Qed.
Theorem subgroup_source_constants_readonly:forall prefix,
 forallb subgroup_source_constantb prefix=true ->Forall readonly_instruction prefix.
Proof.
 intros prefix Checked;apply Forall_forall;intros instruction Member.
 rewrite forallb_forall in Checked;specialize(Checked instruction Member).
 destruct instruction;cbn[subgroup_source_constantb]in Checked;try discriminate;exact I.
Qed.
Definition subgroup_decode_source_function function:=match decode_normalized_function Index64 function with
 |Some decoded=>match subgroup_empty_region(decoded_body(decoded_function_region decoded))with
  |Some canonical=>match subgroup_source_describe canonical with
   |Some syntax=>Some(decoded,syntax)|None=>None end
  |None=>None end
 |None=>None end.
Theorem subgroup_source_function_checked:forall function decoded syntax,
 subgroup_decode_source_function function=Some(decoded,syntax) ->
 decode_normalized_function Index64 function=Some decoded /\
 subgroup_empty_region(decoded_body(decoded_function_region decoded))=Some(subgroup_source_kernel syntax) /\
 forallb subgroup_source_constantb(source_root_prefix syntax)=true /\
 forallb pure_prefix_instruction(source_row_prefix syntax)=true /\
 forallb pure_prefix_instruction(source_column_prefix syntax)=true.
Proof.
 intros function decoded syntax Checked;unfold subgroup_decode_source_function in Checked.
 destruct(decode_normalized_function Index64 function)as[actual|]eqn:Decode;[|discriminate].
 destruct(subgroup_empty_region _)as[canonical|]eqn:Canonical;[|discriminate].
 destruct(subgroup_source_describe canonical)as[found|]eqn:Described;[|discriminate].
 injection Checked as <- <-;apply subgroup_source_describe_checked in Described as[Shape[Root[Row Column]]].
 rewrite Shape in Canonical;repeat split;assumption.
Qed.
Theorem subgroup_source_function_execution:forall function decoded syntax,
 subgroup_decode_source_function function=Some(decoded,syntax) ->forall fuel cfg context expected types env memory,
 eval_region_in_context fuel Index64 cfg context expected types(decoded_body(decoded_function_region decoded))env memory=
 eval_region_in_context fuel Index64 cfg context expected types(subgroup_source_kernel syntax)env memory.
Proof.
 intros function decoded syntax Checked fuel cfg context expected types env memory.
 destruct(subgroup_source_function_checked _ _ _ Checked)as[Decode[Canonical Rest]].
 eapply subgroup_empty_region_execution;exact Canonical.
Qed.
Definition subgroup_source_has_constant prefix id ty value:=existsb(fun instruction=>
 if structured_instruction_eq_dec instruction(subgroup_source_constant id ty value)then true else false)prefix.
Lemma subgroup_source_has_constant_checked:forall prefix id ty value,
 subgroup_source_has_constant prefix id ty value=true ->In(subgroup_source_constant id ty value)prefix.
Proof.
 intros prefix id ty value Checked;unfold subgroup_source_has_constant in Checked.
 apply existsb_exists in Checked as[instruction[Member Equal]].
 destruct(structured_instruction_eq_dec _ _)as[Same|Different];[subst;exact Member|discriminate].
Qed.
Definition subgroup_source_controls_checkb syntax cols:=
 subgroup_source_has_constant(source_root_prefix syntax)(source_zero syntax)Index 0&&
 subgroup_source_has_constant(source_root_prefix syntax)(source_one syntax)Index 1&&
 subgroup_source_has_constant(source_root_prefix syntax)(source_columns syntax)Index cols.
Theorem subgroup_source_whole_execution:forall function decoded syntax cols,
 subgroup_decode_source_function function=Some(decoded,syntax) ->
 subgroup_source_controls_checkb syntax cols=true ->forall fuel cfg context env memory values final groups,
 check_execution_context Index64 context=Returned tt ->
 env(source_groups syntax)=Some(ScalarBinding(Bits Index groups)) ->
 (0<=groups<scalar_half Index64 Index)%Z ->(0<=cols<scalar_half Index64 Index)%Z ->
 eval_region_in_context fuel Index64 cfg context ReturnExit[](decoded_body(decoded_function_region decoded))env memory=Returned(values,final) ->
 values=[] /\exists root events,
 eval_pure_prefix Index64 context(source_root_prefix syntax)env=Returned root /\
 subgroup_source_chain syntax cfg context memory events final /\
 Forall(subgroup_source_event_capture syntax context root)events /\
 map(subgroup_source_output cols)events=seq 0(Z.to_nat groups*Z.to_nat cols).
Proof.
 intros function decoded syntax cols Checked Controls fuel cfg context env memory values final groups Context Groups GroupBound ColumnBound Run.
 rewrite(subgroup_source_function_execution _ _ _ Checked)in Run.
 destruct(subgroup_source_function_checked _ _ _ Checked)as[Decode[Canonical[Root[Row Column]]]].
 unfold subgroup_source_controls_checkb in Controls;repeat rewrite Bool.andb_true_iff in Controls.
 destruct Controls as[[Zero One]Columns];apply subgroup_source_has_constant_checked in Zero,One,Columns.
 eapply subgroup_source_kernel_events;[exact Context|apply subgroup_source_constants_pure;exact Root|
 apply subgroup_source_constants_readonly;exact Root|exact Row|exact Zero|exact One|exact Columns|
 exact Groups|exact GroupBound|exact ColumnBound|exact Run].
Qed.
