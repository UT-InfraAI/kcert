(** Actual execution extraction for the complete lazy half-dot output constructor. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics StructuredIR RuntimeBinding RuntimeTypes
 RuntimeStructured ExecutionOutcome FloatingOps FloatingCompute.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Analyses Require Import prefix.PrefixExecution execution.StructuredBindingFrame execution.IterationFootprints readonly.ReadonlyRegion halfdot.HalfDotForm halfdot.HalfDotFoldExecution halfdot.HalfDotSourceContextTrace halfdot.GuardedHalfDotSyntax halfdot.GuardedHalfDotOutput.
From Kcert.Domains.halfdot Require Import HalfDotSourceNumericalContext.
From Kcert.Spec.numerics Require Import HalfDotRuntimeGuards.
From Kcert.Analyses.numerics Require Import GuardedHalfDotFold GuardedHalfDotOutputCorrectness.
Import ListNotations.
Open Scope Z_scope.

Theorem successful_output_region_head:forall iw cfg context fuel expected types instruction following env memory values final,
 eval_region_in_context fuel iw cfg context expected types(RegionDo instruction following)env memory=Returned(values,final)->
 exists rest local state,fuel=S rest /\
 eval_instruction_in_context iw cfg context rest(eval_region_in_context rest iw cfg context)instruction env memory=Returned(local,state) /\
 eval_region_in_context rest iw cfg context expected types following local state=Returned(values,final).
Proof.
 intros iw cfg context fuel expected types instruction following env memory values final Run.
 destruct fuel as[|rest];cbn[eval_region_in_context]in Run;
 destruct(check_execution_context iw context)as[[]|reason| |reason|reason];cbn[bind_execution]in Run;try discriminate.
 destruct(eval_instruction_in_context iw cfg context rest(eval_region_in_context rest iw cfg context)instruction env memory)
   as[[local state]|reason| |reason|reason]eqn:Step;cbn[bind_execution]in Run;try discriminate.
 exists rest,local,state;auto.
Qed.

Theorem unit_for_instruction_run : forall iw cfg context fuel parent memory lower_id upper_id step_id
 induction arguments initial results types values body lower upper local final,
 original_half_dot_source_bounds iw parent lower_id upper_id step_id=Returned(lower,upper) ->
 lookup_bindings parent initial=Returned values ->
 eval_instruction_in_context iw cfg context fuel(eval_region_in_context fuel iw cfg context)
   (ForInstruction lower_id upper_id step_id induction arguments initial results types body)
   parent memory=Returned(local,final) ->
 exists out,
 run_runtime_for fuel iw types
   (fun index carried state=>bind_execution(bind_runtime_values parent(induction::arguments)
     (ScalarBinding(make_bits iw Index index)::carried))
       (fun environment=>eval_region_in_context fuel iw cfg context YieldExit types body environment state))
   lower upper 1 values memory=Returned(out,final) /\bind_runtime_values parent results out=Returned local.
Proof.
 intros iw cfg context fuel parent memory lower_id upper_id step_id induction arguments initial results types values body lower upper local final
   Bounds Initial Loop.
 unfold original_half_dot_source_bounds in Bounds;cbn[lookup_scalars]in Bounds.
 destruct(parent lower_id)as[blo|]eqn:Lo;[destruct blo as[lo| | |];try discriminate|discriminate].
 destruct(parent upper_id)as[bhi|]eqn:Hi;[destruct bhi as[hi| | |];try discriminate|discriminate].
 destruct(parent step_id)as[bdelta|]eqn:Delta;[destruct bdelta as[delta| | |];try discriminate|discriminate].
 cbn[bind_execution]in Bounds.
 destruct(scalar_arguments_check iw[Index;Index;Index][lo;hi;delta])eqn:Typed;[|discriminate].
 destruct lo as[lot lob|lot],hi as[hit hib|hit],delta as[dt db|dt];try discriminate.
 destruct(signed_bits iw Index db=?1)eqn:Unit;[|discriminate].
 inversion Bounds;subst lower upper;apply Z.eqb_eq in Unit.
 unfold eval_instruction_in_context in Loop.
 destruct(check_execution_context iw context)as[[]|reason| |reason|reason]eqn:Context;
   cbn[bind_execution]in Loop;try discriminate.
 unfold lookup_scalar in Loop;rewrite Lo,Hi,Delta in Loop;cbn[bind_execution]in Loop.
 rewrite Initial in Loop;cbn[bind_execution]in Loop.
 destruct(Nat.eqb(List.length arguments)(List.length types)&&Nat.eqb(List.length results)(List.length types));[|discriminate].
 unfold eval_runtime_for,eval_typed_for in Loop.
 rewrite Typed in Loop;cbn[andb]in Loop.
 destruct(runtime_arguments_check iw types values)eqn:ValuesTyped;cbn[andb bind_execution]in Loop;try discriminate.
 rewrite Unit in Loop;cbn[Z.ltb]in Loop.
 change(bind_instruction_results parent results
   (run_runtime_for fuel iw types
    (fun index carried state=>bind_execution(bind_runtime_values parent(induction::arguments)
      (ScalarBinding(make_bits iw Index index)::carried))
      (fun environment=>eval_region_in_context fuel iw cfg context YieldExit types body environment state))
     (signed_bits iw Index lob)(signed_bits iw Index hib)1 values memory)=Returned(local,final))in Loop.
 unfold bind_instruction_results in Loop.
 destruct(run_runtime_for fuel iw types
   (fun index carried state=>bind_execution(bind_runtime_values parent(induction::arguments)
      (ScalarBinding(make_bits iw Index index)::carried))
      (fun environment=>eval_region_in_context fuel iw cfg context YieldExit types body environment state))
     (signed_bits iw Index lob)(signed_bits iw Index hib)1 values memory)
     as[[out state]|reason| |reason|reason]eqn:Run;cbn[bind_execution]in Loop;try discriminate.
 destruct(bind_runtime_values parent results out)as[bound|reason| |reason|reason]eqn:Bound;
   cbn[bind_execution]in Loop;try discriminate.
 inversion Loop;subst bound state;exists out;auto.
Qed.

Theorem actual_floating_instruction_result:forall iw cfg context fuel run env memory id operation operands local final,
 eval_instruction_in_context iw cfg context fuel run(FloatingInstruction id operation operands)env memory=Returned(local,final)->
 exists args value,lookup_bindings env operands=Returned args /\eval_floating_in(config_hardware cfg)iw operation args=Returned value /\
 bind_fresh env id value=Returned local /\local id=Some value /\final=memory.
Proof.
 intros iw cfg context fuel run env memory id operation operands local final Run.
 unfold eval_instruction_in_context in Run.
 destruct(check_execution_context iw context)as[[]|reason| |reason|reason];cbn[bind_execution]in Run;try discriminate.
 destruct(lookup_bindings env operands)as[args|reason| |reason|reason]eqn:Args;cbn[bind_execution]in Run;try discriminate.
 destruct(eval_floating_in _ iw operation args)as[value|reason| |reason|reason]eqn:Value;cbn[bind_execution]in Run;try discriminate.
 destruct(bind_fresh env id value)as[next|reason| |reason|reason]eqn:Fresh;cbn[bind_execution]in Run;try discriminate.
 inversion Run;subst next final;exists args,value;repeat split;try assumption;eapply bind_fresh_lookup;exact Fresh.
Qed.

Theorem actual_float_constant_binding:forall iw cfg context fuel run env memory id format raw value local final,
 eval_floating iw(FloatConstant format raw)[]=Returned value->
 eval_instruction_in_context iw cfg context fuel run(FloatingInstruction id(FloatConstant format raw)[])env memory=Returned(local,final)->
 local id=Some value.
Proof.
 intros iw cfg context fuel run env memory id format raw value local final Constant Run.
 destruct(actual_floating_instruction_result _ _ _ _ _ _ _ _ _ _ _ _ Run)as(args&actual&Args&Value&Fresh&Lookup&Memory).
 floating_in_reduce_in Value.
 cbn[lookup_bindings]in Args;inversion Args;subst args;rewrite Constant in Value;inversion Value;subst actual;exact Lookup.
Qed.

Theorem actual_true_constant_binding:forall iw cfg context fuel run env memory id local final,
 eval_instruction_in_context iw cfg context fuel run
 (ScalarInstruction id {|scalar_instruction:=Constant 1;scalar_operands:=[];scalar_result:=Integer W1;scalar_properties:=[]|}[])
 env memory=Returned(local,final)->local id=Some(guarded_dot_flag_binding true).
Proof.
 intros iw cfg context fuel run env memory id local final Run.
 unfold eval_instruction_in_context in Run.
 destruct(check_execution_context iw context)as[[]|reason| |reason|reason];cbn[bind_execution lookup_scalars]in Run;try discriminate.
 assert(Constant:eval_scalar iw {|scalar_instruction:=Constant 1;scalar_operands:=[];scalar_result:=Integer W1;scalar_properties:=[]|}[]=Returned(guarded_dot_flag_value true)).
 { destruct iw;vm_compute;reflexivity. }
 rewrite Constant in Run;cbn[bind_execution]in Run.
 destruct(bind_fresh env id(ScalarBinding(guarded_dot_flag_value true)))as[next|reason| |reason|reason]eqn:Fresh;
 cbn[bind_execution]in Run;try discriminate.
 inversion Run;subst next;eapply bind_fresh_lookup;exact Fresh.
Qed.

Theorem actual_prefix_defined_binding:forall instructions instruction id value iw cfg context,
 In instruction instructions->
 (forall fuel run env memory local final,
 eval_instruction_in_context iw cfg context fuel run instruction env memory=Returned(local,final)->local id=Some value)->
 forall fuel env memory remaining local final,
 eval_instruction_prefix fuel iw cfg context instructions env memory=Returned(remaining,(local,final))->local id=Some value.
Proof.
 induction instructions as[|head following IH];intros instruction id value iw cfg context Member Defined fuel env memory remaining local final Prefix;
 [contradiction|].
 cbn[eval_instruction_prefix]in Prefix.
 destruct(check_execution_context iw context)as[[]|reason| |reason|reason];cbn[bind_execution]in Prefix;try discriminate.
 destruct fuel as[|rest];[discriminate|].
 destruct(eval_instruction_in_context iw cfg context rest(eval_region_in_context rest iw cfg context)head env memory)
 as[[next state]|reason| |reason|reason]eqn:Head;cbn[bind_execution]in Prefix;try discriminate.
 destruct Member as[Same|Member].
 - subst head;eapply instruction_prefix_preserves_existing;[exact Prefix|eapply Defined;exact Head].
 - eapply IH;eassumption.
Qed.

Theorem guarded_output_actual_constants:forall guard ids fuel iw cfg context env memory remaining local final,
 eval_instruction_prefix fuel iw cfg context(guarded_half_dot_output_constants guard ids)env memory=Returned(remaining,(local,final))->
 local(guarded_output_half_zero ids)=Some guarded_dot_half_zero /\
 local(guarded_output_true ids)=Some(guarded_dot_flag_binding true) /\
 local(guarded_dot_negative_constant guard)=Some(FloatingBinding(FloatBits Binary32 half_product_guard_negative_bits)) /\
 local(guarded_dot_positive_constant guard)=Some(FloatingBinding(FloatBits Binary32 half_product_guard_positive_bits)) /\
 final=memory /\forall id value,env id=Some value->local id=Some value.
Proof.
 intros guard ids fuel iw cfg context env memory remaining local final Prefix.
 assert(Half:local(guarded_output_half_zero ids)=Some guarded_dot_half_zero).
 { eapply (actual_prefix_defined_binding (guarded_half_dot_output_constants guard ids) (FloatingInstruction (guarded_output_half_zero ids)(FloatConstant Binary16 0) []));[unfold guarded_half_dot_output_constants;cbn;left;reflexivity| |exact Prefix].
   intros;eapply actual_float_constant_binding with(format:=Binary16)(raw:=0);[destruct iw;reflexivity|eassumption]. }
 assert(True:local(guarded_output_true ids)=Some(guarded_dot_flag_binding true)).
 { eapply (actual_prefix_defined_binding (guarded_half_dot_output_constants guard ids) (ScalarInstruction (guarded_output_true ids) {|scalar_instruction:=Constant 1;scalar_operands:=[];scalar_result:=Integer W1;scalar_properties:=[]|}[]));[unfold guarded_half_dot_output_constants;cbn;right;left;reflexivity| |exact Prefix].
   intros;eapply actual_true_constant_binding;eassumption. }
 assert(Negative:local(guarded_dot_negative_constant guard)=Some(FloatingBinding(FloatBits Binary32 half_product_guard_negative_bits))).
 { eapply (actual_prefix_defined_binding (guarded_half_dot_output_constants guard ids) (FloatingInstruction (guarded_dot_negative_constant guard)(FloatConstant Binary32 half_product_guard_negative_bits) []));[unfold guarded_half_dot_output_constants;cbn;right;right;left;reflexivity| |exact Prefix].
   intros;eapply actual_float_constant_binding with(format:=Binary32)(raw:=half_product_guard_negative_bits);[destruct iw;vm_compute;reflexivity|eassumption]. }
 assert(Positive:local(guarded_dot_positive_constant guard)=Some(FloatingBinding(FloatBits Binary32 half_product_guard_positive_bits))).
 { eapply (actual_prefix_defined_binding (guarded_half_dot_output_constants guard ids) (FloatingInstruction (guarded_dot_positive_constant guard)(FloatConstant Binary32 half_product_guard_positive_bits) []));[unfold guarded_half_dot_output_constants;cbn;right;right;right;left;reflexivity| |exact Prefix].
   intros;eapply actual_float_constant_binding with(format:=Binary32)(raw:=half_product_guard_positive_bits);[destruct iw;vm_compute;reflexivity|eassumption]. }
 repeat split;try assumption.
 - eapply (readonly_prefix_memory (guarded_half_dot_output_constants guard ids));[reflexivity|exact Prefix].
 - intros;eapply instruction_prefix_preserves_existing;eassumption.
Qed.

Theorem actual_region_end_values:forall fuel iw cfg context ids types env memory values final,
 eval_region_in_context fuel iw cfg context YieldExit types(RegionEnd YieldExit ids)env memory=Returned(values,final)->
 lookup_bindings env ids=Returned values /\final=memory.
Proof.
 intros fuel iw cfg context ids types env memory values final End.
 destruct fuel;cbn[eval_region_in_context]in End;
 destruct(check_execution_context iw context)as[[]|reason| |reason|reason];cbn[bind_execution]in End;try discriminate.
 cbn[exit_eqb]in End;unfold check_runtime_region_result,check_typed_region_result in End.
 destruct(lookup_bindings env ids)as[known|reason| |reason|reason]eqn:Known;cbn[bind_execution]in End;try discriminate.
 destruct(runtime_arguments_check iw types known);[|discriminate End].
 inversion End;subst known final;auto.
Qed.

Theorem bind_runtime_single_result:forall env id value local,
 bind_runtime_values env[id][value]=Returned local->local id=Some value.
Proof.
 intros env id value local Bound;cbn[bind_runtime_values]in Bound.
 destruct(bind_fresh env id value)as[next|reason| |reason|reason]eqn:Fresh;cbn[bind_execution bind_runtime_values]in Bound;try discriminate.
 inversion Bound;subst next;eapply bind_fresh_lookup;exact Fresh.
Qed.

Theorem bind_runtime_pair_results:forall env left right first second local,
 bind_runtime_values env[left;right][first;second]=Returned local->
 local left=Some first /\local right=Some second.
Proof.
 intros env left right first second local Bound;cbn[bind_runtime_values]in Bound.
 destruct(bind_fresh env left first)as[after|reason| |reason|reason]eqn:First;cbn[bind_execution]in Bound;try discriminate.
 destruct(bind_fresh after right second)as[next|reason| |reason|reason]eqn:Second;
 cbn[bind_execution bind_runtime_values]in Bound;try discriminate.
 inversion Bound;subst next;split.
 - eapply bind_fresh_preserves_existing;[exact Second|eapply bind_fresh_lookup;exact First].
 - eapply bind_fresh_lookup;exact Second.
Qed.

Theorem actual_single_trip_loop_body:forall fuel iw types body initial memory values final,
 run_runtime_for fuel iw types body 0 1 1 initial memory=Returned(values,final)->
 body 0 initial memory=Returned(values,final).
Proof.
 intros fuel iw types body initial memory values final Loop.
 destruct fuel;cbn[run_runtime_for run_typed_for]in Loop;[discriminate Loop|].
 assert(Range:signed_index_rangeb iw 1=true)by(destruct iw;vm_compute;reflexivity).
 replace(0+1)with 1 in Loop by reflexivity;cbn[Z.ltb]in Loop.
 rewrite Range in Loop;unfold check_typed_region_result in Loop.
 destruct(body 0 initial memory)as[[out state]|reason| |reason|reason]eqn:Body;cbn[bind_execution]in Loop;try discriminate.
 destruct(runtime_arguments_check iw types out);cbn[bind_execution]in Loop;try discriminate.
 destruct fuel;cbn[run_typed_for Z.ltb]in Loop;inversion Loop;subst;reflexivity.
Qed.

Record guarded_output_actual_frame shape guard ids result fuel iw cfg context first memory values final := {
 output_constants_fuel:nat;output_constants_parent:runtime_environment;
 output_constants_reached:eval_instruction_prefix fuel iw cfg context(guarded_half_dot_output_constants guard ids)first memory=
   Returned(S output_constants_fuel,(output_constants_parent,memory));
 output_fast_parent:runtime_environment;
 output_fast_reached:eval_instruction_in_context iw cfg context output_constants_fuel
   (eval_region_in_context output_constants_fuel iw cfg context)(guarded_half_dot_fast_loop shape guard ids)
   output_constants_parent memory=Returned(output_fast_parent,memory);
 output_selection_fuel:nat;
 output_fast_fuel_identity:output_constants_fuel=S output_selection_fuel;
 output_final_parent:runtime_environment;
 output_selection_reached:eval_instruction_in_context iw cfg context output_selection_fuel
   (eval_region_in_context output_selection_fuel iw cfg context)(guarded_half_dot_selection_loop shape ids result)
   output_fast_parent memory=Returned(output_final_parent,memory);
 output_result_lookup:lookup_bindings output_final_parent[result]=Returned values;
 output_final_memory:final=memory;
 output_original_bindings:forall id value,first id=Some value->output_final_parent id=Some value
}.

Theorem actual_guarded_output_frame:forall shape guard ids result fuel iw cfg context first memory values final,
 forallb readonly_primitiveb(half_dot_prefix(guarded_loop_form shape))=true->
 eval_region_in_context fuel iw cfg context YieldExit[FloatingType Binary16]
 (guarded_half_dot_output_region shape guard ids result(RegionEnd YieldExit[result]))first memory=Returned(values,final)->
 exists frame:guarded_output_actual_frame shape guard ids result fuel iw cfg context first memory values final,True.
Proof.
 intros shape guard ids result fuel iw cfg context first memory values final Readonly Candidate.
 unfold guarded_half_dot_output_region in Candidate.
 destruct(region_prefix_returned _ _ _ _ _ _ _ _ _ _ _ _ Candidate)as(remaining&constants&state&Prefix&Rest).
 destruct(guarded_output_actual_constants _ _ _ _ _ _ _ _ _ _ _ Prefix)as(Half&True&Negative&Positive&State&Preserve);subst state.
 destruct(successful_output_region_head _ _ _ _ _ _ _ _ _ _ _ _ Rest)as(fast_fuel&fast_parent&fast_memory&Fuel&Fast&Selection);subst remaining.
 assert(FastMemory:fast_memory=memory).
 { eapply readonly_instruction_memory;[apply guarded_half_dot_fast_readonly;exact Readonly| |exact Fast].
   intros;eapply readonly_region_memory;eassumption. }
 subst fast_memory.
 destruct(successful_output_region_head _ _ _ _ _ _ _ _ _ _ _ _ Selection)as(selection_fuel&selected_parent&selected_memory&SelectionFuel&Select&End).
 subst fast_fuel.
 assert(SelectionMemory:selected_memory=memory).
 { eapply readonly_instruction_memory;[apply guarded_half_dot_selection_readonly;exact Readonly| |exact Select].
   intros;eapply readonly_region_memory;eassumption. }
 subst selected_memory.
 destruct(actual_region_end_values _ _ _ _ _ _ _ _ _ _ End)as[Lookup Final].
 exists{|output_constants_fuel:=S selection_fuel;output_constants_parent:=constants;output_constants_reached:=Prefix;
   output_fast_parent:=fast_parent;output_fast_reached:=Fast;output_selection_fuel:=selection_fuel;
   output_fast_fuel_identity:=eq_refl;output_final_parent:=selected_parent;output_selection_reached:=Select;
   output_result_lookup:=Lookup;output_final_memory:=Final;
   output_original_bindings:=fun id value Known=>structured_instruction_preserves_existing _ _ _ _ _ _ _ _ _ _ Select id value
     (structured_instruction_preserves_existing _ _ _ _ _ _ _ _ _ _ Fast id value(Preserve id value Known))|};exact I.
Qed.

Theorem checked_runtime_result_original:forall iw types outcome values memory,
 check_runtime_region_result iw types outcome=Returned(values,memory)->outcome=Returned(values,memory).
Proof.
 intros iw types outcome values memory Checked;unfold check_runtime_region_result,check_typed_region_result in Checked.
 destruct outcome as[[out state]|reason| |reason|reason];cbn[bind_execution]in Checked;try discriminate.
 destruct(runtime_arguments_check iw types out);[|discriminate Checked];inversion Checked;reflexivity.
Qed.

Theorem unit_wrapper_source_bounds:forall iw parent lower step,
 parent lower=Some(ScalarBinding(Bits Index 0))->parent step=Some(ScalarBinding(Bits Index 1))->
 original_half_dot_source_bounds iw parent lower step step=Returned(0,1).
Proof.
 intros iw parent lower step Lo Delta;unfold original_half_dot_source_bounds;cbn[lookup_scalars];rewrite Lo,Delta;
 destruct iw;vm_compute;reflexivity.
Qed.

Theorem actual_boolean_if_selected:forall iw cfg context fuel env memory condition result types yes no flag local final,
 env condition=Some(guarded_dot_flag_binding flag)->
 eval_instruction_in_context iw cfg context fuel(eval_region_in_context fuel iw cfg context)
 (IfInstruction condition result types yes no)env memory=Returned(local,final)->
 exists values,
 eval_region_in_context fuel iw cfg context YieldExit types(if flag then yes else no)env memory=Returned(values,final) /\
 bind_runtime_values env result values=Returned local.
Proof.
 intros iw cfg context fuel env memory condition result types yes no flag local final Flag Branch.
 unfold eval_instruction_in_context in Branch.
 destruct(check_execution_context iw context)as[[]|reason| |reason|reason];cbn[bind_execution]in Branch;try discriminate.
 unfold lookup_scalar in Branch;rewrite Flag in Branch;cbn[bind_execution]in Branch.
 destruct flag;cbn[guarded_dot_flag_binding bind_execution]in Branch;
 [rewrite guarded_half_choice_true in Branch|rewrite guarded_half_choice_false in Branch].
 all:unfold bind_instruction_results in Branch.
 all:match type of Branch with
 | context[bind_execution ?outcome _]=>destruct outcome as[[out state]|reason| |reason|reason]eqn:Selected;
 cbn[bind_execution]in Branch;try discriminate end.
 all:destruct(bind_runtime_values env result out)as[bound|reason| |reason|reason]eqn:Bound;
 cbn[bind_execution]in Branch;try discriminate.
 all:inversion Branch;subst bound state;exists out;split;[eapply checked_runtime_result_original;eassumption|exact Bound].
Qed.

Definition guarded_selection_loop_body fuel iw cfg context shape ids parent index carried memory :=
 bind_execution(bind_runtime_values parent[guarded_output_wrapper_induction ids;guarded_output_wrapper_carry ids]
   (ScalarBinding(make_bits iw Index index)::carried))
 (fun local=>eval_region_in_context fuel iw cfg context YieldExit[FloatingType Binary16]
   (RegionDo(guarded_half_dot_lazy_choice shape ids)(RegionEnd YieldExit[guarded_output_choice ids]))local memory).

Theorem actual_guarded_selection_branch:forall shape ids result fuel iw cfg context parent memory fast flag local final,
 parent(guarded_loop_lower shape)=Some(ScalarBinding(Bits Index 0))->
 parent(guarded_loop_step shape)=Some(ScalarBinding(Bits Index 1))->
 parent(guarded_output_fast_half ids)=Some fast->
 parent(guarded_output_fast_valid ids)=Some(guarded_dot_flag_binding flag)->
 eval_instruction_in_context iw cfg context fuel(eval_region_in_context fuel iw cfg context)
 (guarded_half_dot_selection_loop shape ids result)parent memory=Returned(local,final)->
 exists branch_fuel wrapper selected,
 fuel=S branch_fuel /\
 bind_runtime_values parent[guarded_output_wrapper_induction ids;guarded_output_wrapper_carry ids]
   [ScalarBinding(make_bits iw Index 0);fast]=Returned wrapper /\
 wrapper(guarded_output_wrapper_carry ids)=Some fast /\
 eval_region_in_context branch_fuel iw cfg context YieldExit[FloatingType Binary16]
   (if flag then RegionEnd YieldExit[guarded_output_wrapper_carry ids] else guarded_half_dot_exact_fallback shape ids)
   wrapper memory=Returned([selected],final) /\
 local result=Some selected /\
 (flag=true->selected=fast) /\
 (forall id value,parent id=Some value->wrapper id=Some value).
Proof.
 intros shape ids result fuel iw cfg context parent memory fast flag local final Lo Delta Fast Flag Selection.
 assert(Bounds:original_half_dot_source_bounds iw parent(guarded_loop_lower shape)(guarded_loop_step shape)(guarded_loop_step shape)=Returned(0,1))
 by(apply unit_wrapper_source_bounds;assumption).
 assert(Initial:lookup_bindings parent[guarded_output_fast_half ids]=Returned[fast])by(cbn[lookup_bindings];rewrite Fast;reflexivity).
 unfold guarded_half_dot_selection_loop in Selection.
 destruct(unit_for_instruction_run _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Bounds Initial Selection)as[values[Run Bound]].
 change(run_runtime_for fuel iw[FloatingType Binary16](guarded_selection_loop_body fuel iw cfg context shape ids parent)
   0 1 1[fast]memory=Returned(values,final))in Run.
 pose proof(actual_single_trip_loop_body _ _ _ _ _ _ _ _ Run)as Body.
 unfold guarded_selection_loop_body in Body.
 destruct(bind_runtime_values parent[guarded_output_wrapper_induction ids;guarded_output_wrapper_carry ids]
   [ScalarBinding(make_bits iw Index 0);fast])as[wrapper|reason| |reason|reason]eqn:WrapperBind;
 cbn[bind_execution]in Body;try discriminate.
 destruct(bind_runtime_pair_results _ _ _ _ _ _ WrapperBind)as[Induction Carry].
 assert(WrapperFlag:wrapper(guarded_output_fast_valid ids)=Some(guarded_dot_flag_binding flag))
 by(eapply bind_runtime_values_preserves_existing;[exact WrapperBind|exact Flag]).
 destruct(successful_output_region_head _ _ _ _ _ _ _ _ _ _ _ _ Body)as(branch_fuel&after&state&Fuel&Branch&End);subst fuel.
 unfold guarded_half_dot_lazy_choice in Branch.
 destruct(actual_boolean_if_selected _ _ _ _ _ _ _ _ _ _ _ _ _ _ WrapperFlag Branch)as[chosen[Selected ChoiceBind]].
 destruct(actual_region_end_values _ _ _ _ _ _ _ _ _ _ End)as[Values Memory];subst state.
 assert(ChosenSingle:exists selected,chosen=[selected]).
 { cbn[bind_runtime_values]in ChoiceBind;destruct chosen as[|selected rest];[discriminate ChoiceBind|].
   destruct(bind_fresh wrapper(guarded_output_choice ids)selected)as[after_choice|reason| |reason|reason];
   cbn[bind_execution bind_runtime_values]in ChoiceBind;try discriminate.
   destruct rest;[exists selected;reflexivity|discriminate ChoiceBind]. }
 destruct ChosenSingle as[selected Chosen];subst chosen.
 pose proof(bind_runtime_single_result _ _ _ _ ChoiceBind)as Choice.
 cbn[lookup_bindings]in Values;rewrite Choice in Values;cbn[bind_execution]in Values;inversion Values;subst values.
 exists branch_fuel,wrapper,selected;repeat split;try assumption;try reflexivity.
 - eapply bind_runtime_single_result;exact Bound.
 - intros FlagTrue;subst flag;destruct(actual_region_end_values _ _ _ _ _ _ _ _ _ _ Selected)as[Yes _].
   cbn[lookup_bindings]in Yes;rewrite Carry in Yes;cbn[bind_execution]in Yes;inversion Yes;reflexivity.
 - intros;eapply bind_runtime_values_preserves_existing;eassumption.
Qed.

Theorem actual_complete_guarded_fallback:forall shape ids fuel iw cfg context parent memory values final upper,
 original_half_dot_source_bounds iw parent(guarded_loop_lower shape)(guarded_loop_upper shape)(guarded_loop_step shape)=Returned(0,upper)->
 parent(guarded_loop_original_seed shape)=Some source_half_dot_zero->
 forallb readonly_primitiveb(half_dot_prefix(guarded_loop_form shape))=true->
 eval_region_in_context fuel iw cfg context YieldExit[FloatingType Binary16]
 (guarded_half_dot_exact_fallback shape ids)parent memory=Returned(values,final)->
 exists loop_fuel accumulator stored,
 fuel=S loop_fuel /\
 run_runtime_for loop_fuel iw[FloatingType Binary32]
 (half_dot_source_loop_body loop_fuel iw cfg context parent(guarded_loop_induction shape)
   (half_dot_carry(half_dot_suffix(guarded_loop_form shape)))(half_dot_form_region(guarded_loop_form shape)))
 0 upper 1[source_half_dot_zero]memory=Returned([accumulator],memory) /\
 eval_floating iw(FloatTruncate NearestEven)[accumulator]=Returned stored /\
 values=[stored] /\final=memory.
Proof.
 intros shape ids fuel iw cfg context parent memory values final upper Bounds Zero Readonly Fallback.
 unfold guarded_half_dot_exact_fallback in Fallback.
 destruct(successful_output_region_head _ _ _ _ _ _ _ _ _ _ _ _ Fallback)as(loop_fuel&after&state&Fuel&Loop&TruncateRegion);subst fuel.
 unfold guarded_half_dot_source_loop in Loop.
 destruct(original_half_dot_instruction_run _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Bounds Zero Loop)as[carried[Run Bound]].
 assert(Memory:state=memory).
 { eapply readonly_instruction_memory with(instruction:=guarded_half_dot_source_loop shape);[unfold guarded_half_dot_source_loop;cbn[readonly_instructionb];apply readonly_original_half_dot;exact Readonly| |exact Loop].
   intros;eapply readonly_region_memory;eassumption. }
 subst state.
 assert(CarriedSingle:exists accumulator,carried=[accumulator]).
 { cbn[bind_runtime_values]in Bound;destruct carried as[|accumulator rest];[discriminate Bound|].
   destruct(bind_fresh parent(guarded_loop_original_result shape)accumulator)as[after_loop|reason| |reason|reason];
   cbn[bind_execution bind_runtime_values]in Bound;try discriminate.
   destruct rest;[exists accumulator;reflexivity|discriminate Bound]. }
 destruct CarriedSingle as[accumulator Carried];subst carried.
 pose proof(bind_runtime_single_result _ _ _ _ Bound)as Result.
 destruct(successful_output_region_head _ _ _ _ _ _ _ _ _ _ _ _ TruncateRegion)as(truncate_fuel&truncated&truncated_memory&LoopFuel&Truncate&End).
 destruct(actual_floating_instruction_result _ _ _ _ _ _ _ _ _ _ _ _ Truncate)as(args&stored&Args&Stored&Fresh&Lookup&TruncateMemory);subst truncated_memory.
 floating_in_reduce_in Stored.
 cbn[lookup_bindings]in Args;rewrite Result in Args;cbn[bind_execution]in Args;inversion Args;subst args.
 destruct(actual_region_end_values _ _ _ _ _ _ _ _ _ _ End)as[Yield Final].
 cbn[lookup_bindings]in Yield;rewrite Lookup in Yield;cbn[bind_execution]in Yield;inversion Yield;subst values.
 exists loop_fuel,accumulator,stored;repeat split;try assumption;reflexivity.
Qed.

Theorem bound_runtime_single_arity:forall env id values local,
 bind_runtime_values env[id]values=Returned local->exists value,values=[value].
Proof.
 intros env id values local Bound;cbn[bind_runtime_values]in Bound;destruct values as[|value rest];[discriminate Bound|].
 destruct(bind_fresh env id value)as[next|reason| |reason|reason];cbn[bind_execution bind_runtime_values]in Bound;try discriminate.
 destruct rest;[exists value;reflexivity|discriminate Bound].
Qed.

From Kcert.Analyses Require Import readonly.ReadonlyPrefixReadSetTransport.
Theorem original_bounds_agree:forall iw first second lower upper step lo hi,
 environments_agree_on[lower;upper;step]first second->
 original_half_dot_source_bounds iw first lower upper step=Returned(lo,hi)->
 original_half_dot_source_bounds iw second lower upper step=Returned(lo,hi).
Proof.
 intros iw first second lower upper step lo hi Agree Bounds.
 unfold original_half_dot_source_bounds in *;rewrite <-(readset_lookup_scalars _ _ _ Agree);exact Bounds.
Qed.

Definition guarded_half_dot_output_instructions shape guard ids result :=
 guarded_half_dot_output_constants guard ids++[guarded_half_dot_fast_loop shape guard ids;
 guarded_half_dot_selection_loop shape ids result].

Theorem instruction_prefix_append:forall first second fuel iw cfg context env memory,
 eval_instruction_prefix fuel iw cfg context(first++second)env memory=
 bind_execution(eval_instruction_prefix fuel iw cfg context first env memory)
 (fun '(remaining,(local,state))=>eval_instruction_prefix remaining iw cfg context second local state).
Proof.
 induction first as[|instruction first IH];intros second fuel iw cfg context env memory;[reflexivity|].
 cbn[List.app eval_instruction_prefix].
 destruct(check_execution_context iw context)as[[]|reason| |reason|reason];cbn[bind_execution];try reflexivity.
 destruct fuel;[reflexivity|].
 destruct(eval_instruction_in_context iw cfg context fuel(eval_region_in_context fuel iw cfg context)instruction env memory)
 as[[local state]|reason| |reason|reason];cbn[bind_execution];try reflexivity;apply IH.
Qed.

Theorem actual_instruction_checked_context:forall iw cfg context fuel run instruction env memory local final,
 eval_instruction_in_context iw cfg context fuel run instruction env memory=Returned(local,final)->
 check_execution_context iw context=Returned tt.
Proof.
 intros iw cfg context fuel run instruction env memory local final Run;unfold eval_instruction_in_context in Run.
 destruct(check_execution_context iw context)as[[]|reason| |reason|reason];cbn[bind_execution]in Run;try discriminate;reflexivity.
Qed.

Theorem actual_guarded_prefix_boundary:forall shape guard ids result candidate_fuel fast_fuel selection_fuel iw cfg context first memory constants fast_parent selected_parent,
 eval_instruction_prefix candidate_fuel iw cfg context(guarded_half_dot_output_constants guard ids)first memory=
 Returned(S fast_fuel,(constants,memory))->
 fast_fuel=S selection_fuel->
 eval_instruction_in_context iw cfg context fast_fuel(eval_region_in_context fast_fuel iw cfg context)
 (guarded_half_dot_fast_loop shape guard ids)constants memory=Returned(fast_parent,memory)->
 eval_instruction_in_context iw cfg context selection_fuel(eval_region_in_context selection_fuel iw cfg context)
 (guarded_half_dot_selection_loop shape ids result)fast_parent memory=Returned(selected_parent,memory)->
 eval_instruction_prefix candidate_fuel iw cfg context(guarded_half_dot_output_instructions shape guard ids result)first memory=
 Returned(selection_fuel,(selected_parent,memory)).
Proof.
 intros shape guard ids result candidate_fuel fast_fuel selection_fuel iw cfg context first memory constants fast_parent selected_parent Prefix Fuel Fast Selection.
 pose proof(actual_instruction_checked_context _ _ _ _ _ _ _ _ _ _ Fast)as Context.
 unfold guarded_half_dot_output_instructions;rewrite instruction_prefix_append,Prefix;cbn[bind_execution].
 subst fast_fuel;cbn[eval_instruction_prefix];rewrite Context;cbn[bind_execution].
 rewrite Fast;cbn[bind_execution].
 rewrite Selection;reflexivity.
Qed.
