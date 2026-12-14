(** Native subgroup references inherit completion from the immutable admitted
    source. Equality checks bind the actual decoded body and caller signature. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding StructuredIR RuntimeStructured NormalizedDeclarations NormalizedStructured ExecutionOutcome.
From Kcert.Spec.target Require Import Baseline.
From Kcert.Spec.machine Require Import ByteMemory FiniteMemory KernelArguments Memref MemoryEquivalence I32Subgroup I32SubgroupLaunch LaunchContext SerialInvocation.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import admission.SourceAdmission base.NativeArgumentSeparation execution.IterationControl
 integer.NormalizedI32Subgroup integer.SubgroupNativeOrigin integer.SubgroupNativeRecipe
 integer.SubgroupNativeKernel integer.SubgroupNativePhysical integer.SubgroupRecipeFacts integer.SubgroupOutputObservation
 integer.SubgroupSourceExecution integer.SubgroupObservedTerm integer.I32SubgroupMemory integer.I32SubgroupLaunch integer.I32SubgroupRefinement.
From Kcert.Analyses.integer Require Import SubgroupNativePlan.
From Kcert.Emit Require Import SubgroupNativeAdmission ContractBoundsPrinter.
From Kcert.Framework Require Import SourceInputContract SourceAdmission SourceFamily SourceLaunch SourcePass SourceApi.
Import ListNotations.
Definition source_subgroup_context target:=PhysicalContext(baseline_launch(selected_contract target))serial_launch_context.
Theorem source_api_subgroup_reference_total:forall target(session:source_session target)bits capabilities enabled sites function plan values entries,
 let original:=source_api_native_origin target session in
 subgroup_selected_native_plan(Some original)bits capabilities enabled
  (native_noalias_mask(map snd(subgroup_origin_parameters original))(session_schema _ session))sites function=Some plan ->
 source_api_input_check target session(initial_source_stage _ _ _ _(session_admission _ session))values entries=true ->
 exists recipe fuel arguments final,
 subgroup_check_native_recipe function plan=Some recipe /\subgroup_origin_matchesb original recipe=true /\
 parameter_environment(subgroup_origin_parameters original)values(argument_environment arguments) /\
 input_contract_valid Index64(source_contract_memory target)(map snd(subgroup_origin_parameters original))(session_schema _ session)values entries /\
 check_execution_context Index64(source_subgroup_context target)=Returned tt /\
 source_api_execute target session(initial_source_stage _ _ _ _(session_admission _ session))values entries=Returned([],final) /\
 eval_region_in_context fuel Index64(source_contract_memory target)(source_subgroup_context target)ReturnExit[]
  (decoded_body(decoded_function_region(subgroup_recipe_decoded recipe)))(argument_environment arguments)(listed_memory entries)=Returned([],final).
Proof.
 intros target session bits capabilities enabled sites function plan values entries original Selected Input.
 destruct(subgroup_selected_plan_origin _ _ _ _ _ _ _ _ Selected)as[actual[recipe[Origin[Plan[Recipe Matched]]]]];injection Origin as <-.
 destruct(subgroup_native_origin_checked _ _ Matched)as[Index[Signature Body]].
 change(source_contract_index target=Index64)in Index.
 destruct(source_api_checked_input_contract _ _ _ _ _ Input)as[Contract Globals].
 change(input_contract_valid(source_contract_index target)(source_contract_memory target)
  (map snd(subgroup_origin_parameters original))(session_schema _ session)values entries)in Contract.
 rewrite Index in Contract.
 destruct(source_api_execute_total _ _ _ _ _ Input)as[final Execute].
 pose proof Execute as Run;unfold source_api_execute in Run;rewrite Input in Run.
 unfold source_api_run in Run;cbn[initial_source_stage stage_checked]in Run.
 destruct(attach_arguments _ values)as[arguments| | | |]eqn:Attached;try discriminate.
 change(attach_arguments(subgroup_origin_parameters original)values=Returned arguments)in Attached.
 destruct(serial_kernel_check_sound _ _ (serial_source_checked _ _ _ _(session_admission _ session)))
 as[Attributions[Unique[Integers[Identity[Ids[Types[Program[Function[Launch Rest]]]]]]]]].
 assert(Parameters:parameter_environment(subgroup_origin_parameters original)values(argument_environment arguments)).
 { eapply attached_parameter_environment;[exact Unique|exact Attached]. }
 assert(Context:check_execution_context Index64(source_subgroup_context target)=Returned tt).
 { rewrite <-Index;apply serial_execution_context_checked;exact Launch. }
 change(eval_region_in_context
  (source_execution_fuel _ _ _ _ _(plan_execution _ _ _ _(serial_source_plan _ _ _ _(session_admission _ session))))
  (source_contract_index target)(source_contract_memory target)(source_subgroup_context target)ReturnExit[]
  (subgroup_origin_body original)(argument_environment arguments)(listed_memory entries)=Returned([],final))in Run.
 remember(source_execution_fuel _ _ _ _ _(plan_execution _ _ _ _(serial_source_plan _ _ _ _(session_admission _ session))))
  as budget eqn:Budget in Run.
 rewrite Index in Run.
 rewrite(subgroup_native_origin_execution _ _ Matched)in Run.
 exists recipe,budget,arguments,final;split;[exact Recipe|split;[exact Matched|split;[exact Parameters|split;[exact Contract|
 split;[exact Context|split;[exact Execute|exact Run]]]]]].
Qed.

Theorem source_api_subgroup_physical_admission:forall target(session:source_session target)bits capabilities enabled sites source function plan values entries,
 let original:=source_api_native_origin target session in
 subgroup_selected_native_plan(Some original)bits capabilities enabled
  (native_noalias_mask(map snd(subgroup_origin_parameters original))(session_schema _ session))sites function=Some plan ->
 contract_native_bound_plan Index64(subgroup_origin_parameters original)(session_schema _ session)source=Some sites ->
 source_api_input_check target session(initial_source_stage _ _ _ _(session_admission _ session))values entries=true ->
 exists recipe groups output_view root allocation final,
 subgroup_check_native_recipe function plan=Some recipe /\
 source_api_execute target session(initial_source_stage _ _ _ _(session_admission _ session))values entries=Returned([],final) /\
 argument_view values 3=Some output_view /\listed_memory entries(view_allocation output_view)=Some allocation /\
 let active:=(Z.to_nat groups*Z.to_nat(subgroup_column_count plan))%nat in
 let grid:=Z.to_nat(subgroup_output_count plan/4)in
 let terms:=subgroup_output_term(subgroup_recipe_source recipe)(subgroup_recipe_word recipe)(source_contract_memory target)
  (source_subgroup_context target)root(listed_memory entries)(subgroup_column_count plan)in
 let initial:=subgroup_launch_initial(fun _=>subgroup_source_indices(Z.to_nat(subgroup_word_count plan)))in
 let observe:=fun state=>subgroup_output_memory(listed_memory entries)(view_allocation output_view)allocation
  (subgroup_log_cells(fun _=>subgroup_native_initial_bits plan)
   (subgroup_output_epilogue(subgroup_recipe_source recipe)(source_contract_memory target)(source_subgroup_context target)
    root(listed_memory entries)(subgroup_column_count plan))
   (subgroup_write_log state)(allocation_cells allocation))in
 (exists actions state,subgroup_physical_run active grid terms actions initial=Some state /\
  subgroup_launch_finished active state /\byte_memory_equiv final(observe state)) /\
 (forall actions state,subgroup_physical_run active grid terms actions initial=Some state ->
  (forall action next,subgroup_physical_step active grid terms action state<>Some next) ->
  subgroup_launch_finished active state /\byte_memory_equiv final(observe state)).
Proof.
 intros target session bits capabilities enabled sites source function plan values entries original Selected BoundPlan Input.
 destruct(source_api_subgroup_reference_total _ _ _ _ _ _ _ _ _ _ Selected Input)
 as[recipe[fuel[arguments[final[Recipe[Matched[Parameters[Contract[Context[Execute Run]]]]]]]]]].
 destruct(subgroup_native_origin_checked _ _ Matched)as[Index[Signature Body]].
 destruct(subgroup_selected_caller_facts _ _ _ _ _ _ _ _ _ _ _ _ _ _ Selected BoundPlan Contract Parameters)
 as[actual[groups[Actual[Origin[Noalias[GroupValue[GroupRange GroupLimit]]]]]]].
 rewrite Recipe in Actual;injection Actual as <-.
 destruct(native_argument_noalias_sound _ _ _ _ _ _ _ Contract Noalias)as[[output_view Output]Separated].
 assert(RefContract:input_contract_valid Index64(source_contract_memory target)
  (map snd(decoded_function_parameters(subgroup_recipe_decoded recipe)))(session_schema _ session)values entries).
 { rewrite <-Signature;exact Contract. }
 assert(RefParameters:parameter_environment(decoded_function_parameters(subgroup_recipe_decoded recipe))values(argument_environment arguments)).
 { rewrite <-Signature;exact Parameters. }
 assert(RefNoalias:native_argument_noaliasb(map snd(decoded_function_parameters(subgroup_recipe_decoded recipe)))(session_schema _ session)3=true).
 { rewrite <-Signature;exact Noalias. }
 destruct(subgroup_checked_kernel_launch_bytes function plan recipe(source_contract_memory target)(source_subgroup_context target)
  (argument_environment arguments)(session_schema _ session)values entries output_view groups fuel[]final
  Recipe RefContract RefNoalias RefParameters Output Context GroupValue GroupRange GroupLimit Run)
 as[Returned[root[allocation[RootRun[Present Observe]]]]].
 destruct(subgroup_recipe_source_read_facts _ _ _ Recipe)as[Dimensions Other].
 set(active:=(Z.to_nat groups*Z.to_nat(subgroup_column_count plan))%nat).
 set(grid:=Z.to_nat(subgroup_output_count plan/4)).
 set(terms:=subgroup_output_term(subgroup_recipe_source recipe)(subgroup_recipe_word recipe)(source_contract_memory target)
  (source_subgroup_context target)root(listed_memory entries)(subgroup_column_count plan)).
 set(initial:=subgroup_launch_initial(fun _=>subgroup_source_indices(Z.to_nat(subgroup_word_count plan)))).
 destruct(subgroup_checked_physical_complete plan groups terms Dimensions(proj1 GroupRange)GroupLimit)
 as[actions[state[Physical[Finished Reach]]]].
 exists recipe,groups,output_view,root,allocation,final;split;[exact Recipe|split;[exact Execute|
 split;[exact Output|split;[exact Present|]]]].
 split.
 - exists actions,state;split;[exact Physical|split;[exact Finished|apply Observe;assumption]].
 - intros following last RunPhysical Maximal.
   assert(FinishedLast:subgroup_launch_finished active last).
   { eapply subgroup_checked_physical_maximal_finished;[exact Dimensions|exact(proj1 GroupRange)|exact GroupLimit|
     exact RunPhysical|exact Maximal]. }
   split;[exact FinishedLast|apply Observe;[|exact FinishedLast]].
   eapply subgroup_physical_run_reachable;[constructor|exact RunPhysical].
Qed.
