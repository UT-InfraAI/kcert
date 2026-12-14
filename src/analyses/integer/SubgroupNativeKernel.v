(** Whole-function byte refinement for a checked source recipe and an
    executing subgroup launch. Terms and FP32 bytes are source observations;
    input framing and every actual source write are derived from the caller. *)
From Stdlib Require Import Lists.List ZArith.ZArith Lia Sorting.Permutation.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeStructured StructuredIR NormalizedDeclarations NormalizedStructured ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory FiniteMemory Memref LaunchContext MemoryEquivalence I32Subgroup I32SubgroupLaunch.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import prefix.PurePrefix base.NativeArgumentSeparation execution.IterationControl
 correspondence.OriginalInputOutputEvents integer.NormalizedI32Subgroup integer.SubgroupNativeRecipe
 integer.SubgroupRecipeFacts integer.SubgroupRootCaptures integer.SubgroupSourceExecution
 integer.SubgroupSourceEvents integer.SubgroupSourceWrites integer.SubgroupKernelWrites
 integer.SubgroupOutputObservation integer.SubgroupContractInputs integer.I32SubgroupMemory integer.I32SubgroupLaunch integer.I32SubgroupRefinement.
Import ListNotations.
Open Scope Z_scope.
Theorem subgroup_checked_kernel_launch_bytes:forall function plan recipe cfg context entry schema values entries output_view groups fuel returned final,
 subgroup_check_native_recipe function plan=Some recipe ->
 let parameters:=decoded_function_parameters(subgroup_recipe_decoded recipe)in
 input_contract_valid Index64 cfg(map snd parameters)schema values entries ->
 native_argument_noaliasb(map snd parameters)schema 3=true ->parameter_environment parameters values entry ->
 argument_view values 3=Some output_view ->check_execution_context Index64 context=Returned tt ->
 entry(source_groups(subgroup_recipe_source recipe))=Some(ScalarBinding(Bits Index groups)) ->
 0<=groups<scalar_half Index64 Index ->groups*subgroup_column_count plan<=subgroup_output_count plan ->
 eval_region_in_context fuel Index64 cfg context ReturnExit[]
  (decoded_body(decoded_function_region(subgroup_recipe_decoded recipe)))entry(listed_memory entries)=Returned(returned,final) ->
 returned=[] /\exists root allocation,
 eval_pure_prefix Index64 context(source_root_prefix(subgroup_recipe_source recipe))entry=Returned root /\
 listed_memory entries(view_allocation output_view)=Some allocation /\
 forall state,
 subgroup_launch_reachable(Z.to_nat groups*Z.to_nat(subgroup_column_count plan))
  (subgroup_output_term(subgroup_recipe_source recipe)(subgroup_recipe_word recipe)cfg context root(listed_memory entries)(subgroup_column_count plan))
  (subgroup_launch_initial(fun _=>subgroup_source_indices(Z.to_nat(subgroup_word_count plan))))state ->
 subgroup_launch_finished(Z.to_nat groups*Z.to_nat(subgroup_column_count plan))state ->
 byte_memory_equiv final(subgroup_output_memory(listed_memory entries)(view_allocation output_view)allocation
  (subgroup_log_cells(fun _=>subgroup_native_initial_bits plan)
   (subgroup_output_epilogue(subgroup_recipe_source recipe)cfg context root(listed_memory entries)(subgroup_column_count plan))
   (subgroup_write_log state)(allocation_cells allocation))).
Proof.
 intros function plan recipe cfg context entry schema values entries output_view groups fuel returned final Checked parameters
 Contract Noalias Parameters Output Context Groups GroupRange GroupLimit Run.
 destruct(subgroup_recipe_source_events function plan recipe fuel cfg context entry(listed_memory entries)returned final groups Checked Context Groups GroupRange Run)
 as[Returned[Root[events[RootRun[Chain[Captures[Bounds Coverage]]]]]]].
 destruct(subgroup_recipe_source_read_facts _ _ _ Checked)as[Dimensions Other].
 destruct(subgroup_dimensions_source_bounds _ Dimensions)as[Cols[ColsOutputs[Outputs Rest]]].
 assert(Safe:Forall(fun event=>0<=source_event_group event /\0<=source_event_column event<subgroup_column_count plan /\
  0<=source_event_group event*subgroup_column_count plan+source_event_column event<scalar_modulus Index64 Index)events).
 { eapply Forall_impl;[|exact Bounds];intros event[[GroupLower GroupUpper][ColLower ColUpper]].
   change(scalar_modulus Index64 Index)with 18446744073709551616;repeat split;nia. }
 destruct(subgroup_recipe_chain_writes function plan recipe cfg context entry Root(listed_memory entries)parameters schema values entries output_view
  (listed_memory entries)events final Checked eq_refl Contract Noalias Parameters Output Context RootRun Chain Captures Safe
  ltac:(intros id Different;reflexivity))as[Writes Frame].
 destruct(caller_argument_view_valid _ _ _ _ _ _ _ _ Contract Output)as[Global[Admit[allocation[Present Live]]]].
 split;[exact Returned|exists Root,allocation;split;[exact RootRun|split;[exact Present|]]].
 intros state Reach Finished.
 eapply subgroup_executing_launch_matches_source_bytes;[exact Chain|exact Writes|exact Present| | |exact Reach|exact Finished].
 - rewrite Coverage;apply Permutation_refl.
 - intros index;unfold subgroup_source_payload;apply subgroup_output_epilogue_length.
Qed.
