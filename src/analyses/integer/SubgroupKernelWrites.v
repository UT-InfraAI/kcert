(** Compose checked actual source stores over immutable caller inputs. *)
From Stdlib Require Import Lists.List ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding StructuredIR RuntimeStructured NormalizedDeclarations ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory Memref LaunchContext.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import base.NativeArgumentSeparation execution.IterationControl
 integer.NormalizedI32Subgroup integer.SubgroupNativeRecipe integer.SubgroupSourceExecution
 integer.SubgroupSourceWrites integer.SubgroupEventWrites integer.SubgroupContractInputs
 integer.SubgroupOutputObservation integer.I32SubgroupMemory integer.I32SubgroupLaunch.
Import ListNotations.
Open Scope Z_scope.
Definition subgroup_kernel_payload plan recipe cfg context root snapshot:=
 subgroup_source_payload(fun _=>Z.to_nat(subgroup_word_count plan))
  (subgroup_output_term(subgroup_recipe_source recipe)(subgroup_recipe_word recipe)cfg context root snapshot(subgroup_column_count plan))
  (fun _=>subgroup_native_initial_bits plan)
  (subgroup_output_epilogue(subgroup_recipe_source recipe)cfg context root snapshot(subgroup_column_count plan)).
Theorem subgroup_recipe_chain_writes:forall function plan recipe cfg context entry root snapshot parameters schema values entries output_view memory events final,
 subgroup_check_native_recipe function plan=Some recipe ->parameters=decoded_function_parameters(subgroup_recipe_decoded recipe) ->
 input_contract_valid Index64 cfg(map snd parameters)schema values entries ->
 native_argument_noaliasb(map snd parameters)schema 3=true ->parameter_environment parameters values entry ->
 argument_view values 3=Some output_view ->check_execution_context Index64 context=Returned tt ->
 prefix.PurePrefix.eval_pure_prefix Index64 context(source_root_prefix(subgroup_recipe_source recipe))entry=Returned root ->
 subgroup_source_chain(subgroup_recipe_source recipe)cfg context memory events final ->
 Forall(subgroup_source_event_capture(subgroup_recipe_source recipe)context root)events ->
 Forall(fun event=>0<=source_event_group event /\0<=source_event_column event<subgroup_column_count plan /\
  0<=source_event_group event*subgroup_column_count plan+source_event_column event<scalar_modulus Index64 Index)events ->
 subgroup_unchanged_inputs(view_allocation output_view)memory snapshot ->
 Forall(subgroup_source_event_write(view_allocation output_view)(subgroup_column_count plan)
  (subgroup_kernel_payload plan recipe cfg context root snapshot))events /\
 subgroup_unchanged_inputs(view_allocation output_view)final snapshot.
Proof.
 intros function plan recipe cfg context entry root snapshot parameters schema values entries output_view memory events final
 Checked ParametersEq Contract Noalias Parameters Output Context Root Chain.
 induction Chain as[memory|event following final Execute Chain IH];intros Captures Bounds Frame.
 - split;[constructor|exact Frame].
 - inversion Captures as[|? ? Capture TailCaptures];subst.
   inversion Bounds as[|? ? Bound TailBounds];subst;destruct Bound as[Group[Column Address]].
   pose proof(subgroup_recipe_event_write function plan recipe cfg context entry root snapshot
    (decoded_function_parameters(subgroup_recipe_decoded recipe))schema values entries output_view event Checked eq_refl Contract Noalias
    Parameters Output Context Root Capture Execute Group Column Address Frame)as Write.
   assert(NextFrame:subgroup_unchanged_inputs(view_allocation output_view)(source_event_after event)snapshot).
   { destruct Write as[allocation[Present Written]];intros id Different.
     rewrite Written;unfold subgroup_output_memory;rewrite replace_allocation_other by exact Different;apply Frame;exact Different. }
   destruct(IH TailCaptures TailBounds NextFrame)as[Writes FinalFrame].
   split;[constructor;[exact Write|exact Writes]|exact FinalFrame].
Qed.
