(** Finite interface checks supply all entry descriptor facts for the generated
    phase. The source caller contract supplies values and memory as before. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith.
From Kcert.Spec.ir Require Import ExecutionOutcome StructuredIR NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.target Require Import Baseline Launch.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext Interleaving RankedLayout PhaseAdmission Progress CollectiveRank StaticAttributions NormalizedInvocation.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import base.ContractInitialization coarsen.CoarsenedPhaseProgram coarsen.CoarsenedPhaseDecode coarsen.CoarsenedPhaseControl.
From Kcert.Framework Require Import SourceInputContract SourceLaunch.
From Kcert.Analyses Require Import correspondence.SourceOwnedScratch.
From Kcert.Framework Require Import OwnedSourcePreparation.
From Kcert.Framework Require Import CoarsenedOwnedPreparation.
From Kcert.Analyses Require Import collective.SingleBarrierInitialization.
Import ListNotations.
Section Preparation.
Variable target:baseline_target.
Variable source:normalized_module.
Variable selector:kernel_selector.
Variable shape:launch_shape.
Variable before:owned_source_preparation target source selector shape.
Variable factor:Z.
Variable preparation:checked_coarsened_owned_preparation target source selector shape before factor.
Let after:=cop_prepared _ _ _ _ _ _ preparation.
Let kernel:=owned_preparation_kernel _ _ _ _ after.
Definition coarsened_entry_layout_checkb:=
 forallb(fun parameter=>identity_argument_type(snd parameter))(decoded_function_parameters kernel)&&
 forallb(fun declaration=>row_major_layout_check(attribution_offset declaration)(attribution_extents declaration)
 (attribution_strides declaration))(decoded_function_attributions kernel).
Record checked_coarsened_entry_layouts:={coarsened_entry_layout_checked:coarsened_entry_layout_checkb=true}.
Definition certify_coarsened_entry_layouts:option checked_coarsened_entry_layouts.
Proof.
 destruct coarsened_entry_layout_checkb eqn:Checked;
 [exact(Some{|coarsened_entry_layout_checked:=Checked|})|exact None].
Defined.
Theorem coarsened_entry_layout_facts : forall(checked:checked_coarsened_entry_layouts),
 forallb(fun parameter=>identity_argument_type(snd parameter))(decoded_function_parameters kernel)=true /\
 single_barrier_attributions_identity(decoded_function_attributions kernel).
Proof.
 intros[Checked];unfold coarsened_entry_layout_checkb in Checked;apply Bool.andb_true_iff in Checked as[Parameters Attributions].
 split;[exact Parameters|];apply Forall_forall;intros declaration Member.
 apply row_major_layout_check_spec;apply forallb_forall with(x:=declaration)in Attributions;assumption.
Qed.
Theorem coarsened_prepared_reachable_uniform_layouts : forall(checked:checked_coarsened_entry_layouts)schema input invocation,
 owned_source_callers _ _ _ _ schema before input ->owned_source_prepare _ _ _ _ after input=Returned invocation ->
 forall state,reachable_collective(prepared_initial invocation)state ->collective_uniform state /\state_layouts_valid state.
Proof.
 intros checked schema input invocation Caller Initialized state Reach.
 destruct(coarsened_entry_layout_facts checked)as[Parameters Attributions].
 destruct(owned_source_prepared_owned_initial _ _ _ _ _ _ _ Initialized)as[Finite[Global Actual]].
 unfold initialize_owned_candidate in Actual.
 pose proof(cop_body _ _ _ _ _ _ preparation)as Body;fold after in Body.
 assert(Contract:input_contract_valid
 (launch_index_width(settings_limits(baseline_settings target(CoarsenedLaunch.coarsened_launch factor shape))))
 (settings_memory(baseline_settings target(CoarsenedLaunch.coarsened_launch factor shape)))
 (map snd(decoded_function_parameters kernel))schema(input_values input)(input_caller input)).
 { unfold owned_source_callers,launch_caller_contract,decoded_input_contract in Caller.
   destruct Caller as[values[entries[Input[Contract Globals]]]].
   unfold kernel,after;rewrite(cop_signature _ _ _ _ _ _ preparation);exact Contract. }
 destruct(coarsened_phase_plan_control _ _ _ _ _ _
 (checked_source_phase_plan _ _ _ _ _ _(cop_phase _ _ _ _ _ _ preparation)))as[Fixed[Prefix Views]].
 unfold owned_preparation_kernel in Body;rewrite Body in Actual.
 eapply owned_single_barrier_reachable_uniform_layouts;
 [exact Contract|exact Parameters|exact Attributions|exact Prefix|exact Views|exact Fixed|exact Actual|exact Reach].
Qed.
End Preparation.
