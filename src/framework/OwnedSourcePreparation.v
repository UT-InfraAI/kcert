(** * An explicit stage path for compiler-owned static scratch.
    Caller inputs contain values and caller allocations. Static declarations
    determine fresh workgroup instances. The legacy launch adapter is unchanged. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeTypes StructuredIR StaticTypes
  NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.target Require Import Launch Barrier Baseline.
From Kcert.Spec.machine Require Import ByteMemory AddressBinding FiniteMemory KernelArguments LaunchContext Interleaving Barrier
  StaticScratch StaticAttributions Invocation AttributedInvocation CompactParticipants NormalizedInvocation SourceInitialization.
From Kcert.Spec.problem Require Import InputContract BaselineSource BaselinePass SourceRefinement.
From Kcert.Analyses Require Import correspondence.OwnedScratchConstruction base.ContractInitialization.
From Kcert.Framework Require Import SourceInputContract SourceFamily SourceLaunch.
From Kcert.Analyses Require Import correspondence.SourceOwnedScratch.
From Kcert.Analyses Require Import correspondence.OwnedEntryBindings.
Import ListNotations.
Open Scope string_scope.

Definition owned_candidate_preparation_check target kernel :=
  mapping_ids_distinctb(map fst(decoded_function_parameters kernel)) &&
  forallb(fun parameter=>serial_argument_type(snd parameter))(decoded_function_parameters kernel) &&
  check_target_program target(decoded_body(decoded_function_region kernel))(decoded_function_parameters kernel)
    (decoded_function_attributions kernel) &&
  (barrier_capabilities_check(baseline_barriers(selected_contract target)) &&
    region_barriers_check(decoded_body(decoded_function_region kernel)) &&
    unique_barrier_sitesb(decoded_body(decoded_function_region kernel))) &&
  owned_entry_signature_check(source_contract_index target)kernel.

Record owned_source_preparation target source selector shape := {
  owned_preparation_candidate:owned_candidate_plan(baseline_settings target shape)source selector;
  owned_preparation_static:owned_candidate_preparation_check target
    (owned_candidate_kernel _ _ _ owned_preparation_candidate)=true;
}.
Definition owned_preparation_kernel target source selector shape
  (prepared:owned_source_preparation target source selector shape) :=
  owned_candidate_kernel _ _ _(owned_preparation_candidate _ _ _ _ prepared).
Definition certify_owned_source_preparation target source selector shape
  :option(owned_source_preparation target source selector shape).
Proof.
  destruct(certify_owned_candidate_plan(baseline_settings target shape)source selector)as[plan|];[|exact None].
  destruct(owned_candidate_preparation_check target(owned_candidate_kernel _ _ _ plan))eqn:Static;[|exact None].
  exact(Some{|owned_preparation_candidate:=plan;owned_preparation_static:=Static|}).
Defined.

Theorem owned_preparation_static_facts : forall target source selector shape
  (prepared:owned_source_preparation target source selector shape),
  NoDup(map fst(decoded_function_parameters(owned_preparation_kernel _ _ _ _ prepared))) /\
  forallb(fun parameter=>serial_argument_type(snd parameter))
    (decoded_function_parameters(owned_preparation_kernel _ _ _ _ prepared))=true /\
  check_target_program target(decoded_body(decoded_function_region(owned_preparation_kernel _ _ _ _ prepared)))
    (decoded_function_parameters(owned_preparation_kernel _ _ _ _ prepared))
    (decoded_function_attributions(owned_preparation_kernel _ _ _ _ prepared))=true /\
  barrier_capabilities_check(baseline_barriers(selected_contract target)) &&
    region_barriers_check(decoded_body(decoded_function_region(owned_preparation_kernel _ _ _ _ prepared))) &&
    unique_barrier_sitesb(decoded_body(decoded_function_region(owned_preparation_kernel _ _ _ _ prepared)))=true /\
  owned_entry_signature_check(source_contract_index target)(owned_preparation_kernel _ _ _ _ prepared)=true.
Proof.
  intros;pose proof(owned_preparation_static _ _ _ _ prepared)as Static;
  unfold owned_candidate_preparation_check in Static;fold(owned_preparation_kernel _ _ _ _ prepared)in Static.
  repeat rewrite Bool.andb_true_iff in Static;destruct Static as[[[[Unique Types]Target][[Barrier Region]Sites]]Entry].
  split;[apply mapping_ids_distinctb_spec;exact Unique|];split;[exact Types|];split;[exact Target|];split.
  - apply Bool.andb_true_iff;split;[apply Bool.andb_true_iff;auto|exact Sites].
  - exact Entry.
Qed.

Definition owned_source_input target source selector shape
  (prepared:owned_source_preparation target source selector shape)input :normalized_invocation_input :=
  {|input_shape:=shape;input_contexts:=materialize_participants shape CompleteLaunchParticipants;
    input_values:=input_values input;input_caller:=input_caller input;
    input_instances:=owned_workgroup_instances(source_contract_memory target)shape
      (decoded_function_attributions(owned_preparation_kernel _ _ _ _ prepared))(input_caller input)|}.
Definition owned_source_callers target source selector shape schema
  (prepared:owned_source_preparation target source selector shape) :=
  launch_caller_contract target(owned_preparation_kernel _ _ _ _ prepared)schema.
Definition owned_source_prepare target source selector shape
  (prepared:owned_source_preparation target source selector shape)input :=
  prepare_source_invocation target source selector(owned_source_input _ _ _ _ prepared input).

Theorem owned_source_input_preserves_values : forall target source selector shape prepared input,
  input_values(owned_source_input target source selector shape prepared input)=input_values input.
Proof. reflexivity. Qed.
Theorem owned_source_input_preserves_caller : forall target source selector shape prepared input,
  input_caller(owned_source_input target source selector shape prepared input)=input_caller input.
Proof. reflexivity. Qed.
Theorem owned_source_input_actual_instances : forall target source selector shape prepared input,
  input_instances(owned_source_input target source selector shape prepared input)=
  owned_workgroup_instances(source_contract_memory target)shape
    (decoded_function_attributions(owned_preparation_kernel _ _ _ _ prepared))(input_caller input).
Proof. reflexivity. Qed.
Theorem owned_source_caller_result : forall target source selector shape prepared input memory,
  caller_result(owned_source_input target source selector shape prepared input)memory=caller_result input memory.
Proof. reflexivity. Qed.

Theorem owned_source_domain_transport : forall target original original_selector schema
  (previous:checked_source_stage target original original_selector schema)source selector shape
  (prepared:owned_source_preparation target source selector shape),
  decoded_function_parameters(owned_preparation_kernel _ _ _ _ prepared)=source_stage_parameters _ _ _ _ previous ->
  forall input,source_stage_callers _ _ _ _ previous input <->owned_source_callers _ _ _ _ schema prepared input.
Proof.
  intros target original original_selector schema previous source selector shape prepared Signature input;
  unfold source_stage_callers,owned_source_callers,launch_caller_contract,decoded_input_contract;
  unfold source_stage_parameters in Signature;rewrite Signature;reflexivity.
Qed.

Theorem owned_source_preparation_complete : forall target source selector shape schema
  (prepared:owned_source_preparation target source selector shape)input,
  owned_source_callers _ _ _ _ schema prepared input ->
  exists invocation,owned_source_prepare _ _ _ _ prepared input=Returned invocation.
Proof.
  intros target source selector shape schema prepared input [values[caller[Input[Contract Global]]]];subst input.
  pose(plan:=owned_preparation_candidate _ _ _ _ prepared).
  pose(kernel:=owned_preparation_kernel _ _ _ _ prepared).
  destruct(owned_preparation_static_facts _ _ _ _ prepared)as[Unique[Types[Target[Barriers Entry]]]].
  fold kernel in Contract,Unique,Types,Target,Barriers,Entry.
  pose proof(contract_finite_memory_checked _ _ _ _ _ _ Contract)as Finite.
  assert(Length:List.length(decoded_function_parameters kernel)=List.length values).
  { destruct Contract as[CallerTypes _];pose proof(Forall2_length CallerTypes)as E;rewrite length_map in E;exact E. }
  destruct(attach_arguments_complete _ _ Length)as[arguments Attached].
  pose proof(contract_attached_arguments_checked _ _ _ _ _ _ _ Contract Unique Types Attached)as Arguments.
  destruct(initialize_owned_candidate_complete (baseline_settings target shape)source selector plan caller Finite Global
    (baseline_barriers(selected_contract target))values arguments Barriers Attached Arguments)as[initial Initialized].
  change (initialize_attributed_invocation (baseline_settings target shape)(baseline_barriers(selected_contract target))
    (decoded_body(decoded_function_region kernel))(materialize_participants shape CompleteLaunchParticipants)
    (decoded_function_parameters kernel)values caller(decoded_function_attributions kernel)
    (owned_workgroup_instances(source_contract_memory target)shape(decoded_function_attributions kernel)caller)=Returned initial)in Initialized.
  assert(Bindings:initial_bindings_check(source_contract_index target)kernel initial=true).
  { eapply attributed_invocation_entry_bindings_checked with(settings:=baseline_settings target shape)
      (cfg:=source_contract_memory target)(schema:=schema);
    [reflexivity|reflexivity|exact Contract|exact Unique|exact Entry|exact Initialized]. }
  exists{|prepared_module:=owned_candidate_module _ _ _ plan;prepared_kernel:=kernel;prepared_initial:=initial|}.
  unfold owned_source_prepare,prepare_source_invocation,owned_source_input.
  pose proof(owned_candidate_decode _ _ _ plan)as Decoded.
  change(decode_normalized_module(source_contract_index target)source=Some(owned_candidate_module _ _ _ plan))in Decoded.
  fold(source_contract_index target);rewrite Decoded,(owned_candidate_selected _ _ _ plan).
  change(owned_candidate_kernel _ _ _ plan)with kernel.
  change(owned_preparation_kernel _ _ _ _ prepared)with kernel.
  cbn[input_shape input_contexts input_values input_caller input_instances serial_input].
  pose proof(owned_candidate_launch _ _ _ plan)as Launch.
  change(function_launch_check kernel shape=true)in Launch.
  rewrite Target,Launch;cbn[andb].
  rewrite Initialized;cbn[bind_execution];rewrite Bindings;reflexivity.
Qed.

Theorem owned_source_selected_candidate : forall target source selector shape prepared input invocation,
  owned_source_prepare target source selector shape prepared input=Returned invocation ->
  prepared_kernel invocation=owned_preparation_kernel _ _ _ _ prepared /\
  prepared_module invocation=owned_candidate_module _ _ _(owned_preparation_candidate _ _ _ _ prepared).
Proof.
  intros target source selector shape prepared input invocation Prepared.
  destruct(prepare_source_invocation_origin _ _ _ _ _ Prepared)as[Decoded[Selected _]].
  pose proof(owned_candidate_decode _ _ _(owned_preparation_candidate _ _ _ _ prepared))as Origin.
  change(decode_normalized_module(source_contract_index target)source=
    Some(owned_candidate_module _ _ _(owned_preparation_candidate _ _ _ _ prepared)))in Origin.
  fold(source_contract_index target)in Decoded;rewrite Origin in Decoded;
    injection Decoded as Module.
  rewrite <-Module,(owned_candidate_selected _ _ _(owned_preparation_candidate _ _ _ _ prepared))in Selected;
    injection Selected as Kernel;split;[symmetry;exact Kernel|symmetry;exact Module].
Qed.

Definition owned_source_resource_check target source selector shape
  (prepared:owned_source_preparation target source selector shape)digest receipt :=
  check_target_request target shape(decoded_function_attributions(owned_preparation_kernel _ _ _ _ prepared))0
    (decoded_function_symbol(owned_preparation_kernel _ _ _ _ prepared))digest receipt.
Definition owned_source_bound_prepare target source selector shape
  (prepared:owned_source_preparation target source selector shape)digest receipt input :=
  prepare_normalized_invocation target source selector(owned_source_input _ _ _ _ prepared input)0 digest receipt.

Theorem owned_source_bind_prepare : forall target source selector shape prepared digest receipt input invocation,
  owned_source_resource_check target source selector shape prepared digest receipt=true ->
  (owned_source_bound_prepare _ _ _ _ prepared digest receipt input=Returned invocation <->
    owned_source_prepare _ _ _ _ prepared input=Returned invocation).
Proof.
  intros target source selector shape prepared digest receipt input invocation Resources;split.
  - apply prepare_source_unbind.
  - intros Prepared;apply prepare_source_bind;[exact Prepared|].
    rewrite(proj1(owned_source_selected_candidate _ _ _ _ _ _ _ Prepared));exact Resources.
Qed.

Theorem owned_source_bound_origin : forall target source selector shape prepared digest receipt input invocation,
  owned_source_bound_prepare target source selector shape prepared digest receipt input=Returned invocation ->
  prepared_invocation_origin target source selector(owned_source_input _ _ _ _ prepared input)0 digest receipt invocation.
Proof. intros;eapply prepare_normalized_invocation_sound;exact H. Qed.

Theorem owned_source_prepared_caller_projection : forall target source selector shape prepared input invocation id,
  owned_source_prepare target source selector shape prepared input=Returned invocation ->
  caller_result input(collective_memory(prepared_initial invocation))id=caller_result input(listed_memory(input_caller input))id.
Proof.
  intros target source selector shape prepared input invocation id Prepared.
  destruct(prepare_source_invocation_origin _ _ _ _ _ Prepared)as[_[_[_[_[Initialized _]]]]].
  destruct(attributed_invocation_origin _ _ _ _ _ _ _ _ _ _ Initialized)as[_[Finite[Extension _]]].
  destruct(attributed_invocation_sound _ _ _ _ _ _ _ _ _ _ Initialized)as[_[_[Memory _]]].
  cbn[input_caller owned_source_input]in Finite,Extension,Memory.
  rewrite Memory;unfold caller_result;cbn[input_caller owned_source_input].
  destruct(existsb(fun entry=>Nat.eqb id(entry_identity entry))(input_caller input))eqn:Member;[|reflexivity].
  apply existsb_exists in Member as[entry[InCaller Equal]];apply Nat.eqb_eq in Equal;subst id.
  unfold invocation_entries;rewrite(checked_caller_lookup_preserved _ _ _ entry Extension InCaller).
  destruct(check_finite_memory_sound _ _ Finite)as[Unique _];symmetry;apply lookup_allocation_member;assumption.
Qed.

Theorem owned_source_retirement_caller_projection : forall target source selector shape prepared input invocation memory id,
  owned_source_prepare target source selector shape prepared input=Returned invocation ->
  caller_result input(retire_scratch memory(invocation_reservations(input_instances(owned_source_input _ _ _ _ prepared input))))id=
    caller_result input memory id.
Proof.
  intros target source selector shape prepared input invocation memory id Prepared.
  destruct(prepare_source_invocation_origin _ _ _ _ _ Prepared)as[_[_[_[_[Initialized _]]]]].
  destruct(attributed_invocation_origin _ _ _ _ _ _ _ _ _ _ Initialized)as[_[_[Extension _]]].
  cbn[input_caller owned_source_input]in Extension.
  unfold caller_result;destruct(existsb(fun entry=>Nat.eqb id(entry_identity entry))(input_caller input))eqn:Member;[|reflexivity].
  apply existsb_exists in Member as[entry[InCaller Equal]];apply Nat.eqb_eq in Equal;subst id;
    eapply scratch_retirement_frames_caller;[exact Extension|exact InCaller].
Qed.

(** This bridge exposes the exact initializer used by a phase producer. *)
Theorem owned_source_prepared_owned_initial : forall target source selector shape
  (prepared:owned_source_preparation target source selector shape)input invocation,
  owned_source_prepare _ _ _ _ prepared input=Returned invocation ->
  exists (Finite:check_finite_memory(source_contract_memory target)(input_caller input)=true)
    (Global:caller_globalsb(input_caller input)=true),
  initialize_owned_candidate(baseline_settings target shape)source selector
    (owned_preparation_candidate _ _ _ _ prepared)(input_caller input)Finite Global
    (baseline_barriers(selected_contract target))(input_values input)=Returned(prepared_initial invocation).
Proof.
  intros target source selector shape prepared input invocation Prepared.
  destruct(prepare_source_invocation_origin _ _ _ _ _ Prepared)as[_[_[_[_[Initialized _]]]]].
  rewrite(proj1(owned_source_selected_candidate _ _ _ _ _ _ _ Prepared))in Initialized.
  cbn[input_shape input_contexts input_values input_caller input_instances owned_source_input]in Initialized.
  destruct(attributed_invocation_origin _ _ _ _ _ _ _ _ _ _ Initialized)as[Global[Finite _]].
  exists Finite,Global;exact Initialized.
Qed.

Theorem owned_source_bound_preparation_complete : forall target source selector shape schema prepared digest receipt input,
  owned_source_resource_check target source selector shape prepared digest receipt=true ->
  owned_source_callers _ _ _ _ schema prepared input ->
  exists invocation,owned_source_bound_prepare _ _ _ _ prepared digest receipt input=Returned invocation.
Proof.
  intros target source selector shape schema prepared digest receipt input Resources Caller.
  destruct(owned_source_preparation_complete _ _ _ _ schema prepared _ Caller)as[invocation Initialized].
  exists invocation;apply(proj2(owned_source_bind_prepare _ _ _ _ _ _ _ _ _ Resources));exact Initialized.
Qed.

Theorem owned_source_original_domain_preparation : forall target original original_selector schema
  (previous:checked_source_stage target original original_selector schema)source selector shape
  (prepared:owned_source_preparation target source selector shape)input,
  decoded_function_parameters(owned_preparation_kernel _ _ _ _ prepared)=source_stage_parameters _ _ _ _ previous ->
  source_stage_callers _ _ _ _ previous input ->
  exists invocation,owned_source_prepare _ _ _ _ prepared input=Returned invocation.
Proof.
  intros target original original_selector schema previous source selector shape prepared input Signature Caller.
  apply owned_source_preparation_complete with(schema:=schema).
  apply(proj1(owned_source_domain_transport _ _ _ _ previous _ _ _ prepared Signature input));exact Caller.
Qed.
