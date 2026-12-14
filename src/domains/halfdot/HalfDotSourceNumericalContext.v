(** * Local original-source half-dot context projection.
    This constructor slice fixes a decoded source site and derives recipe data
    from its actual operand prefix. Its frame is proof evidence about reached
    original execution, including the output store. It is not public request
    data. Universal caller coverage and nested output-loop focus are separate
    obligations before constructing a complete source_numerical_context. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics RuntimeBinding RuntimeTypes RuntimeStructured StructuredIR RuntimeMemory
  ExecutionOutcome FloatingOps FloatingCompute NormalizedStructured NormalizedDeclarations MixedOperands.
From Kcert.Spec.machine Require Import ByteMemory FiniteMemory KernelArguments Memref NormalizedInvocation LaunchContext.
From Kcert.Spec.problem Require Import FloatingObservation NumericalProfiles.
From Kcert.Analyses Require Import prefix.PrefixExecution halfdot.HalfDotForm halfdot.HalfDotFoldExecution halfdot.HalfDotLoopCoverage halfdot.HalfDotNumericalTrace halfdot.HalfDotSourceContextTrace.
From Kcert.Framework Require Import NumericalBudgetRecipe SourceNumericalPolicy SourceNumericalContext.
Import ListNotations.
Open Scope string_scope.
Open Scope Z_scope.

Record checked_original_half_dot_site original iw selector := {
  source_site_module:decoded_module;
  source_site_kernel:decoded_function;
  source_site_decoded:decode_normalized_module iw original=Some source_site_module;
  source_site_selected:select_decoded_kernel source_site_module selector=Some source_site_kernel;
  source_site_prefix:list structured_instruction;
  source_site_lower:nat;source_site_upper:nat;source_site_step:nat;
  source_site_induction:nat;source_site_carry:nat;source_site_seed:nat;source_site_result:nat;
  source_site_form:half_dot_form;
  source_site_truncated:nat;source_site_output_view:nat;source_site_output_indices:list nat;
  source_site_body:structured_region;
  source_site_described:describe_half_dot_body source_site_carry source_site_body=Some source_site_form;
  source_site_left_independent:half_dot_left(half_dot_suffix source_site_form)<>source_site_carry;
  source_site_right_independent:half_dot_right(half_dot_suffix source_site_form)<>source_site_carry;
  source_site_zero_constant:In (FloatingInstruction source_site_seed (FloatConstant Binary32 0) []) source_site_prefix;
  source_site_region:decoded_body(decoded_function_region source_site_kernel)=
    fold_right RegionDo
      (RegionDo (ForInstruction source_site_lower source_site_upper source_site_step source_site_induction
        [source_site_carry] [source_site_seed] [source_site_result] [FloatingType Binary32] source_site_body)
        (RegionDo (FloatingInstruction source_site_truncated (FloatTruncate NearestEven) [source_site_result])
          (RegionDo (StoreInstruction source_site_output_view source_site_truncated source_site_output_indices)
            (RegionEnd ReturnExit [])))) source_site_prefix
}.
Arguments checked_original_half_dot_site original iw selector : clear implicits.

Definition original_half_dot_site_instruction {original iw selector}(site:checked_original_half_dot_site original iw selector) :=
  ForInstruction(source_site_lower _ _ _ site)(source_site_upper _ _ _ site)(source_site_step _ _ _ site)
    (source_site_induction _ _ _ site)[source_site_carry _ _ _ site][source_site_seed _ _ _ site]
    [source_site_result _ _ _ site][FloatingType Binary32](source_site_body _ _ _ site).
Definition original_half_dot_site_truncation {original iw selector}(site:checked_original_half_dot_site original iw selector) :=
  FloatingInstruction(source_site_truncated _ _ _ site)(FloatTruncate NearestEven)[source_site_result _ _ _ site].
Definition original_half_dot_site_store {original iw selector}(site:checked_original_half_dot_site original iw selector) :=
  StoreInstruction(source_site_output_view _ _ _ site)(source_site_truncated _ _ _ site)(source_site_output_indices _ _ _ site).
Definition original_half_dot_site_dot_path {original iw selector}(site:checked_original_half_dot_site original iw selector) :=
  [List.length(source_site_prefix _ _ _ site)].
Definition original_half_dot_site_finite_path {original iw selector}(site:checked_original_half_dot_site original iw selector) :=
  List.app (original_half_dot_site_dot_path site) [0%nat].
Definition original_half_dot_site_descriptor {original iw selector}(site:checked_original_half_dot_site original iw selector) :=
  {|context_descriptor_name:="original-half-dot-site";context_descriptor_version:=1;
    context_descriptor_dot_path:=original_half_dot_site_dot_path site;
    context_descriptor_finite_path:=original_half_dot_site_finite_path site|}.

(** The bounds are decoded from original runtime SSA values using the same
    signed Index interpretation as SCF. The site has a unit-step reduction. *)
Definition original_half_dot_source_bounds iw (env:runtime_environment) lower upper step : execution_outcome(Z*Z) :=
  bind_execution(lookup_scalars env [lower;upper;step])(fun values=>
    if scalar_arguments_check iw [Index;Index;Index] values then
      match values with
      | [Bits _ lo;Bits _ hi;Bits _ delta]=>
        if signed_bits iw Index delta=?1 then Returned(signed_bits iw Index lo,signed_bits iw Index hi)
        else Unsupported "original half-dot context needs unit step"
      | _=>Unsupported "original half-dot context control values" end
    else Unsupported "original half-dot context control types").

(** This inversion reconstructs the source fold from actual execution of the
    original For instruction. A later frame constructor can use it rather than
    asking its caller to provide a fold trace or numerical result property. *)
Theorem original_half_dot_instruction_run : forall iw cfg context fuel parent memory lower_id upper_id step_id
 induction carry seed_id result_id body lower upper local final,
 original_half_dot_source_bounds iw parent lower_id upper_id step_id=Returned(lower,upper) ->
 parent seed_id=Some source_half_dot_zero ->
 eval_instruction_in_context iw cfg context fuel(eval_region_in_context fuel iw cfg context)
   (ForInstruction lower_id upper_id step_id induction[carry][seed_id][result_id][FloatingType Binary32]body)
   parent memory=Returned(local,final) ->
 exists values,
 run_runtime_for fuel iw [FloatingType Binary32]
   (half_dot_source_loop_body fuel iw cfg context parent induction carry body)lower upper 1[source_half_dot_zero]memory=
   Returned(values,final) /\bind_runtime_values parent[result_id]values=Returned local.
Proof.
 intros iw cfg context fuel parent memory lower_id upper_id step_id induction carry seed_id result_id body lower upper local final
   Bounds Seed Loop.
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
 cbn[lookup_bindings]in Loop;rewrite Seed in Loop;cbn[bind_execution]in Loop.
 unfold eval_runtime_for,eval_typed_for in Loop.
 rewrite Typed in Loop;cbn[andb]in Loop.
 assert(Zero:runtime_arguments_check iw[FloatingType Binary32][source_half_dot_zero]=true)by(intros;vm_compute;reflexivity).
 rewrite Zero in Loop;cbn[bind_execution]in Loop;rewrite Unit in Loop;cbn[Z.ltb]in Loop.
 change(bind_instruction_results parent[result_id]
   (run_runtime_for fuel iw[FloatingType Binary32](half_dot_source_loop_body fuel iw cfg context parent induction carry body)
     (signed_bits iw Index lob)(signed_bits iw Index hib)1[source_half_dot_zero]memory)=Returned(local,final))in Loop.
 unfold bind_instruction_results in Loop.
 destruct(run_runtime_for fuel iw[FloatingType Binary32](half_dot_source_loop_body fuel iw cfg context parent induction carry body)
     (signed_bits iw Index lob)(signed_bits iw Index hib)1[source_half_dot_zero]memory)
     as[[values state]|reason| |reason|reason]eqn:Run;cbn[bind_execution]in Loop;try discriminate.
 destruct(bind_runtime_values parent[result_id]values)as[bound|reason| |reason|reason]eqn:Bound;
   cbn[bind_execution]in Loop;try discriminate.
 inversion Loop;subst bound state;exists values;auto.
Qed.

Record original_half_dot_output_frame {original iw selector}(site:checked_original_half_dot_site original iw selector)
  cfg context fuel input slot := {
  source_frame_arguments:list kernel_argument;
  source_frame_arguments_attached:attach_arguments(decoded_function_parameters(source_site_kernel _ _ _ site))
    (input_values input)=Returned source_frame_arguments;
  source_frame_body_fuel:nat;
  source_frame_parent:runtime_environment;
  source_frame_memory:byte_memory;
  source_frame_prefix_reached:eval_instruction_prefix fuel iw cfg context(source_site_prefix _ _ _ site)
    (argument_environment source_frame_arguments)(listed_memory(input_caller input))=
      Returned(S source_frame_body_fuel,(source_frame_parent,source_frame_memory));
  source_frame_lower:Z;source_frame_upper:Z;
  source_frame_bounds:original_half_dot_source_bounds iw source_frame_parent (source_site_lower _ _ _ site)
    (source_site_upper _ _ _ site)(source_site_step _ _ _ site)=Returned(source_frame_lower,source_frame_upper);
  source_frame_result:runtime_binding;
  source_frame_loop_environment:runtime_environment;
  source_frame_loop_reached:eval_instruction_in_context iw cfg context source_frame_body_fuel
    (eval_region_in_context source_frame_body_fuel iw cfg context)(original_half_dot_site_instruction site)
    source_frame_parent source_frame_memory=Returned(source_frame_loop_environment,source_frame_memory);
  source_frame_loop_result:source_frame_loop_environment(source_site_result _ _ _ site)=Some source_frame_result;
  source_frame_store_fuel:nat;
  source_frame_store_environment:runtime_environment;
  source_frame_truncate_reached:eval_instruction_prefix source_frame_body_fuel iw cfg context
    [original_half_dot_site_truncation site] source_frame_loop_environment source_frame_memory=
      Returned(source_frame_store_fuel,(source_frame_store_environment,source_frame_memory));
  source_frame_output_descriptor:memref_descriptor;
  source_frame_output_arguments:list scalar_value;
  source_frame_output_lookup:source_frame_store_environment(source_site_output_view _ _ _ site)=
    Some(FloatingMemrefBinding Binary16 source_frame_output_descriptor);
  source_frame_output_indices:lookup_scalars source_frame_store_environment(source_site_output_indices _ _ _ site)=
    Returned source_frame_output_arguments;
  source_frame_output_resolved:resolve_memref_access iw source_frame_output_descriptor source_frame_output_arguments=
    Returned(output_offset slot);
  source_frame_output_format:output_format slot=Binary16;
  source_frame_output_allocation:output_allocation slot=view_allocation source_frame_output_descriptor;
  source_frame_final:byte_memory;
  source_frame_store_reached:eval_instruction_in_context iw cfg context (Nat.pred source_frame_store_fuel)
    (eval_region_in_context (Nat.pred source_frame_store_fuel) iw cfg context)(original_half_dot_site_store site)
    source_frame_store_environment source_frame_memory=Returned(source_frame_store_environment,source_frame_final);
  source_frame_original_complete:eval_region_in_context fuel iw cfg context ReturnExit []
    (decoded_body(decoded_function_region(source_site_kernel _ _ _ site)))
    (argument_environment source_frame_arguments)(listed_memory(input_caller input))=Returned([],source_frame_final)
}.
Arguments original_half_dot_output_frame {original iw selector} site cfg context fuel input slot.

Theorem original_half_dot_frame_seed : forall original iw selector(site:checked_original_half_dot_site original iw selector)
  cfg context fuel input slot(frame:original_half_dot_output_frame site cfg context fuel input slot),
  source_frame_parent _ _ _ _ _ _ frame(source_site_seed _ _ _ site)=Some source_half_dot_zero.
Proof.
  intros;eapply source_half_dot_zero_prefix_provenance;
    [apply source_site_zero_constant|apply(source_frame_prefix_reached _ _ _ _ _ _ frame)].
Qed.

Theorem source_frame_original_fold : forall {original iw selector}(site:checked_original_half_dot_site original iw selector)
 cfg context fuel input slot(frame:original_half_dot_output_frame site cfg context fuel input slot),
 run_runtime_for(source_frame_body_fuel _ _ _ _ _ _ frame)iw[FloatingType Binary32]
   (half_dot_source_loop_body(source_frame_body_fuel _ _ _ _ _ _ frame)iw cfg context(source_frame_parent _ _ _ _ _ _ frame)
     (source_site_induction _ _ _ site)(source_site_carry _ _ _ site)(source_site_body _ _ _ site))
   (source_frame_lower _ _ _ _ _ _ frame)(source_frame_upper _ _ _ _ _ _ frame)1[source_half_dot_zero]
   (source_frame_memory _ _ _ _ _ _ frame)=Returned([source_frame_result _ _ _ _ _ _ frame],source_frame_memory _ _ _ _ _ _ frame).
Proof.
 intros original iw selector site cfg context fuel input slot frame.
 destruct(original_half_dot_instruction_run iw cfg context(source_frame_body_fuel _ _ _ _ _ _ frame)
   (source_frame_parent _ _ _ _ _ _ frame)(source_frame_memory _ _ _ _ _ _ frame)
   (source_site_lower _ _ _ site)(source_site_upper _ _ _ site)(source_site_step _ _ _ site)
   (source_site_induction _ _ _ site)(source_site_carry _ _ _ site)(source_site_seed _ _ _ site)(source_site_result _ _ _ site)
   (source_site_body _ _ _ site)(source_frame_lower _ _ _ _ _ _ frame)(source_frame_upper _ _ _ _ _ _ frame)
   (source_frame_loop_environment _ _ _ _ _ _ frame)(source_frame_memory _ _ _ _ _ _ frame)
   (source_frame_bounds _ _ _ _ _ _ frame)(original_half_dot_frame_seed _ _ _ site _ _ _ _ _ frame)
   (source_frame_loop_reached _ _ _ _ _ _ frame))as[values[Run Bound]].
 destruct(collect_original_half_dot_complete (source_site_body _ _ _ site)(source_site_carry _ _ _ site)(source_site_form _ _ _ site)
   (source_frame_body_fuel _ _ _ _ _ _ frame)(source_frame_body_fuel _ _ _ _ _ _ frame)iw cfg context
   (source_frame_parent _ _ _ _ _ _ frame)(source_site_induction _ _ _ site)
   (source_frame_lower _ _ _ _ _ _ frame)(source_frame_upper _ _ _ _ _ _ frame)source_half_dot_zero
   (source_frame_memory _ _ _ _ _ _ frame)values(source_frame_memory _ _ _ _ _ _ frame)
   (source_site_described _ _ _ site)Run)as[samples[result[Values Collected]]].
 subst values;cbn[bind_runtime_values]in Bound.
 destruct(bind_fresh(source_frame_parent _ _ _ _ _ _ frame)(source_site_result _ _ _ site)result)
   as[bound|reason| |reason|reason]eqn:Fresh;cbn[bind_execution bind_runtime_values]in Bound;try discriminate.
 inversion Bound;subst bound.
 pose proof(bind_fresh_lookup _ _ _ _ Fresh)as Lookup.
 rewrite(source_frame_loop_result _ _ _ _ _ _ frame)in Lookup;inversion Lookup;subst result;exact Run.
Qed.

Definition project_original_half_dot_recipe_context original descriptor samples:numerical_recipe_context :=
  {|recipe_context_source:=original;
    recipe_context_dots:=match source_half_dot_norm samples with
      | Some norm=>[(context_descriptor_dot_path descriptor,(source_half_dot_count samples,norm))]|None=>[] end;
    recipe_context_guards:=[(context_descriptor_finite_path descriptor,source_half_dot_finiteb samples)]|}.
Definition produce_checked_original_half_dot_context {original iw selector}(site:checked_original_half_dot_site original iw selector)
  cfg context fuel input : execution_outcome numerical_recipe_context :=
  bind_execution(attach_arguments(decoded_function_parameters(source_site_kernel _ _ _ site))(input_values input))
    (fun arguments=>bind_execution(eval_instruction_prefix fuel iw cfg context(source_site_prefix _ _ _ site)
      (argument_environment arguments)(listed_memory(input_caller input)))
      (fun '(remaining,(parent,memory))=>bind_execution(original_half_dot_source_bounds iw parent
        (source_site_lower _ _ _ site)(source_site_upper _ _ _ site)(source_site_step _ _ _ site))
        (fun '(lower,upper)=>bind_execution(collect_original_half_dot_operand_prefixes (Z.to_nat(upper-lower))
          (source_site_form _ _ _ site)(Nat.pred remaining) iw cfg context parent(source_site_induction _ _ _ site)
          (source_site_carry _ _ _ site) lower memory)
          (fun samples=>Returned(project_original_half_dot_recipe_context original(original_half_dot_site_descriptor site)samples))))).

Definition original_half_dot_frame_samples {original iw selector}(site:checked_original_half_dot_site original iw selector)
 cfg context fuel input slot(frame:original_half_dot_output_frame site cfg context fuel input slot) samples : Prop :=
 collect_original_half_dot_operand_prefixes
   (Z.to_nat(source_frame_upper _ _ _ _ _ _ frame-source_frame_lower _ _ _ _ _ _ frame))
   (source_site_form _ _ _ site)(source_frame_body_fuel _ _ _ _ _ _ frame) iw cfg context
   (source_frame_parent _ _ _ _ _ _ frame)(source_site_induction _ _ _ site)(source_site_carry _ _ _ site)
   (source_frame_lower _ _ _ _ _ _ frame)(source_frame_memory _ _ _ _ _ _ frame)=Returned samples.

Definition original_half_dot_context_relations {original iw selector}(site:checked_original_half_dot_site original iw selector)
 cfg context fuel : source_numerical_context_relations :=
 {|context_output_fact:=fun source input slot=>source=original /\
     exists frame:original_half_dot_output_frame site cfg context fuel input slot,True;
   context_dot_fact:=fun source input slot path count norm=>source=original /\
     path=original_half_dot_site_dot_path site /\
     exists(frame:original_half_dot_output_frame site cfg context fuel input slot) samples terms,
       original_half_dot_frame_samples site cfg context fuel input slot frame samples /\
       source_half_dot_terms samples=Some terms /\count=List.length samples /\norm=half_dot_term_norm terms;
   context_guard_fact:=fun source input slot path flag=>source=original /\
     path=original_half_dot_site_finite_path site /\
     exists(frame:original_half_dot_output_frame site cfg context fuel input slot) samples,
       original_half_dot_frame_samples site cfg context fuel input slot frame samples /\flag=source_half_dot_finiteb samples|}.

Theorem original_half_dot_frame_produces_samples : forall original iw selector(site:checked_original_half_dot_site original iw selector)
 cfg context fuel input slot(frame:original_half_dot_output_frame site cfg context fuel input slot),
 exists samples,original_half_dot_frame_samples site cfg context fuel input slot frame samples /\
   half_dot_fold_trace iw(half_dot_suffix(source_site_form _ _ _ site))source_half_dot_zero samples(source_frame_result _ _ _ _ _ _ frame) /\
   map fst samples=half_dot_iteration_indices(source_frame_lower _ _ _ _ _ _ frame)
     (Z.to_nat(source_frame_upper _ _ _ _ _ _ frame-source_frame_lower _ _ _ _ _ _ frame)) /\
   source_half_dot_count samples=Z.to_nat(source_frame_upper _ _ _ _ _ _ frame-source_frame_lower _ _ _ _ _ _ frame).
Proof.
 intros original iw selector site cfg context fuel input slot frame.
 destruct(collect_original_half_dot_complete (source_site_body _ _ _ site)(source_site_carry _ _ _ site)(source_site_form _ _ _ site)
   (source_frame_body_fuel _ _ _ _ _ _ frame)(source_frame_body_fuel _ _ _ _ _ _ frame)iw cfg context
   (source_frame_parent _ _ _ _ _ _ frame)(source_site_induction _ _ _ site)
   (source_frame_lower _ _ _ _ _ _ frame)(source_frame_upper _ _ _ _ _ _ frame)source_half_dot_zero
   (source_frame_memory _ _ _ _ _ _ frame)[source_frame_result _ _ _ _ _ _ frame](source_frame_memory _ _ _ _ _ _ frame)
   (source_site_described _ _ _ site)(source_frame_original_fold _ _ _ _ _ _ frame)) as [samples [result [Values Collected]]].
 inversion Values;subst result.
 destruct(collect_original_half_dot_sound _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
   (source_site_described _ _ _ site) Collected) as [_ [_ [Trace [Indices Count]]]].
 exists samples;split.
 - unfold original_half_dot_frame_samples;eapply original_half_dot_prefixes_match_trace;
     [apply source_site_described|apply source_site_left_independent|apply source_site_right_independent|exact Collected].
 - split;[exact Trace|]. split;[exact Indices|exact Count].
Qed.

Theorem recipe_lookup_singleton : forall A path key(value:A),
 recipe_lookup path [(key,value)]=Some value <->path=key.
Proof.
 intros;cbn[recipe_lookup];destruct(recipe_path_eqb path key)eqn:Equal.
 - apply recipe_path_eqb_spec in Equal;split;intros;exact Equal||reflexivity.
 - split;[discriminate|intros ->;pose proof(proj2(recipe_path_eqb_spec key key)eq_refl);congruence].
Qed.
Theorem project_original_half_dot_context_meaning : forall original iw selector(site:checked_original_half_dot_site original iw selector)
 cfg context fuel input slot(frame:original_half_dot_output_frame site cfg context fuel input slot) samples,
 original_half_dot_frame_samples site cfg context fuel input slot frame samples ->
 source_indexed_recipe_context original
   (source_context_meaning(original_half_dot_context_relations site cfg context fuel)) input slot
   (project_original_half_dot_recipe_context original(original_half_dot_site_descriptor site)samples).
Proof.
 intros original iw selector site cfg context fuel input slot frame samples Samples.
 split;[reflexivity|]. unfold source_context_meaning;split.
 - cbn[original_half_dot_context_relations];split;[reflexivity|exists frame;exact I].
 - split.
   + intros path count norm Lookup.
     cbn[project_original_half_dot_recipe_context recipe_context_dots]in Lookup.
     unfold source_half_dot_norm in Lookup.
     destruct(source_half_dot_terms samples)as[terms|]eqn:Terms;cbn[option_map]in Lookup;
       [|cbn[recipe_lookup]in Lookup;discriminate].
     cbn[recipe_lookup]in Lookup.
     destruct(recipe_path_eqb path(context_descriptor_dot_path(original_half_dot_site_descriptor site)))eqn:Path;
       [|discriminate].
     inversion Lookup;subst count norm;apply recipe_path_eqb_spec in Path.
     cbn[original_half_dot_context_relations];split;[reflexivity|]. split;[exact Path|].
     exists frame,samples,terms;repeat split;assumption||reflexivity.
   + intros path flag Lookup.
     cbn[project_original_half_dot_recipe_context recipe_context_guards]in Lookup.
     cbn[recipe_lookup]in Lookup.
     destruct(recipe_path_eqb path(context_descriptor_finite_path(original_half_dot_site_descriptor site)))eqn:Path;
       [|discriminate].
     inversion Lookup;subst flag;apply recipe_path_eqb_spec in Path.
     cbn[original_half_dot_context_relations];split;[reflexivity|]. split;[exact Path|].
     exists frame,samples;auto.
Qed.
Theorem project_original_half_dot_policy_ready : forall original descriptor samples profile,
 source_context_policy_readyb(SourceDotPolicy profile)descriptor
   (project_original_half_dot_recipe_context original descriptor samples)=true.
Proof.
 intros;unfold source_context_policy_readyb;cbn[project_original_half_dot_recipe_context recipe_context_guards recipe_context_dots].
 assert(FinitePath:recipe_path_eqb(context_descriptor_finite_path descriptor)(context_descriptor_finite_path descriptor)=true)
   by(apply recipe_path_eqb_spec;reflexivity).
 assert(DotPath:recipe_path_eqb(context_descriptor_dot_path descriptor)(context_descriptor_dot_path descriptor)=true)
   by(apply recipe_path_eqb_spec;reflexivity).
 cbn[recipe_lookup];rewrite FinitePath.
 unfold source_half_dot_finiteb,source_half_dot_norm.
 destruct(source_half_dot_terms samples)as[terms|]eqn:Terms;[|reflexivity].
 cbn[option_map recipe_lookup];rewrite DotPath.
 apply Z.leb_le;apply half_dot_term_norm_nonnegative.
Qed.
Theorem original_half_dot_frame_context_sound : forall original iw selector(site:checked_original_half_dot_site original iw selector)
 cfg context fuel input slot(frame:original_half_dot_output_frame site cfg context fuel input slot),
 exists samples,
   produce_checked_original_half_dot_context site cfg context fuel input=
     Returned(project_original_half_dot_recipe_context original(original_half_dot_site_descriptor site)samples) /\
   source_indexed_recipe_context original(source_context_meaning(original_half_dot_context_relations site cfg context fuel))
     input slot(project_original_half_dot_recipe_context original(original_half_dot_site_descriptor site)samples) /\
   half_dot_fold_trace iw(half_dot_suffix(source_site_form _ _ _ site))source_half_dot_zero samples(source_frame_result _ _ _ _ _ _ frame) /\
   source_half_dot_count samples=Z.to_nat(source_frame_upper _ _ _ _ _ _ frame-source_frame_lower _ _ _ _ _ _ frame).
Proof.
 intros original iw selector site cfg context fuel input slot frame.
 destruct(original_half_dot_frame_produces_samples _ _ _ site _ _ _ _ _ frame)as[samples[Samples[Trace[Indices Count]]]].
 exists samples;split.
 - unfold produce_checked_original_half_dot_context.
   rewrite(source_frame_arguments_attached _ _ _ _ _ _ frame);cbn[bind_execution].
   rewrite(source_frame_prefix_reached _ _ _ _ _ _ frame);cbn[bind_execution Nat.pred].
   rewrite(source_frame_bounds _ _ _ _ _ _ frame);cbn[bind_execution].
   unfold original_half_dot_frame_samples in Samples;rewrite Samples;reflexivity.
 - split;[eapply project_original_half_dot_context_meaning;exact Samples|]. split;assumption.
Qed.

Theorem checked_original_half_dot_site_correspondence : forall original iw selector
 (site:checked_original_half_dot_site original iw selector),
 selected_kernel_corresponds iw original(source_site_module _ _ _ site)selector(source_site_kernel _ _ _ site).
Proof.
 intros;eapply select_decoded_kernel_sound;
 [eapply decode_normalized_module_sound;apply source_site_decoded|apply source_site_selected].
Qed.
Theorem original_half_dot_frame_samples_trace : forall original iw selector(site:checked_original_half_dot_site original iw selector)
 cfg context fuel input slot(frame:original_half_dot_output_frame site cfg context fuel input slot)samples,
 original_half_dot_frame_samples site cfg context fuel input slot frame samples ->
 half_dot_fold_trace iw(half_dot_suffix(source_site_form _ _ _ site))source_half_dot_zero samples(source_frame_result _ _ _ _ _ _ frame) /\
 map fst samples=half_dot_iteration_indices(source_frame_lower _ _ _ _ _ _ frame)
   (Z.to_nat(source_frame_upper _ _ _ _ _ _ frame-source_frame_lower _ _ _ _ _ _ frame)) /\
 source_half_dot_count samples=Z.to_nat(source_frame_upper _ _ _ _ _ _ frame-source_frame_lower _ _ _ _ _ _ frame).
Proof.
 intros original iw selector site cfg context fuel input slot frame samples Samples.
 destruct(original_half_dot_frame_produces_samples _ _ _ site _ _ _ _ _ frame)as[actual[Actual Rest]].
 unfold original_half_dot_frame_samples in Samples,Actual;rewrite Samples in Actual;inversion Actual;subst actual;exact Rest.
Qed.
Theorem original_half_dot_frame_context_limit : forall original iw selector(site:checked_original_half_dot_site original iw selector)
 cfg context fuel input slot(frame:original_half_dot_output_frame site cfg context fuel input slot)profile,
 exists recipe_context budget,
 produce_checked_original_half_dot_context site cfg context fuel input=Returned recipe_context /\
 source_indexed_recipe_context original(source_context_meaning(original_half_dot_context_relations site cfg context fuel))
   input slot recipe_context /\
 evaluate_numerical_recipe(source_context_limit_recipe(SourceDotPolicy profile)(original_half_dot_site_descriptor site))recipe_context=Some budget /\
 source_context_policy_meaning(original_half_dot_context_relations site cfg context fuel)original(SourceDotPolicy profile)
   (original_half_dot_site_descriptor site)input slot budget.
Proof.
 intros original iw selector site cfg context fuel input slot frame profile.
 destruct(original_half_dot_frame_context_sound _ _ _ site _ _ _ _ _ frame)as[samples[Produced[Indexed Rest]]].
 destruct(@source_context_ready_limit (original_half_dot_context_relations site cfg context fuel)original(SourceDotPolicy profile)
   (original_half_dot_site_descriptor site)input slot
   (project_original_half_dot_recipe_context original(original_half_dot_site_descriptor site)samples)
   (proj2 Indexed)(project_original_half_dot_policy_ready original(original_half_dot_site_descriptor site)samples profile))
   as[budget[Evaluated Meaning]].
 exists(project_original_half_dot_recipe_context original(original_half_dot_site_descriptor site)samples),budget;auto.
Qed.
Theorem original_half_dot_context_output_requires_source_focus : forall original iw selector(site:checked_original_half_dot_site original iw selector)
 cfg context fuel source input slot,
 context_output_fact(original_half_dot_context_relations site cfg context fuel)source input slot ->
 source=original /\exists(frame:original_half_dot_output_frame site cfg context fuel input slot),
   eval_region_in_context fuel iw cfg context ReturnExit []
     (decoded_body(decoded_function_region(source_site_kernel _ _ _ site)))
     (argument_environment(source_frame_arguments _ _ _ _ _ _ frame))(listed_memory(input_caller input))=
     Returned([],source_frame_final _ _ _ _ _ _ frame) /\
   eval_instruction_in_context iw cfg context(Nat.pred(source_frame_store_fuel _ _ _ _ _ _ frame))
     (eval_region_in_context(Nat.pred(source_frame_store_fuel _ _ _ _ _ _ frame))iw cfg context)
     (original_half_dot_site_store site)(source_frame_store_environment _ _ _ _ _ _ frame)(source_frame_memory _ _ _ _ _ _ frame)=
     Returned(source_frame_store_environment _ _ _ _ _ _ frame,source_frame_final _ _ _ _ _ _ frame) /\
   output_format slot=Binary16 /\
   output_allocation slot=view_allocation(source_frame_output_descriptor _ _ _ _ _ _ frame) /\
   resolve_memref_access iw(source_frame_output_descriptor _ _ _ _ _ _ frame)(source_frame_output_arguments _ _ _ _ _ _ frame)=
     Returned(output_offset slot).
Proof.
 intros original iw selector site cfg context fuel source input slot[Source[frame _]].
 split;[exact Source|]. exists frame;repeat split;
 [exact(source_frame_original_complete _ _ _ _ _ _ frame)|exact(source_frame_store_reached _ _ _ _ _ _ frame)|
  exact(source_frame_output_format _ _ _ _ _ _ frame)|exact(source_frame_output_allocation _ _ _ _ _ _ frame)|
  exact(source_frame_output_resolved _ _ _ _ _ _ frame)].
Qed.

