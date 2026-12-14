(** * Universal two-loop collective admission for checked vector preparation.
    Original caller facts establish actual group and scalar-tail headers.
    All reachable schedules use shared safety and source-access origins. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR NormalizedDeclarations.
From Kcert.Spec.target Require Import Launch Baseline.
From Kcert.Spec.machine Require Import ByteMemory FiniteMemory KernelArguments LaunchContext ThreadStep Interleaving Barrier
  CompactParticipants SingleThread FixedViews NormalizedInvocation Invocation SourceInitialization Progress PhaseAdmission AddressBinding.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import base.BoundedEnvironment admission.ArgumentAdmission execution.IterationControl execution.IterationFootprints prefix.PurePrefix prefix.PurePrefixCorrespondence base.LaunchInitialization admission.MappedCollectiveAdmission execution.SequentialIterationControl collective.SequentialIterationCollectiveProgress.
From Kcert.Forms.loop_vectorize Require Import VectorTemplateCheck VectorTemplateForward VectorSourceScope VectorGroupHeader.
From Kcert.Analyses Require Import affine.GridStride vector.VectorExpandedLanePlan.
From Kcert.Framework Require Import SourceInputContract SourceFamily SourceLaunch SourcePass.
From Kcert.Forms.loop_parallelize Require Import Rewrite Generated.
From Kcert.Forms.loop_vectorize Require Import Description Decoded Preparation Facts Invocation Reference RuntimeFacts ReferenceRuntime
  Executor Prefix Headers Control Progress Collective.
Import ListNotations.
Open Scope Z_scope.

Theorem prepared_vector_phase_certificate : forall target source selector schema checked parameters
    (prepared:vector_preparation target source selector schema checked parameters) values entries invocation,
  input_contract_valid (source_contract_index target) (source_contract_memory target)
    (map snd (checked_parameters _ _ _ _ checked)) schema values entries -> caller_globalsb entries=true ->
  prepare_source_invocation target (vector_next_source _ _ _ _ _ _ prepared) selector
    (source_launch_input (vector_prepared_plan _ _ _ _ _ _ prepared) (serial_input values entries))=Returned invocation ->
  phase_source_certificate (prepared_initial invocation).
Proof.
  intros target source selector schema checked parameters prepared values entries invocation Hi Hglobals Ep.
  set (description:=vector_mapped_data _ (vector_original_form _ _ _ _ _ _ prepared)).
  set (fresh:=vector_fresh _ _ _ _ _ _ prepared).
  set (width:=vector_prepared_width _ _ _ _ _ _ prepared).
  pose proof (prepared_vector_width_cases _ _ _ _ _ _ prepared) as Hwidth;fold width in Hwidth.
  assert (Hwidth_positive:(0<width)%nat) by lia.
  set (result:=vector_template _ _ _ _ _ _ prepared).
  set (expanded:=vector_template_expanded result).
  set (erased:=vector_template_erased result).
  set (grid:=dim_x (launch_grid (source_plan_shape (vector_prepared_plan _ _ _ _ _ _ prepared)))).
  set (block:=dim_x (launch_block (source_plan_shape (vector_prepared_plan _ _ _ _ _ _ prepared)))).
  assert (Eshape:source_plan_shape (vector_prepared_plan _ _ _ _ _ _ prepared)=parallel_shape grid block)
    by (exact (proj1 (vector_one_dimensional_shape_exact _ (vector_shape_checked _ _ _ _ _ _ prepared)))).
  set (settings:=baseline_settings target (parallel_shape grid block)).
  destruct (prepared_vector_reference_runtime _ _ _ _ _ _ prepared grid block values entries Eshape Hi Hglobals)
    as [arguments [context [first [count [body_fuel [reference_memory [Earguments [Hreference [Efirst [Bcount [Hcount [Hstride [Hlast Hreference_run]]]]]]]]]]]]].
  fold description in Efirst,Bcount.
  destruct (prepared_vector_initialized _ _ _ _ _ _ prepared _ _ Hi Hglobals)
    as [actual [attached [Eactual [Eattached Estate]]]].
  rewrite Ep in Eactual;inversion Eactual;subst actual.
  rewrite <-(vector_parameters_equal _ _ _ _ _ _ prepared),Earguments in Eattached;inversion Eattached;subst attached.
  destruct (prepared_vector_scope_facts _ _ _ _ _ _ prepared)
    as [Hprefix [Hupper [Hinduction [Hbody [Hfresh [Hparameters Hunique]]]]]].
  fold description fresh in Hprefix,Hupper,Hinduction,Hbody,Hfresh,Hparameters,Hunique.
  destruct (prepared_vector_actual_template _ _ _ _ _ _ prepared) as [Etemplate [Hunused Ebody]].
  fold description fresh width result expanded in Etemplate,Ebody.
  destruct (prepared_vector_footprints _ _ _ _ _ _ prepared) as [footprints [Efoot Hfoot_independent]].
  fold description in Efoot.
  destruct (vector_source_local_scope _ _ _ _ _ _ _ _ Earguments Hunique Efirst) as [Hfree Hnone].
  assert (Hinitial:parameter_environment (checked_parameters _ _ _ _ checked) values (argument_environment arguments)).
  { eapply attached_parameter_environment;[exact (NoDup_app_remove_r _ _ Hunique)|exact Earguments]. }
  assert (Hgroups:0<=count/Z.of_nat width) by (apply Z.div_pos;lia).
  assert (Hfull:Z.of_nat width*(count/Z.of_nat width)<=count).
  { pose proof (Z.div_mod count (Z.of_nat width) ltac:(lia));pose proof (Z.mod_pos_bound count (Z.of_nat width) ltac:(lia));lia. }
  assert (Hheaders:forall current parent,check_bound_launch_context (settings_limits settings) (settings_shape settings) current=Returned tt ->
    eval_pure_prefix (launch_index_width (settings_limits settings)) (PhysicalContext (settings_limits settings) current)
      (vector_decoded_full_prefix width fresh description) (argument_environment arguments)=Returned parent ->
    sequential_loop_headers (launch_index_width (settings_limits settings)) (grid_stride grid block)
      (vector_checked_loops width fresh description expanded (parallel_context_owner block) (count/Z.of_nat width) count current) parent /\
    parent (fresh+width)%nat=Some (ScalarBinding (Bits Index (Z.of_nat width))) /\
    vector_constant_bindings (vector_decoded_constants width fresh) 0 parent /\
    vector_divisor_bindings (vector_decoded_divisors description) parent).
  { intros current parent Hcurrent Eparent.
    destruct (vector_actual_prefix_headers width description fresh (checked_parameters _ _ _ _ checked) values arguments
      (settings_limits settings) grid block (PhysicalContext (settings_limits settings) context) current first parent count expanded
      Hwidth Hprefix Hfresh Hupper Hinduction Hparameters Hunique Earguments Hreference Hcurrent Efirst Bcount Hcount Hstride Hlast Eparent)
      as [Hagree [Hsaved [Hheaders Hscope]]].
    destruct Hsaved as [Hbounded [Hparameters_actual [Bfour [Bconstants Bdivisors]]]].
    split;[exact Hheaders|];split;[exact Bfour|];split;[exact Bconstants|exact Bdivisors]. }
  assert (Hconditions:sequential_collective_progress_conditions settings (vector_decoded_full_prefix width fresh description)
    (argument_environment arguments) (vector_checked_loops width fresh description expanded (parallel_context_owner block) (count/Z.of_nat width) count)
    (grid_stride grid block)
    (fun current=>vector_two_loop_progress width (checked_parameters _ _ _ _ checked) values
      (vector_original_induction description) (vector_original_body description) fresh (fresh+width+6)%nat
      (vector_decoded_local_ids description) (fresh+width+4)%nat (fresh+width+5)%nat (launch_index_width (settings_limits settings))
      (PhysicalContext (settings_limits settings) current))).
  { eapply vector_candidate_progress_conditions;try reflexivity;try eassumption;try lia.
    - exact (vector_macro_order_checked _ _ _ _ _ _ prepared).
    - intros current Hcurrent;eapply parallel_context_owner_range;exact Hcurrent. }
  assert (Hsettings:collective_settings (prepared_initial invocation)=settings) by (rewrite Estate,Eshape;reflexivity).
  destruct (prepared_source_initial_valid _ _ _ _ _ Ep) as [[Hvalid Hgrid] Hpositive].
  eapply vector_two_loop_phase_certificate with (parameters:=checked_parameters _ _ _ _ checked) (schema:=schema)
    (values:=values) (entries:=entries) (lower:=(vector_mapping_base description+5)%nat)
    (upper:=vector_original_upper description) (step:=(vector_mapping_base description+6)%nat)
    (induction:=vector_original_induction description) (body:=vector_original_body description)
    (bound:=fresh) (fresh:=(fresh+width+6)%nat) (local_ids:=vector_decoded_local_ids description)
    (group:=(fresh+width+4)%nat) (element:=(fresh+width+5)%nat) (prefix:=vector_decoded_full_prefix width fresh description)
    (initial_environment:=argument_environment arguments)
    (group_loop:=fun current=>vector_checked_group_loop width fresh description expanded (parallel_context_owner block current) (count/Z.of_nat width))
    (tail_loop:=fun current=>vector_checked_tail_loop width fresh description (parallel_context_owner block current) (count/Z.of_nat width) count)
    (owner:=parallel_context_owner block) (stride:=grid_stride grid block) (groups:=count/Z.of_nat width);
    try reflexivity;try lia;try assumption.
  - rewrite Hsettings;exact Hi.
  - exact (vector_independence_checked _ _ _ _ _ _ prepared).
  - rewrite Hsettings;intros current Hcurrent;eapply parallel_context_owner_range;exact Hcurrent.
  - rewrite Hsettings;intros a b Ha Hb Eowner;eapply parallel_context_owner_injective;[exact Ha|exact Hb|exact Eowner].
  - eapply prepared_vector_collective_invariant;[exact Hi|exact Hglobals|exact Ep|constructor].
  - rewrite Hsettings;exact Hconditions.
  - rewrite Estate,Eshape,Ebody.
    apply sequential_collective_progress_initial.
    + pose proof (checked_contexts_bound _ _
        (initialization_contexts_checked _ _ _ _ (vector_initialization _ _ _ _ _ _ prepared))) as Hcontexts.
      rewrite Eshape in Hcontexts;exact Hcontexts.
    + intros current Hin;apply vector_checked_loops_region.
Qed.

Definition prepared_vector_admitted target source selector schema checked parameters
    (prepared:vector_preparation target source selector schema checked parameters)
    : admitted_launch_source target (vector_next_source _ _ _ _ _ _ prepared) selector schema.
Proof.
  refine {|launch_source_contract:=vector_next_contract _ _ _ _ _ _ prepared;
    launch_source_plan:=vector_prepared_plan _ _ _ _ _ _ prepared|}.
  - destruct (source_stage_nonempty _ _ _ _ checked) as [input Hinput].
    destruct Hinput as [values [entries [Einput [Hi Hglobals]]]];subst input.
    exists (serial_input values entries);exists values,entries;split;[reflexivity|];split;[|exact Hglobals].
    unfold decoded_input_contract in Hi|-*;rewrite <-(vector_parameters_equal _ _ _ _ _ _ prepared);exact Hi.
  - intros input [values [entries [Einput [Hi Hglobals]]]];subst input.
    unfold decoded_input_contract in Hi;rewrite <-(vector_parameters_equal _ _ _ _ _ _ prepared) in Hi.
    destruct (prepared_vector_initialized _ _ _ _ _ _ prepared _ _ Hi Hglobals)
      as [invocation [arguments [Einvocation Hrest]]];exists invocation;exact Einvocation.
  - intros input invocation [values [entries [Einput [Hi Hglobals]]]] Ep;subst input.
    unfold decoded_input_contract in Hi;rewrite <-(vector_parameters_equal _ _ _ _ _ _ prepared) in Hi.
    eapply prepared_vector_phase_certificate;[exact Hi|exact Hglobals|exact Ep].
Defined.
