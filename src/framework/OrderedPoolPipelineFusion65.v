(** Checked original #65 pool fusion for actual exact source components and caller arguments. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import ExecutionOutcome FloatingBits FloatingValue RuntimeBinding RuntimeMemory
  RuntimeTypes Scalar StructuredIR NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory FiniteMemory KernelArguments Memref
  RankedLayout LaunchContext MemoryEquivalence NormalizedInvocation SerialInvocation.
From Kcert.Analyses.execution Require Import IterationControl RegionComparison.
From Kcert.Framework Require Import SourcePipeline SourcePipelineFusion OrderedPoolPipelineActivity.
From Kcert.Spec.contract Require Import SourceGuarantee.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax.
From Kcert.Spec.target Require Import Baseline.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses.base Require Import InitializationEvidence.
From Kcert.Analyses.memory Require Import InitializedCallerTransport.
From Kcert.Analyses.samefusion Require Import OrderedPoolTapTrace SameIndexMemory OrderedPoolCanonical65
  OrderedPoolKernelPair65.
Import ListNotations.
Open Scope nat_scope.

Record opc65_roles := {
  opc65_input_arg : nat;
  opc65_bias_arg : nat;
  opc65_pool_arg : nat;
  opc65_result_arg : nat
}.

Definition opc65_roles_check original reduce fused : option opc65_roles :=
  match original,reduce,fused with
  | [PipelineArgument input; PipelineArgument bias; PipelineArgument pool;_],
    [PipelineArgument poolB;PipelineArgument output;_],
    [PipelineArgument inputF;PipelineArgument biasF;PipelineArgument poolF;PipelineArgument outputF;_] =>
      if Nat.eqb pool poolB && Nat.eqb input inputF && Nat.eqb bias biasF &&
         Nat.eqb pool poolF && Nat.eqb output outputF
      then Some {| opc65_input_arg:=input; opc65_bias_arg:=bias;
                   opc65_pool_arg:=pool; opc65_result_arg:=output |} else None
  | _,_,_ => None
  end.

Lemma opc65_roles_check_sound a b f roles :
  opc65_roles_check a b f = Some roles ->
  exists rows images fused_images,
    a = [PipelineArgument (opc65_input_arg roles);PipelineArgument (opc65_bias_arg roles);
         PipelineArgument (opc65_pool_arg roles);rows] /\
    b = [PipelineArgument (opc65_pool_arg roles);PipelineArgument (opc65_result_arg roles);images] /\
    f = [PipelineArgument (opc65_input_arg roles);PipelineArgument (opc65_bias_arg roles);
         PipelineArgument (opc65_pool_arg roles);PipelineArgument (opc65_result_arg roles);fused_images].
Proof.
  destruct a as [|[input|] [|[bias|] [|[pool|] [|rows [|]]]]]; try discriminate.
  destruct b as [|[poolB|] [|[output|] [|images [|]]]]; try discriminate.
  destruct f as [|[inputF|] [|[biasF|] [|[poolF|] [|[outputF|] [|fused_images [|]]]]]]; try discriminate.
  cbn [opc65_roles_check].
  destruct (Nat.eqb pool poolB && Nat.eqb input inputF && Nat.eqb bias biasF &&
      Nat.eqb pool poolF && Nat.eqb output outputF) eqn:Linked; try discriminate.
  intros Equal; injection Equal as <-.
  repeat rewrite andb_true_iff in Linked.
  destruct Linked as [[[[P I] B] F] O]; apply Nat.eqb_eq in P,I,B,F,O; subst.
  exists rows,images,fused_images; repeat split; reflexivity.
Qed.

Definition opc65_argument_view values position :=
  match nth_error values position with
  | Some (FloatingMemrefBinding Binary32 view) => Some view
  | _ => None
  end.

Lemma opc65_argument_view_sound values position view :
  opc65_argument_view values position = Some view ->
  nth_error values position = Some (FloatingMemrefBinding Binary32 view).
Proof.
  unfold opc65_argument_view.
  destruct (nth_error values position) as [[scalar|view0|floating|f layout]|] eqn:Value; try discriminate.
  destruct f; intros Check; try discriminate; now injection Check as <-.
Qed.


Definition opc65_dense_viewb view :=
  match view_element view with
  | Store32 => Z.eqb (view_offset view) 0 && z_list_eqb (view_strides view) [1%Z]
  | _ => false
  end.

Lemma opc65_dense_view_sound view : opc65_dense_viewb view = true -> opc65_dense_view view.
Proof.
  unfold opc65_dense_viewb,opc65_dense_view.
  destruct (view_element view) eqn:Width; try discriminate.
  intros Check; apply andb_true_iff in Check as [Offset Strides].
  apply Z.eqb_eq in Offset; apply z_list_eqb_spec in Strides; auto.
Qed.

Definition opc65_separated first second := negb (Nat.eqb (view_allocation first) (view_allocation second)).

Lemma opc65_separated_sound first second : opc65_separated first second = true ->
  view_allocation first <> view_allocation second.
Proof. unfold opc65_separated; rewrite negb_true_iff,Nat.eqb_neq; tauto. Qed.

Definition opc65_caller_view_check input bias pooled output :=
  forallb opc65_dense_viewb [input;bias;pooled;output] &&
  opc65_separated input pooled && opc65_separated bias pooled && opc65_separated output pooled &&
  opc65_separated input output && opc65_separated bias output.

Lemma opc65_caller_view_check_sound input bias pooled output :
  opc65_caller_view_check input bias pooled output = true ->
  opc65_dense_view pooled /\ opc65_dense_view output /\
  view_allocation input <> view_allocation pooled /\
  view_allocation bias <> view_allocation pooled /\
  view_allocation output <> view_allocation pooled /\
  view_allocation input <> view_allocation output /\
  view_allocation bias <> view_allocation output.
Proof.
  unfold opc65_caller_view_check; repeat rewrite andb_true_iff.
  intros [[[[[Views InputPool] BiasPool] OutputPool] InputOutput] BiasOutput].
  rewrite forallb_forall in Views.
  repeat split; try (apply opc65_separated_sound; assumption);
    apply opc65_dense_view_sound,Views; cbn; auto.
Qed.

Definition opc65_dead_argument pooled binding :=
  match runtime_view_layout binding with
  | Some view=>opc65_separated view pooled
  | None=>true
  end.

Definition opc65_dead_afterb pooled values later :=
  forallb (fun bindings =>
    match bind_pipeline_arguments bindings values with
    | Some args=>forallb (opc65_dead_argument pooled) args
    | None=>false
    end) later.

Theorem opc65_dead_after_sound pooled values later :
  opc65_dead_afterb pooled values later = true ->
  forall bindings args binding view,
    In bindings later -> bind_pipeline_arguments bindings values = Some args ->
    In binding args -> runtime_view_layout binding = Some view ->
    view_allocation view <> view_allocation pooled.
Proof.
  unfold opc65_dead_afterb; rewrite forallb_forall.
  intros Dead bindings args binding view Member Bound Used Layout.
  specialize (Dead _ Member); rewrite Bound,forallb_forall in Dead.
  specialize (Dead _ Used); unfold opc65_dead_argument in Dead; rewrite Layout in Dead.
  now apply opc65_separated_sound.
Qed.

Lemma opc65_parameter_lookup parameters args env number id value :
  nth_error (map fst parameters) number = Some id ->
  parameter_environment parameters args env ->
  nth_error args number = Some value -> env id = Some value.
Proof.
  rewrite nth_error_map.
  destruct (nth_error parameters number) as [[name ty]|] eqn:Formal; try discriminate.
  intros Id Bind Actual; cbn in Id; injection Id as <-.
  destruct (Bind _ _ _ Formal) as [actual [Arg Env]].
  now rewrite Actual in Arg; injection Arg as <-.
Qed.

Definition opc65_component_ids target component :=
  map fst (decoded_function_parameters (pipeline_component_kernel target component)).

Definition opc65_component_body target component :=
  decoded_body (decoded_function_region (pipeline_component_kernel target component)).

Definition opc65_components_check target producer reducer fused :=
  match source_contract_index target with
  | Index64 =>
      opc65_canonical_sources_check (opc65_component_body target producer)
        (opc65_component_body target reducer) (opc65_component_body target fused) &&
      nat_list_eqb (opc65_component_ids target producer) [0;1;2;3] &&
      nat_list_eqb (opc65_component_ids target reducer) [0;1;2] &&
      nat_list_eqb (opc65_component_ids target fused) [0;1;2;3;4]
  | Index32 => false
  end.

Theorem opc65_components_check_sound target producer reducer fused :
  opc65_components_check target producer reducer fused = true ->
  source_contract_index target = Index64 /\
  opc65_component_body target producer = wf_kernel opc65_pool_syntax /\
  opc65_component_body target reducer = wf_kernel opc65_channels_syntax /\
  opc65_component_body target fused = wf_kernel opc65_fused_syntax /\
  opc65_component_ids target producer = [0;1;2;3] /\
  opc65_component_ids target reducer = [0;1;2] /\
  opc65_component_ids target fused = [0;1;2;3;4].
Proof.
  unfold opc65_components_check; destruct (source_contract_index target) eqn:Width; try discriminate.
  repeat rewrite andb_true_iff.
  intros [[[Bodies A] B] F].
  destruct (opc65_canonical_sources_checked _ _ _ Bodies) as [BodyA [BodyB BodyF]].
  apply nat_list_eqb_spec in A,B,F.
  repeat split; assumption || reflexivity.
Qed.

Record opc65_bound_plan := {
  opc65_bound_roles : opc65_roles;
  opc65_bound_input : memref_descriptor;
  opc65_bound_bias : memref_descriptor;
  opc65_bound_pool : memref_descriptor;
  opc65_bound_output : memref_descriptor;
  opc65_bound_images : Z;
  opc65_bound_argsA : list runtime_binding;
  opc65_bound_argsB : list runtime_binding;
  opc65_bound_argsF : list runtime_binding
}.

Definition opc65_caller_check target (producer reducer fused:source_pipeline_component target) later values entries :=
  match opc65_roles_check (pipeline_arguments _ producer) (pipeline_arguments _ reducer) (pipeline_arguments _ fused),
    source_pipeline_arguments target [producer;reducer] values, bind_pipeline_arguments (pipeline_arguments _ fused) values with
  | Some roles, Some [argsA;argsB], Some argsF =>
      match opc65_activity argsA argsB argsF,
        opc65_argument_view values (opc65_input_arg roles), opc65_argument_view values (opc65_bias_arg roles),
        opc65_argument_view values (opc65_pool_arg roles), opc65_argument_view values (opc65_result_arg roles) with
      | Some images, Some input, Some bias, Some pooled, Some output =>
          match listed_memory entries (view_allocation output) with
          | Some _ =>
             if opc65_caller_view_check input bias pooled output &&
                opc65_dead_afterb pooled values (map (pipeline_arguments target) later)
             then Some {| opc65_bound_roles:=roles; opc65_bound_input:=input;opc65_bound_bias:=bias;
               opc65_bound_pool:=pooled; opc65_bound_output:=output;opc65_bound_images:=images;
               opc65_bound_argsA:=argsA;opc65_bound_argsB:=argsB;opc65_bound_argsF:=argsF |}
             else None
          | None=>None end
      | _,_,_,_,_ => None end
  | _,_,_=>None end.

Record opc65_bound_facts target (producer reducer fused:source_pipeline_component target) later values entries plan : Prop := {
  opc65_facts_args :
    source_pipeline_arguments target [producer;reducer] values = Some [opc65_bound_argsA plan;opc65_bound_argsB plan];
  opc65_facts_fused : bind_pipeline_arguments (pipeline_arguments _ fused) values = Some (opc65_bound_argsF plan);
  opc65_facts_activity : opc65_activity (opc65_bound_argsA plan) (opc65_bound_argsB plan) (opc65_bound_argsF plan) = Some (opc65_bound_images plan);
  opc65_facts_source_bindings : opc65_roles_check (pipeline_arguments _ producer)
     (pipeline_arguments _ reducer) (pipeline_arguments _ fused) = Some (opc65_bound_roles plan);
  opc65_facts_input_at : nth_error values (opc65_input_arg (opc65_bound_roles plan)) =
    Some (FloatingMemrefBinding Binary32 (opc65_bound_input plan));
  opc65_facts_bias_at : nth_error values (opc65_bias_arg (opc65_bound_roles plan)) =
    Some (FloatingMemrefBinding Binary32 (opc65_bound_bias plan));
  opc65_facts_pool_at : nth_error values (opc65_pool_arg (opc65_bound_roles plan)) =
    Some (FloatingMemrefBinding Binary32 (opc65_bound_pool plan));
  opc65_facts_output_at : nth_error values (opc65_result_arg (opc65_bound_roles plan)) =
    Some (FloatingMemrefBinding Binary32 (opc65_bound_output plan));
  opc65_facts_views : opc65_caller_view_check (opc65_bound_input plan)
    (opc65_bound_bias plan) (opc65_bound_pool plan) (opc65_bound_output plan) = true;
  opc65_facts_present : exists buffer, listed_memory entries (view_allocation (opc65_bound_output plan)) = Some buffer;
  opc65_facts_dead : opc65_dead_afterb (opc65_bound_pool plan) values (map (pipeline_arguments target) later) = true
}.

Theorem opc65_caller_check_sound target producer reducer fused later values entries plan :
  opc65_caller_check target producer reducer fused later values entries = Some plan ->
  opc65_bound_facts target producer reducer fused later values entries plan.
Proof.
  unfold opc65_caller_check.
  destruct (opc65_roles_check _ _ _) as [roles|] eqn:Roles; try discriminate.
  destruct (source_pipeline_arguments _ _ _) as [[|a [|b [|other rest]]]|] eqn:Args; try discriminate.
  destruct (bind_pipeline_arguments _ _) as [f|] eqn:F; try discriminate.
  destruct (opc65_activity a b f) as [images|] eqn:Activity; try discriminate.
  destruct (opc65_argument_view values (opc65_input_arg roles)) as [input|] eqn:Input; try discriminate.
  destruct (opc65_argument_view values (opc65_bias_arg roles)) as [bias|] eqn:Bias; try discriminate.
  destruct (opc65_argument_view values (opc65_pool_arg roles)) as [pool|] eqn:Pool; try discriminate.
  destruct (opc65_argument_view values (opc65_result_arg roles)) as [output|] eqn:Output; try discriminate.
  destruct (listed_memory entries (view_allocation output)) as [buffer|] eqn:Present; try discriminate.
  destruct (opc65_caller_view_check input bias pool output &&
    opc65_dead_afterb pool values (map (pipeline_arguments target) later)) eqn:Checks; try discriminate.
  intros Result; injection Result as <-.
  apply andb_true_iff in Checks as [Views Dead].
  apply opc65_argument_view_sound in Input,Bias,Pool,Output.
  constructor; cbn; try assumption; eauto.
Qed.

Lemma opc65_decode_argument parameters values prepared ids :
  map fst parameters=ids -> NoDup (map fst parameters) ->
  attach_arguments parameters values=Returned prepared ->
  forall index id value, nth_error ids index=Some id ->
    nth_error values index=Some value -> argument_environment prepared id=Some value.
Proof.
  intros Ids Unique Attach index id value Identity Value.
  eapply (opc65_parameter_lookup parameters values (argument_environment prepared) index id value); [now rewrite Ids|eapply attached_parameter_environment; eassumption|exact Value].
Qed.

Theorem opc65_canonical_pipeline_refines target (producer reducer fused:source_pipeline_component target)
    later values entries plan memoryF :
  opc65_components_check target producer reducer fused=true ->
  opc65_caller_check target producer reducer fused later values entries=Some plan ->
  source_pipeline_callers target [producer;reducer] [opc65_bound_argsA plan;opc65_bound_argsB plan] entries ->
  pipeline_component_callers target fused (opc65_bound_argsF plan) entries ->
  pipeline_component_outcome target false fused (opc65_bound_argsF plan) entries memoryF ->
  exists memory,
    source_pipeline_outcome target false [producer;reducer] [opc65_bound_argsA plan;opc65_bound_argsB plan] entries memory /\
    byte_memory_equiv_outside (view_allocation (opc65_bound_pool plan)) memory memoryF.
Proof.
  intros Structure Check Callers CallerF OutcomeF.
  destruct (opc65_components_check_sound _ _ _ _ Structure)
    as (Width & BodyA & BodyB & BodyF & IdsA & IdsB & IdsF).
  pose proof (opc65_caller_check_sound _ _ _ _ _ _ _ _ Check) as Facts.
  destruct plan as [roles input bias pooled output images argsA argsB argsF].
  destruct Facts as [Args BindF Activity RoleCheck Input Bias Pool Output Views [out_buffer Present] Dead].
  cbn in *.
  destruct (opc65_roles_check_sound _ _ _ _ RoleCheck) as (a_rows & b_images & f_images & BindingsA & BindingsB & BindingsF).
  destruct (opc65_activity_sound _ _ _ _ Activity) as (Images & RowsA & RowsB & RowsF).
  destruct (opc65_caller_view_check_sound _ _ _ _ Views)
    as (DenseP & DenseO & InputPool & BiasPool & OutputPool & InputOutput & BiasOutput).
  cbn [source_pipeline_arguments] in Args.
  destruct (bind_pipeline_arguments (pipeline_arguments target producer) values) as [a|] eqn:BindA; try discriminate.
  destruct (bind_pipeline_arguments (pipeline_arguments target reducer) values) as [b|] eqn:BindB; try discriminate.
  injection Args as <- <-.
  assert (BindRole : forall bindings arguments position slot view,
    bind_pipeline_arguments bindings values=Some arguments ->
    nth_error bindings position=Some (PipelineArgument slot) ->
    nth_error values slot=Some (FloatingMemrefBinding Binary32 view) ->
    nth_error arguments position=Some (FloatingMemrefBinding Binary32 view)).
  { intros bindings arguments position slot view Bound Slot Word.
    rewrite (bind_pipeline_arguments_nth _ _ _ _ _ Bound Slot). exact Word. }
  destruct (source_pipeline_complete target false [producer;reducer] [a;b] entries Callers) as [memory Pipeline].
  inversion Pipeline as [|componentA restA argumentsA followingA entriesA middle memoryA RunAOutcome Rest]; subst.
  inversion Rest as [|componentB restB argumentsB followingB entriesB middleB memoryB RunBOutcome End]; subst.
  inversion End as [entriesEnd memoryEnd EndEquiv|]; subst.
  destruct Callers as [CallerA [CallerB _]].
  pose proof (pipeline_original_initialized_extension _ _ _ _ _ CallerA RunAOutcome) as ExtMiddle.
  pose proof (pipeline_callers_refresh target [reducer] [b] entries middle (conj CallerB I) ExtMiddle) as [CallerB' _].
  pose proof (pipeline_original_initialized_extension _ _ _ _ _ CallerB' RunBOutcome) as ExtMiddleB.
  destruct (pipeline_component_run _ _ _ _ CallerA)
    as (preparedA & fuelA & finalA & UniqueA & AttachA & _ & Context & EvalA & ExtendA & OutA).
  destruct (pipeline_component_run _ _ _ _ CallerB')
    as (preparedB & fuelB & finalB & UniqueB & AttachB & _ & _ & EvalB & ExtendB & OutB).
  destruct (pipeline_component_run _ _ _ _ CallerF)
    as (preparedF & fuelF & finalF & UniqueF & AttachF & _ & _ & EvalF & ExtendF & OutF).
  pose proof (OutA _ RunAOutcome) as MemoryA.
  pose proof (OutB _ RunBOutcome) as MemoryB.
  pose proof (OutF _ OutcomeF) as MemoryF.
  assert (Refresh : byte_memory_equiv (listed_memory (refreshed_entries middle entries)) finalA).
  { eapply byte_memory_equiv_trans; [apply refreshed_memory_equiv;exact ExtMiddle|].
    eapply byte_memory_equiv_trans; [apply byte_memory_equiv_sym;exact MemoryA|].
    apply caller_result_extension; exact ExtendA. }
  unfold opc65_component_ids in IdsA,IdsB,IdsF.
  pose proof (opc65_decode_argument _ _ _ _ IdsA UniqueA AttachA) as FindA.
  pose proof (opc65_decode_argument _ _ _ _ IdsB UniqueB AttachB) as FindB.
  pose proof (opc65_decode_argument _ _ _ _ IdsF UniqueF AttachF) as FindF.
  assert (AInput : argument_environment preparedA 0=Some (FloatingMemrefBinding Binary32 input)).
  { apply (FindA 0); [reflexivity|eapply BindRole; [exact BindA|rewrite BindingsA;reflexivity|exact Input]]. }
  assert (ABias : argument_environment preparedA 1=Some (FloatingMemrefBinding Binary32 bias)).
  { apply (FindA 1); [reflexivity|eapply BindRole; [exact BindA|rewrite BindingsA;reflexivity|exact Bias]]. }
  assert (APool : argument_environment preparedA 2=Some (FloatingMemrefBinding Binary32 pooled)).
  { apply (FindA 2); [reflexivity|eapply BindRole; [exact BindA|rewrite BindingsA;reflexivity|exact Pool]]. }
  assert (ARows : argument_environment preparedA 3=Some (opc_index_word (64*images)%Z)).
  { now apply (FindA 3). }
  assert (BPool : argument_environment preparedB 0=Some (FloatingMemrefBinding Binary32 pooled)).
  { apply (FindB 0); [reflexivity|eapply BindRole; [exact BindB|rewrite BindingsB;reflexivity|exact Pool]]. }
  assert (BOutput : argument_environment preparedB 1=Some (FloatingMemrefBinding Binary32 output)).
  { apply (FindB 1); [reflexivity|eapply BindRole; [exact BindB|rewrite BindingsB;reflexivity|exact Output]]. }
  assert (BRows : argument_environment preparedB 2=Some (opc_index_word images)).
  { now apply (FindB 2). }
  assert (FInput : argument_environment preparedF 0=Some (FloatingMemrefBinding Binary32 input)).
  { apply (FindF 0); [reflexivity|eapply BindRole; [exact BindF|rewrite BindingsF;reflexivity|exact Input]]. }
  assert (FBias : argument_environment preparedF 1=Some (FloatingMemrefBinding Binary32 bias)).
  { apply (FindF 1); [reflexivity|eapply BindRole; [exact BindF|rewrite BindingsF;reflexivity|exact Bias]]. }
  assert (FOutput : argument_environment preparedF 3=Some (FloatingMemrefBinding Binary32 output)).
  { apply (FindF 3); [reflexivity|eapply BindRole; [exact BindF|rewrite BindingsF;reflexivity|exact Output]]. }
  assert (FRows : argument_environment preparedF 4=Some (opc_index_word images)).
  { now apply (FindF 4). }
  fold (opc65_component_body target producer) in EvalA.
  fold (opc65_component_body target reducer) in EvalB.
  fold (opc65_component_body target fused) in EvalF.
  rewrite Width,BodyA in EvalA; rewrite Width,BodyB in EvalB; rewrite Width,BodyF in EvalF.
  rewrite Width in Context.
  pose proof (opc65_canonical_kernel_pair (source_contract_memory target)
    (PhysicalContext (baseline_launch (selected_contract target)) serial_launch_context) input bias pooled output
    (argument_environment preparedA) (argument_environment preparedB) (argument_environment preparedF)
    fuelA fuelB fuelF (listed_memory entries) finalA (listed_memory (refreshed_entries middle entries)) finalB finalF images out_buffer
    Context Images DenseP DenseO InputPool BiasPool OutputPool InputOutput BiasOutput Present
    AInput ABias APool ARows BPool BOutput BRows FInput FBias FOutput FRows EvalA Refresh EvalB EvalF) as Related.
  assert (Left : byte_memory_equiv memory finalB).
  { eapply byte_memory_equiv_trans; [apply byte_memory_equiv_sym;exact EndEquiv|].
    eapply byte_memory_equiv_trans; [apply refreshed_memory_equiv;exact ExtMiddleB|].
    eapply byte_memory_equiv_trans; [apply byte_memory_equiv_sym;exact MemoryB|].
    apply caller_result_extension;exact ExtendB. }
  assert (Right : byte_memory_equiv finalF memoryF).
  { eapply byte_memory_equiv_trans; [apply byte_memory_equiv_sym,caller_result_extension;exact ExtendF|exact MemoryF]. }
  exists memory; split; [exact Pipeline|].
  intros id Other; eapply allocation_agree_trans; [exact (Left id)|].
  eapply allocation_agree_trans; [exact (Related id Other)|exact (Right id)].
Qed.

Definition ordered_pool_pipeline_check target producer reducer fused later values entries evidence :=
  if opc65_components_check target producer reducer fused &&
     source_pipeline_bound_check target [producer;reducer] values entries evidence &&
     source_pipeline_bound_check target [fused] values entries evidence
  then opc65_caller_check target producer reducer fused later values entries
  else None.

Theorem ordered_pool_pipeline_check_sound target producer reducer fused later values entries evidence plan :
  ordered_pool_pipeline_check target producer reducer fused later values entries evidence=Some plan ->
  (forall memoryF,
    pipeline_component_outcome target false fused (opc65_bound_argsF plan) entries memoryF ->
    exists memory,
      source_pipeline_outcome target false [producer;reducer] [opc65_bound_argsA plan;opc65_bound_argsB plan] entries memory /\
      byte_memory_equiv_outside (view_allocation (opc65_bound_pool plan)) memory memoryF) /\
  (forall bindings args binding view,
    In bindings (map (pipeline_arguments target) later) ->
    bind_pipeline_arguments bindings values=Some args ->
    In binding args -> runtime_view_layout binding=Some view ->
    view_allocation view <> view_allocation (opc65_bound_pool plan)).
Proof.
  unfold ordered_pool_pipeline_check.
  destruct (_ && _ && _) eqn:Guards; try discriminate.
  intros Check. apply andb_true_iff in Guards as [Original Fused]; apply andb_true_iff in Original as [Structure Original].
  pose proof (opc65_caller_check_sound _ _ _ _ _ _ _ _ Check) as Facts.
  destruct (source_pipeline_bound_check_sound _ _ _ _ _ Original) as (orig & Stages & Callers & _).
  rewrite (opc65_facts_args _ _ _ _ _ _ _ _ Facts) in Stages; injection Stages as <-.
  destruct (source_pipeline_bound_check_sound _ _ _ _ _ Fused) as (args & Binding & FusedCaller & _).
  cbn [source_pipeline_arguments] in Binding.
  rewrite (opc65_facts_fused _ _ _ _ _ _ _ _ Facts) in Binding; injection Binding as <-.
  destruct FusedCaller as [FusedCaller _].
  split.
  - intros memoryF Outcome; eapply opc65_canonical_pipeline_refines; eassumption.
  - apply opc65_dead_after_sound; exact (opc65_facts_dead _ _ _ _ _ _ _ _ Facts).
Qed.
