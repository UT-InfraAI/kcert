(** * Productive private-member loops from immutable caller facts.
    Each member is checked even when its output guards are always inactive.
    The finite family uses one caller-independent budget and unchanged memory. *)
From Stdlib Require Import Lists.List ZArith.ZArith NArith.NArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar FloatingValue ExecutionOutcome RuntimeBinding
 RuntimeStructured StructuredIR SequenceAdmission.
From Kcert.Spec.machine Require Import ByteMemory FiniteMemory KernelArguments MemoryTotality LaunchContext.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Spec.target Require Import Launch.
From Kcert.Analyses Require Import admission.LoopAdmission contextual.ContextualAdmission contextual.ContextualPurePrefixFacts
 execution.IterationFootprints execution.TerminalValueLoopExecution prefix.PurePrefix
 readonly.ReadonlyTerminalLoopSafety mapping.SerialRectangularForm staging.DenseOutputSource
 staging.DenseMemberCallback staging.DenseRootExecution staging.RegisterProductRegion.
Import ListNotations.
Open Scope Z_scope.

Definition dense_root_facts iw cfg shape schema parameters description
 (checked:checked_dense_root_execution iw cfg shape schema parameters description):=
 contextual_pure_next_facts _ _ _ _(dense_root_prefix _ _ _ _ _ _ checked).
Record checked_dense_product_prefix iw cfg shape schema parameters base geometry description:={
 product_prefix_root:checked_dense_root_execution iw cfg shape schema parameters description;
 product_prefix_generated:checked_contextual_pure_prefix_facts iw(launch_context_scope shape)
  (dense_root_facts _ _ _ _ _ _ product_prefix_root)(product_generated_prefix base geometry description)
}.
Definition product_prefix_facts iw cfg shape schema parameters base geometry description
 (checked:checked_dense_product_prefix iw cfg shape schema parameters base geometry description):=
 contextual_pure_next_facts _ _ _ _(product_prefix_generated _ _ _ _ _ _ _ _ checked).
Definition certify_dense_product_prefix iw cfg shape schema parameters base geometry description:
 option(checked_dense_product_prefix iw cfg shape schema parameters base geometry description).
Proof.
 destruct(certify_dense_root_execution iw cfg shape schema parameters description)as[root|];[|exact None].
 destruct(certify_launch_pure_prefix iw shape(dense_root_facts _ _ _ _ _ _ root)
  (product_generated_prefix base geometry description))as[generated|];[|exact None].
 exact(Some{|product_prefix_root:=root;product_prefix_generated:=generated|}).
Defined.

Theorem product_prefix_executes_for_every_caller : forall iw cfg shape schema parameters base geometry description
 (checked:checked_dense_product_prefix iw cfg shape schema parameters base geometry description)context values entries arguments,
 input_contract_valid iw cfg(map snd parameters)schema values entries->attach_arguments parameters values=Returned arguments->
 launch_context_scope shape context->check_execution_context iw context=Returned tt->
 exists root environment upper seed,
 eval_pure_prefix iw context(rectangular_prefix(dense_output_grid description))(argument_environment arguments)=Returned root/\
 eval_pure_prefix iw context(product_generated_prefix base geometry description)root=Returned environment/\
 admission_environment_models iw cfg(execution_access_context context)(listed_memory entries)
  (product_prefix_facts _ _ _ _ _ _ _ _ checked)environment/\
 existing_bindings_preserved root environment/\
 environment(dense_inner_lower(dense_output_inner description))=Some(ScalarBinding(Bits Index
  (geometry_lower(dense_root_geometry _ _ _ _ _ _(product_prefix_root _ _ _ _ _ _ _ _ checked)))))/\
 environment(dense_inner_upper(dense_output_inner description))=Some(ScalarBinding(Bits Index upper))/\
 environment(dense_inner_step(dense_output_inner description))=Some(ScalarBinding(Bits Index
  (geometry_step(dense_root_geometry _ _ _ _ _ _(product_prefix_root _ _ _ _ _ _ _ _ checked)))))/\
 lookup_bindings environment[dense_inner_initial(dense_output_inner description)]=Returned[seed]/\
 runtime_arguments_check iw[FloatingType Binary32][seed]=true.
Proof.
 intros iw cfg shape schema parameters base geometry description checked context values entries arguments Caller Arguments Scope Context.
 destruct(dense_root_controls_from_every_caller _ _ _ _ _ _(product_prefix_root _ _ _ _ _ _ _ _ checked)
  _ _ _ _ Caller Arguments Scope Context)as[root[upper[seed[Prefix[Models[Lower[Upper[Stride[Seed[Typed Capacity]]]]]]]]]].
 destruct(contextual_pure_prefix_total _ _ _ _(product_prefix_generated _ _ _ _ _ _ _ _ checked)
  cfg context(listed_memory entries)root Scope Context Models)as[environment[Generated GeneratedModels]].
 assert(Frame:existing_bindings_preserved root environment)by(eapply pure_prefix_preserves_existing;exact Generated).
 assert(SeedBinding:root(dense_inner_initial(dense_output_inner description))=Some seed).
 { cbn[lookup_bindings]in Seed;destruct(root(dense_inner_initial(dense_output_inner description)))as[binding|]eqn:Binding;
   cbn[bind_execution]in Seed;try discriminate;injection Seed as <-;reflexivity. }
 exists root,environment,upper,seed;repeat split;try assumption;try(apply Frame;assumption).
 cbn[lookup_bindings];rewrite(Frame _ _ SeedBinding);reflexivity.
Qed.

Definition private_member_loop base geometry description member:=
 let inner:=dense_output_inner description in
 ForInstruction(dense_inner_lower inner)(dense_inner_upper inner)(dense_inner_step inner)
  (dense_inner_induction inner)[product_private_input base geometry][dense_inner_initial inner]
  [dense_inner_result inner][FloatingType Binary32]
  (dense_member_callback description(product_member_controls base geometry member)).
Definition private_member_loop_certificate iw shape facts base geometry description member:=
 let inner:=dense_output_inner description in
 checked_terminal_value_loop iw(launch_context_scope shape)facts
  (dense_inner_lower inner)(dense_inner_upper inner)(dense_inner_step inner)(dense_inner_induction inner)
  [product_private_input base geometry][dense_inner_initial inner][dense_inner_result inner][FloatingType Binary32]
  (dense_member_callback description(product_member_controls base geometry member)).
Definition certify_private_member_loop iw shape facts base geometry description member:
 option(private_member_loop_certificate iw shape facts base geometry description member):=
 let inner:=dense_output_inner description in
 certify_terminal_value_loop iw(launch_context_scope shape)(certify_contextual_launch_instruction iw shape)facts
  (dense_inner_lower inner)(dense_inner_upper inner)(dense_inner_step inner)(dense_inner_induction inner)
  [product_private_input base geometry][dense_inner_initial inner][dense_inner_result inner][FloatingType Binary32]
  (dense_member_callback description(product_member_controls base geometry member)).

Inductive admitted_private_members iw shape facts base geometry description:list nat->Type:=
 | AdmittedPrivateNil:admitted_private_members iw shape facts base geometry description[]
 | AdmittedPrivateCons:forall member members,
   private_member_loop_certificate iw shape facts base geometry description member->
   admitted_private_members iw shape facts base geometry description members->
   admitted_private_members iw shape facts base geometry description(member::members).
Fixpoint certify_private_members iw shape facts base geometry description members:
 option(admitted_private_members iw shape facts base geometry description members).
Proof.
 destruct members as[|member members];[exact(Some(AdmittedPrivateNil _ _ _ _ _ _))|].
 destruct(certify_private_member_loop iw shape facts base geometry description member)as[head|];[|exact None].
 destruct(certify_private_members iw shape facts base geometry description members)as[tail|];[|exact None].
 exact(Some(AdmittedPrivateCons _ _ _ _ _ _ _ _ head tail)).
Defined.
Definition private_member_budget iw shape facts base geometry description member
 (checked:private_member_loop_certificate iw shape facts base geometry description member):=
 N.to_nat(contextual_instruction_budget _ _ _ _(checked_terminal_loop_instruction _ _ _ _ _ _ _ _ _ _ _ _ checked)).
Fixpoint private_members_budget iw shape facts base geometry description members
 (checked:admitted_private_members iw shape facts base geometry description members):nat:=
 match checked with
 |AdmittedPrivateNil _ _ _ _ _ _=>0%nat
 |AdmittedPrivateCons _ _ _ _ _ _ member _ head tail=>
  Nat.max(private_member_budget _ _ _ _ _ _ _ head)(private_members_budget _ _ _ _ _ _ _ tail)
 end.

Theorem every_checked_private_member_completes : forall iw shape facts base geometry description members
 (checked:admitted_private_members iw shape facts base geometry description members)member cfg context initial environment memory fuel,
 In member members->launch_context_scope shape context->check_execution_context iw context=Returned tt->
 admission_environment_models iw cfg(execution_access_context context)initial facts environment->
 memory_initialized_extension initial memory->(private_members_budget _ _ _ _ _ _ _ checked<=fuel)%nat->
 exists local,eval_instruction_in_context iw cfg context fuel(eval_region_in_context fuel iw cfg context)
  (private_member_loop base geometry description member)environment memory=Returned(local,memory).
Proof.
 intros iw shape facts base geometry description members checked.
 induction checked as[|head members head_checked tail IH];intros member cfg context initial environment memory fuel
  Member Scope Context Models Initialized Budget;[contradiction|].
 cbn[private_members_budget]in Budget;destruct Member as[<-|Member].
 - unfold private_member_loop.
   destruct(checked_terminal_loop_actual_evaluation _ _ _ _ _ _ _ _ _ _ _ _ head_checked
    cfg context initial environment memory fuel Scope Context Models Initialized
    ltac:(change(private_member_budget _ _ _ _ _ _ _ head_checked<=fuel)%nat;
     eapply Nat.le_trans;[apply Nat.le_max_l|exact Budget]))as[local[Execute FinalModels]].
   exists local;exact Execute.
 - eapply IH;try eassumption.
   eapply Nat.le_trans;[apply Nat.le_max_r|exact Budget].
Qed.

Record checked_dense_member_execution iw cfg shape schema parameters base geometry description:={
 dense_members_prefix:checked_dense_product_prefix iw cfg shape schema parameters base geometry description;
 dense_members_admitted:admitted_private_members iw shape
  (product_prefix_facts _ _ _ _ _ _ _ _ dense_members_prefix)base geometry description(seq 0(product_member_count geometry))
}.
Definition certify_dense_member_execution iw cfg shape schema parameters base geometry description:
 option(checked_dense_member_execution iw cfg shape schema parameters base geometry description).
Proof.
 destruct(certify_dense_product_prefix iw cfg shape schema parameters base geometry description)as[prefix|];[|exact None].
 destruct(certify_private_members iw shape(product_prefix_facts _ _ _ _ _ _ _ _ prefix)base geometry description
  (seq 0(product_member_count geometry)))as[members|];[|exact None].
 exact(Some{|dense_members_prefix:=prefix;dense_members_admitted:=members|}).
Defined.
Theorem every_caller_constructs_all_private_member_loops : forall iw cfg shape schema parameters base geometry description
 (checked:checked_dense_member_execution iw cfg shape schema parameters base geometry description)context values entries arguments,
 input_contract_valid iw cfg(map snd parameters)schema values entries->attach_arguments parameters values=Returned arguments->
 launch_context_scope shape context->check_execution_context iw context=Returned tt->
 exists environment fuel,
 eval_pure_prefix iw context(rectangular_prefix(dense_output_grid description)++product_generated_prefix base geometry description)
  (argument_environment arguments)=Returned environment/\
 forall member,(member<product_member_count geometry)%nat->exists local,
 eval_instruction_in_context iw cfg context fuel(eval_region_in_context fuel iw cfg context)
  (private_member_loop base geometry description member)environment(listed_memory entries)=Returned(local,listed_memory entries).
Proof.
 intros iw cfg shape schema parameters base geometry description checked context values entries arguments Caller Arguments Scope Context.
 destruct(product_prefix_executes_for_every_caller _ _ _ _ _ _ _ _(dense_members_prefix _ _ _ _ _ _ _ _ checked)
  _ _ _ _ Caller Arguments Scope Context)as[root[environment[upper[seed[Prefix[Generated[Models Remaining]]]]]]].
 exists environment,(private_members_budget _ _ _ _ _ _ _(dense_members_admitted _ _ _ _ _ _ _ _ checked));split.
 - rewrite pure_prefix_append,Prefix;cbn[bind_execution];exact Generated.
 - intros member Member;eapply(every_checked_private_member_completes _ _ _ _ _ _ _
    (dense_members_admitted _ _ _ _ _ _ _ _ checked)member cfg context(listed_memory entries)environment(listed_memory entries)_);
    try eassumption.
   + apply in_seq;lia.
   + apply memory_initialized_extension_refl.
   + apply Nat.le_refl.
Qed.
