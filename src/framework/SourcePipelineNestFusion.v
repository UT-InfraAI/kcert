(** * Same-index fusion of an output-fold producer into an elementwise tail (form F1, M2).
    For two checked exact source stages [A; B] of a pipeline, where [A] is a
    row/column nest whose column body has readonly folds and ends in its only
    store at the row-major output index, [B] a flat elementwise stage over the
    same [N = R * P] elements, and a third session [F] whose decoded kernel is
    their same-index fusion ([nest_check], analyses/samefusion/SameIndexNestForm.v),
    every serial outcome of [F] on its own caller is an outcome of the
    pipeline [A; B]: byte-equal on every caller allocation when the
    intermediate store is kept ([bitwise/v1]), and byte-equal on every caller
    allocation except the intermediate's when it is dropped
    ([bitwise-outside/v1]). The counts [R], [P] and [N] are fixed by prefix
    constants or by the pipeline's index bindings. Serial source semantics
    only: no launch, machine, premise or numerical foundation. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding NormalizedStructured NormalizedDeclarations StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory Memref MemoryEquivalence MemoryTotality FiniteMemory
  KernelArguments Invocation NormalizedInvocation LaunchContext SerialInvocation.
From Kcert.Spec.target Require Import Baseline.
From Kcert.Spec.problem Require Import InputContract BaselineSource.
From Kcert.Analyses Require Import admission.SourceAdmission memory.InitializedCallerTransport.
From Kcert.Analyses.samefusion Require Import SameIndexMemory SameIndexForm SameIndexNestForm.
From Kcert.Framework Require Import SourceInputContract SourceAdmission SourceFamily SourceLaunch
  SourcePass SourceApi LaunchRefinement SourcePipeline SourcePipelineFusion.
Import ListNotations.

(** The index constant a parameter position is bound to in the pipeline, if any. *)
Definition pipeline_fixed (bindings:list source_pipeline_argument) p : option Z :=
 match nth_error bindings p with Some (PipelineIndex value)=>Some value | _=>None end.

Definition nest_mode_fusable (inplace:bool) target (cA cB cF:source_pipeline_component target) (keep:bool) : option nest_plan :=
 let kA:=pipeline_component_kernel target cA in let kB:=pipeline_component_kernel target cB in
 let kF:=pipeline_component_kernel target cF in
 if pipeline_arguments_eqb (pipeline_arguments _ cF) (pipeline_arguments _ cA++pipeline_arguments _ cB) then
   nest_mode_check inplace (source_contract_index target)
     (decoded_function_parameters kA) (decoded_body (decoded_function_region kA))
     (decoded_function_parameters kB) (decoded_body (decoded_function_region kB))
     (decoded_function_parameters kF) (decoded_body (decoded_function_region kF))
     (contract_separations (session_schema _ (pipeline_session _ cF)))
     (pipeline_linked (pipeline_arguments _ cA) (pipeline_arguments _ cB))
     (pipeline_fixed (pipeline_arguments _ cA)) (pipeline_fixed (pipeline_arguments _ cB)) keep
 else None.

Definition nest_fusable := nest_mode_fusable false.

(** The intermediate is dead after the fused pair: no later stage binds its pipeline argument. *)
Definition nest_dead_afterb target (cA:source_pipeline_component target) (plan:nest_plan)
    (later:list (source_pipeline_component target)) :=
 match nth_error (pipeline_arguments _ cA) (np_positionT plan) with
 | Some (PipelineArgument k)=>forallb (fun component=>forallb (fun binding=>negb (pipeline_argument_eqb binding (PipelineArgument k)))
     (pipeline_arguments _ component)) later
 | _=>false end.

Theorem nest_mode_fusion_refines : forall (inplace:bool) target (cA cB cF:source_pipeline_component target) keep plan
 values entries argsA argsB argsF memoryF,
 nest_mode_fusable inplace target cA cB cF keep=Some plan ->
 source_pipeline_arguments target [cA;cB] values=Some [argsA;argsB] ->
 bind_pipeline_arguments (pipeline_arguments _ cF) values=Some argsF ->
 source_pipeline_callers target [cA;cB] [argsA;argsB] entries ->
 pipeline_component_callers target cF argsF entries ->
 pipeline_component_outcome target false cF argsF entries memoryF ->
 exists memory view,
   source_pipeline_outcome target false [cA;cB] [argsA;argsB] entries memory /\
   argument_view argsA (np_positionT plan)=Some view /\
   (if inplace || keep then byte_memory_equiv memory memoryF
    else byte_memory_equiv_outside (view_allocation view) memory memoryF).
Proof.
 intros inplace target cA cB cF keep plan values entries argsA argsB argsF memoryF Fusable Arguments ArgumentsF Callers CallerF OutcomeF.
 unfold nest_mode_fusable in Fusable.
 destruct(pipeline_arguments_eqb(pipeline_arguments _ cF)(pipeline_arguments _ cA++pipeline_arguments _ cB))eqn:Bindings;
 [|discriminate];apply pipeline_arguments_eqb_sound in Bindings.
 cbn[source_pipeline_arguments]in Arguments.
 destruct(bind_pipeline_arguments(pipeline_arguments _ cA)values)as[argsA'|]eqn:BindA;[|discriminate].
 destruct(bind_pipeline_arguments(pipeline_arguments _ cB)values)as[argsB'|]eqn:BindB;[|discriminate].
 injection Arguments as -> ->.
 rewrite Bindings,bind_pipeline_arguments_app,BindA,BindB in ArgumentsF;injection ArgumentsF as <-.
 (* the pipeline's outcome *)
 destruct(source_pipeline_complete target false[cA;cB][argsA;argsB]entries Callers)as[memory Pipeline].
 inversion Pipeline as[|componentA restA argumentsA followingA entriesA middle memoryA OutcomeA PipelineB];subst.
 inversion PipelineB as[|componentB restB argumentsB followingB entriesB memoryB memoryB' OutcomeB End];subst.
 inversion End as[entriesEnd memoryEnd EquivEnd| ];subst.
 destruct Callers as[CallerA[CallerB _]].
 pose proof(pipeline_original_initialized_extension _ _ _ _ _ CallerA OutcomeA)as ExtensionMiddle.
 pose proof(pipeline_callers_refresh target[cB][argsB]entries middle(conj CallerB I)ExtensionMiddle)as[CallerB' _].
 pose proof(pipeline_original_initialized_extension _ _ _ _ _ CallerB' OutcomeB)as ExtensionB.
 (* the three serial runs *)
 destruct(pipeline_component_run _ _ _ _ CallerA)
   as[argumentsA[fuelA[finalA[IdsA[AttachA[ContractA[Context[RunA[ExtA OutA]]]]]]]]].
 destruct(pipeline_component_run _ _ _ _ CallerB')
   as[argumentsB[fuelB[finalB[IdsB[AttachB[_[_[RunB[ExtB OutB]]]]]]]]].
 destruct(pipeline_component_run _ _ _ _ CallerF)
   as[argumentsF[fuelF[finalF[IdsF[AttachF[ContractF[_[RunF[ExtF OutF]]]]]]]]].
 pose proof(OutA _ OutcomeA)as EquivA;pose proof(OutB _ OutcomeB)as EquivB;pose proof(OutF _ OutcomeF)as EquivF.
 assert(MB0:byte_memory_equiv(listed_memory(refreshed_entries middle entries))finalA).
 { eapply byte_memory_equiv_trans;[apply refreshed_memory_equiv;exact ExtensionMiddle|].
   eapply byte_memory_equiv_trans;[apply byte_memory_equiv_sym;exact EquivA|apply caller_result_extension;exact ExtA]. }
 assert(Linked:forall p q,pipeline_linked(pipeline_arguments _ cA)(pipeline_arguments _ cB)p q=true ->
   nth_error argsA p=nth_error argsB q).
 { intros p q Link;unfold pipeline_linked in Link.
   destruct(nth_error(pipeline_arguments _ cA)p)as[a|]eqn:BindingA;[|discriminate].
   destruct(nth_error(pipeline_arguments _ cB)q)as[b|]eqn:BindingB;[|discriminate].
   apply pipeline_argument_eqb_sound in Link;subst b.
   rewrite(bind_pipeline_arguments_nth _ _ _ _ _ BindA BindingA),(bind_pipeline_arguments_nth _ _ _ _ _ BindB BindingB).
   reflexivity. }
 destruct ContractF as[_[_[_[_[_[_ Separations]]]]]].
 assert(FixedA:forall p z,pipeline_fixed(pipeline_arguments _ cA)p=Some z -> nth_error argsA p=Some(ScalarBinding(Bits Index z))).
 { intros p z Fixed;unfold pipeline_fixed in Fixed.
   destruct(nth_error(pipeline_arguments _ cA)p)as[[k|value]|]eqn:Binding;try discriminate;injection Fixed as <-.
   rewrite(bind_pipeline_arguments_nth _ _ _ _ _ BindA Binding);reflexivity. }
 assert(FixedB:forall p z,pipeline_fixed(pipeline_arguments _ cB)p=Some z -> nth_error argsB p=Some(ScalarBinding(Bits Index z))).
 { intros p z Fixed;unfold pipeline_fixed in Fixed.
   destruct(nth_error(pipeline_arguments _ cB)p)as[[k|value]|]eqn:Binding;try discriminate;injection Fixed as <-.
   rewrite(bind_pipeline_arguments_nth _ _ _ _ _ BindB Binding);reflexivity. }
 destruct(nest_mode_kernel_fusion inplace _ _ _ _ _ _ _ _ _ _ _ _ _ _ keep plan argsA argsB argumentsA argumentsB argumentsF entries
   fuelA fuelB fuelF(listed_memory entries)(listed_memory(refreshed_entries middle entries))[][][]finalA finalB finalF
   Context Fusable Linked FixedA FixedB IdsA IdsB IdsF AttachA AttachB AttachF ContractA Separations MB0 RunA RunB RunF)
   as[view[View Related]].
 exists memory,view;split;[exact Pipeline|];split;[exact View|].
 assert(Left:byte_memory_equiv memory finalB).
 { eapply byte_memory_equiv_trans;[apply byte_memory_equiv_sym;exact EquivEnd|].
   eapply byte_memory_equiv_trans;[apply refreshed_memory_equiv;exact ExtensionB|].
   eapply byte_memory_equiv_trans;[apply byte_memory_equiv_sym;exact EquivB|apply caller_result_extension;exact ExtB]. }
 assert(Right:byte_memory_equiv finalF memoryF).
 { eapply byte_memory_equiv_trans;[apply byte_memory_equiv_sym;apply caller_result_extension;exact ExtF|exact EquivF]. }
 destruct inplace.
 { cbn; eapply byte_memory_equiv_trans;[exact Left|];eapply byte_memory_equiv_trans;[exact Related|exact Right]. }
 destruct Related as[Outside Kept]. cbn. destruct keep.
 - eapply byte_memory_equiv_trans;[exact Left|];eapply byte_memory_equiv_trans;[apply Kept;reflexivity|exact Right].
 - intros id Different;eapply allocation_agree_trans;[exact(Left id)|].
   eapply allocation_agree_trans;[exact(Outside id Different)|exact(Right id)].
Qed.

Theorem nest_fusion_refines : forall target (cA cB cF:source_pipeline_component target) keep plan
 values entries argsA argsB argsF memoryF,
 nest_fusable target cA cB cF keep=Some plan ->
 source_pipeline_arguments target [cA;cB] values=Some [argsA;argsB] ->
 bind_pipeline_arguments (pipeline_arguments _ cF) values=Some argsF ->
 source_pipeline_callers target [cA;cB] [argsA;argsB] entries ->
 pipeline_component_callers target cF argsF entries ->
 pipeline_component_outcome target false cF argsF entries memoryF ->
 exists memory view,
   source_pipeline_outcome target false [cA;cB] [argsA;argsB] entries memory /\
   argument_view argsA (np_positionT plan)=Some view /\
   (if keep then byte_memory_equiv memory memoryF
    else byte_memory_equiv_outside (view_allocation view) memory memoryF).
Proof. intros; eapply (nest_mode_fusion_refines false); eassumption. Qed.
