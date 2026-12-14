(** * Same-index fusion of two pipeline stages (form F1, flat producer and consumer).
    For two checked exact source stages [A; B] of a pipeline and a third
    session [F] whose decoded kernel is their same-index fusion
    ([same_index_check], analyses/samefusion/SameIndexForm.v), every serial
    outcome of [F] on its own caller is an outcome of the pipeline [A; B]:
    byte-equal on every caller allocation when the intermediate store is kept
    ([bitwise/v1]), and byte-equal on every caller allocation except the
    intermediate's when it is dropped ([bitwise-outside/v1]). The statement is
    about serial source semantics only: no launch, machine, premise or
    numerical foundation. [F]'s parameters are [A]'s followed by [B]'s and
    its pipeline bindings are [A]'s followed by [B]'s. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding NormalizedStructured NormalizedDeclarations StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory Memref MemoryEquivalence MemoryTotality FiniteMemory
  KernelArguments Invocation NormalizedInvocation LaunchContext SerialInvocation.
From Kcert.Spec.target Require Import Baseline.
From Kcert.Spec.problem Require Import InputContract BaselineSource.
From Kcert.Analyses Require Import admission.SourceAdmission memory.InitializedCallerTransport.
From Kcert.Analyses.samefusion Require Import SameIndexMemory SameIndexForm.
From Kcert.Framework Require Import SourceInputContract SourceAdmission SourceFamily SourceLaunch
  SourcePass SourceApi LaunchRefinement SourcePipeline.
Import ListNotations.

Definition pipeline_argument_eqb (first second:source_pipeline_argument) :=
 match first,second with
 | PipelineArgument a,PipelineArgument b=>Nat.eqb a b
 | PipelineIndex a,PipelineIndex b=>Z.eqb a b
 | _,_=>false end.
Lemma pipeline_argument_eqb_sound : forall a b,pipeline_argument_eqb a b=true -> a=b.
Proof. intros[a|a][b|b]H;cbn in H;try discriminate;[apply Nat.eqb_eq in H|apply Z.eqb_eq in H];subst;reflexivity. Qed.
Fixpoint pipeline_arguments_eqb first second :=
 match first,second with
 | [],[]=>true | a::rest,b::others=>pipeline_argument_eqb a b && pipeline_arguments_eqb rest others | _,_=>false end.
Lemma pipeline_arguments_eqb_sound : forall a b,pipeline_arguments_eqb a b=true -> a=b.
Proof.
 induction a as[|x rest IH];intros[|y others]H;cbn in H;try discriminate;[reflexivity|].
 apply Bool.andb_true_iff in H as[Head Tail];rewrite(pipeline_argument_eqb_sound _ _ Head),(IH _ Tail);reflexivity.
Qed.

(** Two parameter positions are linked when they are bound to the same pipeline argument. *)
Definition pipeline_linked (bindingsA bindingsB:list source_pipeline_argument) p q :=
 match nth_error bindingsA p,nth_error bindingsB q with Some a,Some b=>pipeline_argument_eqb a b | _,_=>false end.

Definition pipeline_component_kernel target (component:source_pipeline_component target) :=
 source_stage_kernel _ _ _ _ (pipeline_original_stage target component).

(** The decidable check. [keep] selects the relation: [true] keeps the
    intermediate store ([bitwise/v1]); [false] drops it ([bitwise-outside/v1]). *)
Definition same_index_fusable target (cA cB cF:source_pipeline_component target) (keep:bool) : option same_index_plan :=
 let kA:=pipeline_component_kernel target cA in let kB:=pipeline_component_kernel target cB in
 let kF:=pipeline_component_kernel target cF in
 if pipeline_arguments_eqb (pipeline_arguments _ cF) (pipeline_arguments _ cA++pipeline_arguments _ cB) then
   same_index_check (decoded_function_parameters kA) (decoded_body (decoded_function_region kA))
     (decoded_function_parameters kB) (decoded_body (decoded_function_region kB))
     (decoded_function_parameters kF) (decoded_body (decoded_function_region kF))
     (contract_separations (session_schema _ (pipeline_session _ cF)))
     (pipeline_linked (pipeline_arguments _ cA) (pipeline_arguments _ cB)) keep
 else None.

(** The intermediate is dead after the fused pair: no later stage binds its pipeline argument. *)
Definition same_index_dead_afterb target (cA:source_pipeline_component target) (plan:same_index_plan)
    (later:list (source_pipeline_component target)) :=
 match nth_error (pipeline_arguments _ cA) (sip_positionT plan) with
 | Some (PipelineArgument k)=>forallb (fun component=>forallb (fun binding=>negb (pipeline_argument_eqb binding (PipelineArgument k)))
     (pipeline_arguments _ component)) later
 | _=>false end.

Lemma bind_pipeline_arguments_app : forall first second values,
 bind_pipeline_arguments (first++second) values=
 match bind_pipeline_arguments first values,bind_pipeline_arguments second values with
 | Some a,Some b=>Some (a++b) | _,_=>None end.
Proof.
 induction first as[|binding rest IH];intros second values;cbn[app bind_pipeline_arguments].
 - destruct(bind_pipeline_arguments second values);reflexivity.
 - rewrite IH;destruct(match binding with PipelineArgument position=>nth_error values position
     | PipelineIndex value=>Some(ScalarBinding(Bits Index value))end);
   destruct(bind_pipeline_arguments rest values);destruct(bind_pipeline_arguments second values);reflexivity.
Qed.
Definition pipeline_argument_value binding (values:list runtime_binding) :=
 match binding with PipelineArgument position=>nth_error values position
 | PipelineIndex value=>Some (ScalarBinding (Bits Index value)) end.
Lemma bind_pipeline_arguments_nth : forall bindings values arguments position binding,
 bind_pipeline_arguments bindings values=Some arguments -> nth_error bindings position=Some binding ->
 nth_error arguments position=pipeline_argument_value binding values.
Proof.
 induction bindings as[|head rest IH];intros values arguments position binding Bind Position;[destruct position;discriminate|].
 cbn[bind_pipeline_arguments]in Bind.
 destruct(match head with PipelineArgument position=>nth_error values position
   | PipelineIndex value=>Some(ScalarBinding(Bits Index value))end)as[value|]eqn:Value;[|discriminate].
 destruct(bind_pipeline_arguments rest values)as[following|]eqn:Following;[|discriminate].
 injection Bind as <-;destruct position as[|position];cbn in Position|-*.
 - injection Position as <-;destruct head;exact(eq_sym Value).
 - eapply IH;eassumption.
Qed.

Lemma caller_result_extension : forall values entries final,
 memory_initialized_extension (listed_memory entries) final ->
 byte_memory_equiv (caller_result (serial_input values entries) final) final.
Proof.
 intros values entries final Extension id;unfold caller_result;cbn[serial_input input_caller].
 destruct(existsb(fun entry=>Nat.eqb id(entry_identity entry))entries)eqn:Present.
 - destruct(final id);[apply allocation_equiv_refl|exact I].
 - specialize(Extension id).
   destruct(listed_memory entries id)as[allocation|]eqn:Lookup.
   + destruct(lookup_allocation_entry _ _ _ Lookup)as[entry[Member[Identity _]]].
     assert(True':existsb(fun entry=>Nat.eqb id(entry_identity entry))entries=true).
     { apply existsb_exists;exists entry;split;[exact Member|apply Nat.eqb_eq;symmetry;exact Identity]. }
     rewrite True' in Present;discriminate.
   + destruct(final id);[contradiction|exact I].
Qed.

(** The serial run of an original component on a valid caller. *)
Lemma pipeline_component_run : forall target component values entries,
 pipeline_component_callers target component values entries ->
 let kernel:=pipeline_component_kernel target component in
 exists arguments fuel final,
   NoDup (map fst (decoded_function_parameters kernel)) /\
   attach_arguments (decoded_function_parameters kernel) values=Returned arguments /\
   input_contract_valid (source_contract_index target) (source_contract_memory target)
     (map snd (decoded_function_parameters kernel)) (session_schema _ (pipeline_session _ component)) values entries /\
   check_execution_context (source_contract_index target)
     (PhysicalContext (baseline_launch (selected_contract target)) serial_launch_context)=Returned tt /\
   eval_region_in_context fuel (source_contract_index target) (source_contract_memory target)
     (PhysicalContext (baseline_launch (selected_contract target)) serial_launch_context) ReturnExit []
     (decoded_body (decoded_function_region kernel)) (argument_environment arguments) (listed_memory entries)=Returned ([],final) /\
   memory_initialized_extension (listed_memory entries) final /\
   (forall memory,pipeline_component_outcome target false component values entries memory ->
     byte_memory_equiv (caller_result (serial_input values entries) final) memory).
Proof.
 intros target component values entries Caller kernel.
 destruct Caller as[actual[caller[Equal[Contract Globals]]]];injection Equal as Values Entries;subst actual caller.
 pose(initial:=session_admission target(pipeline_session _ component)).
 assert(Length:List.length(decoded_function_parameters(serial_plan_kernel _ _ _ _(serial_source_plan _ _ _ _ initial)))=
   List.length values).
 { destruct Contract as[Types _];pose proof(Forall2_length Types)as Length;rewrite length_map in Length;exact Length. }
 destruct(attach_arguments_complete _ _ Length)as[arguments Attached].
 destruct(serial_kernel_check_sound _ _(serial_source_checked _ _ _ _ initial))
   as[_[Ids[_[_[_[_[_[_[Launch _]]]]]]]]].
 destruct(source_execution_total _ _ _ _ _
   (plan_execution _ _ _ _(serial_source_plan _ _ _ _ initial))_ _ _ _ Contract Attached
   (serial_execution_context_checked _ Launch))as[final[Execute Extension]].
 exists arguments,(source_execution_fuel _ _ _ _ _(plan_execution _ _ _ _(serial_source_plan _ _ _ _ initial))),final.
 split;[exact Ids|];split;[exact Attached|];split;[exact Contract|];split;[exact(serial_execution_context_checked _ Launch)|].
 split;[exact Execute|];split;[exact Extension|].
 intros memory Outcome.
 exact(serial_stage_outcome_matches_evaluation _ _ _ _ initial _ _ _ _ _ _ Contract Globals Attached Execute Outcome).
Qed.

Theorem same_index_fusion_refines : forall target (cA cB cF:source_pipeline_component target) keep plan
 values entries argsA argsB argsF memoryF,
 same_index_fusable target cA cB cF keep=Some plan ->
 source_pipeline_arguments target [cA;cB] values=Some [argsA;argsB] ->
 bind_pipeline_arguments (pipeline_arguments _ cF) values=Some argsF ->
 source_pipeline_callers target [cA;cB] [argsA;argsB] entries ->
 pipeline_component_callers target cF argsF entries ->
 pipeline_component_outcome target false cF argsF entries memoryF ->
 exists memory view,
   source_pipeline_outcome target false [cA;cB] [argsA;argsB] entries memory /\
   argument_view argsA (sip_positionT plan)=Some view /\
   (if keep then byte_memory_equiv memory memoryF
    else byte_memory_equiv_outside (view_allocation view) memory memoryF).
Proof.
 intros target cA cB cF keep plan values entries argsA argsB argsF memoryF Fusable Arguments ArgumentsF Callers CallerF OutcomeF.
 unfold same_index_fusable in Fusable.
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
 destruct(same_index_kernel_fusion _ _ _ _ _ _ _ _ _ _ _ _ keep plan argsA argsB argumentsA argumentsB argumentsF entries
   fuelA fuelB fuelF(listed_memory entries)(listed_memory(refreshed_entries middle entries))[][][]finalA finalB finalF
   Context Fusable Linked IdsA IdsB IdsF AttachA AttachB AttachF ContractA Separations MB0 RunA RunB RunF)
   as[view[View[Outside Kept]]].
 exists memory,view;split;[exact Pipeline|];split;[exact View|].
 assert(Left:byte_memory_equiv memory finalB).
 { eapply byte_memory_equiv_trans;[apply byte_memory_equiv_sym;exact EquivEnd|].
   eapply byte_memory_equiv_trans;[apply refreshed_memory_equiv;exact ExtensionB|].
   eapply byte_memory_equiv_trans;[apply byte_memory_equiv_sym;exact EquivB|apply caller_result_extension;exact ExtB]. }
 assert(Right:byte_memory_equiv finalF memoryF).
 { eapply byte_memory_equiv_trans;[apply byte_memory_equiv_sym;apply caller_result_extension;exact ExtF|exact EquivF]. }
 destruct keep.
 - eapply byte_memory_equiv_trans;[exact Left|];eapply byte_memory_equiv_trans;[apply Kept;reflexivity|exact Right].
 - intros id Different;eapply allocation_agree_trans;[exact(Left id)|].
   eapply allocation_agree_trans;[exact(Outside id Different)|exact(Right id)].
Qed.

(** The fused session's compiled stage: its candidate outcome is an outcome of the pipeline. *)
Theorem same_index_fusion_candidate_refines : forall target (cA cB cF:source_pipeline_component target) keep plan
 values entries argsA argsB argsF memoryF,
 same_index_fusable target cA cB cF keep=Some plan ->
 source_pipeline_arguments target [cA;cB] values=Some [argsA;argsB] ->
 bind_pipeline_arguments (pipeline_arguments _ cF) values=Some argsF ->
 source_pipeline_callers target [cA;cB] [argsA;argsB] entries ->
 pipeline_component_callers target cF argsF entries ->
 pipeline_component_outcome target true cF argsF entries memoryF ->
 exists memory view,
   source_pipeline_outcome target false [cA;cB] [argsA;argsB] entries memory /\
   argument_view argsA (sip_positionT plan)=Some view /\
   (if keep then byte_memory_equiv memory memoryF
    else byte_memory_equiv_outside (view_allocation view) memory memoryF).
Proof.
 intros target cA cB cF keep plan values entries argsA argsB argsF memoryF Fusable Arguments ArgumentsF Callers CallerF OutcomeF.
 eapply same_index_fusion_refines;try eassumption.
 apply pipeline_component_exact;assumption.
Qed.

(** ** In-place consumers: [B] writes its result back into the intermediate ([U = T]). *)
Definition same_index_inplace_fusable target (cA cB cF:source_pipeline_component target) : option same_index_plan :=
 let kA:=pipeline_component_kernel target cA in let kB:=pipeline_component_kernel target cB in
 let kF:=pipeline_component_kernel target cF in
 if pipeline_arguments_eqb (pipeline_arguments _ cF) (pipeline_arguments _ cA++pipeline_arguments _ cB) then
   same_index_inplace_check (decoded_function_parameters kA) (decoded_body (decoded_function_region kA))
     (decoded_function_parameters kB) (decoded_body (decoded_function_region kB))
     (decoded_function_parameters kF) (decoded_body (decoded_function_region kF))
     (contract_separations (session_schema _ (pipeline_session _ cF)))
     (pipeline_linked (pipeline_arguments _ cA) (pipeline_arguments _ cB))
 else None.

Theorem same_index_inplace_fusion_refines : forall target (cA cB cF:source_pipeline_component target) plan
 values entries argsA argsB argsF memoryF,
 same_index_inplace_fusable target cA cB cF=Some plan ->
 source_pipeline_arguments target [cA;cB] values=Some [argsA;argsB] ->
 bind_pipeline_arguments (pipeline_arguments _ cF) values=Some argsF ->
 source_pipeline_callers target [cA;cB] [argsA;argsB] entries ->
 pipeline_component_callers target cF argsF entries ->
 pipeline_component_outcome target false cF argsF entries memoryF ->
 exists memory view,
   source_pipeline_outcome target false [cA;cB] [argsA;argsB] entries memory /\
   argument_view argsA (sip_positionT plan)=Some view /\
   byte_memory_equiv memory memoryF.
Proof.
 intros target cA cB cF plan values entries argsA argsB argsF memoryF Fusable Arguments ArgumentsF Callers CallerF OutcomeF.
 unfold same_index_inplace_fusable in Fusable.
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
 destruct(same_index_kernel_fusion_inplace _ _ _ _ _ _ _ _ _ _ _ _ plan argsA argsB argumentsA argumentsB argumentsF entries
   fuelA fuelB fuelF(listed_memory entries)(listed_memory(refreshed_entries middle entries))[][][]finalA finalB finalF
   Context Fusable Linked IdsA IdsB IdsF AttachA AttachB AttachF ContractA Separations MB0 RunA RunB RunF)
   as[view[View Equal]].
 exists memory,view;split;[exact Pipeline|];split;[exact View|].
 assert(Left:byte_memory_equiv memory finalB).
 { eapply byte_memory_equiv_trans;[apply byte_memory_equiv_sym;exact EquivEnd|].
   eapply byte_memory_equiv_trans;[apply refreshed_memory_equiv;exact ExtensionB|].
   eapply byte_memory_equiv_trans;[apply byte_memory_equiv_sym;exact EquivB|apply caller_result_extension;exact ExtB]. }
 assert(Right:byte_memory_equiv finalF memoryF).
 { eapply byte_memory_equiv_trans;[apply byte_memory_equiv_sym;apply caller_result_extension;exact ExtF|exact EquivF]. }
 eapply byte_memory_equiv_trans;[exact Left|];eapply byte_memory_equiv_trans;[exact Equal|exact Right].
Qed.

Theorem same_index_inplace_fusion_candidate_refines : forall target (cA cB cF:source_pipeline_component target) plan
 values entries argsA argsB argsF memoryF,
 same_index_inplace_fusable target cA cB cF=Some plan ->
 source_pipeline_arguments target [cA;cB] values=Some [argsA;argsB] ->
 bind_pipeline_arguments (pipeline_arguments _ cF) values=Some argsF ->
 source_pipeline_callers target [cA;cB] [argsA;argsB] entries ->
 pipeline_component_callers target cF argsF entries ->
 pipeline_component_outcome target true cF argsF entries memoryF ->
 exists memory view,
   source_pipeline_outcome target false [cA;cB] [argsA;argsB] entries memory /\
   argument_view argsA (sip_positionT plan)=Some view /\ byte_memory_equiv memory memoryF.
Proof.
 intros target cA cB cF plan values entries argsA argsB argsF memoryF Fusable Arguments ArgumentsF Callers CallerF OutcomeF.
 eapply same_index_inplace_fusion_refines;try eassumption.
 apply pipeline_component_exact;assumption.
Qed.

(** ** The fourth relation: a body reads its own output at its own index. *)
Definition same_index_inplace_self_fusable target (cA cB cF:source_pipeline_component target) : option same_index_plan :=
 let kA:=pipeline_component_kernel target cA in let kB:=pipeline_component_kernel target cB in
 let kF:=pipeline_component_kernel target cF in
 if pipeline_arguments_eqb (pipeline_arguments _ cF) (pipeline_arguments _ cA++pipeline_arguments _ cB) then
   same_index_inplace_self_check (decoded_function_parameters kA) (decoded_body (decoded_function_region kA))
     (decoded_function_parameters kB) (decoded_body (decoded_function_region kB))
     (decoded_function_parameters kF) (decoded_body (decoded_function_region kF))
     (contract_separations (session_schema _ (pipeline_session _ cF)))
     (pipeline_linked (pipeline_arguments _ cA) (pipeline_arguments _ cB))
 else None.

Theorem same_index_inplace_self_fusion_refines : forall target (cA cB cF:source_pipeline_component target) plan
 values entries argsA argsB argsF memoryF,
 same_index_inplace_self_fusable target cA cB cF=Some plan ->
 source_pipeline_arguments target [cA;cB] values=Some [argsA;argsB] ->
 bind_pipeline_arguments (pipeline_arguments _ cF) values=Some argsF ->
 source_pipeline_callers target [cA;cB] [argsA;argsB] entries ->
 pipeline_component_callers target cF argsF entries ->
 pipeline_component_outcome target false cF argsF entries memoryF ->
 exists memory view,
   source_pipeline_outcome target false [cA;cB] [argsA;argsB] entries memory /\
   argument_view argsA (sip_positionT plan)=Some view /\
   byte_memory_equiv memory memoryF.
Proof.
 intros target cA cB cF plan values entries argsA argsB argsF memoryF Fusable Arguments ArgumentsF Callers CallerF OutcomeF.
 unfold same_index_inplace_self_fusable in Fusable.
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
 destruct(same_index_kernel_fusion_inplace_self _ _ _ _ _ _ _ _ _ _ _ _ plan argsA argsB argumentsA argumentsB argumentsF entries
   fuelA fuelB fuelF(listed_memory entries)(listed_memory(refreshed_entries middle entries))[][][]finalA finalB finalF
   Context Fusable Linked IdsA IdsB IdsF AttachA AttachB AttachF ContractA Separations MB0 RunA RunB RunF)
   as[view[View Equal]].
 exists memory,view;split;[exact Pipeline|];split;[exact View|].
 assert(Left:byte_memory_equiv memory finalB).
 { eapply byte_memory_equiv_trans;[apply byte_memory_equiv_sym;exact EquivEnd|].
   eapply byte_memory_equiv_trans;[apply refreshed_memory_equiv;exact ExtensionB|].
   eapply byte_memory_equiv_trans;[apply byte_memory_equiv_sym;exact EquivB|apply caller_result_extension;exact ExtB]. }
 assert(Right:byte_memory_equiv finalF memoryF).
 { eapply byte_memory_equiv_trans;[apply byte_memory_equiv_sym;apply caller_result_extension;exact ExtF|exact EquivF]. }
 eapply byte_memory_equiv_trans;[exact Left|];eapply byte_memory_equiv_trans;[exact Equal|exact Right].
Qed.

Definition same_index_drop_self_fusable target (cA cB cF:source_pipeline_component target) : option same_index_plan :=
 let kA:=pipeline_component_kernel target cA in let kB:=pipeline_component_kernel target cB in
 let kF:=pipeline_component_kernel target cF in
 if pipeline_arguments_eqb (pipeline_arguments _ cF) (pipeline_arguments _ cA++pipeline_arguments _ cB) then
   same_index_drop_self_check (decoded_function_parameters kA) (decoded_body (decoded_function_region kA))
     (decoded_function_parameters kB) (decoded_body (decoded_function_region kB))
     (decoded_function_parameters kF) (decoded_body (decoded_function_region kF))
     (contract_separations (session_schema _ (pipeline_session _ cF)))
     (pipeline_linked (pipeline_arguments _ cA) (pipeline_arguments _ cB))
 else None.

Theorem same_index_drop_self_fusion_refines : forall target (cA cB cF:source_pipeline_component target) plan
 values entries argsA argsB argsF memoryF,
 same_index_drop_self_fusable target cA cB cF=Some plan ->
 source_pipeline_arguments target [cA;cB] values=Some [argsA;argsB] ->
 bind_pipeline_arguments (pipeline_arguments _ cF) values=Some argsF ->
 source_pipeline_callers target [cA;cB] [argsA;argsB] entries ->
 pipeline_component_callers target cF argsF entries ->
 pipeline_component_outcome target false cF argsF entries memoryF ->
 exists memory view,
   source_pipeline_outcome target false [cA;cB] [argsA;argsB] entries memory /\
   argument_view argsA (sip_positionT plan)=Some view /\
   byte_memory_equiv_outside (view_allocation view) memory memoryF.
Proof.
 intros target cA cB cF plan values entries argsA argsB argsF memoryF Fusable Arguments ArgumentsF Callers CallerF OutcomeF.
 unfold same_index_drop_self_fusable in Fusable.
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
   as[argumentsB[fuelB[finalB[IdsB[AttachB[ContractB[_[RunB[ExtB OutB]]]]]]]]].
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
 destruct(same_index_kernel_fusion_drop_self _ _ _ _ _ _ _ _ _ _ _ _ _ _ plan argsA argsB argumentsA argumentsB argumentsF entries
   fuelA fuelB fuelF(listed_memory entries)(listed_memory(refreshed_entries middle entries))[][][]finalA finalB finalF
   Context Fusable Linked IdsA IdsB IdsF AttachA AttachB AttachF ContractA ContractB Separations MB0 RunA RunB RunF)
   as[view[View Outside]].
 exists memory,view;split;[exact Pipeline|];split;[exact View|].
 assert(Left:byte_memory_equiv memory finalB).
 { eapply byte_memory_equiv_trans;[apply byte_memory_equiv_sym;exact EquivEnd|].
   eapply byte_memory_equiv_trans;[apply refreshed_memory_equiv;exact ExtensionB|].
   eapply byte_memory_equiv_trans;[apply byte_memory_equiv_sym;exact EquivB|apply caller_result_extension;exact ExtB]. }
 assert(Right:byte_memory_equiv finalF memoryF).
 { eapply byte_memory_equiv_trans;[apply byte_memory_equiv_sym;apply caller_result_extension;exact ExtF|exact EquivF]. }
 intros id Different;eapply allocation_agree_trans;[exact(Left id)|].
 eapply allocation_agree_trans;[exact(Outside id Different)|exact(Right id)].
Qed.

