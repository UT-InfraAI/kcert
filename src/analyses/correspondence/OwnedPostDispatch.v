(** A finite static checker constructs the complete owned post-release dispatch. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool NArith.NArith.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeStructured StructuredIR SequenceAdmission ExecutionOutcome.
From Kcert.Spec.machine Require Import LaunchContext ThreadStep ThreadCorrespondence MemoryTotality.
From Kcert.Analyses Require Import contextual.ContextualAdmission contextual.ContextualValueAdmissionTree contextual.ContextualValueControlAdmission execution.StructuredEquality prefix.PrefixExecution readonly.ReadonlyRegion.
From Kcert.Analyses Require Import publication.OwnedPublishedWordArray.
From Kcert.Analyses Require Import publication.PublishedAdmissionUpgrade.
From Kcert.Analyses Require Import contextual.ContextualValuePrefix.
From Kcert.Analyses Require Import base.CheckedVoidDispatch.
From Kcert.Analyses Require Import prefix.PrimitivePrefixControl.
Import ListNotations.
Open Scope Z_scope.
Fixpoint split_void_postrelease region :option(list structured_instruction*nat*structured_region*structured_region*structured_region) :=
 match region with
 |RegionDo(IfInstruction condition[][]yes no)following=>Some([],condition,yes,no,following)
 |RegionDo instruction following=>match split_void_postrelease following with
  |Some(prefix,condition,yes,no,post)=>Some(instruction::prefix,condition,yes,no,post)|None=>None end
 |_=>None end.
Record checked_void_postrelease iw shape facts region := {
 postrelease_prefix:list structured_instruction;
 postrelease_condition:nat;
 postrelease_yes:structured_region;
 postrelease_no:structured_region;
 postrelease_following:structured_region;
 postrelease_syntax:region=fold_right RegionDo(RegionDo(IfInstruction postrelease_condition[][]postrelease_yes postrelease_no)postrelease_following)postrelease_prefix;
 postrelease_readonly:forallb readonly_primitiveb postrelease_prefix=true;
 postrelease_primitive:forallb primitive_instruction postrelease_prefix=true;
 postrelease_prefix_certificate:checked_contextual_value_prefix iw shape facts postrelease_prefix;
 postrelease_condition_checked:admission_runtime_operands_check(contextual_prefix_facts _ _ _ _ postrelease_prefix_certificate)[postrelease_condition][ScalarType(Integer W1)]=true;
 postrelease_yes_tree:contextual_value_tree iw(launch_context_scope shape)YieldExit(contextual_prefix_facts _ _ _ _ postrelease_prefix_certificate)[]postrelease_yes;
 postrelease_no_tree:contextual_value_tree iw(launch_context_scope shape)YieldExit(contextual_prefix_facts _ _ _ _ postrelease_prefix_certificate)[]postrelease_no;
 postrelease_following_tree:contextual_value_tree iw(launch_context_scope shape)ReturnExit(contextual_prefix_facts _ _ _ _ postrelease_prefix_certificate)[]postrelease_following;
}.
Definition certify_void_postrelease iw shape facts region :option(checked_void_postrelease iw shape facts region).
Proof.
 destruct(split_void_postrelease region)as[parts|];[|exact None].
 destruct parts as[[[[prefix condition]yes]no]following].
 destruct(structured_region_equalb region(fold_right RegionDo(RegionDo(IfInstruction condition[][]yes no)following)prefix))eqn:Syntax;[|exact None].
 destruct(forallb readonly_primitiveb prefix)eqn:Readonly;[|exact None].
 destruct(forallb primitive_instruction prefix)eqn:Primitive;[|exact None].
 destruct(certify_contextual_value_prefix iw shape facts prefix)as[checked|];[|exact None].
 destruct(admission_runtime_operands_check(contextual_prefix_facts _ _ _ _ checked)[condition][ScalarType(Integer W1)])eqn:Condition;[|exact None].
 destruct(certify_contextual_mapped_value_tree iw shape YieldExit(contextual_prefix_facts _ _ _ _ checked)[]yes)as[Yes|];[|exact None].
 destruct(certify_contextual_mapped_value_tree iw shape YieldExit(contextual_prefix_facts _ _ _ _ checked)[]no)as[No|];[|exact None].
 destruct(certify_contextual_mapped_value_tree iw shape ReturnExit(contextual_prefix_facts _ _ _ _ checked)[]following)as[Following|];[|exact None].
 exact(Some{|postrelease_prefix:=prefix;postrelease_condition:=condition;postrelease_yes:=yes;postrelease_no:=no;postrelease_following:=following;
 postrelease_syntax:=proj1(structured_region_equalb_spec _ _)Syntax;postrelease_readonly:=Readonly;postrelease_primitive:=Primitive;
 postrelease_prefix_certificate:=checked;postrelease_condition_checked:=Condition;postrelease_yes_tree:=Yes;postrelease_no_tree:=No;postrelease_following_tree:=Following|}).
Defined.
Definition certify_owned_void_postrelease iw shape facts partial_id flag_id extent region :=
 certify_void_postrelease iw shape(published_owned_entry_facts facts partial_id flag_id extent)region.
Theorem actual_checked_postrelease_dispatch :forall iw shape facts region(checked:checked_void_postrelease iw shape facts region)cfg context base env memory fuel,
 launch_context_scope shape context ->check_execution_context iw context=Returned tt ->
 admission_environment_models iw cfg(execution_access_context context)base facts env ->memory_initialized_extension base memory ->
 (N.to_nat(contextual_prefix_budget _ _ _ _(postrelease_prefix_certificate _ _ _ _ checked))<=fuel)%nat ->
 exists remaining local bits active,
 eval_instruction_prefix fuel iw cfg context(postrelease_prefix _ _ _ _ checked)env memory=Returned(remaining,(local,memory)) /\
 lookup_scalar local(postrelease_condition _ _ _ _ checked)=Returned(Bits(Integer W1)bits) /\
 active=ThreadRunning YieldExit[](if bits=?0 then postrelease_no _ _ _ _ checked else postrelease_yes _ _ _ _ checked)local
 (ResumeBranch(contextual_value_parent ReturnExit[][](postrelease_following _ _ _ _ checked)local)FinishThread) /\
 thread_execution iw cfg context(ThreadRunning ReturnExit[]region env FinishThread)memory active memory /\
 contextual_value_control_admitted iw(launch_context_scope shape)cfg context base active.
Proof.
 intros iw shape facts region checked cfg context base env memory fuel Scope Context Models Extension Budget.
 destruct(contextual_prefix_total _ _ _ _(postrelease_prefix_certificate _ _ _ _ checked)cfg context base env memory fuel Scope Context Models Extension Budget)
 as(remaining&local&final&Execute&Next&Initialized).
 assert(Final:final=memory)by(eapply readonly_prefix_memory;[exact(postrelease_readonly _ _ _ _ checked)|exact Execute]);subst final.
 destruct(actual_checked_void_branch_entry iw(launch_context_scope shape)cfg context base(contextual_prefix_facts _ _ _ _(postrelease_prefix_certificate _ _ _ _ checked))local memory
 (postrelease_condition _ _ _ _ checked)(postrelease_yes _ _ _ _ checked)(postrelease_no _ _ _ _ checked)(postrelease_following _ _ _ _ checked)FinishThread
 Scope Context Next(postrelease_condition_checked _ _ _ _ checked)(postrelease_yes_tree _ _ _ _ checked)(postrelease_no_tree _ _ _ _ checked)
 (postrelease_following_tree _ _ _ _ checked)(ContextualValueContinuationFinish _ _ _ _ _))as(bits&active&Lookup&Active&Dispatch&DescriptorChecked).
 exists remaining,local,bits,active;split;[exact Execute|];split;[exact Lookup|];split;[exact Active|];split;[|exact DescriptorChecked].
 rewrite(postrelease_syntax _ _ _ _ checked);eapply thread_execution_trans.
 - eapply actual_primitive_prefix_control;[exact(postrelease_primitive _ _ _ _ checked)|exact Context|exact Execute].
 - eapply thread_execution_once;exact Dispatch.
Qed.
Theorem actual_checked_owned_postrelease_dispatch :forall iw shape facts partial_id flag_id extent region
 (checked:checked_void_postrelease iw shape(published_owned_entry_facts facts partial_id flag_id extent)region)
 cfg context first memory env partial_view flag_view partial_old flag_old fuel,
 launch_context_scope shape context ->check_execution_context iw context=Returned tt ->
 partial_id<>flag_id ->admission_lookup facts partial_id=Some partial_old ->admission_lookup facts flag_id=Some flag_old ->
 env partial_id=Some(FloatingMemrefBinding Binary32 partial_view)->env flag_id=Some(MemrefBinding flag_view)->
 admission_environment_models iw cfg(execution_access_context context)first facts env ->memory_initialized_extension first memory ->
 dense_owned_word_access iw cfg(execution_access_context context)memory partial_view extent ->published_dense_word_array iw cfg memory partial_view extent ->
 dense_owned_word_access iw cfg(execution_access_context context)memory flag_view extent ->published_dense_word_array iw cfg memory flag_view extent ->
 (N.to_nat(contextual_prefix_budget _ _ _ _(postrelease_prefix_certificate _ _ _ _ checked))<=fuel)%nat ->
 exists remaining local bits active,
 eval_instruction_prefix fuel iw cfg context(postrelease_prefix _ _ _ _ checked)env memory=Returned(remaining,(local,memory)) /\
 lookup_scalar local(postrelease_condition _ _ _ _ checked)=Returned(Bits(Integer W1)bits) /\
 active=ThreadRunning YieldExit[](if bits=?0 then postrelease_no _ _ _ _ checked else postrelease_yes _ _ _ _ checked)local
 (ResumeBranch(contextual_value_parent ReturnExit[][](postrelease_following _ _ _ _ checked)local)FinishThread) /\
 thread_execution iw cfg context(ThreadRunning ReturnExit[]region env FinishThread)memory active memory /\
 contextual_value_control_admitted iw(launch_context_scope shape)cfg context memory active.
Proof.
 intros iw shape facts partial_id flag_id extent region checked cfg context first memory env partial_view flag_view partial_old flag_old fuel
 Scope Context Distinct PartialPresent FlagPresent PartialBinding FlagBinding Models Extension PartialAccess PartialPublished FlagAccess FlagPublished Budget.
 eapply actual_checked_postrelease_dispatch;[exact Scope|exact Context| |apply memory_initialized_extension_refl|exact Budget].
 eapply actual_published_owned_entry_models;eassumption.
Qed.
