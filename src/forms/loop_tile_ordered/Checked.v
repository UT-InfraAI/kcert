(** Finite source checks and candidate admission build one reusable local pass. *)
From Stdlib Require Import Lists.List ZArith.ZArith NArith.NArith Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeStructured StructuredIR SequenceAdmission.
From Kcert.Spec.machine Require Import ByteMemory MemoryTotality LaunchContext ThreadStep ThreadCorrespondence.
From Kcert.Analyses Require Import rewrite.LocalReplacement contextual.ContextualAdmission admission.PreciseContextualAdmission execution.StructuredEquality base.OrdinaryTerminalSuffix prefix.PurePrefix prefix.PurePrefixCorrespondence readonly.ReadonlyTerminalLoopSafety execution.TerminalValueLoopExecution.
From Kcert.Forms.loop_tile_ordered Require Import Decoded Eligibility Correctness.
Import ListNotations.
Section Local.
Context(iw:index_width)(scope:thread_execution_context->Prop)(facts:admission_facts)(bound width:nat)(stride:Z).
Record checked_ordered_tile_local(source candidate:structured_instruction):={
 tile_checked_cap:Z;
 tile_checked_source:ordered_tile_source_cap iw facts bound width stride source=Some tile_checked_cap;
 tile_checked_decoded:ordered_tile_runtime_instruction bound(Z.of_nat width)stride source=Some candidate;
 tile_checked_admission:contextual_instruction_admission iw scope facts candidate
}.
Definition certify_ordered_tile_candidate
 (checker:forall facts instruction,option(contextual_instruction_admission iw scope facts instruction))instruction:
 option(contextual_instruction_admission iw scope facts instruction).
Proof.
 destruct instruction as[result operation operands|result view indices|view value indices|result view dimension|result source ty|
 result source offsets sizes steps ty|result operation operands|operation operands|condition ids types yes no|
 lower upper step induction arguments initial results types body|result operation operands|name].
 all:lazymatch goal with
 | |-option(contextual_instruction_admission _ _ _(ForInstruction _ _ _ _ _ _ _ _ _))=>idtac
 | _=>exact None end.
 exact(certify_precise_contextual_instruction iw scope checker facts
 (ForInstruction lower upper step induction arguments initial results types body)).
Defined.
Definition certify_ordered_tile_local
 (checker:forall facts instruction,option(contextual_instruction_admission iw scope facts instruction))source candidate:
 option(checked_ordered_tile_local source candidate).
Proof.
 destruct(ordered_tile_source_cap iw facts bound width stride source)as[cap|]eqn:Source;[|exact None].
 destruct(ordered_tile_runtime_instruction bound(Z.of_nat width)stride source)as[expected|]eqn:Decoded;[|exact None].
 destruct(structured_instruction_eq_dec expected candidate)as[Equal|Different];[|exact None];subst expected.
 destruct(certify_ordered_tile_candidate checker candidate)as[Certified|];[|exact None].
 exact(Some{|tile_checked_cap:=cap;tile_checked_source:=Source;tile_checked_decoded:=Decoded;tile_checked_admission:=Certified|}).
Defined.
Theorem checked_ordered_tile_evaluation : forall source candidate(checked:checked_ordered_tile_local source candidate)
 cfg context base_memory env memory source_fuel target_fuel local final,
 scope context->check_execution_context iw context=Returned tt->
 admission_environment_models iw cfg(execution_access_context context)base_memory facts env->memory_initialized_extension base_memory memory->
 (N.to_nat(contextual_instruction_budget _ _ _ _(tile_checked_admission _ _ checked))<=target_fuel)%nat->
 eval_instruction_in_context iw cfg context source_fuel(eval_region_in_context source_fuel iw cfg context)source env memory=Returned(local,final)->
 eval_instruction_in_context iw cfg context target_fuel(eval_region_in_context target_fuel iw cfg context)candidate env memory=Returned(local,final).
Proof.
 intros source candidate checked cfg context base_memory env memory source_fuel target_fuel local final Scope Context Models Extension Budget Source.
 destruct(contextual_instruction_total _ _ _ _(tile_checked_admission _ _ checked)cfg context base_memory env memory target_fuel Scope Context Models Extension Budget)
 as[target_local[target_final[Target Rest]]].
 pose proof(tile_checked_source _ _ checked)as Check.
 pose proof(tile_checked_decoded _ _ checked)as Decoded.
 destruct source as[result operation operands|result view indices|view value indices|result view dimension|result source ty|
 result source offsets sizes steps ty|result operation operands|operation operands|condition ids types yes no|
 lower upper step induction arguments initial results types body|result operation operands|name];
 try(cbn[ordered_tile_source_cap]in Check;discriminate).
 destruct(ordered_tile_source_cap_static _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Check)
 as[Width[Stride[Cap[Span[Ids[Fresh Body]]]]]].
 destruct(ordered_tile_source_cap_models _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Check Models)
 as[lane[rows[values[Lower[Upper[Step[Lane[Rows[Initial Values]]]]]]]]].
 destruct(ordered_tile_decoded_instruction_joint_completion iw cfg context bound source_fuel target_fuel width stride lane rows(tile_checked_cap _ _ checked)
 lower upper step induction arguments initial results types body candidate env values memory local final target_local target_final
 Decoded Context Body Ids Fresh Width Stride Lane Rows Cap Span Lower Upper Step Initial Values Source Target)as[SameLocal SameMemory].
 subst target_local target_final;exact Target.
Qed.
Definition ordered_tile_local_replacement source candidate(checked:checked_ordered_tile_local source candidate):
 checked_local_replacement iw scope facts source candidate.
Proof.
 refine({|replacement_admission:=tile_checked_admission _ _ checked|}).
 exact(checked_ordered_tile_evaluation source candidate checked).
Defined.
Theorem checked_ordered_tile_publication_prefix : forall source candidate(checked:checked_ordered_tile_local source candidate)
 cfg context base_memory env memory source_fuel target_fuel local expected following_types following continuation
 terminal_expected terminal_types operation operands terminal_following terminal_env terminal_continuation final_memory,
 scope context->check_execution_context iw context=Returned tt->
 admission_environment_models iw cfg(execution_access_context context)base_memory facts env->memory_initialized_extension base_memory memory->
 (N.to_nat(contextual_instruction_budget _ _ _ _(tile_checked_admission _ _ checked))<=target_fuel)%nat->
 eval_instruction_in_context iw cfg context source_fuel(eval_region_in_context source_fuel iw cfg context)source env memory=Returned(local,memory)->
 thread_execution iw cfg context(ThreadRunning expected following_types(RegionDo source following)env continuation)memory
 (ThreadRunning terminal_expected terminal_types(RegionDo(BarrierInstruction operation operands)terminal_following)terminal_env terminal_continuation)final_memory->
 thread_execution iw cfg context(ThreadRunning expected following_types(RegionDo candidate following)env continuation)memory
 (ThreadRunning terminal_expected terminal_types(RegionDo(BarrierInstruction operation operands)terminal_following)terminal_env terminal_continuation)final_memory.
Proof.
 intros source candidate checked.
 exact(checked_local_publication_prefix iw scope facts source candidate(ordered_tile_local_replacement source candidate checked)).
Qed.
Theorem checked_ordered_tile_full_publication_prefix : forall source candidate(checked:checked_ordered_tile_local source candidate)
 cfg context base_memory origin env prefix memory source_fuel target_fuel local expected following_types following continuation
 terminal_expected terminal_types operation operands terminal_following terminal_env terminal_continuation final_memory,
 scope context->check_execution_context iw context=Returned tt->
 admission_environment_models iw cfg(execution_access_context context)base_memory facts env->memory_initialized_extension base_memory memory->
 (N.to_nat(contextual_instruction_budget _ _ _ _(tile_checked_admission _ _ checked))<=target_fuel)%nat->
 forallb pure_prefix_instruction prefix=true->eval_pure_prefix iw context prefix origin=Returned env->
 eval_instruction_in_context iw cfg context source_fuel(eval_region_in_context source_fuel iw cfg context)source env memory=Returned(local,memory)->
 thread_execution iw cfg context(ThreadRunning expected following_types(fold_right RegionDo(RegionDo source following)prefix)origin continuation)memory
 (ThreadRunning terminal_expected terminal_types(RegionDo(BarrierInstruction operation operands)terminal_following)terminal_env terminal_continuation)final_memory->
 thread_execution iw cfg context(ThreadRunning expected following_types(fold_right RegionDo(RegionDo candidate following)prefix)origin continuation)memory
 (ThreadRunning terminal_expected terminal_types(RegionDo(BarrierInstruction operation operands)terminal_following)terminal_env terminal_continuation)final_memory.
Proof.
 intros source candidate checked.
 exact(checked_local_full_publication_prefix iw scope facts source candidate(ordered_tile_local_replacement source candidate checked)).
Qed.

End Local.
