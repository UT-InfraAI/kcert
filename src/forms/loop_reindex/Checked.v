(** Local certificate for [loop.reindex] mode [split] (issue #1640).
    The finite source check is [reindex_split_source_cap]; the candidate must
    equal the canonical decoded ordered tile and be admitted. Exactness is the
    shared ordered-tile theorem [ordered_tile_decoded_instruction_joint_completion]. *)
From Stdlib Require Import Lists.List ZArith.ZArith NArith.NArith Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeStructured StructuredIR SequenceAdmission.
From Kcert.Spec.machine Require Import ByteMemory MemoryTotality LaunchContext ThreadStep ThreadCorrespondence.
From Kcert.Analyses Require Import rewrite.LocalReplacement contextual.ContextualAdmission admission.PreciseContextualAdmission execution.StructuredEquality.
From Kcert.Forms.loop_tile_ordered Require Import Decoded Correctness Checked.
From Kcert.Forms.loop_reindex Require Import Eligibility.
Import ListNotations.
Section Local.
Context(iw:index_width)(scope:thread_execution_context->Prop)(facts:admission_facts)(bound width:nat)(stride:Z).
Record checked_reindex_split_local(source candidate:structured_instruction):={
 split_checked_cap:Z;
 split_checked_source:reindex_split_source_cap iw facts bound width stride source=Some split_checked_cap;
 split_checked_decoded:ordered_tile_runtime_instruction bound(Z.of_nat width)stride source=Some candidate;
 split_checked_admission:contextual_instruction_admission iw scope facts candidate
}.
Definition certify_reindex_split_local
 (checker:forall facts instruction,option(contextual_instruction_admission iw scope facts instruction))source candidate:
 option(checked_reindex_split_local source candidate).
Proof.
 destruct(reindex_split_source_cap iw facts bound width stride source)as[cap|]eqn:Source;[|exact None].
 destruct(ordered_tile_runtime_instruction bound(Z.of_nat width)stride source)as[expected|]eqn:Decoded;[|exact None].
 destruct(structured_instruction_eq_dec expected candidate)as[Equal|Different];[|exact None];subst expected.
 destruct(certify_ordered_tile_candidate iw scope facts checker candidate)as[Certified|];[|exact None].
 exact(Some{|split_checked_cap:=cap;split_checked_source:=Source;split_checked_decoded:=Decoded;split_checked_admission:=Certified|}).
Defined.
Theorem checked_reindex_split_evaluation : forall source candidate(checked:checked_reindex_split_local source candidate)
 cfg context base_memory env memory source_fuel target_fuel local final,
 scope context->check_execution_context iw context=Returned tt->
 admission_environment_models iw cfg(execution_access_context context)base_memory facts env->memory_initialized_extension base_memory memory->
 (N.to_nat(contextual_instruction_budget _ _ _ _(split_checked_admission _ _ checked))<=target_fuel)%nat->
 eval_instruction_in_context iw cfg context source_fuel(eval_region_in_context source_fuel iw cfg context)source env memory=Returned(local,final)->
 eval_instruction_in_context iw cfg context target_fuel(eval_region_in_context target_fuel iw cfg context)candidate env memory=Returned(local,final).
Proof.
 intros source candidate checked cfg context base_memory env memory source_fuel target_fuel local final Scope Context Models Extension Budget Source.
 destruct(contextual_instruction_total _ _ _ _(split_checked_admission _ _ checked)cfg context base_memory env memory target_fuel Scope Context Models Extension Budget)
 as[target_local[target_final[Target Rest]]].
 pose proof(split_checked_source _ _ checked)as Check.
 pose proof(split_checked_decoded _ _ checked)as Decoded.
 destruct source as[result operation operands|result view indices|view value indices|result view dimension|result source ty|
 result source offsets sizes steps ty|result operation operands|operation operands|condition ids types yes no|
 lower upper step induction arguments initial results types body|result operation operands|name];
 try(cbn[reindex_split_source_cap]in Check;discriminate).
 destruct(reindex_split_source_cap_static _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Check)
 as[Width[Stride[Cap[Span[Ids[Fresh Body]]]]]].
 destruct(reindex_split_source_cap_models _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Check Models)
 as[lane[rows[values[Lower[Upper[Step[Lane[Rows[Initial Values]]]]]]]]].
 destruct(ordered_tile_decoded_instruction_joint_completion iw cfg context bound source_fuel target_fuel width stride lane rows(split_checked_cap _ _ checked)
 lower upper step induction arguments initial results types body candidate env values memory local final target_local target_final
 Decoded Context Body Ids Fresh Width Stride Lane Rows Cap Span Lower Upper Step Initial Values Source Target)as[SameLocal SameMemory].
 subst target_local target_final;exact Target.
Qed.
Definition reindex_split_local_replacement source candidate(checked:checked_reindex_split_local source candidate):
 checked_local_replacement iw scope facts source candidate.
Proof.
 refine({|replacement_admission:=split_checked_admission _ _ checked|}).
 exact(checked_reindex_split_evaluation source candidate checked).
Defined.
End Local.
