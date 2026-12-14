(** Finite source check and local certificate for [loop.reindex] mode
    [coalesce] (issue #1640). The source is a carry-free perfect nest whose
    lower bounds are 0, whose steps are 1 and whose inner trip count is
    positive, all read from the admission facts of the loop's environment. The
    candidate must equal [coalesce_runtime_instruction] of the source and be
    admitted. Exactness is [coalesce_instruction_joint_completion]. *)
From Stdlib Require Import Lists.List ZArith.ZArith NArith.NArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeStructured StructuredIR SequenceAdmission.
From Kcert.Spec.machine Require Import ByteMemory MemoryTotality LaunchContext ThreadStep ThreadCorrespondence.
From Kcert.Analyses Require Import base.BoundedEnvironment execution.StructuredBodyCorrespondence rewrite.LocalReplacement
 contextual.ContextualAdmission admission.PreciseContextualAdmission execution.StructuredEquality reindex.CoalesceNest.
From Kcert.Forms.loop_tile_ordered Require Import Eligibility Checked.
Import ListNotations.
Open Scope Z_scope.

(** The decoded perfect nest: bounds, inductions and innermost body. *)
Definition coalesce_source_parts instruction : option(nat*nat*nat*nat*nat*nat*nat*nat*structured_region) :=
 match instruction with
 |ForInstruction lower upper step outer[][][][]
   (RegionDo(ForInstruction inner_lower inner_upper inner_step inner[][][][]body)(RegionEnd YieldExit[]))=>
  Some(lower,upper,step,outer,inner_lower,inner_upper,inner_step,inner,body)
 |_=>None end.
Lemma coalesce_source_parts_sound : forall instruction lower upper step outer inner_lower inner_upper inner_step inner body,
 coalesce_source_parts instruction=Some(lower,upper,step,outer,inner_lower,inner_upper,inner_step,inner,body)->
 instruction=ForInstruction lower upper step outer[][][][]
  (RegionDo(ForInstruction inner_lower inner_upper inner_step inner[][][][]body)(RegionEnd YieldExit[])).
Proof.
 intros instruction lower upper step outer inner_lower inner_upper inner_step inner body Parts.
 unfold coalesce_source_parts in Parts.
 repeat match type of Parts with
 |match ?x with _=>_ end=Some _=>destruct x;try discriminate end.
 inversion Parts;subst;reflexivity.
Qed.
Lemma coalesce_source_parts_candidate : forall base instruction lower upper step outer inner_lower inner_upper inner_step inner body,
 coalesce_source_parts instruction=Some(lower,upper,step,outer,inner_lower,inner_upper,inner_step,inner,body)->
 coalesce_runtime_instruction base instruction=Some(coalesce_nest_candidate base lower upper step outer inner_upper inner body).
Proof.
 intros base instruction lower upper step outer inner_lower inner_upper inner_step inner body Parts.
 rewrite(coalesce_source_parts_sound _ _ _ _ _ _ _ _ _ _ Parts);reflexivity.
Qed.

Definition coalesce_exact_fact facts id value:bool:=match tile_index_fact facts id with
 |Some(lower,upper)=>(lower=?value)&&(upper=?value+1) |None=>false end.
Lemma coalesce_exact_fact_models : forall facts id value iw cfg context base env,
 coalesce_exact_fact facts id value=true->admission_environment_models iw cfg context base facts env->
 env id=Some(ScalarBinding(Bits Index value)).
Proof.
 intros facts id value iw cfg context base env Check Models;unfold coalesce_exact_fact in Check.
 destruct(tile_index_fact facts id)as[[lower upper]|]eqn:Fact;[|discriminate].
 apply andb_true_iff in Check;destruct Check as[Lower Upper];apply Z.eqb_eq in Lower,Upper;subst.
 destruct(tile_index_fact_models _ _ _ _ _ _ _ _ _ Fact Models)as[bits[Binding[_ Range]]].
 assert(bits=value)by lia;subst;exact Binding.
Qed.
Definition reindex_coalesce_source_check iw facts bound instruction:bool:=
 match coalesce_source_parts instruction with
 |Some(lower,upper,step,outer,inner_lower,inner_upper,inner_step,inner,body)=>
  match tile_index_fact facts upper,tile_index_fact facts inner_upper with
  |Some(rows_lower,rows_end),Some(width_lower,width_end)=>
   coalesce_exact_fact facts lower 0&&coalesce_exact_fact facts step 1&&
   coalesce_exact_fact facts inner_lower 0&&coalesce_exact_fact facts inner_step 1&&
   (0<=?rows_lower)&&(1<=?width_lower)&&(rows_end*width_end<?scalar_half iw Index)&&
   Nat.ltb outer bound&&Nat.ltb inner bound&&bounded_structured_regionb bound body
  |_,_=>false end
 |None=>false end.

Section Local.
Context(iw:index_width)(scope:thread_execution_context->Prop)(facts:admission_facts)(bound:nat).
Record checked_reindex_coalesce_local(source candidate:structured_instruction):={
 coalesce_checked_source:reindex_coalesce_source_check iw facts bound source=true;
 coalesce_checked_decoded:coalesce_runtime_instruction bound source=Some candidate;
 coalesce_checked_admission:contextual_instruction_admission iw scope facts candidate
}.
Definition certify_reindex_coalesce_local
 (checker:forall facts instruction,option(contextual_instruction_admission iw scope facts instruction))source candidate:
 option(checked_reindex_coalesce_local source candidate).
Proof.
 destruct(reindex_coalesce_source_check iw facts bound source)eqn:Source;[|exact None].
 destruct(coalesce_runtime_instruction bound source)as[expected|]eqn:Decoded;[|exact None].
 destruct(structured_instruction_eq_dec expected candidate)as[Equal|Different];[|exact None];subst expected.
 destruct(certify_ordered_tile_candidate iw scope facts checker candidate)as[Certified|];[|exact None].
 exact(Some{|coalesce_checked_source:=Source;coalesce_checked_decoded:=Decoded;coalesce_checked_admission:=Certified|}).
Defined.
Theorem checked_reindex_coalesce_evaluation : forall source candidate(checked:checked_reindex_coalesce_local source candidate)
 cfg context base_memory env memory source_fuel target_fuel local final,
 scope context->check_execution_context iw context=Returned tt->
 admission_environment_models iw cfg(execution_access_context context)base_memory facts env->memory_initialized_extension base_memory memory->
 (N.to_nat(contextual_instruction_budget _ _ _ _(coalesce_checked_admission _ _ checked))<=target_fuel)%nat->
 eval_instruction_in_context iw cfg context source_fuel(eval_region_in_context source_fuel iw cfg context)source env memory=Returned(local,final)->
 eval_instruction_in_context iw cfg context target_fuel(eval_region_in_context target_fuel iw cfg context)candidate env memory=Returned(local,final).
Proof.
 intros source candidate checked cfg context base_memory env memory source_fuel target_fuel local final Scope Context Models Extension Budget Source.
 destruct(contextual_instruction_total _ _ _ _(coalesce_checked_admission _ _ checked)cfg context base_memory env memory target_fuel Scope Context Models Extension Budget)
 as[target_local[target_final[Target Rest]]].
 pose proof(coalesce_checked_source _ _ checked)as Check.
 pose proof(coalesce_checked_decoded _ _ checked)as Decoded.
 unfold reindex_coalesce_source_check in Check.
 destruct(coalesce_source_parts source)as[[[[[[[[[lower upper]step]outer]inner_lower]inner_upper]inner_step]inner]body]|]eqn:Parts;[|discriminate].
 destruct(tile_index_fact facts upper)as[[rows_lower rows_end]|]eqn:RowsFact;[|discriminate].
 destruct(tile_index_fact facts inner_upper)as[[width_lower width_end]|]eqn:WidthFact;[|discriminate].
 repeat rewrite andb_true_iff in Check.
 destruct Check as[[[[[[[[[Lower Step]InnerLower]InnerStep]RowsLower]WidthLower]Span]Outer]Inner]Body].
 apply Z.leb_le in RowsLower,WidthLower;apply Z.ltb_lt in Span;apply Nat.ltb_lt in Outer,Inner.
 rewrite(coalesce_source_parts_candidate bound _ _ _ _ _ _ _ _ _ _ Parts)in Decoded;injection Decoded as Candidate;subst candidate.
 rewrite(coalesce_source_parts_sound _ _ _ _ _ _ _ _ _ _ Parts)in Source.
 destruct(tile_index_fact_models _ _ _ _ _ _ _ _ _ RowsFact Models)as[rows[RowsBinding[_ RowsRange]]].
 destruct(tile_index_fact_models _ _ _ _ _ _ _ _ _ WidthFact Models)as[width[WidthBinding[_ WidthRange]]].
 destruct(coalesce_instruction_joint_completion iw cfg context bound source_fuel target_fuel lower upper step outer inner_lower inner_upper inner_step inner body
 env memory rows width local final target_local target_final Context Body Outer Inner
 (coalesce_exact_fact_models _ _ _ _ _ _ _ _ Lower Models)(coalesce_exact_fact_models _ _ _ _ _ _ _ _ Step Models)
 (coalesce_exact_fact_models _ _ _ _ _ _ _ _ InnerLower Models)(coalesce_exact_fact_models _ _ _ _ _ _ _ _ InnerStep Models)
 RowsBinding WidthBinding ltac:(nia)ltac:(nia)ltac:(nia)Source Target)as[SameLocal SameMemory].
 subst target_local target_final;exact Target.
Qed.
Definition reindex_coalesce_local_replacement source candidate(checked:checked_reindex_coalesce_local source candidate):
 checked_local_replacement iw scope facts source candidate.
Proof.
 refine({|replacement_admission:=coalesce_checked_admission _ _ checked|}).
 exact(checked_reindex_coalesce_evaluation source candidate checked).
Defined.
End Local.
