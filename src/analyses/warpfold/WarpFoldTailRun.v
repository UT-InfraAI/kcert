(** Execution of the trees and the epilogue after the source fold. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeTypes RuntimeStructured
 StructuredIR StaticStructured FloatingValue NormalizedOrderedTree.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding LaunchContext OrderedSubgroup.
From Kcert.Analyses.prefix Require Import PrefixExecution PurePrefix.
From Kcert.Analyses.rewrite Require Import BodyCorrespondence.
From Kcert.Analyses.execution Require Import ScopedStructuredRenaming RuntimeResultReadFrames StructuredBindingFrame
 ParallelCoordinateExecution IterationFootprints.
From Kcert.Analyses.vector Require Import Fp16LoadRunExecution.
From Kcert.Analyses.reduction Require Import ReadonlyFloatingFacts.
From Kcert.Analyses.integer Require Import SourceI32Form.
From Kcert.Analyses.warpfold Require Import WarpFoldExecution WarpFoldValues WarpFoldComponent WarpFoldBindings WarpFoldSyntax WarpFoldIteration WarpFoldTail.
Import ListNotations.

Lemma wf_identity_related:forall(scope:nat->Prop)instructions,
 (forall id,In id(wf_segment_names instructions)->scope id)->forallb wf_pureb instructions=true->
 Forall2(warp_fold_renamed_instruction scope(fun id=>id))instructions instructions.
Proof.
 intros scope instructions;induction instructions as[|instruction rest IH];intros Support Pure;[constructor|].
 cbn in Pure;apply Bool.andb_true_iff in Pure as[Head Tail].
 assert(Ids:scoped_primitive_ids scope instruction).
 { destruct instruction;cbn in Head;try discriminate;eexists;split;[reflexivity| |reflexivity|];apply Forall_forall;intros id Member;
   apply Support;unfold wf_segment_names;cbn[flat_map elementwise_instruction_ids];apply in_or_app;left;exact Member. }
 constructor.
 - apply warp_fold_identity_renamed;[destruct instruction;cbn in Head|-*;try discriminate;reflexivity|exact Ids].
 - apply IH;[|exact Tail].
   intros id Member;apply Support;unfold wf_segment_names in *;cbn[flat_map];apply in_or_app;right;exact Member.
Qed.

Section Tail.
Variable syntax:warp_fold_syntax.
Variable families:nat.
Variable trees epilogue:list structured_instruction.
Variable roots:list nat.
Variable cfg:byte_memory_config.
Variable context:thread_execution_context.
Hypothesis facts:wf_tail_facts syntax families trees epilogue roots.
Hypothesis distinct:NoDup roots.

Theorem wf_tail_execution:forall parent out local(partials:nat->list Z)fuel memory remaining env_tail final,
 check_execution_context Index64 context=Returned tt->
 List.length(wf_results syntax)=(wf_lanes*families)%nat->
 bind_runtime_values parent(wf_results syntax)out=Returned local->
 runtime_arguments_check Index64(repeat warp_fold_f32(wf_lanes*families))out=true->
 (forall lane,(lane<wf_lanes)%nat->warp_fold_encodes(warp_fold_project out(wf_positions families lane))=partials lane)->
 eval_instruction_prefix fuel Index64 cfg context(wf_tail syntax)local memory=Returned(remaining,(env_tail,final))->
 final=memory /\exists entry payload_env,
 bind_runtime_values parent roots(warp_fold_decodes(wf_root_words families partials))=Returned entry /\
 eval_pure_prefix Index64 context epilogue entry=Returned payload_env /\
 (forall id,In id(runtime_prefix_result_ids epilogue) \/ In id roots->env_tail id=payload_env id).
Proof.
 intros parent out local partials fuel memory remaining env_tail final Context ResultLength Bind Typed Partials Run.
 rewrite(wft_split _ _ _ _ _ facts)in Run.
 destruct(instruction_prefix_append_returned _ _ _ _ _ _ _ _ _ _ _ Run)as[treefuel[env_trees[treememory[TreeRun EpilogueRun]]]].
 pose proof(wf_pure_straight _(wft_trees _ _ _ _ _ facts))as TreeStraight.
 pose proof(wf_pure_straight _(wft_epilogue _ _ _ _ _ facts))as EpilogueStraight.
 destruct(warp_fold_prefix_facts _ _ _ _ _ _ _ _ _ _ TreeStraight TreeRun)as[TreeMemory[TreeFresh[TreeKept _]]];subst treememory.
 destruct(warp_fold_prefix_facts _ _ _ _ _ _ _ _ _ _ EpilogueStraight EpilogueRun)as[EpilogueMemory[EpilogueFresh[EpilogueKept _]]].
 split;[exact EpilogueMemory|].
 destruct(warp_fold_bind_success_facts _ _ _ _ Bind)as[ResultsDistinct[ResultsUnbound ResultsLength]].
 destruct(actual_readonly_floating_run_facts Index64 cfg context trees local memory env_trees memory
  (wf_pure_readonly _(wft_trees _ _ _ _ _ facts))(source_i32_prefix_run _ _ _ _ _ _ _ _ _ _ TreeRun))
  as[_[_ NodeFacts]].
 assert(LocalKept:forall id value,parent id=Some value->local id=Some value)
  by(intros;eapply bind_runtime_values_preserves_existing;eassumption).
 assert(Roots:forall family,(family<families)%nat->
  env_trees(nth family roots 0)=Some(warp_fold_decode(nth family(wf_root_words families partials)0%Z))).
 { intros family Family.
   destruct(wft_family _ _ _ _ _ facts family Family)as[nodes[Inside Checked]].
   unfold wf_root_words;rewrite warp_fold_nth_map_seq by exact Family.
   apply(warp_fold_checked_root_binding(wf_family_ids(wf_results syntax)family)nodes);[| |exact Checked].
   - apply wf_leaf_bindings.
     + unfold wf_family_ids;rewrite length_firstn,length_skipn,ResultLength;unfold wf_lanes in *;lia.
     + intros lane Lane.
       assert(Position:(wf_lanes*family+lane<List.length(wf_results syntax))%nat)by(rewrite ResultLength;unfold wf_lanes in *;nia).
       assert(Id:nth lane(wf_family_ids(wf_results syntax)family)0=nth(wf_lanes*family+lane)(wf_results syntax)0).
       { unfold wf_family_ids;rewrite nth_firstn,(proj2(Nat.ltb_lt lane wf_lanes)Lane),nth_skipn;f_equal;lia. }
       rewrite Id.
       assert(OutLength:(wf_lanes*family+lane<List.length out)%nat)by lia.
       assert(Value:local(nth(wf_lanes*family+lane)(wf_results syntax)0)=Some(nth(wf_lanes*family+lane)out(ScalarBinding(Poison Index)))).
       { eapply warp_fold_bind_lookup;[exact Bind|apply nth_error_nth';exact Position|apply nth_error_nth';exact OutLength]. }
       rewrite(TreeKept _ _ Value).
       rewrite <-(Partials lane Lane).
       unfold warp_fold_encodes,warp_fold_project,wf_positions;rewrite !map_map.
       rewrite warp_fold_nth_map_seq by exact Family.
       f_equal;symmetry;apply(warp_fold_decode_encode Index64).
       clear-Typed OutLength;revert out Typed OutLength;generalize(wf_lanes*families)%nat as count.
       generalize(wf_lanes*family+lane)%nat as position.
       induction position as[|position IH];intros count out Typed Bound;destruct count;destruct out as[|value rest];
        cbn in *;try lia;try discriminate;apply Bool.andb_true_iff in Typed as[Head Tail];[exact Head|apply(IH count);[exact Tail|lia]].
   - apply Forall_forall;intros node Member;rewrite Forall_forall in Inside,NodeFacts.
     exact(proj2(NodeFacts _(Inside node Member))). }
 assert(RootsUnbound:forall id,In id roots->parent id=None).
 { intros id Member;pose proof(TreeFresh id(wft_roots_trees _ _ _ _ _ facts id Member))as Unbound.
   destruct(parent id)as[value|]eqn:Value;[rewrite(LocalKept _ _ Value)in Unbound;discriminate|reflexivity]. }
 destruct(warp_fold_bind_succeeds roots parent(warp_fold_decodes(wf_root_words families partials))distinct RootsUnbound
  ltac:(unfold warp_fold_decodes,wf_root_words;rewrite !length_map,length_seq;exact(wft_roots_length _ _ _ _ _ facts)))
  as[entry Entry].
 set(scope:=fun id=>In id(runtime_prefix_result_ids epilogue) \/ In id roots \/
  (~In id(wf_results syntax) /\ ~In id(runtime_prefix_result_ids trees))).
 assert(Agree:scoped_renamed_environment scope(fun id=>id)env_trees entry).
 { intros id[Result|[Root|[NotResult NotTree]]].
   - rewrite(EpilogueFresh id Result).
     destruct(In_dec Nat.eq_dec id roots)as[Root|NotRoot].
     + exfalso;pose proof(EpilogueFresh id Result)as Unbound.
       apply In_nth_error in Root as[family At].
       assert(Family:(family<families)%nat)by(rewrite <-(wft_roots_length _ _ _ _ _ facts);apply nth_error_Some;rewrite At;discriminate).
       pose proof(Roots family Family)as Bound;rewrite(nth_error_nth _ _ _ At)in Bound;rewrite Bound in Unbound;discriminate.
     + rewrite(warp_fold_bind_outside _ _ _ _ Entry id NotRoot).
       pose proof(EpilogueFresh id Result)as Unbound.
       destruct(parent id)as[value|]eqn:Value;[|reflexivity].
       rewrite(TreeKept _ _(LocalKept _ _ Value))in Unbound;discriminate.
   - apply In_nth_error in Root as[family At].
     assert(Family:(family<families)%nat)by(rewrite <-(wft_roots_length _ _ _ _ _ facts);apply nth_error_Some;rewrite At;discriminate).
     pose proof(Roots family Family)as Bound;rewrite(nth_error_nth _ _ _ At)in Bound;rewrite Bound.
     symmetry;eapply warp_fold_bind_lookup;[exact Entry|exact At|].
     unfold warp_fold_decodes;rewrite nth_error_map.
     rewrite(nth_error_nth'(wf_root_words families partials)0%Z)by(unfold wf_root_words;rewrite length_map,length_seq;exact Family).
     reflexivity.
   - rewrite(actual_prefix_outside_results _ _ _ _ _ _ _ _ _ _ TreeRun id NotTree).
     rewrite(warp_fold_bind_outside _ _ _ _ Bind id NotResult).
     rewrite(warp_fold_bind_outside _ _ _ _ Entry id ltac:(intro Root;apply NotTree;apply(wft_roots_trees _ _ _ _ _ facts);exact Root)).
     reflexivity. }
 assert(Related:Forall2(warp_fold_renamed_instruction scope(fun id=>id))epilogue epilogue).
 { apply wf_identity_related;[|exact(wft_epilogue _ _ _ _ _ facts)].
   intros id Member;exact(wft_support _ _ _ _ _ facts id Member). }
 assert(Identity:scoped_renaming_injective scope(fun id=>id))by(intros a b _ _ Same;exact Same).
 destruct(warp_fold_renamed_prefix Index64 cfg context scope(fun id=>id)epilogue epilogue env_trees entry memory treefuel remaining
  env_tail final(List.length epilogue)Context Identity Related Agree EpilogueRun(le_n _))as[payload_env[PayloadRun PayloadAgree]].
 exists entry,payload_env;split;[exact Entry|split].
 - eapply wf_pure_prefix_eval;[exact(wf_pure_prefix _(wft_epilogue _ _ _ _ _ facts))|exact PayloadRun].
 - intros id Member;apply PayloadAgree;destruct Member as[Result|Root];[left;exact Result|right;left;exact Root].
Qed.
End Tail.
