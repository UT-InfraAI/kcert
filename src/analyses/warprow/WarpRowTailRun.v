(** Execution of the row statistics, the row finish and the element code
    after the source fold. The maximum root, every term and the sum root are
    the machine words of the oriented trees; the finish values are those of
    the finish code evaluated on the root environment and the two roots; and
    the stored element value is that of the element code evaluated on the
    output's own bindings, the roots and the finish values. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeTypes RuntimeStructured
 StructuredIR StaticStructured FloatingValue FloatingOps NormalizedOrderedTree RuntimeMemory.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding LaunchContext OrderedSubgroup OrderedWarpRow MemoryEquivalence Memref.
From Kcert.Analyses.prefix Require Import PrefixExecution PurePrefix.
From Kcert.Analyses.rewrite Require Import BodyCorrespondence.
From Kcert.Analyses.execution Require Import ScopedStructuredRenaming RuntimeResultReadFrames StructuredBindingFrame
 ParallelCoordinateExecution IterationFootprints.
From Kcert.Analyses.readonly Require Import ReadonlyPrefixReadSetTransport ReadonlyAllocationLocalTransport.
From Kcert.Analyses.reduction Require Import ReadonlyFloatingFacts.
From Kcert.Analyses.vector Require Import Fp16LoadRunExecution.
From Kcert.Analyses.integer Require Import SourceI32Form.
From Kcert.Analyses.warpfold Require Import WarpFoldValues WarpFoldComponent WarpFoldBindings WarpFoldSyntax WarpFoldTail
 WarpFoldTailRun WarpFoldFoldRun.
From Kcert.Analyses.warprow Require Import WarpRowTree WarpRowTail.
Import ListNotations.

Definition wr_f32_instructionb instruction:=match instruction with
 | FloatingInstruction _ operation _=>negb(floating_operation_hardware operation)&&
   match floating_operation_result operation with FloatingType Binary32=>true|_=>false end
 | _=>false end.

Section Tail.
Variable levels:nat.
Variable syntax:warp_fold_syntax.
Variable max_nodes:list wr_max_node.
Variable exponential:floating_operation.
Variable terms:list wr_term.
Variable sum_nodes:list ordered_float_node.
Variable max_root sum_root:nat.
Variable finish element:list structured_instruction.
Variable root_ids:list nat.
Notation lanes:=(warp_row_width levels).

Definition wr_stats:=flat_map wr_max_code max_nodes++flat_map(wr_term_code exponential max_root)terms++
 map ordered_node_instruction sum_nodes.
Definition wr_finish_ids:=runtime_prefix_result_ids finish.
Definition wr_default_term:={|wrt_difference:=0;wrt_exponential:=0;wrt_term:=0;wrt_max:=0;wrt_sum:=0|}.

Record wr_tail_facts:Prop:={
 wrt_split:wf_tail syntax=wr_stats++finish++element;
 wrt_results:List.length(wf_results syntax)=(2*lanes)%nat;
 wrt_terms_length:List.length terms=lanes;
 wrt_terms_inputs:forall lane,(lane<lanes)%nat->
  wrt_max(nth lane terms wr_default_term)=nth lane(wf_results syntax)0%nat /\
  wrt_sum(nth lane terms wr_default_term)=nth(lanes+lane)(wf_results syntax)0%nat;
 wrt_software:floating_operation_hardware exponential=false;
 wrt_max_tree:wr_tree_rootb levels(firstn lanes(wf_results syntax))(map wr_max_triple max_nodes)max_root=true;
 wrt_sum_tree:wr_tree_rootb levels(map wrt_term terms)sum_nodes sum_root=true;
 wrt_stats_pure:forallb wf_pureb wr_stats=true;
 wrt_finish_f32:forallb wr_f32_instructionb finish=true;
 wrt_finish_support:forall id,In id(wf_segment_names finish)->
  In id wr_finish_ids \/id=max_root \/id=sum_root \/In id root_ids;
 wrt_element_readonly:readonly_prefix_checkb element=true;
 wrt_element_straight:forallb warp_fold_straightb element=true;
 wrt_element_support:forall id,In id(wf_segment_names element)->
  In id(runtime_prefix_result_ids element) \/In id wr_finish_ids \/id=max_root \/id=sum_root \/
  (~In id(wf_results syntax) /\~In id(runtime_prefix_result_ids wr_stats));
 wrt_roots_distinct:NoDup(max_root::sum_root::wr_finish_ids);
 wrt_max_defined:In max_root(wf_results syntax) \/In max_root(runtime_prefix_result_ids wr_stats);
 wrt_sum_defined:In sum_root(wf_results syntax) \/In sum_root(runtime_prefix_result_ids wr_stats);
 wrt_finish_fresh:forall id,In id wr_finish_ids->~In id(wf_results syntax) /\~In id(runtime_prefix_result_ids wr_stats) /\
  ~In id root_ids}.
Hypothesis facts:wr_tail_facts.

(** The machine words of a row from the lanes' fold words. *)
Definition wr_max_word_of(partials:nat->list Z):=warp_row_root levels wr_max_word(fun lane=>nth 0 (partials lane)0%Z).
Definition wr_term_words(partials:nat->list Z)maximum lane:=
 wr_term_word exponential maximum(nth 0(partials lane)0%Z)(nth 1(partials lane)0%Z).
Definition wr_sum_word_of(partials:nat->list Z):=
 warp_row_root levels wr_add_word(wr_term_words partials(wr_max_word_of partials)).
(** The finish values: the finish code on the root environment and the roots. *)
Definition wr_finish_words context(root:runtime_environment)(roots:list Z):list Z:=
 match bind_runtime_values root[max_root;sum_root](warp_fold_decodes roots)with
 | Returned entry=>match eval_pure_prefix Index64 context finish entry with
   | Returned env=>warp_fold_encodes(map(fun id=>match env id with Some value=>value|None=>FloatingBinding(FloatPoison Binary32)end)
     wr_finish_ids)
   | _=>[] end
 | _=>[] end.

Lemma wr_straight_readonly:forall instructions,forallb warp_fold_straightb instructions=true->Forall readonly_instruction instructions.
Proof.
 induction instructions as[|instruction rest IH];intros Straight;constructor;cbn in Straight;
 apply Bool.andb_true_iff in Straight as[Head Tail];[destruct instruction;cbn in Head|-*;try discriminate;exact I|apply IH;exact Tail].
Qed.
Lemma wr_pure_straight:forall instructions,forallb wf_pureb instructions=true->forallb warp_fold_straightb instructions=true.
Proof. apply wf_pure_straight. Qed.
Lemma wr_f32_pure:forall instructions,forallb wr_f32_instructionb instructions=true->forallb wf_pureb instructions=true.
Proof.
 induction instructions as[|instruction rest IH];intros Checked;[reflexivity|].
 cbn in Checked|-*;apply Bool.andb_true_iff in Checked as[Head Tail];rewrite IH by exact Tail.
 destruct instruction;cbn in Head|-*;try discriminate;apply Bool.andb_true_iff in Head as[Software _];rewrite Software;reflexivity.
Qed.
Lemma wr_f32_result:forall instructions id,forallb wr_f32_instructionb instructions=true->In id(runtime_prefix_result_ids instructions)->
 exists operation operands,In(FloatingInstruction id operation operands)instructions /\
  floating_operation_hardware operation=false /\floating_operation_result operation=FloatingType Binary32.
Proof.
 induction instructions as[|instruction rest IH];intros id Checked Member;[contradiction|].
 cbn in Checked;apply Bool.andb_true_iff in Checked as[Head Tail].
 cbn[runtime_prefix_result_ids flat_map]in Member;apply in_app_or in Member as[Here|There].
 - destruct instruction as[| | | | | | |result operation operands| | | |];cbn in Head;try discriminate.
   cbn in Here;destruct Here as[<-|[]].
   apply Bool.andb_true_iff in Head as[Software Format];apply Bool.negb_true_iff in Software.
   exists operation,operands;split;[left;reflexivity|split;[exact Software|]].
   destruct(floating_operation_result operation)as[| |[]|];try discriminate;reflexivity.
 - destruct(IH id Tail There)as[operation[operands[Inside Rest]]];exists operation,operands;split;[right;exact Inside|exact Rest].
Qed.
Lemma wr_identity_related:forall(scope:nat->Prop)instructions,
 (forall id,In id(wf_segment_names instructions)->scope id)->forallb warp_fold_straightb instructions=true->
 Forall2(warp_fold_renamed_instruction scope(fun id=>id))instructions instructions.
Proof.
 intros scope instructions;induction instructions as[|instruction rest IH];intros Support Straight;[constructor|].
 cbn in Straight;apply Bool.andb_true_iff in Straight as[Head Tail].
 assert(Ids:scoped_primitive_ids scope instruction).
 { destruct instruction;cbn in Head;try discriminate;eexists;split;try reflexivity;apply Forall_forall;intros id Member;
   apply Support;unfold wf_segment_names;cbn[flat_map elementwise_instruction_ids];apply in_or_app;left;exact Member. }
 constructor.
 - apply warp_fold_identity_renamed;[exact Head|exact Ids].
 - apply IH;[|exact Tail].
   intros id Member;apply Support;unfold wf_segment_names in *;cbn[flat_map];apply in_or_app;right;exact Member.
Qed.
Lemma wr_results_app:forall first second id,In id(runtime_prefix_result_ids(first++second))<->
 In id(runtime_prefix_result_ids first) \/In id(runtime_prefix_result_ids second).
Proof. intros;unfold runtime_prefix_result_ids;rewrite flat_map_app;apply in_app_iff. Qed.
Lemma wr_code_in_stats:forall instruction,
 (exists node,In node max_nodes /\In instruction(wr_max_code node)) \/
 (exists term,In term terms /\In instruction(wr_term_code exponential max_root term)) \/
 (exists node,In node sum_nodes /\instruction=ordered_node_instruction node)->
 In instruction wr_stats.
Proof.
 intros instruction[[node[Node Inside]]|[[term[Term Inside]]|[node[Node ->]]]];unfold wr_stats;
 repeat rewrite in_app_iff;[left|right;left|right;right];
 [apply in_flat_map;eauto|apply in_flat_map;eauto|apply in_map;exact Node].
Qed.

(** The output's payload environment: its own bindings, the two roots and
    the finish values. *)
Definition wr_payload_env(parent:runtime_environment)(words:list Z):=
 bind_runtime_values parent(max_root::sum_root::wr_finish_ids)(warp_fold_decodes words).

Theorem wr_tail_execution:forall context cfg parent root out local(partials:nat->list Z)fuel memory snapshot remaining env_tail final,
 check_execution_context Index64 context=Returned tt->
 bind_runtime_values parent(wf_results syntax)out=Returned local->
 runtime_arguments_check Index64(repeat warp_fold_f32(2*lanes))out=true->
 (forall lane,(lane<lanes)%nat->partials lane=warp_fold_encodes(warp_fold_project out[lane;(lanes+lane)%nat]))->
 (forall id value,root id=Some value->parent id=Some value)->
 (forall id,In id root_ids->root id<>None)->
 (forall id,In id(readonly_prefix_views element)->~In id(wf_results syntax) /\~In id(runtime_prefix_result_ids(wf_tail syntax)))->
 (forall id binding view,In id(readonly_prefix_views element)->parent id=Some binding->runtime_view_layout binding=Some view->
  one_allocation_agreement memory snapshot(view_allocation view))->
 eval_instruction_prefix fuel Index64 cfg context(wf_tail syntax)local memory=Returned(remaining,(env_tail,final))->
 let maximum:=wr_max_word_of partials in let total:=wr_sum_word_of partials in
 let words:=maximum::total::wr_finish_words context root[maximum;total]in
 final=memory /\exists payload payload_env,
 wr_payload_env parent words=Returned payload /\
 eval_instruction_prefix(List.length element)Index64 cfg context element payload snapshot=Returned(0%nat,(payload_env,snapshot)) /\
 forall id,In id(runtime_prefix_result_ids element) \/In id wr_finish_ids \/id=max_root \/id=sum_root->env_tail id=payload_env id.
Proof.
 intros context cfg parent root out local partials fuel memory snapshot remaining env_tail final Context Bind Typed Partials
  RootKept RootBound Views ViewAgree Run maximum total words.
 rewrite(wrt_split facts)in Run.
 destruct(instruction_prefix_append_returned _ _ _ _ _ _ _ _ _ _ _ Run)as[f1[env_s[m1[StatsRun Rest]]]].
 destruct(instruction_prefix_append_returned _ _ _ _ _ _ _ _ _ _ _ Rest)as[f2[env_f[m2[FinishRun ElementRun]]]].
 pose proof(wr_pure_straight _(wrt_stats_pure facts))as StatsStraight.
 pose proof(wr_pure_straight _(wr_f32_pure _(wrt_finish_f32 facts)))as FinishStraight.
 pose proof(wrt_element_straight facts)as ElementStraight.
 destruct(warp_fold_prefix_facts _ _ _ _ _ _ _ _ _ _ StatsStraight StatsRun)as[M1[StatsFresh[StatsKept _]]];subst m1.
 destruct(warp_fold_prefix_facts _ _ _ _ _ _ _ _ _ _ FinishStraight FinishRun)as[M2[FinishFresh[FinishKept _]]];subst m2.
 destruct(warp_fold_prefix_facts _ _ _ _ _ _ _ _ _ _ ElementStraight ElementRun)as[Final[ElementFresh[ElementKept _]]];subst final.
 split;[reflexivity|].
 destruct(warp_fold_bind_success_facts _ _ _ _ Bind)as[ResultsDistinct[ResultsUnbound ResultsLength]].
 assert(TailStraight:forallb warp_fold_straightb(wr_stats++finish++element)=true)
  by(rewrite !forallb_app,StatsStraight,FinishStraight,ElementStraight;reflexivity).
 destruct(actual_readonly_floating_run_facts Index64 cfg context _ local memory env_tail memory
  (wr_straight_readonly _ TailStraight)(source_i32_prefix_run _ _ _ _ _ _ _ _ _ _ Run))as[_[_ TailFacts]].
 assert(Fact:forall instruction,In instruction(wr_stats++finish++element)->floating_instruction_fact Index64 env_tail instruction).
 { intros instruction Member;rewrite Forall_forall in TailFacts;exact(proj2(TailFacts _ Member)). }
 assert(StatsFact:forall instruction,In instruction wr_stats->floating_instruction_fact Index64 env_tail instruction)
  by(intros;apply Fact,in_or_app;left;assumption).
 assert(LocalKept:forall id value,parent id=Some value->local id=Some value)
  by(intros;eapply bind_runtime_values_preserves_existing;eassumption).
 assert(TailKept:forall id value,local id=Some value->env_tail id=Some value)
  by(intros;apply ElementKept,FinishKept,StatsKept;assumption).
 assert(OutLength:List.length out=(2*lanes)%nat)by(rewrite <-ResultsLength;exact(wrt_results facts)).
 assert(OutTyped:forall position,(position<2*lanes)%nat->
  runtime_binding_check Index64 warp_fold_f32(nth position out(ScalarBinding(Poison Index)))=true).
 { clear-Typed OutLength;intros position;revert out Typed OutLength;generalize(2*lanes)%nat as count.
   induction position as[|position IH];intros count out Checked Length Bound;destruct count;destruct out as[|value rest];
   cbn in *;try lia;try discriminate;apply Bool.andb_true_iff in Checked as[Head Tail];[exact Head|apply(IH count);[exact Tail|lia|lia]]. }
 assert(ResultValue:forall position,(position<2*lanes)%nat->
  env_tail(nth position(wf_results syntax)0%nat)=Some(nth position out(ScalarBinding(Poison Index)))).
 { intros position Position;apply TailKept;eapply warp_fold_bind_lookup;[exact Bind| |];apply nth_error_nth';lia. }
 assert(Word:forall lane slot,(lane<lanes)%nat->(slot<2)%nat->
  env_tail(nth(lanes*slot+lane)(wf_results syntax)0%nat)=Some(warp_fold_decode(nth slot(partials lane)0%Z))).
 { intros lane slot Lane Slot;rewrite Partials by exact Lane.
   destruct slot as[|[|]];[| |lia].
   - replace(lanes*0+lane)%nat with lane by lia;rewrite ResultValue by lia;f_equal.
     unfold warp_fold_encodes,warp_fold_project;cbn.
     symmetry;eapply warp_fold_decode_encode;apply OutTyped;lia.
   - replace(lanes*1+lane)%nat with(lanes+lane)%nat by lia;rewrite ResultValue by lia;f_equal.
     unfold warp_fold_encodes,warp_fold_project;cbn.
     symmetry;eapply warp_fold_decode_encode;apply OutTyped;lia. }
 (* The maximum tree. *)
 assert(MaxBinding:env_tail max_root=Some(warp_fold_decode maximum)).
 { apply(wr_checked_root_binding wr_max_word wr_max_triple_fact wr_max_triple_fact_sound levels
    (firstn lanes(wf_results syntax))(map wr_max_triple max_nodes));[|apply Forall_map|exact(wrt_max_tree facts)].
   - intros lane Lane;rewrite nth_firstn,(proj2(Nat.ltb_lt _ _)Lane).
     replace lane with(lanes*0+lane)%nat at 1 by lia;apply Word;lia.
   - apply Forall_forall;intros node Member;exists node;split;[reflexivity|].
     apply Forall_forall;intros instruction Inside;apply StatsFact,wr_code_in_stats;left;exists node;auto. }
 (* The terms. *)
 assert(TermBinding:forall lane,(lane<lanes)%nat->
  env_tail(wrt_term(nth lane terms wr_default_term))=Some(warp_fold_decode(wr_term_words partials maximum lane))).
 { intros lane Lane;destruct(wrt_terms_inputs facts lane Lane)as[Max Sum].
   assert(Member:In(nth lane terms wr_default_term)terms)by(apply nth_In;rewrite(wrt_terms_length facts);exact Lane).
   apply(wr_term_sound env_tail exponential max_root);[exact(wrt_software facts)| |exact MaxBinding| |].
   - apply Forall_forall;intros instruction Inside;apply StatsFact,wr_code_in_stats;right;left;eexists;split;eassumption.
   - rewrite Max;replace lane with(lanes*0+lane)%nat at 1 by lia;apply Word;lia.
   - rewrite Sum;replace(lanes+lane)%nat with(lanes*1+lane)%nat by lia;apply Word;lia. }
 (* The sum tree. *)
 assert(SumBinding:env_tail sum_root=Some(warp_fold_decode total)).
 { apply(wr_checked_root_binding wr_add_word wr_add_fact wr_add_sound levels(map wrt_term terms)sum_nodes);
   [|apply Forall_forall|exact(wrt_sum_tree facts)].
   - intros lane Lane;rewrite(nth_indep _ _(wrt_term wr_default_term))by(rewrite length_map,(wrt_terms_length facts);exact Lane).
     rewrite map_nth;apply TermBinding;exact Lane.
   - intros node Member;apply StatsFact,wr_code_in_stats;right;right;exists node;auto. }
 (* Root freshness and the binding of the roots in the earlier environments. *)
 assert(DefinedUnbound:forall id,In id(wf_results syntax) \/In id(runtime_prefix_result_ids wr_stats)->parent id=None).
 { intros id[Result|Stat];[apply ResultsUnbound;exact Result|].
   pose proof(StatsFresh id Stat)as Unbound;destruct(parent id)as[value|]eqn:Value;[|reflexivity].
   rewrite(LocalKept _ _ Value)in Unbound;discriminate. }
 assert(RootUnbound:forall id,parent id=None->root id=None).
 { intros id Unbound;destruct(root id)as[value|]eqn:Value;[rewrite(RootKept _ _ Value)in Unbound;discriminate|reflexivity]. }
 assert(MaxParent:parent max_root=None)by(apply DefinedUnbound;exact(wrt_max_defined facts)).
 assert(SumParent:parent sum_root=None)by(apply DefinedUnbound;exact(wrt_sum_defined facts)).
 assert(StatsBound:forall id,In id(wf_results syntax) \/In id(runtime_prefix_result_ids wr_stats)->env_s id<>None).
 { intros id[Result|Stat].
   - apply In_nth_error in Result as[position At].
     assert(Position:(position<2*lanes)%nat)by(rewrite <-(wrt_results facts);apply nth_error_Some;rewrite At;discriminate).
     assert(Value:local id=Some(nth position out(ScalarBinding(Poison Index)))).
     { eapply warp_fold_bind_lookup;[exact Bind|exact At|apply nth_error_nth';lia]. }
     rewrite(StatsKept _ _ Value);discriminate.
   - exact(warp_fold_prefix_bound _ _ _ _ _ _ _ _ _ _ StatsStraight StatsRun id Stat). }
 assert(Later:forall id,env_s id<>None->env_tail id=env_s id).
 { intros id Bound;destruct(env_s id)as[value|]eqn:Value;[|contradiction].
   apply ElementKept,FinishKept;exact Value. }
 assert(MaxStats:env_s max_root=Some(warp_fold_decode maximum)).
 { pose proof(StatsBound _(wrt_max_defined facts))as Bound;rewrite <-(Later _ Bound);exact MaxBinding. }
 assert(SumStats:env_s sum_root=Some(warp_fold_decode total)).
 { pose proof(StatsBound _(wrt_sum_defined facts))as Bound;rewrite <-(Later _ Bound);exact SumBinding. }
 pose proof(wrt_roots_distinct facts)as Distinct.
 inversion Distinct as[|? ? MaxOutside Distinct1];subst;inversion Distinct1 as[|? ? SumOutside FinishDistinct];subst.
 (* The finish on the root environment. *)
 destruct(warp_fold_bind_succeeds[max_root;sum_root]root[warp_fold_decode maximum;warp_fold_decode total]
  ltac:(constructor;[intros[Same|[]];apply MaxOutside;left;exact Same|constructor;[intros[]|constructor]])
  ltac:(intros id[<-|[<-|[]]];apply RootUnbound;assumption)eq_refl)as[entry Entry].
 set(finish_scope:=fun id=>In id(wf_segment_names finish)).
 assert(FinishAgree:scoped_renamed_environment finish_scope(fun id=>id)env_s entry).
 { intros id Member;destruct(wrt_finish_support facts id Member)as[Result|[->|[->|Root]]].
   - rewrite(FinishFresh id Result).
     assert(NotMax:id<>max_root)by(intro Same;subst;apply MaxOutside;right;exact Result).
     assert(NotSum:id<>sum_root)by(intro Same;subst;apply SumOutside;exact Result).
     rewrite(warp_fold_bind_outside _ _ _ _ Entry id ltac:(intros[Same|[Same|[]]];congruence)).
     symmetry;apply RootUnbound;destruct(parent id)as[value|]eqn:Value;[|reflexivity].
     pose proof(FinishFresh id Result)as Unbound;rewrite(StatsKept _ _(LocalKept _ _ Value))in Unbound;discriminate.
   - rewrite MaxStats;symmetry;exact(warp_fold_bind_lookup _ _ _ _ Entry 0 _ _ eq_refl eq_refl).
   - rewrite SumStats;symmetry;exact(warp_fold_bind_lookup _ _ _ _ Entry 1 _ _ eq_refl eq_refl).
   - pose proof(RootBound id Root)as Bound;destruct(root id)as[value|]eqn:Value;[|contradiction].
     assert(NotMax:id<>max_root)by(intro Same;subst;rewrite(RootUnbound _ MaxParent)in Value;discriminate).
     assert(NotSum:id<>sum_root)by(intro Same;subst;rewrite(RootUnbound _ SumParent)in Value;discriminate).
     rewrite(warp_fold_bind_outside _ _ _ _ Entry id ltac:(intros[Same|[Same|[]]];congruence)),Value.
     apply StatsKept,LocalKept,RootKept;exact Value. }
 assert(FinishRelated:Forall2(warp_fold_renamed_instruction finish_scope(fun id=>id))finish finish)
  by(apply wr_identity_related;[intros id Member;exact Member|exact FinishStraight]).
 assert(Identity:forall scope,scoped_renaming_injective scope(fun id=>id))by(intros scope a b _ _ Same;exact Same).
 destruct(warp_fold_renamed_prefix Index64 cfg context finish_scope(fun id=>id)finish finish env_s entry memory f1 f2 env_f memory
  (List.length finish)Context(Identity _)FinishRelated FinishAgree FinishRun(le_n _))as[finished[FinishTarget FinishAfter]].
 assert(FinishPure:eval_pure_prefix Index64 context finish entry=Returned finished)
  by(eapply wf_pure_prefix_eval;[exact(wf_pure_prefix _(wr_f32_pure _(wrt_finish_f32 facts)))|exact FinishTarget]).
 assert(FinishValue:forall id,In id wr_finish_ids->exists value,env_f id=Some value /\finished id=Some value /\
  runtime_binding_check Index64 warp_fold_f32 value=true).
 { intros id Member.
   destruct(wr_f32_result _ _(wrt_finish_f32 facts)Member)as[operation[operands[Inside[Software Format]]]].
   pose proof(Fact _(ltac:(apply in_or_app;right;apply in_or_app;left;exact Inside)))as InstructionFact.
   unfold floating_instruction_fact in InstructionFact;rewrite Software in InstructionFact.
   destruct InstructionFact as[args[value[_[Eval Bound]]]].
   pose proof(warp_fold_prefix_bound _ _ _ _ _ _ _ _ _ _ FinishStraight FinishRun id Member)as FinishBound.
   destruct(env_f id)as[actual|]eqn:Actual;[|contradiction].
   assert(Same:actual=value).
   { rewrite(ElementKept _ _ Actual)in Bound;injection Bound as <-;reflexivity. }
   subst actual;exists value;split;[reflexivity|split].
   - rewrite <-(FinishAfter id(ltac:(unfold finish_scope,wf_segment_names;
      apply in_flat_map;exists(FloatingInstruction id operation operands);split;[exact Inside|left;reflexivity])));exact Actual.
   - pose proof(eval_floating_return_typed _ _ _ _ Eval)as Checked;rewrite Format in Checked;exact Checked. }
 (* The payload environment. *)
 assert(FinishWords:wr_finish_words context root[maximum;total]=
  warp_fold_encodes(map(fun id=>match finished id with Some value=>value|None=>FloatingBinding(FloatPoison Binary32)end)wr_finish_ids)).
 { unfold wr_finish_words;cbn[warp_fold_decodes map];rewrite Entry;cbn[bind_execution].
   unfold warp_fold_decodes in Entry;cbn in Entry;rewrite FinishPure;reflexivity. }
 assert(FinishUnbound:forall id,In id wr_finish_ids->parent id=None).
 { intros id Member;pose proof(FinishFresh id Member)as Unbound;destruct(parent id)as[value|]eqn:Value;[|reflexivity].
   rewrite(StatsKept _ _(LocalKept _ _ Value))in Unbound;discriminate. }
 destruct(warp_fold_bind_succeeds(max_root::sum_root::wr_finish_ids)parent(warp_fold_decodes words)Distinct
  ltac:(intros id[<-|[<-|Member]];[exact MaxParent|exact SumParent|apply FinishUnbound;exact Member])
  ltac:(unfold words,warp_fold_decodes;rewrite FinishWords,length_map;cbn[List.length];rewrite warp_fold_encodes_length,length_map;reflexivity))
  as[payload Payload].
 assert(PayloadFinish:forall id,In id wr_finish_ids->payload id=env_f id).
 { intros id Member;destruct(FinishValue id Member)as[value[Actual[Finished Checked]]];rewrite Actual.
   apply In_nth_error in Member as[position At].
   apply(warp_fold_bind_lookup _ _ _ _ Payload(S(S position)));[exact At|].
   unfold words,warp_fold_decodes;rewrite FinishWords;cbn[map nth_error].
   unfold warp_fold_encodes;rewrite !map_map,nth_error_map,At;cbn.
   rewrite Finished;f_equal;eapply warp_fold_decode_encode;exact Checked. }
 assert(EnvFMax:env_f max_root=Some(warp_fold_decode maximum))by(rewrite FinishKept with(value:=warp_fold_decode maximum);[reflexivity|exact MaxStats]).
 assert(EnvFSum:env_f sum_root=Some(warp_fold_decode total))by(rewrite FinishKept with(value:=warp_fold_decode total);[reflexivity|exact SumStats]).
 assert(PayloadMax:payload max_root=Some(warp_fold_decode maximum))by exact(warp_fold_bind_lookup _ _ _ _ Payload 0 _ _ eq_refl eq_refl).
 assert(PayloadSum:payload sum_root=Some(warp_fold_decode total))by exact(warp_fold_bind_lookup _ _ _ _ Payload 1 _ _ eq_refl eq_refl).
 (* The element code on the payload environment. *)
 set(element_scope:=fun id=>In id(wf_segment_names element)).
 assert(ElementAgree:scoped_renamed_environment element_scope(fun id=>id)env_f payload).
 { intros id Member;destruct(In_dec Nat.eq_dec id(runtime_prefix_result_ids element))as[Result|NotResult].
   - rewrite(ElementFresh id Result).
     destruct(In_dec Nat.eq_dec id(max_root::sum_root::wr_finish_ids))as[Root|NotRoot].
     + exfalso;pose proof(ElementFresh id Result)as Unbound.
       destruct Root as[<-|[<-|Finish]];[rewrite EnvFMax in Unbound|rewrite EnvFSum in Unbound|
        destruct(FinishValue id Finish)as[value[Actual _]];rewrite Actual in Unbound];discriminate.
     + rewrite(warp_fold_bind_outside _ _ _ _ Payload id NotRoot).
       symmetry;destruct(parent id)as[value|]eqn:Value;[|reflexivity].
       pose proof(ElementFresh id Result)as Unbound;rewrite(FinishKept _ _(StatsKept _ _(LocalKept _ _ Value)))in Unbound;discriminate.
   - destruct(In_dec Nat.eq_dec id wr_finish_ids)as[Finish|NotFinish];[symmetry;apply PayloadFinish;exact Finish|].
     destruct(Nat.eq_dec id max_root)as[->|NotMax];[rewrite EnvFMax,PayloadMax;reflexivity|].
     destruct(Nat.eq_dec id sum_root)as[->|NotSum];[rewrite EnvFSum,PayloadSum;reflexivity|].
     destruct(wrt_element_support facts id Member)as[Result|[Finish|[Same|[Same|[NotOut NotStat]]]]];try contradiction.
     rewrite(actual_prefix_outside_results _ _ _ _ _ _ _ _ _ _ FinishRun id NotFinish).
     rewrite(actual_prefix_outside_results _ _ _ _ _ _ _ _ _ _ StatsRun id NotStat).
     rewrite(warp_fold_bind_outside _ _ _ _ Bind id NotOut).
     rewrite(warp_fold_bind_outside _ _ _ _ Payload id ltac:(intros[Same|[Same|Finish]];[congruence|congruence|contradiction])).
     reflexivity. }
 assert(ElementRelated:Forall2(warp_fold_renamed_instruction element_scope(fun id=>id))element element)
  by(apply wr_identity_related;[intros id Member;exact Member|exact ElementStraight]).
 destruct(warp_fold_renamed_prefix Index64 cfg context element_scope(fun id=>id)element element env_f payload memory f2 remaining env_tail memory
  (List.length element)Context(Identity _)ElementRelated ElementAgree ElementRun(le_n _))as[payload_env[ElementTarget ElementAfter]].
 rewrite Nat.sub_diag in ElementTarget.
 assert(Loads:prefix_load_allocations_agree element payload memory snapshot).
 { intros id binding view Member Known Layout;destruct(Views id Member)as[NotOut NotTail].
   assert(NotRoot:~In id(max_root::sum_root::wr_finish_ids)).
   { rewrite(wrt_split facts)in NotTail.
     intros[<-|[<-|Finish]].
     - destruct(wrt_max_defined facts)as[Out|Stat];[contradiction|apply NotTail,wr_results_app;left;exact Stat].
     - destruct(wrt_sum_defined facts)as[Out|Stat];[contradiction|apply NotTail,wr_results_app;left;exact Stat].
     - apply NotTail,wr_results_app;right;apply wr_results_app;left;exact Finish. }
   rewrite(warp_fold_bind_outside _ _ _ _ Payload id NotRoot)in Known.
   exact(ViewAgree id binding view Member Known Layout). }
 destruct(checked_readonly_prefix_allocation_transport _ _ _ _ _ _ _ _ _ _ _(wrt_element_readonly facts)Loads ElementTarget)
  as[_ SnapshotRun].
 exists payload,payload_env;split;[exact Payload|split;[exact SnapshotRun|]].
 intros id[Result|[Finish|[Same|Same]]];try subst id.
 - apply ElementAfter;unfold element_scope,wf_segment_names.
   unfold runtime_prefix_result_ids in Result;apply in_flat_map in Result as[instruction[Inside Here]].
   apply in_flat_map;exists instruction;split;[exact Inside|].
   assert(Straight:warp_fold_straightb instruction=true)by(rewrite forallb_forall in ElementStraight;apply ElementStraight;exact Inside).
   destruct instruction;cbn in Straight;try discriminate;cbn in Here|-*;destruct Here as[<-|[]];left;reflexivity.
 - destruct(FinishValue id Finish)as[value[Actual _]].
   rewrite(ElementKept _ _ Actual);symmetry.
   eapply instruction_prefix_preserves_existing;[exact SnapshotRun|rewrite PayloadFinish by exact Finish;exact Actual].
 - rewrite(ElementKept _ _ EnvFMax);symmetry;eapply instruction_prefix_preserves_existing;[exact SnapshotRun|exact PayloadMax].
 - rewrite(ElementKept _ _ EnvFSum);symmetry;eapply instruction_prefix_preserves_existing;[exact SnapshotRun|exact PayloadSum].
Qed.
End Tail.
