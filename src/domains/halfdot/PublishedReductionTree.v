(** Generated shared reads and FP32 joins consume the actual published slots. *)
From Stdlib Require Import Lists.List ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeMemory StructuredIR ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory Memref LaunchContext.
From Kcert.Analyses Require Import base.BalancedReductionPlan halfdot.ReductionPlanExecution.
From Kcert.Domains.halfdot Require Import ReductionTreeProgram.
From Kcert.Analyses Require Import prefix.PrefixExecution.
From Kcert.Domains.halfdot Require Import PublishedLeaderReads LeaderDecodedLoop.
From Kcert.Analyses Require Import publication.OwnedPublishedWordArray.
From Kcert.Domains.halfdot Require Import ReductionPartialLoads.
Import ListNotations.
Open Scope Z_scope.
Record published_tree_program := {
 published_tree_plan:reduction_plan;
 published_tree_instructions:list structured_instruction;
 published_tree_result:nat;
 published_tree_next:nat
}.
Definition compile_published_tree view fresh lanes : option published_tree_program :=
 match balanced_reduction_plan lanes with
 |None=>None
 |Some plan=>let reads:=compile_partial_reads view fresh 0 lanes in
 match compile_reduction_plan(partial_read_ids reads)(partial_read_next reads)plan with
 |None=>None
 |Some code=>Some{|published_tree_plan:=plan;
 published_tree_instructions:=partial_read_instructions reads++reduction_instructions code;
 published_tree_result:=reduction_result code;published_tree_next:=reduction_next code|}end end.
Theorem compiled_published_tree_actual_reads:forall iw cfg context view_id view fresh lanes program partials env memory fuel remaining after final,
 compile_published_tree view_id fresh lanes=Some program->length partials=lanes->
 check_execution_context iw context=Returned tt->env view_id=Some(FloatingMemrefBinding Binary32 view)->
 (forall position value,nth_error partials position=Some value->
 eval_runtime_memref_load iw cfg(execution_access_context context)memory(FloatingMemrefBinding Binary32 view)[make_bits iw Index(Z.of_nat position)]=Returned value)->
 eval_instruction_prefix fuel iw cfg context(published_tree_instructions program)env memory=Returned(remaining,(after,final))->
 balanced_reduction_plan lanes=Some(published_tree_plan program)/\
 exists value,eval_partial_reduction_plan iw partials(published_tree_plan program)=Returned value/\
 after(published_tree_result program)=Some value/\final=memory.
Proof.
 intros iw cfg context view_id view fresh lanes program partials env memory fuel remaining after final Compiled Length Context View Reads Run.
 unfold compile_published_tree in Compiled;destruct(balanced_reduction_plan lanes)as[plan|]eqn:Plan;[|discriminate].
 destruct(compile_reduction_plan(partial_read_ids(compile_partial_reads view_id fresh 0 lanes))
 (partial_read_next(compile_partial_reads view_id fresh 0 lanes))plan)as[code|]eqn:Code;[|discriminate].
 injection Compiled as Equal;subst program;cbn[published_tree_instructions]in Run;cbn[published_tree_plan published_tree_result].
 split;[reflexivity|].
 destruct(instruction_prefix_append_result _ _ _ _ _ _ _ _ _ _ _ Run)as[read_fuel[read_env[read_memory[Loaded Joined]]]].
 rewrite<-Length in Loaded,Code.
 assert(ActualReads:forall position value,nth_error partials position=Some value->
 eval_runtime_memref_load iw cfg(execution_access_context context)memory(FloatingMemrefBinding Binary32 view)
 [make_bits iw Index(0+Z.of_nat position)]=Returned value).
 { intros;rewrite Z.add_0_l;eapply Reads;eassumption. }
 destruct(compiled_partial_reads_actual_values partials iw cfg context view_id view fresh 0 env memory fuel read_fuel read_env read_memory Context View ActualReads Loaded)
 as[Lookup Memory];subst read_memory.
 eapply compiled_reduction_program_evaluates_plan;eassumption.
Qed.
Lemma leader_slots_nth_exact:forall published iw cfg memory partial_view flag_view start position partial flag,
 leader_slots_from iw cfg memory partial_view flag_view start published->nth_error published position=Some(partial,flag)->
 leader_published_slot iw cfg memory partial_view flag_view(start+Z.of_nat position)partial flag.
Proof.
 induction published as[|[head valid]rest IH];intros iw cfg memory partial_view flag_view start[|position]partial flag Slots Found;cbn in Found;try discriminate.
 - injection Found as SamePartial SameFlag;subst;cbn[leader_slots_from]in Slots;rewrite Z.add_0_r;exact(proj1 Slots).
 - cbn[leader_slots_from]in Slots;rewrite Nat2Z.inj_succ.
 replace(start+Z.succ(Z.of_nat position))with(start+1+Z.of_nat position)by lia.
 eapply IH;[exact(proj2 Slots)|exact Found].
Qed.
Theorem leader_slots_partial_reads:forall published iw cfg owner memory partial_view flag_view extent,
 dense_owned_word_access iw cfg owner memory partial_view extent->
 leader_slots_from iw cfg memory partial_view flag_view 0 published->
 Z.of_nat(length published)<=extent->extent<=scalar_modulus iw Index->
 forall position value,nth_error(map fst published)position=Some value->
 eval_runtime_memref_load iw cfg owner memory(FloatingMemrefBinding Binary32 partial_view)[make_bits iw Index(Z.of_nat position)]=Returned value.
Proof.
 intros published iw cfg owner memory partial_view flag_view extent Access Slots Length Extent position value Found.
 destruct(nth_error published position)as[[partial flag]|]eqn:Pair.
 - rewrite nth_error_map,Pair in Found;cbn in Found;injection Found as Equal;subst value.
   pose proof(leader_slots_nth_exact _ _ _ _ _ _ _ _ _ _ Slots Pair)as Slot;rewrite Z.add_0_l in Slot.
   destruct Slot as[[raw[Value[Initialized Wellformed]]]Flag];subst partial.
   assert(Range:0<=Z.of_nat position<extent).
   { assert(Bound:(position<length published)%nat)by(apply nth_error_Some;rewrite Pair;discriminate);lia. }
   destruct(dense_owned_exact_fp32_published_read _ _ _ _ _ _ _ _ Access Range Initialized Wellformed)as[event[Loaded Fields]].
   unfold make_bits;rewrite normalize_bits_small by lia.
   eapply traced_runtime_load_result;exact Loaded.
 - rewrite nth_error_map,Pair in Found;discriminate.
Qed.
Theorem compiled_published_tree_uses_released_slots:forall published iw cfg context view_id partial_view flag_view extent fresh lanes program env memory fuel remaining after final,
 compile_published_tree view_id fresh lanes=Some program->length published=lanes->
 check_execution_context iw context=Returned tt->env view_id=Some(FloatingMemrefBinding Binary32 partial_view)->
 dense_owned_word_access iw cfg(execution_access_context context)memory partial_view extent->
 leader_slots_from iw cfg memory partial_view flag_view 0 published->
 Z.of_nat lanes<=extent->extent<=scalar_modulus iw Index->
 eval_instruction_prefix fuel iw cfg context(published_tree_instructions program)env memory=Returned(remaining,(after,final))->
 balanced_reduction_plan lanes=Some(published_tree_plan program)/\
 exists value,eval_partial_reduction_plan iw(map fst published)(published_tree_plan program)=Returned value/\
 after(published_tree_result program)=Some value/\final=memory.
Proof.
 intros published iw cfg context view_id partial_view flag_view extent fresh lanes program env memory fuel remaining after final Compiled Length Context View Access Slots Size Extent Run.
 eapply compiled_published_tree_actual_reads;[exact Compiled|rewrite length_map;exact Length|exact Context|exact View| |exact Run].
 eapply leader_slots_partial_reads;[exact Access|exact Slots|rewrite Length;exact Size|exact Extent].
Qed.
