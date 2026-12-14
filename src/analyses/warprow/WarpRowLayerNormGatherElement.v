(** Gathered elements of the warp-row LayerNorm. A straight readonly element
    code computes the FP32 element word of a flat index from that index and
    root-scope identities only (root constants and parameters): for example
    the phase interleave of several contraction outputs followed by a channel
    bias. The source holds one copy of the code in every fold component and
    one in the element head; every copy is a checked renaming of the
    canonical (head) copy, so every copy computes the same closed form
    [rlge_word] of its index on the immutable snapshot. No floating-point
    law is used: the closed form is the canonical code's own execution. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeTypes RuntimeStructured
 StructuredIR StaticStructured FloatingValue FloatingOps RuntimeMemory.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Analyses.prefix Require Import PrefixExecution.
From Kcert.Analyses.base Require Import ScopedRenamingInference.
From Kcert.Analyses.execution Require Import ScopedStructuredRenaming RuntimeResultReadFrames.
From Kcert.Analyses.readonly Require Import ReadonlyPrefixReadSetTransport.
From Kcert.Analyses.reduction Require Import ReadonlyFloatingFacts.
From Kcert.Analyses.integer Require Import SourceI32Form.
From Kcert.Analyses.warpfold Require Import WarpFoldValues WarpFoldComponent WarpFoldSyntax WarpFoldPlan WarpFoldCheck.
From Kcert.Analyses.warprow Require Import WarpRowTail WarpRowTailRun.
Import ListNotations.
Open Scope Z_scope.

Record rlge_element:={rlge_code:list structured_instruction;rlge_input:nat;rlge_value:nat}.
Definition rlge_results e:=runtime_prefix_result_ids(rlge_code e).
(** The free identities of the canonical code: every name it uses that it
    does not define, other than its input index. *)
Definition rlge_free e:=filter(fun id=>negb(wf_inb id(rlge_results e))&&negb(Nat.eqb id(rlge_input e)))
 (wf_segment_names(rlge_code e)).
(** The canonical environment of index [address]: the input and the free
    identities of the root environment, nothing else. *)
Definition rlge_env(root:runtime_environment)e(address:Z):runtime_environment:=fun id=>
 if Nat.eqb id(rlge_input e)then Some(ScalarBinding(Bits Index address))
 else if wf_inb id(rlge_free e)then root id else None.
Definition rlge_word cfg context snapshot(root:runtime_environment)e(address:Z):Z:=
 match eval_instruction_prefix(List.length(rlge_code e))Index64 cfg context(rlge_code e)(rlge_env root e address)snapshot with
 | Returned(_,(env,_))=>match env(rlge_value e)with Some b=>warp_fold_encode b|None=>0 end
 | _=>0 end.

Lemma rlge_free_spec:forall e id,In id(rlge_free e)->~In id(rlge_results e) /\id<>rlge_input e.
Proof.
 intros e id Member;unfold rlge_free in Member;apply filter_In in Member as[_ Keep].
 apply Bool.andb_true_iff in Keep as[NotResult NotInput];apply Bool.negb_true_iff in NotResult,NotInput.
 split;[apply wf_inb_false;exact NotResult|intro Same;subst;rewrite Nat.eqb_refl in NotInput;discriminate].
Qed.
Lemma rlge_results_names:forall code id,forallb warp_fold_straightb code=true->
 In id(runtime_prefix_result_ids code)->In id(wf_segment_names code).
Proof.
 intros code id Straight Result;unfold runtime_prefix_result_ids in Result;apply in_flat_map in Result as[instruction[Inside Here]].
 unfold wf_segment_names;apply in_flat_map;exists instruction;split;[exact Inside|].
 assert(Kind:warp_fold_straightb instruction=true)by(rewrite forallb_forall in Straight;apply Straight;exact Inside).
 destruct instruction;cbn in Kind;try discriminate;cbn in Here|-*;destruct Here as[<-|[]];left;reflexivity.
Qed.

(** The canonical code: straight, readonly, its input is not a result, its
    value is the FP32 result of a software floating instruction, and every
    view it loads is a free identity. *)
Definition rlge_value_instructionb e instruction:=match instruction with
 | FloatingInstruction result operation _=>Nat.eqb result(rlge_value e)&&negb(floating_operation_hardware operation)&&
   match floating_operation_result operation with FloatingType Binary32=>true|_=>false end
 | _=>false end.
Definition rlge_canonicalb e:=
 forallb warp_fold_straightb(rlge_code e)&&readonly_prefix_checkb(rlge_code e)&&
 negb(wf_inb(rlge_input e)(rlge_results e))&&existsb(rlge_value_instructionb e)(rlge_code e)&&
 forallb(fun id=>wf_inb id(rlge_free e))(readonly_prefix_views(rlge_code e)).
Record rlge_canonical e:Prop:={
 rlgec_straight:forallb warp_fold_straightb(rlge_code e)=true;
 rlgec_readonly:readonly_prefix_checkb(rlge_code e)=true;
 rlgec_input:~In(rlge_input e)(rlge_results e);
 rlgec_value:exists operation operands,In(FloatingInstruction(rlge_value e)operation operands)(rlge_code e) /\
  floating_operation_hardware operation=false /\floating_operation_result operation=FloatingType Binary32;
 rlgec_views:forall id,In id(readonly_prefix_views(rlge_code e))->In id(rlge_free e)}.
Theorem rlge_canonicalb_sound:forall e,rlge_canonicalb e=true->rlge_canonical e.
Proof.
 intros e Checked;unfold rlge_canonicalb in Checked;repeat rewrite Bool.andb_true_iff in Checked.
 destruct Checked as[[[[Straight Readonly]Input]Value]Views].
 constructor.
 - exact Straight.
 - exact Readonly.
 - apply wf_inb_false,Bool.negb_true_iff;exact Input.
 - apply existsb_exists in Value as[instruction[Member Checked]].
   destruct instruction as[| | | | | | | | | |result operation operands|];cbn in Checked;try discriminate.
   repeat rewrite Bool.andb_true_iff in Checked;destruct Checked as[[Result Software]Format].
   apply Nat.eqb_eq in Result;subst result;apply Bool.negb_true_iff in Software.
   exists operation,operands;split;[exact Member|split;[exact Software|]].
   destruct(floating_operation_result operation)as[| |[]|];try discriminate;reflexivity.
 - intros id Member;rewrite forallb_forall in Views;apply wf_inb_spec,Views,Member.
Qed.

(** A copy: [code'] with input [input'] and value [value'], renamed onto the
    canonical code by the positional name map. Every name of the copy is a
    result renamed to a canonical result, the input renamed to the canonical
    input, or a free identity kept unchanged. *)
Definition rlge_support code'(input':nat):=nodup Nat.eq_dec(wf_segment_names code'++[input']).
Definition rlge_rename e code'(input':nat):=
 inferred_name_map(combine(wf_segment_names code'++[input'])(wf_segment_names(rlge_code e)++[rlge_input e])).
Definition rlge_classifyb e code' input' id:=let rename:=rlge_rename e code' input' in
 (wf_inb id(runtime_prefix_result_ids code')&&wf_inb(rename id)(rlge_results e))||
 (Nat.eqb id input'&&Nat.eqb(rename id)(rlge_input e))||
 (Nat.eqb(rename id)id&&wf_inb id(rlge_free e)).
Definition rlge_copyb e code' input' value':=let support:=rlge_support code' input' in let rename:=rlge_rename e code' input' in
 forallb warp_fold_straightb code'&&wf_renamedb support rename code'(rlge_code e)&&scoped_injectiveb support rename&&
 Nat.eqb(rename value')(rlge_value e)&&wf_inb value'(runtime_prefix_result_ids code')&&
 forallb(rlge_classifyb e code' input')support.
Lemma rlge_copy_straight:forall e code' input' value',rlge_copyb e code' input' value'=true->forallb warp_fold_straightb code'=true.
Proof.
 intros e code' input' value' Checked;unfold rlge_copyb in Checked;repeat rewrite Bool.andb_true_iff in Checked.
 destruct Checked as[[[[[Straight _]_]_]_]_];exact Straight.
Qed.

(** Every copy computes the closed form of its index. *)
Theorem rlge_copy_run:forall e code' input' value' cfg context snapshot(root local after:runtime_environment)fuel remaining final address,
 rlge_canonical e->rlge_copyb e code' input' value'=true->
 check_execution_context Index64 context=Returned tt->
 local input'=Some(ScalarBinding(Bits Index address))->
 (forall id,In id(rlge_free e)->local id=root id)->
 eval_instruction_prefix fuel Index64 cfg context code' local snapshot=Returned(remaining,(after,final))->
 final=snapshot /\after value'=Some(warp_fold_decode(rlge_word cfg context snapshot root e address)).
Proof.
 intros e code' input' value' cfg context snapshot root local after fuel remaining final address Canon Copy Context Input Free Run.
 unfold rlge_copyb in Copy;repeat rewrite Bool.andb_true_iff in Copy.
 destruct Copy as[[[[[Straight Renamed]Injective]Value]ValueResult]Classify].
 destruct(warp_fold_prefix_facts Index64 cfg context _ _ _ _ _ _ _ Straight Run)as[Final[Fresh[_ _]]];subst final.
 split;[reflexivity|].
 set(support:=rlge_support code' input')in *.
 set(rename:=rlge_rename e code' input')in *.
 assert(Agree:scoped_renamed_environment(fun id=>In id support)rename local(rlge_env root e address)).
 { intros id Member;rewrite forallb_forall in Classify;specialize(Classify id Member).
   unfold rlge_classifyb in Classify;fold rename in Classify.
   repeat rewrite Bool.orb_true_iff in Classify;repeat rewrite Bool.andb_true_iff in Classify.
   destruct Classify as[[[Result RResult]|[Same RInput]]|[RId FreeId]].
   - apply wf_inb_spec in Result,RResult.
     rewrite(Fresh id Result);unfold rlge_env.
     destruct(Nat.eqb(rename id)(rlge_input e))eqn:IsInput.
     { apply Nat.eqb_eq in IsInput;rewrite IsInput in RResult;exfalso;exact(rlgec_input _ Canon RResult). }
     destruct(wf_inb(rename id)(rlge_free e))eqn:IsFree;[|reflexivity].
     apply wf_inb_spec,rlge_free_spec in IsFree as[NotResult _];contradiction.
   - apply Nat.eqb_eq in Same,RInput;subst id;rewrite Input;unfold rlge_env;rewrite RInput,Nat.eqb_refl;reflexivity.
   - apply Nat.eqb_eq in RId;apply wf_inb_spec in FreeId;rewrite RId;unfold rlge_env.
     destruct(rlge_free_spec _ _ FreeId)as[_ NotInput].
     apply Nat.eqb_neq in NotInput;rewrite NotInput.
     assert(Inside:wf_inb id(rlge_free e)=true)by(apply wf_inb_spec;exact FreeId).
     rewrite Inside;apply Free;exact FreeId. }
 destruct(warp_fold_renamed_prefix Index64 cfg context(fun id=>In id support)rename code'(rlge_code e)local(rlge_env root e address)
  snapshot fuel remaining after snapshot(List.length(rlge_code e))Context(scoped_injectiveb_sound _ _ Injective)
  (wf_renamedb_sound _ _ _ _ Renamed)Agree Run(le_n _))as[env[Target Related]].
 rewrite Nat.sub_diag in Target.
 destruct(actual_readonly_floating_run_facts Index64 cfg context _(rlge_env root e address)snapshot env snapshot
  (wr_straight_readonly _(rlgec_straight _ Canon))(source_i32_prefix_run _ _ _ _ _ _ _ _ _ _ Target))as[_[_ Facts]].
 rewrite Forall_forall in Facts.
 destruct(rlgec_value _ Canon)as[operation[operands[Member[Software Format]]]].
 pose proof(proj2(Facts _ Member))as Fact;unfold floating_instruction_fact in Fact;rewrite Software in Fact.
 destruct Fact as[args[v[_[Eval Bound]]]].
 assert(Typed:runtime_binding_check Index64 warp_fold_f32 v=true)
  by(pose proof(eval_floating_return_typed _ _ _ _ Eval)as Checked;rewrite Format in Checked;exact Checked).
 assert(Word:rlge_word cfg context snapshot root e address=warp_fold_encode v).
 { unfold rlge_word;rewrite Target,Bound;reflexivity. }
 rewrite Word,(warp_fold_decode_encode Index64 v Typed).
 assert(InSupport:In value' support).
 { unfold support,rlge_support;apply nodup_In,in_or_app;left.
   apply rlge_results_names;[exact Straight|apply wf_inb_spec;exact ValueResult]. }
 rewrite(Related value' InSupport);apply Nat.eqb_eq in Value;rewrite Value;exact Bound.
Qed.

(** Every view a copy loads is a view of the canonical code when the copy's
    views are checked to be among them. *)
Definition rlge_views_withinb e instructions:=
 forallb(fun id=>wf_inb id(readonly_prefix_views(rlge_code e)))(readonly_prefix_views instructions).
Lemma rlge_views_within:forall e instructions id,rlge_views_withinb e instructions=true->
 In id(readonly_prefix_views instructions)->In id(readonly_prefix_views(rlge_code e)).
Proof.
 intros e instructions id Checked Member;unfold rlge_views_withinb in Checked;rewrite forallb_forall in Checked.
 apply wf_inb_spec,Checked,Member.
Qed.
