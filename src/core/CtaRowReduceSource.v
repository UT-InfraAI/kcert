(** Source execution of block-cooperative row reductions (#1687).

    A decoded body computes what its program computes: every successful run of
    the source instructions binds each SSA value to the value of its slot,
    reading caller words through the stage's own loads, and leaves memory
    unchanged. A complete accepted stage therefore stores [rr_phase_value]
    with the ordered fold at every active output word and changes nothing
    else. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat Lia Sorting.Permutation.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics Structured ExecutionOutcome RuntimeBinding RuntimeTypes RuntimeStructured
  StructuredIR FloatingBits FloatingCompute FloatingValue FloatingOps FloatingConversions RuntimeMemory.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding LaunchContext Memref MemoryEquivalence FiniteMemory.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses.prefix Require Import PrefixExecution PurePrefix PurePrefixCorrespondence FloatingPrefixExecution.
From Kcert.Analyses.epilogue Require Import ScalarEpilogue.
From Kcert.Analyses.ordered_gemm Require Import StableRowSyntax.
From Kcert.Analyses.execution Require Import IterationControl StructuredEquality.
From Kcert.Analyses.base Require Import NativeArgumentSeparation.
From Kcert.Analyses.integer Require Import SubgroupSourceExecution SubgroupSourceCaptures I32SubgroupMemory I32SubgroupEpilogue
  SubgroupCallerViews SubgroupContractInputs SubgroupInputPositions.
From Kcert.Analyses.halfdot Require Import HalfDotLoopCoverage SerialOutputFoldSourceFocus.
From Kcert.Analyses.samefusion Require Import SameIndexForm.
From Kcert.Analyses.warpfold Require Import WarpFoldComponent WarpFoldValues WarpFoldSyntax WarpFoldFoldRun WarpFoldSourceEvents WarpFoldWrites
  WarpFoldLaunch WarpFoldKernelBytes WarpFoldNormalized.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate Tf32SourceSteps Tf32SourceFold Tf32SourceIteration Tf32SourcePrefix
  Tf32SourceKernel Tf32SourceValues.
From Kcert.Analyses.integer Require Import SubgroupNativeOrigin.
From Kcert.Analyses.samefusion Require Import SameIndexIteration.
From Kcert.Analyses Require Import correspondence.OriginalInputOutputEvents.
From Kcert.Spec.machine Require Import SerialInvocation KernelArguments.
From Kcert.Spec.ir Require Import StaticTypes NormalizedDeclarations NormalizedStructured.
From Kcert.Analyses Require Import admission.SourceAdmission.
From Kcert.Framework Require Import SourceInputContract SourceAdmission SourceFamily SourceLaunch SourcePass SourceApi
  SourceSubgroupAdmission SourcePipeline.
From Kcert.Emit Require Import NormalizedPrinter.
From Kcert.Core Require Import WgmmaWidePointwiseFusion WgmmaRnaGroupNormSource CtaRowReduceSyntax CtaRowReducePlan CtaRowReduceValues CtaRowReduceIndex.
Import ListNotations.
Local Open Scope Z_scope.

Lemma rr_find_cons : forall (A:Type) id (value:A) rest other,
  stable_find ((id,value)::rest) other=if Nat.eqb id other then Some value else stable_find rest other.
Proof. intros;unfold stable_find;cbn;destruct (Nat.eqb id other);reflexivity. Qed.

Section Body.
Variable cfg:byte_memory_config.
Variable context:thread_execution_context.
Hypothesis Context:check_execution_context Index64 context=Returned tt.
Variable space:rr_space.
Variable root:list structured_instruction.
Variable resolve:nat->option (nat*Z).
Variable read:nat->Z->Z.
Variables group sub column:Z.
Hypothesis Space:rr_in_space space group sub column.
Let row := rrs_subs space*group+sub.
Let value := rr_instruction_value read (fun _ _=>0) (fun _=>0) row.
Let run := rr_run read (fun _ _=>0) (fun _=>0) row.

(** Root constants as bound by the running environment. *)
Definition rr_root_holds (env:runtime_environment) :=
  (forall id k,ep_root_index_constant root id=Some k->env id=Some (ScalarBinding (Bits Index k)) /\ 0<=k<rr_index_limit) /\
  (forall id word,ep_root_literal root id=Some word->env id=Some (FloatingBinding (FloatBits Binary32 word))).
Definition rr_binding_holds carry slots (env:runtime_environment) id binding := match binding with
  | RrIndexValue e=>env id=Some (ScalarBinding (Bits Index (rr_index_eval e group sub column))) /\
      0<=rr_index_eval e group sub column<rr_index_limit
  | RrWord ref=>env id=Some (rr_ref_value carry slots ref) /\
      match ref with StableLocal slot=>(slot<List.length slots)%nat | _=>True end end.
Definition rr_env_holds carry slots (env:runtime_environment) bindings :=
  forall id binding,stable_find bindings id=Some binding->rr_binding_holds carry slots env id binding.
Definition rr_views_hold (env:runtime_environment) memory views := forall view,In view views->
  exists descriptor,env view=Some (FloatingMemrefBinding Binary32 descriptor) /\
  forall buffer words,resolve view=Some (buffer,words)->forall index,tc_load_word cfg context memory descriptor index=read buffer index.

Lemma rr_root_keep : forall first second,tc_keeps first second->rr_root_holds first->rr_root_holds second.
Proof.
  intros first second Keep [Constants Literals];split;intros id k Found.
  - destruct (Constants id k Found) as [Known Range];split;[apply Keep;exact Known|exact Range].
  - apply Keep,Literals;exact Found.
Qed.
Lemma rr_views_keep : forall first second memory views,tc_keeps first second->rr_views_hold first memory views->rr_views_hold second memory views.
Proof. intros first second memory views Keep Holds view Member;destruct (Holds view Member) as [d [Known Words]];exists d;auto. Qed.
Lemma rr_ref_append : forall carry slots more ref,match ref with StableLocal slot=>(slot<List.length slots)%nat | _=>True end->
  rr_ref_value carry (slots++more) ref=rr_ref_value carry slots ref.
Proof. intros carry slots more [slot|word|] Bound;cbn;[apply app_nth1;exact Bound|reflexivity|reflexivity]. Qed.
Lemma rr_env_extend : forall carry slots more first second bindings,tc_keeps first second->
  rr_env_holds carry slots first bindings->rr_env_holds carry (slots++more) second bindings.
Proof using.
  intros carry slots more first second bindings Keep Holds id binding Found;pose proof (Holds id binding Found) as Known.
  destruct binding as [e|ref];cbn in Known|-*;destruct Known as [Known Bound];(split;[apply Keep|]).
  - exact Known.
  - exact Bound.
  - rewrite rr_ref_append by exact Bound;exact Known.
  - destruct ref;[rewrite length_app;apply Nat.lt_lt_add_r;exact Bound|exact I|exact I].
Qed.

Lemma rr_lookup_index_holds : forall carry slots env bindings id e,rr_root_holds env->rr_env_holds carry slots env bindings->
  rr_lookup_index root bindings id=Some e->
  env id=Some (ScalarBinding (Bits Index (rr_index_eval e group sub column))) /\ 0<=rr_index_eval e group sub column<rr_index_limit.
Proof.
  intros carry slots env bindings id e [Constants _] Holds Found;unfold rr_lookup_index in Found.
  destruct (stable_find bindings id) as [binding|] eqn:Bound.
  - destruct binding;[|discriminate];injection Found as ->;exact (Holds _ _ Bound).
  - destruct (ep_root_index_constant root id) as [k|] eqn:Constant;[|discriminate];injection Found as <-.
    cbn [rr_index_eval];replace (0*group+0*sub+0*column+k) with k by ring;apply Constants;exact Constant.
Qed.
Lemma rr_lookup_word_holds : forall carry slots env bindings id ref,rr_root_holds env->rr_env_holds carry slots env bindings->
  rr_lookup_word root bindings id=Some ref->
  env id=Some (rr_ref_value carry slots ref) /\ match ref with StableLocal slot=>(slot<List.length slots)%nat | _=>True end.
Proof.
  intros carry slots env bindings id ref [_ Literals] Holds Found;unfold rr_lookup_word in Found.
  destruct (stable_find bindings id) as [binding|] eqn:Bound.
  - destruct binding;[discriminate|];injection Found as ->;exact (Holds _ _ Bound).
  - destruct (ep_root_literal root id) as [word|] eqn:Literal;[|discriminate];injection Found as <-.
    split;[apply Literals;exact Literal|exact I].
Qed.
Lemma rr_lookup_words_hold : forall carry slots env bindings ids refs,rr_root_holds env->rr_env_holds carry slots env bindings->
  rr_lookup_words root bindings ids=Some refs->lookup_bindings env ids=Returned (map (rr_ref_value carry slots) refs).
Proof.
  intros carry slots env bindings ids;induction ids as [|id ids IH];intros refs Root Holds Found;cbn in Found;[injection Found as <-;reflexivity|].
  destruct (rr_lookup_word root bindings id) as [ref|] eqn:Head;[|discriminate].
  destruct (rr_lookup_words root bindings ids) as [rest|] eqn:Tail;[|discriminate];injection Found as <-.
  cbn [lookup_bindings map];rewrite (proj1 (rr_lookup_word_holds _ _ _ _ _ _ Root Holds Head)),(IH _ Root Holds eq_refl);reflexivity.
Qed.

Lemma rr_constant_form_eval : forall e k,rr_constant_form e=Some k->rr_index_eval e group sub column=k.
Proof.
  intros [g s c k0| | | |] k Found;try discriminate;cbn in Found;destruct g,s,c;try discriminate.
  injection Found as ->;cbn [rr_index_eval];ring.
Qed.
Lemma rr_index_operation_holds : forall op a b e result,rr_index_operation space op a b=Some e->
  rr_index_nonnegativeb e=true->rr_index_upper space e<rr_index_limit->
  eval_scalar Index64 op [Bits Index (rr_index_eval a group sub column);Bits Index (rr_index_eval b group sub column)]=Returned result->
  result=Bits Index (rr_index_eval e group sub column) /\ 0<=rr_index_eval e group sub column<rr_index_limit.
Proof.
  intros op a b e result Form Positive Upper Eval;unfold rr_index_operation in Form.
  destruct (rr_index_nonnegativeb a) eqn:PA;[|discriminate];destruct (rr_index_nonnegativeb b) eqn:PB;[|discriminate];cbn [andb] in Form.
  assert (Range:0<=rr_index_eval e group sub column<rr_index_limit).
  { pose proof (rr_index_nonnegative _ _ _ _ _ Space Positive);pose proof (rr_index_bounded _ _ _ _ _ Space Positive);lia. }
  assert (Value:exists opcode,scalar_instruction op=Binary opcode /\ scalar_result op=Index /\ In opcode [Add;Mul;DivU;RemU;And] /\
    tc_binary_value opcode (rr_index_eval a group sub column) (rr_index_eval b group sub column)=rr_index_eval e group sub column).
  { destruct (scalar_instruction op) as [|opcode| | | |] eqn:Instruction;try discriminate;
      destruct opcode;try discriminate;
      destruct (scalar_operands op) as [|[|] [|[|] [|]]];try discriminate;destruct (scalar_result op) eqn:Result;try discriminate;
      (eexists;split;[reflexivity|split;[reflexivity|split;[cbn;tauto|]]]);cbn [tc_binary_value].
    - injection Form as <-;symmetry;apply rr_plus_eval.
    - destruct (rr_constant_form b) as [m|] eqn:B.
      + injection Form as <-;rewrite rr_times_eval,(rr_constant_form_eval _ _ B);reflexivity.
      + destruct (rr_constant_form a) as [m|] eqn:A;[|discriminate];injection Form as <-.
        rewrite rr_times_eval,(rr_constant_form_eval _ _ A);ring.
    - destruct (rr_constant_form b) as [d|] eqn:B;[|discriminate];destruct (0<?d) eqn:D;[|discriminate];apply Z.ltb_lt in D.
      injection Form as <-;rewrite rr_quotient_eval,(rr_constant_form_eval _ _ B) by assumption;reflexivity.
    - destruct (rr_constant_form b) as [d|] eqn:B;[|discriminate];destruct (0<?d) eqn:D;[|discriminate];apply Z.ltb_lt in D.
      injection Form as <-;rewrite rr_remainder_eval,(rr_constant_form_eval _ _ B) by assumption;reflexivity. }
  destruct Value as [opcode [Instruction [Result [Allowed Value]]]].
  rewrite (tc_eval_binary _ _ _ _ _ _ _ Instruction Allowed Eval),Result,Value.
  split;[apply tc_make_index_small;exact Range|exact Range].
Qed.

Lemma rr_operation_software : forall hardware op args,rr_operationb op=true->eval_floating_in hardware Index64 op args=eval_floating Index64 op args.
Proof.
  intros hardware op args Allowed;destruct op;try reflexivity;unfold rr_operationb,stable_scalar_op in Allowed;
    destruct (ep_float_kind _);discriminate.
Qed.

(** One source instruction. *)
Lemma rr_instruction_run : forall carry slots bindings instruction binding code env memory fuel body local final,
  rr_decode_instruction space root resolve bindings (List.length slots) instruction=Some (binding,code)->
  rr_root_holds env->rr_env_holds carry slots env bindings->rr_views_hold env memory (rr_load_views [instruction])->
  eval_instruction_in_context Index64 cfg context fuel body instruction env memory=Returned (local,final)->
  final=memory /\ tc_keeps env local /\ List.length (run carry column slots code)=(List.length slots+List.length code)%nat /\
  (exists more,run carry column slots code=(slots++more)%list) /\
  rr_env_holds carry (run carry column slots code) local (binding::bindings).
Proof.
  intros carry slots bindings instruction binding code env memory fuel body local final Decode Root Holds Views Run.
  assert (Extend:forall id entry more,tc_keeps env local->rr_binding_holds carry (slots++more) local id entry->
    rr_env_holds carry (slots++more) local ((id,entry)::bindings)).
  { intros id entry more Keep Head other found Found;rewrite rr_find_cons in Found;destruct (Nat.eqb_spec id other) as [<-|Other].
    - injection Found as <-;exact Head.
    - exact (rr_env_extend _ _ more _ _ _ Keep Holds _ _ Found). }
  destruct instruction as [id op operands|id view indices| | | | | | | | |id op operands|];cbn [rr_decode_instruction] in Decode;try discriminate.
  - destruct operands as [|a [|b [|]]];try discriminate.
    destruct (rr_lookup_index root bindings a) as [x|] eqn:A;[|discriminate].
    destruct (rr_lookup_index root bindings b) as [y|] eqn:B;[|discriminate].
    destruct (rr_index_operation space op x y) as [e|] eqn:Form;[|discriminate].
    destruct (rr_index_nonnegativeb e) eqn:Positive;[|discriminate];destruct (rr_index_upper space e<?rr_index_limit) eqn:Upper;[|discriminate].
    apply Z.ltb_lt in Upper;injection Decode as <- <-.
    destruct (tc_scalar_instruction _ _ _ _ _ _ _ _ _ _ _ Context Run) as [values [result [Values [Eval [Fresh Memory]]]]].
    cbn [lookup_scalars] in Values;rewrite (proj1 (rr_lookup_index_holds _ _ _ _ _ _ Root Holds A)),
      (proj1 (rr_lookup_index_holds _ _ _ _ _ _ Root Holds B)) in Values;cbn [bind_execution] in Values;injection Values as <-.
    destruct (rr_index_operation_holds _ _ _ _ _ Form Positive Upper Eval) as [-> Range].
    pose proof (tc_keeps_fresh _ _ _ _ Fresh) as Keep.
    split;[exact Memory|split;[exact Keep|unfold run;cbn [rr_run List.length];split;[lia|split;[exists [];symmetry;apply app_nil_r|]]]].
    rewrite <-(app_nil_r slots) at 1;apply Extend;[exact Keep|split;[exact (tc_fresh _ _ _ _ Fresh)|exact Range]].
  - destruct indices as [|index [|]];try discriminate.
    destruct (rr_lookup_index root bindings index) as [e|] eqn:Index;[|discriminate].
    destruct (resolve view) as [[buffer words]|] eqn:Resolved;[|discriminate].
    destruct (rr_to_row (rrs_subs space) e) as [moved|] eqn:Moved;[|discriminate];injection Decode as <- <-.
    destruct (tc_load_instruction _ _ _ _ _ _ _ _ _ _ _ Context Run) as [descriptor [values [loaded [View [Values [Load [Fresh Memory]]]]]]].
    cbn [lookup_scalars] in Values;rewrite (proj1 (rr_lookup_index_holds _ _ _ _ _ _ Root Holds Index)) in Values;
      cbn [bind_execution] in Values;injection Values as <-.
    destruct (Views view) as [d [Known Words]];[cbn;left;reflexivity|].
    unfold lookup_runtime_view in View;rewrite Known in View;injection View as <-.
    destruct (tc_floating_load_word _ _ _ _ _ _ Load) as [-> Valid].
    pose proof (tc_keeps_fresh _ _ _ _ Fresh) as Keep.
    split;[exact Memory|split;[exact Keep|unfold run;cbn [rr_run List.length];split;[rewrite length_app;reflexivity|split;[eexists;reflexivity|]]]].
    apply Extend;[exact Keep|split;[|rewrite length_app;cbn;lia]].
    rewrite (tc_fresh _ _ _ _ Fresh);f_equal;cbn [rr_ref_value];rewrite app_nth2,Nat.sub_diag by lia;cbn [nth rr_instruction_value].
    assert (Address:rr_index_eval moved row 0 column=rr_index_eval e group sub column)
      by (apply rr_to_row_eval;[apply Space|exact Moved]).
    rewrite Address,<-(Words _ _ Resolved).
    unfold warp_fold_decode;rewrite (proj2 (Z.leb_le _ _) (proj1 Valid));reflexivity.
  - destruct (rr_operationb op) eqn:Allowed;[|discriminate].
    destruct (rr_lookup_words root bindings operands) as [refs|] eqn:Operands;[|discriminate];injection Decode as <- <-.
    destruct (tc_floating_instruction _ _ _ _ _ _ _ _ _ _ _ Context Run) as [values [result [Values [Eval [Fresh Memory]]]]].
    rewrite (rr_lookup_words_hold _ _ _ _ _ _ Root Holds Operands) in Values;injection Values as <-.
    rewrite rr_operation_software in Eval by exact Allowed.
    pose proof (tc_keeps_fresh _ _ _ _ Fresh) as Keep.
    split;[exact Memory|split;[exact Keep|unfold run;cbn [rr_run List.length];split;[rewrite length_app;reflexivity|split;[eexists;reflexivity|]]]].
    apply Extend;[exact Keep|split;[|rewrite length_app;cbn;lia]].
    rewrite (tc_fresh _ _ _ _ Fresh);f_equal;cbn [rr_ref_value];rewrite app_nth2,Nat.sub_diag by lia;cbn [nth rr_instruction_value].
    unfold rr_compute;rewrite Eval;reflexivity.
Qed.

Lemma rr_run_app : forall carry c slots first second,run carry c slots (first++second)=run carry c (run carry c slots first) second.
Proof. intros carry c slots first;revert slots;induction first as [|i rest IH];intros slots second;[reflexivity|cbn;apply IH]. Qed.

(** A straight-line source body. *)
Theorem rr_code_run : forall instructions carry slots bindings final_bindings code env memory fuel remaining local final,
  rr_decode_code space root resolve bindings (List.length slots) instructions=Some (final_bindings,code)->
  rr_root_holds env->rr_env_holds carry slots env bindings->rr_views_hold env memory (rr_load_views instructions)->
  eval_instruction_prefix fuel Index64 cfg context instructions env memory=Returned (remaining,(local,final))->
  final=memory /\ tc_keeps env local /\ List.length (run carry column slots code)=(List.length slots+List.length code)%nat /\
  (exists more,run carry column slots code=(slots++more)%list) /\
  rr_env_holds carry (run carry column slots code) local final_bindings.
Proof.
  intros instructions;induction instructions as [|head rest IH];
    intros carry slots bindings final_bindings code env memory fuel remaining local final Decode Root Holds Views Run;cbn [rr_decode_code] in Decode.
  - injection Decode as <- <-;cbn in Run;injection Run as _ <- <-.
    split;[reflexivity|split;[intros id binding Known;exact Known|cbn;split;[lia|split;[exists [];symmetry;apply app_nil_r|exact Holds]]]].
  - destruct (rr_decode_instruction space root resolve bindings (List.length slots) head) as [[binding first]|] eqn:Head;[|discriminate].
    destruct (rr_decode_code space root resolve (binding::bindings) _ rest) as [[last second]|] eqn:Tail;[|discriminate];injection Decode as <- <-.
    cbn [eval_instruction_prefix] in Run;rewrite Context in Run;cbn [bind_execution] in Run.
    destruct fuel as [|fuel];[discriminate|].
    destruct (eval_instruction_in_context Index64 cfg context fuel _ head env memory) as [[middle state]|r| |r|r] eqn:First;
      cbn [bind_execution] in Run;try discriminate.
    assert (HeadViews:rr_views_hold env memory (rr_load_views [head]))
      by (intros view Member;apply Views;cbn in Member|-*;rewrite app_nil_r in Member;apply in_or_app;left;exact Member).
    destruct (rr_instruction_run _ _ _ _ _ _ _ _ _ _ _ _ Head Root Holds HeadViews First) as [-> [Keep [Length [[more More] Next]]]].
    rewrite <-Length in Tail.
    destruct (IH _ _ _ _ _ _ _ _ _ _ _ Tail (rr_root_keep _ _ Keep Root) Next
      ltac:(apply (rr_views_keep _ _ _ _ Keep);intros view Member;apply Views;cbn;apply in_or_app;right;exact Member) Run)
      as [Memory [Keep' [Length' [[more' More'] Last]]]].
    rewrite rr_run_app;split;[exact Memory|split;[exact (tc_keeps_trans _ _ _ Keep Keep')|]].
    split;[rewrite Length',Length,length_app;lia|split;[exists (more++more')%list;rewrite More',More,<-app_assoc;reflexivity|exact Last]].
Qed.
End Body.

(** ** The fold loop *)

Lemma rr_f32_check : forall binding,runtime_binding_check Index64 (FloatingType Binary32) binding=true->
  rr_word (warp_fold_encode binding)=binding.
Proof. intros binding Checked;exact (warp_fold_decode_encode Index64 binding Checked). Qed.
Lemma rr_eval_typed : forall op args result,eval_floating Index64 op args=Returned result->
  runtime_arguments_check Index64 (floating_operation_operands op) args=true /\
  runtime_binding_check Index64 (floating_operation_result op) result=true.
Proof.
  intros op args result Eval;split;[|exact (eval_floating_in_return_typed (fun _ _=>None) _ _ _ _ Eval) || idtac].
  - unfold eval_floating in Eval;destruct (floating_operation_check op);[|discriminate];cbn [andb] in Eval.
    destruct (runtime_arguments_check _ _ _);[reflexivity|discriminate].
  - unfold eval_floating in Eval;destruct (_ && _);[|discriminate].
    destruct (eval_floating_payload _ _ _) as [v|r| |r|r];cbn [bind_execution] in Eval;try discriminate.
    destruct (runtime_binding_check _ _ v) eqn:Typed;[|discriminate];injection Eval as <-;exact Typed.
Qed.

Theorem rr_unit_fold : forall count fuel body (step:Z->Z->Z) memory start seed values final,
  (forall index acc returned next,Z.of_nat start<=index<Z.of_nat (start+count)->
    body index [rr_word acc] memory=Returned (returned,next)->runtime_arguments_check Index64 [FloatingType Binary32] returned=true->
    returned=[rr_word (step acc index)] /\ next=memory)->
  run_runtime_for fuel Index64 [FloatingType Binary32] body (Z.of_nat start) (Z.of_nat (start+count)) 1 [rr_word seed] memory=Returned (values,final)->
  values=[rr_word (fold_left (fun acc index=>step acc (Z.of_nat index)) (seq start count) seed)] /\ final=memory.
Proof.
  intros count;induction count as [|count IH];intros fuel body step memory start seed values final Body Run;
    destruct fuel as [|fuel];unfold run_runtime_for in Run;cbn [run_typed_for] in Run.
  - rewrite (proj2 (Z.ltb_ge _ _)) in Run by lia;injection Run as <- <-;split;reflexivity.
  - rewrite (proj2 (Z.ltb_ge _ _)) in Run by lia;injection Run as <- <-;split;reflexivity.
  - rewrite (proj2 (Z.ltb_lt _ _)) in Run by lia;discriminate.
  - rewrite (proj2 (Z.ltb_lt _ _)) in Run by lia.
    destruct (signed_index_rangeb Index64 (Z.of_nat start+1));[|discriminate].
    destruct (body (Z.of_nat start) [rr_word seed] memory) as [[returned next]|r| |r|r] eqn:Iteration;
      cbn [check_typed_region_result bind_execution] in Run;try discriminate.
    destruct (runtime_arguments_check Index64 [FloatingType Binary32] returned) eqn:Typed;cbn [bind_execution] in Run;[|discriminate].
    destruct (Body (Z.of_nat start) seed returned next ltac:(lia) Iteration Typed) as [-> ->].
    replace (Z.of_nat start+1) with (Z.of_nat (S start)) in Run by lia.
    replace (start+S count)%nat with (S start+count)%nat in Run by lia.
    cbn [seq fold_left];apply (IH fuel body);[intros;apply Body;[lia|assumption|assumption]|exact Run].
Qed.

Lemma rr_prefix_head : forall cfg context fuel head rest env memory remaining local final,check_execution_context Index64 context=Returned tt->
  eval_instruction_prefix fuel Index64 cfg context (head::rest) env memory=Returned (remaining,(local,final))->
  exists fuel' middle state,eval_instruction_in_context Index64 cfg context fuel'
      (eval_region_in_context fuel' Index64 cfg context) head env memory=Returned (middle,state) /\
    eval_instruction_prefix fuel' Index64 cfg context rest middle state=Returned (remaining,(local,final)).
Proof.
  intros cfg context fuel head rest env memory remaining local final Context Run;cbn [eval_instruction_prefix] in Run.
  rewrite Context in Run;cbn [bind_execution] in Run;destruct fuel as [|fuel];[discriminate|].
  destruct (eval_instruction_in_context Index64 cfg context fuel _ head env memory) as [[middle state]|r| |r|r] eqn:First;
    cbn [bind_execution] in Run;try discriminate.
  exists fuel,middle,state;split;assumption.
Qed.

(** The combining instructions at the end of a fold body. *)
Lemma rr_fold_step_run : forall cfg context carry next body op term operands,check_execution_context Index64 context=Returned tt->
  rr_fold_step carry next body=Some (op,term,operands)->
  exists steps,body=(term++steps)%list /\ forall env memory fuel remaining local final acc values,
  env carry=Some (rr_word acc)->lookup_bindings env operands=Returned values->
  eval_instruction_prefix fuel Index64 cfg context steps env memory=Returned (remaining,(local,final))->
  final=memory /\ local next=Some (rr_word (rr_step op acc (map warp_fold_encode values))).
Proof.
  intros cfg context carry next body op term operands Context Step;unfold rr_fold_step in Step.
  assert (Body:body=rev (rev body)) by (symmetry;apply rev_involutive).
  assert (Single:forall id o ids env memory fuel remaining local final,
    eval_instruction_prefix fuel Index64 cfg context [FloatingInstruction id o ids] env memory=Returned (remaining,(local,final))->
    rr_operationb o=true->
    exists args result,lookup_bindings env ids=Returned args /\ eval_floating Index64 o args=Returned result /\
    bind_fresh env id result=Returned local /\ final=memory).
  { intros id o ids env memory fuel remaining local final Run Allowed;cbn [eval_instruction_prefix] in Run.
    rewrite Context in Run;cbn [bind_execution] in Run;destruct fuel as [|fuel];[discriminate|].
    destruct (eval_instruction_in_context _ _ _ _ _ _ _ _) as [[l m]|r| |r|r] eqn:One;cbn [bind_execution] in Run;try discriminate.
    injection Run as _ <- <-.
    destruct (tc_floating_instruction _ _ _ _ _ _ _ _ _ _ _ Context One) as [args [result [Args [Eval [Fresh Memory]]]]].
    rewrite rr_operation_software in Eval by exact Allowed;exists args,result;auto. }
  destruct (rev body) as [|last rest];[discriminate|].
  destruct last as [| | | | | | | | | |id o ids|];try discriminate;destruct o as [|f r c| |f r|f p| | | | |f| | | | | | |];try discriminate.
  - destruct f;try discriminate;destruct r;try discriminate;destruct c;try discriminate.
    destruct ids as [|a [|b [|]]];try discriminate;destruct (Nat.eqb_spec id next) as [->|];[|discriminate].
    exists [FloatingInstruction next (FloatBinary Binary32 NearestEven ComputeAdd) [a;b]].
    destruct (Nat.eqb_spec a carry) as [->|];[|destruct (Nat.eqb_spec b carry) as [->|];[|discriminate]];injection Step as <- <- <-;
      (split;[rewrite Body;reflexivity|intros env memory fuel remaining local final acc values Carry Operands Run]);
      destruct (Single _ _ _ _ _ _ _ _ _ Run eq_refl) as [args [result [Args [Eval [Fresh ->]]]]];(split;[reflexivity|]);
      cbn [lookup_bindings] in Args,Operands;rewrite Carry in Args.
    + destruct (env b) as [v|];[|discriminate];cbn [bind_execution] in Args,Operands;injection Args as <-;injection Operands as <-.
      destruct (rr_eval_typed _ _ _ Eval) as [Typed Result];cbn [floating_operation_operands runtime_arguments_check] in Typed.
      repeat rewrite andb_true_iff in Typed;destruct Typed as [_ [V _]].
      rewrite (tc_fresh _ _ _ _ Fresh);f_equal;unfold rr_step;cbn [map];unfold rr_compute,warp_fold_add_operation.
      rewrite (rr_f32_check v V),Eval;symmetry;apply rr_f32_check;exact Result.
    + destruct (env a) as [v|];[|discriminate];cbn [bind_execution] in Args,Operands;injection Args as <-;injection Operands as <-.
      destruct (rr_eval_typed _ _ _ Eval) as [Typed Result];cbn [floating_operation_operands runtime_arguments_check] in Typed.
      repeat rewrite andb_true_iff in Typed;destruct Typed as [V _].
      rewrite (tc_fresh _ _ _ _ Fresh);f_equal;unfold rr_step;cbn [map];unfold rr_compute,warp_fold_add_operation.
      rewrite (rr_f32_check v V),Eval;symmetry;apply rr_f32_check;exact Result.
  - destruct f;try discriminate;destruct r;try discriminate;destruct ids as [|a [|b [|c [|]]]];try discriminate.
    destruct (Nat.eqb_spec id next) as [->|];[|discriminate];destruct (Nat.eqb_spec c carry) as [->|];[|discriminate];injection Step as <- <- <-.
    exists [FloatingInstruction next (FloatFMA Binary32 NearestEven) [a;b;carry]].
    split;[rewrite Body;reflexivity|intros env memory fuel remaining local final acc values Carry Operands Run].
    destruct (Single _ _ _ _ _ _ _ _ _ Run eq_refl) as [args [result [Args [Eval [Fresh ->]]]]];split;[reflexivity|].
    cbn [lookup_bindings] in Args,Operands;rewrite Carry in Args.
    destruct (env a) as [x|];[|discriminate];destruct (env b) as [y|];[|discriminate].
    cbn [bind_execution] in Args,Operands;injection Args as <-;injection Operands as <-.
    destruct (rr_eval_typed _ _ _ Eval) as [Typed Result];cbn [floating_operation_operands repeat runtime_arguments_check] in Typed.
    repeat rewrite andb_true_iff in Typed;destruct Typed as [X [Y _]].
    rewrite (tc_fresh _ _ _ _ Fresh);f_equal;unfold rr_step;cbn [map];unfold rr_compute.
    rewrite (rr_f32_check x X),(rr_f32_check y Y),Eval;symmetry;apply rr_f32_check;exact Result.
  - destruct f;try discriminate;destruct ids as [|flag [|yes [|no [|]]]];try discriminate.
    destruct rest as [|[| | | | | | | | | |compare o ids|] rest];try discriminate;destruct o as [|f r c| |f r|f p| | | | |f| | | | | | |];try discriminate.
    destruct f;try discriminate;destruct ids as [|x [|y [|]]];try discriminate.
    destruct (Nat.eqb_spec id next) as [->|];[|discriminate];destruct (Nat.eqb_spec flag compare) as [->|];[|discriminate];cbn [andb] in Step.
    set (first:=negb (Nat.eqb x carry)) in *;set (chosen:=negb (Nat.eqb yes carry)) in *;set (value:=if first then x else y) in *.
    destruct (Nat.eqb_spec (if first then y else x) carry) as [C1|];[|discriminate].
    destruct (Nat.eqb_spec value carry) as [|Other];[discriminate|].
    destruct (Nat.eqb_spec (if chosen then yes else no) value) as [C2|];[|discriminate].
    destruct (Nat.eqb_spec (if chosen then no else yes) carry) as [C3|];[|discriminate];cbn [andb negb] in Step.
    destruct (rr_pick_keeps_larger p first chosen);[|discriminate];injection Step as <- <- <-.
    exists [FloatingInstruction compare (FloatCompare Binary32 p) [x;y];FloatingInstruction next (FloatSelect Binary32) [compare;yes;no]].
    split;[rewrite Body;cbn [rev];rewrite <-app_assoc;reflexivity|intros env memory fuel remaining local final acc values Carry Operands Run].
    destruct (rr_prefix_head _ _ _ _ _ _ _ _ _ _ Context Run) as [fuel1 [middle [state [One Rest]]]].
    destruct (tc_floating_instruction _ _ _ _ _ _ _ _ _ _ _ Context One) as [args [bit [Args [Eval [Fresh ->]]]]].
    rewrite rr_operation_software in Eval by reflexivity.
    destruct (Single _ _ _ _ _ _ _ _ _ Rest eq_refl) as [args' [result [Args' [Eval' [Fresh' ->]]]]];split;[reflexivity|].
    pose proof (tc_keeps_fresh _ _ _ _ Fresh) as Keep.
    cbn [lookup_bindings] in Operands;destruct (env value) as [v|] eqn:Value;[|discriminate];cbn [bind_execution] in Operands;injection Operands as <-.
    assert (Pair:args=if first then [v;rr_word acc] else [rr_word acc;v]).
    { clear -Args Value Carry C1;cbn [lookup_bindings] in Args;subst value;destruct first;subst;rewrite Value,Carry in Args;
        cbn [bind_execution] in Args;injection Args as <-;reflexivity. }
    assert (Pair':args'=bit::if chosen then [v;rr_word acc] else [rr_word acc;v]).
    { clear -Args' Value Carry C2 C3 Keep Fresh;cbn [lookup_bindings] in Args';rewrite (tc_fresh _ _ _ _ Fresh) in Args'.
      pose proof (Keep _ _ Value) as V;pose proof (Keep _ _ Carry) as C;clearbody chosen;destruct chosen;rewrite C2,C3,V,C in Args';
        cbn [bind_execution] in Args';injection Args' as <-;reflexivity. }
    subst args args';destruct (rr_eval_typed _ _ _ Eval) as [Typed _];destruct (rr_eval_typed _ _ _ Eval') as [_ Result].
    assert (V:rr_word (warp_fold_encode v)=v).
    { cbn [floating_operation_operands] in Typed;destruct first;cbn [runtime_arguments_check] in Typed;
        repeat rewrite andb_true_iff in Typed;apply rr_f32_check;tauto. }
    rewrite (tc_fresh _ _ _ _ Fresh');f_equal;unfold rr_step;cbn [map];rewrite V.
    unfold rr_compute at 2;replace (if first then _ else _) with (if first then [v;rr_word acc] else [rr_word acc;v]) by reflexivity.
    rewrite Eval;unfold rr_compute;rewrite Eval';symmetry;apply rr_f32_check;exact Result.
Qed.

(** ** Accepted stages *)

(** What [rr_fold_stage] checked. *)
Definition rr_fold_space columns subs extent := {|rrs_groups:=(extent-1)/subs+1;rrs_subs:=subs;rrs_columns:=columns|}.
Inductive rr_fold_source params arguments schema columns body : rr_stage->Prop :=
  | RrFoldSource : forall syntax subs output extent outer carry initial total next renv rcode env ccode op term operands seed
      term_env tcode post_env post terms result index,
    let root:=wf_root syntax in let resolve:=rr_resolve params arguments in let space:=rr_fold_space columns subs extent in
    let slots:=List.length (rcode++ccode) in
    body=wf_kernel syntax->
    ep_root_index_constant root (wf_count syntax)=Some columns->ep_root_index_constant root (wf_columns syntax)=Some subs->
    resolve (wf_view syntax)=Some (output,extent)->rr_count root params arguments (wf_rows syntax)=Some outer->
    wf_arguments syntax=[carry]->wf_initial syntax=[initial]->wf_results syntax=[total]->
    wf_types syntax=[FloatingType Binary32]->wf_yields syntax=[next]->
    tc_root_constantsb root=true->tc_constant_is root (wf_zero syntax) Index 0=true->tc_constant_is root (wf_one syntax) Index 1=true->
    0<columns->0<subs->extent*subs<rr_words_limit->extent*columns<rr_words_limit->subs<rr_words_limit->
    forallb pure_prefix_instruction (wf_row_prefix syntax)=true->
    rr_viewsb params schema (wf_view syntax)
      (rr_load_views (wf_row_prefix syntax++wf_column_prefix syntax++wf_body syntax++wf_tail syntax))=true->
    rr_decode_code space root resolve [(wf_row syntax,RrIndexValue (RrLinear 1 0 0 0))] 0 (wf_row_prefix syntax)=Some (renv,rcode)->
    rr_decode_code space root resolve ((wf_column syntax,RrIndexValue (RrLinear 0 1 0 0))::renv) (List.length rcode)
      (wf_column_prefix syntax)=Some (env,ccode)->
    forallb rr_prefix_instructionb (rcode++ccode)=true->
    rr_fold_step carry next (wf_body syntax)=Some (op,term,operands)->ep_root_literal root initial=Some seed->rr_seedb op seed=true->
    rr_decode_code space root resolve ((wf_induction syntax,RrIndexValue (RrLinear 0 0 1 0))::env) slots term=Some (term_env,tcode)->
    rr_decode_code space root resolve ((total,RrWord StableCarry)::env) slots (wf_tail syntax)=Some (post_env,post)->
    rr_lookup_words root term_env operands=Some terms->rr_lookup_word root post_env (wf_value syntax)=Some result->
    rr_lookup_index root post_env (wf_index syntax)=Some index->rr_to_row subs index=Some rr_row_index->
    rr_fold_source params arguments schema columns body {|rrg_phase:={|rrp_kind:=RrFold op seed;
      rrp_prefix:=rcode++ccode;rrp_body:=tcode;rrp_terms:=terms;rrp_post:=post;rrp_result:=result;
      rrp_output:=output;rrp_extent:=extent|};rrg_count:=outer;rrg_subs:=subs|}.

Lemma rr_describe_kernel : forall body syntax,wf_describe body=Some syntax->body=wf_kernel syntax.
Proof.
  intros body syntax Described;unfold wf_describe in Described;destruct (wf_parse body) as [parsed|];[|discriminate].
  destruct (structured_region_equalb body (wf_kernel parsed)) eqn:Same;[|discriminate];injection Described as <-.
  apply structured_region_equalb_spec;exact Same.
Qed.

Theorem rr_fold_stage_source : forall target stage columns result,rr_fold_stage target stage columns=Some result->
  let origin:=source_api_native_origin target (pipeline_session _ stage) in
  rr_fold_source (subgroup_origin_parameters origin) (pipeline_arguments _ stage) (session_schema _ (pipeline_session _ stage))
    columns (subgroup_origin_body origin) result.
Proof.
  intros target stage columns result Accepted origin;unfold rr_fold_stage in Accepted;fold origin in Accepted.
  destruct (wf_describe (subgroup_origin_body origin)) as [syntax|] eqn:Described;[|discriminate].
  destruct (ep_root_index_constant (wf_root syntax) (wf_count syntax)) as [count|] eqn:Count;[|discriminate].
  destruct (ep_root_index_constant (wf_root syntax) (wf_columns syntax)) as [subs|] eqn:Subs;[|discriminate].
  destruct (rr_resolve _ _ (wf_view syntax)) as [[output extent]|] eqn:Output;[|discriminate].
  destruct (rr_count _ _ _ (wf_rows syntax)) as [outer|] eqn:Outer;[|discriminate].
  destruct (wf_arguments syntax) as [|carry [|]] eqn:Arguments;try discriminate.
  destruct (wf_initial syntax) as [|initial [|]] eqn:Initial;try discriminate.
  destruct (wf_results syntax) as [|total [|]] eqn:Results;try discriminate.
  destruct (wf_types syntax) as [|[| |[]|] [|]] eqn:Types;try discriminate;
  destruct (wf_yields syntax) as [|next [|]] eqn:Yields;try discriminate.
  match type of Accepted with (if ?c then _ else _)=_=>destruct c eqn:Checked;[|discriminate] end.
  repeat rewrite andb_true_iff in Checked.
  destruct Checked as [[[[[[[[[[Root Zero] One] Same] C0] S0] Area] Cells] Small] Pure] Views].
  apply Z.eqb_eq in Same;subst count;apply Z.ltb_lt in C0,S0,Area,Cells,Small.
  destruct (rr_decode_code _ _ _ _ _ (wf_row_prefix syntax)) as [[renv rcode]|] eqn:Row;[|discriminate].
  destruct (rr_decode_code _ _ _ _ _ (wf_column_prefix syntax)) as [[env ccode]|] eqn:Column;[|discriminate].
  destruct (rr_fold_step carry next (wf_body syntax)) as [[[op term] operands]|] eqn:Step;[|discriminate].
  destruct (ep_root_literal (wf_root syntax) initial) as [seed|] eqn:Seed;[|discriminate].
  destruct (rr_seedb op seed) eqn:Seedb;[|discriminate].
  cbn [andb] in Accepted;destruct (forallb rr_prefix_instructionb (rcode++ccode)) eqn:Prefix;[|discriminate].
  destruct (rr_decode_code _ _ _ _ _ term) as [[term_env tcode]|] eqn:Term;[|discriminate].
  destruct (rr_decode_code _ _ _ _ _ (wf_tail syntax)) as [[post_env post]|] eqn:Post;[|discriminate].
  destruct (rr_lookup_words _ term_env operands) as [terms|] eqn:Terms;[|discriminate].
  destruct (rr_lookup_word _ post_env (wf_value syntax)) as [value|] eqn:Value;[|discriminate].
  destruct (rr_lookup_index _ post_env (wf_index syntax)) as [index|] eqn:Index;[|discriminate];cbn [option_map] in Accepted.
  destruct (rr_to_row subs index) as [moved|] eqn:Moved;[|discriminate].
  destruct (rr_index_eqb moved rr_row_index) eqn:Address;[|discriminate];apply rr_index_eqb_spec in Address;subst moved.
  injection Accepted as <-.
  eapply (RrFoldSource _ _ _ _ _ syntax);try eassumption;apply rr_describe_kernel;exact Described.
Qed.

Inductive rr_map_source params arguments schema columns body : rr_stage->Prop :=
  | RrMapSource : forall loop output extent count env code result,
    let root:=sl_prefix loop in let resolve:=rr_resolve params arguments in
    let space:={|rrs_groups:=extent/columns;rrs_subs:=1;rrs_columns:=columns|} in
    body=flat_region (sl_prefix loop) (sl_lower loop) (sl_upper loop) (sl_step loop) (sl_induction loop)
      (store_region (sl_view loop) (sl_value loop) (sl_induction loop) (sl_body loop))->
    resolve (sl_view loop)=Some (output,extent)->rr_count root params arguments (sl_upper loop)=Some count->
    tc_root_constantsb root=true->tc_constant_is root (sl_lower loop) Index 0=true->tc_constant_is root (sl_step loop) Index 1=true->
    0<columns->extent mod columns=0->extent<rr_words_limit->
    rr_viewsb params schema (sl_view loop) (rr_load_views (sl_body loop))=true->
    rr_decode_code space root resolve [(sl_induction loop,RrIndexValue (rr_element_index columns))] 0 (sl_body loop)=Some (env,code)->
    rr_lookup_word root env (sl_value loop)=Some result->
    rr_map_source params arguments schema columns body {|rrg_phase:={|rrp_kind:=RrMap;rrp_prefix:=[];rrp_body:=code;rrp_terms:=[];
      rrp_post:=[];rrp_result:=result;rrp_output:=output;rrp_extent:=extent|};rrg_count:=count;rrg_subs:=1|}.

Theorem rr_map_stage_source : forall target stage columns result,rr_map_stage target stage columns=Some result->
  let origin:=source_api_native_origin target (pipeline_session _ stage) in
  rr_map_source (subgroup_origin_parameters origin) (pipeline_arguments _ stage) (session_schema _ (pipeline_session _ stage))
    columns (subgroup_origin_body origin) result.
Proof.
  intros target stage columns result Accepted origin;unfold rr_map_stage in Accepted;fold origin in Accepted.
  destruct (describe_store_loop (subgroup_origin_body origin)) as [loop|] eqn:Described;[|discriminate].
  destruct (rr_resolve _ _ (sl_view loop)) as [[output extent]|] eqn:Output;[|discriminate].
  destruct (rr_count _ _ _ (sl_upper loop)) as [count|] eqn:Count;[|discriminate].
  match type of Accepted with (if ?c then _ else _)=_=>destruct c eqn:Checked;[|discriminate] end.
  repeat rewrite andb_true_iff in Checked;destruct Checked as [[[[[[Root Zero] One] C0] Whole] Small] Views].
  apply Z.ltb_lt in C0,Small;apply Z.eqb_eq in Whole.
  destruct (rr_decode_code _ _ _ _ _ (sl_body loop)) as [[env code]|] eqn:Code;[|discriminate].
  destruct (rr_lookup_word _ env (sl_value loop)) as [value|] eqn:Value;[|discriminate];injection Accepted as <-.
  eapply (RrMapSource _ _ _ _ _ loop);try eassumption;apply describe_store_loop_sound;exact Described.
Qed.

(** ** Shared facts of a running stage *)

Lemma rr_root_constant_binding : forall root id k,tc_root_constantsb root=true->ep_root_index_constant root id=Some k->
  (exists instruction,In instruction root /\ tc_root_binding instruction=Some (id,ScalarBinding (Bits Index k))) /\ 0<=k<rr_index_limit.
Proof.
  intros root id k;induction root as [|head rest IH];intros Constants Found;[discriminate|].
  cbn [tc_root_constantsb forallb] in Constants;apply andb_true_iff in Constants as [_ Rest].
  assert (Later:ep_root_index_constant rest id=Some k->
    (exists instruction,In instruction (head::rest) /\ tc_root_binding instruction=Some (id,ScalarBinding (Bits Index k))) /\ 0<=k<rr_index_limit).
  { intros Tail;destruct (IH Rest Tail) as [[i [Member Binding]] Range];split;[exists i;split;[right;exact Member|exact Binding]|exact Range]. }
  destruct head as [r o [|]| | | | | | | | | | |];cbn [ep_root_index_constant] in Found;try (apply Later;exact Found).
  destruct (Nat.eqb_spec r id) as [->|];[|apply Later;exact Found].
  destruct (scalar_instruction o) eqn:Op;try discriminate;destruct (scalar_result o) eqn:Ty;try discriminate.
  match type of Found with (if ?c then _ else _)=_=>destruct c eqn:Range;[|discriminate] end.
  injection Found as ->;apply andb_true_iff in Range as [Low High];apply Z.leb_le in Low;apply Z.ltb_lt in High.
  change (scalar_half Index64 Index) with 9223372036854775808 in High.
  split;[|unfold rr_index_limit;lia].
  eexists;split;[left;reflexivity|cbn [tc_root_binding];rewrite Op,Ty;f_equal;f_equal;f_equal].
  apply tc_make_index_small;change (scalar_half Index64 Index) with 9223372036854775808;lia.
Qed.
Lemma rr_root_literal_binding : forall root id word,tc_root_constantsb root=true->ep_root_literal root id=Some word->
  exists instruction,In instruction root /\ tc_root_binding instruction=Some (id,FloatingBinding (FloatBits Binary32 word)).
Proof.
  intros root id word;induction root as [|head rest IH];intros Constants Found;[discriminate|].
  cbn [tc_root_constantsb forallb] in Constants;apply andb_true_iff in Constants as [_ Rest].
  assert (Later:ep_root_literal rest id=Some word->
    exists instruction,In instruction (head::rest) /\ tc_root_binding instruction=Some (id,FloatingBinding (FloatBits Binary32 word))).
  { intros Tail;destruct (IH Rest Tail) as [i [Member Binding]];exists i;split;[right;exact Member|exact Binding]. }
  destruct head as [| | | | | | | | | |r o ids|];cbn [ep_root_literal] in Found;try (apply Later;exact Found).
  destruct o;try (apply Later;exact Found);destruct format;try (apply Later;exact Found);destruct ids;try (apply Later;exact Found).
  destruct (Nat.eqb_spec r id) as [->|];[|apply Later;exact Found].
  injection Found as ->;eexists;split;[left;reflexivity|reflexivity].
Qed.

Lemma rr_root_environment : forall context root env local,check_execution_context Index64 context=Returned tt->
  tc_root_constantsb root=true->eval_pure_prefix Index64 context root env=Returned local->rr_root_holds root local.
Proof.
  intros context root env local Context Constants Run;split;intros id k Found.
  - destruct (rr_root_constant_binding _ _ _ Constants Found) as [[i [Member Binding]] Range];split;[|exact Range].
    exact (tc_root_prefix _ _ _ _ Context Constants Run _ _ _ Member Binding).
  - destruct (rr_root_literal_binding _ _ _ Constants Found) as [i [Member Binding]].
    exact (tc_root_prefix _ _ _ _ Context Constants Run _ _ _ Member Binding).
Qed.
Lemma rr_root_small_constant : forall context root env local id value,check_execution_context Index64 context=Returned tt->
  tc_root_constantsb root=true->eval_pure_prefix Index64 context root env=Returned local->
  tc_constant_is root id Index value=true->0<=value<rr_index_limit->local id=Some (ScalarBinding (Bits Index value)).
Proof.
  intros context root env local id value Context Constants Run Is Range;unfold tc_constant_is in Is.
  destruct (tc_root_constant root id Index) as [found|] eqn:Found;[|discriminate];apply Z.eqb_eq in Is;subst found.
  destruct (tc_root_constant_member _ _ _ _ Constants Found) as [instruction [Member Binding]].
  rewrite (tc_root_prefix _ _ _ _ Context Constants Run _ _ _ Member Binding);f_equal;f_equal.
  apply tc_make_index_small;exact Range.
Qed.

Lemma rr_prefix_app : forall cfg context first second fuel env memory remaining local final,
  eval_instruction_prefix fuel Index64 cfg context (first++second) env memory=Returned (remaining,(local,final))->
  exists fuel' middle state,eval_instruction_prefix fuel Index64 cfg context first env memory=Returned (fuel',(middle,state)) /\
    eval_instruction_prefix fuel' Index64 cfg context second middle state=Returned (remaining,(local,final)).
Proof.
  intros cfg context first;induction first as [|head rest IH];intros second fuel env memory remaining local final Run.
  - exists fuel,env,memory;split;[reflexivity|exact Run].
  - cbn [app eval_instruction_prefix] in Run|-*;destruct (check_execution_context Index64 context) as [[]|r| |r|r];cbn [bind_execution] in Run|-*;try discriminate.
    destruct fuel as [|fuel];[discriminate|].
    destruct (eval_instruction_in_context Index64 cfg context fuel _ head env memory) as [[m s]|r| |r|r];cbn [bind_execution] in Run|-*;try discriminate.
    exact (IH _ _ _ _ _ _ _ Run).
Qed.

(** A prefix program runs the same for every column and fold result. *)
Lemma rr_prefix_free : forall read row code,forallb rr_prefix_instructionb code=true->forall carry c carry' c' slots,
  rr_run read (fun _ _=>0) (fun _=>0) row carry c slots code=rr_run read (fun _ _=>0) (fun _=>0) row carry' c' slots code.
Proof.
  intros read row code;induction code as [|head rest IH];intros Checked carry c carry' c' slots;[reflexivity|].
  cbn [forallb] in Checked;apply andb_true_iff in Checked as [Head Rest];cbn [rr_run].
  assert (Same:rr_instruction_value read (fun _ _=>0) (fun _=>0) row carry c slots head=
    rr_instruction_value read (fun _ _=>0) (fun _=>0) row carry' c' slots head).
  { unfold rr_prefix_instructionb in Head;apply andb_true_iff in Head as [Row Free].
    destruct head as [buffer words index|phase|phase|op refs];cbn in Row|-*;try reflexivity;try discriminate.
    - apply negb_true_iff in Row;rewrite (rr_row_only index row 0 c c' Row);reflexivity.
    - f_equal;apply map_ext_in;intros ref Member;rewrite forallb_forall in Free;specialize (Free ref Member).
      destruct ref;[reflexivity|reflexivity|discriminate]. }
  rewrite Same;apply IH;exact Rest.
Qed.

(** ** Caller views *)
Section Callers.
Variable cfg:byte_memory_config.
Variable context:thread_execution_context.
Variables (params:list (nat*runtime_type)) (arguments:list source_pipeline_argument) (schema:input_contract_schema).
Variables (values:list runtime_binding) (entries:list allocation_entry).
Variable output:nat.
Variable views:list nat.
Hypothesis Contract:input_contract_valid Index64 cfg (map snd params) schema values entries.
Hypothesis Views:rr_viewsb params schema output views=true.

(** [read] gives the words of a pipeline buffer as the stage's own argument
    views load them from the caller's memory. *)
Definition rr_caller_reads (read:nat->Z->Z) := forall view position buffer words descriptor,
  wf_parameter_position params view=Some position->rr_resolve params arguments view=Some (buffer,words)->
  argument_view values position=Some descriptor->
  forall index,read buffer index=tc_load_word cfg context (listed_memory entries) descriptor index.
Variable read:nat->Z->Z.
Hypothesis Reads:rr_caller_reads read.

Lemma rr_output_view : forall env,parameter_environment params values env->
  exists position descriptor,wf_parameter_position params output=Some position /\ argument_view values position=Some descriptor /\
  env output=Some (FloatingMemrefBinding Binary32 descriptor) /\ view_element descriptor=Store32 /\ view_offset descriptor=0 /\
  view_strides descriptor=[1].
Proof.
  intros env Parameters;unfold rr_viewsb in Views;destruct (wf_parameter_position params output) as [position|] eqn:Position;[|discriminate].
  repeat rewrite andb_true_iff in Views;destruct Views as [[All _] _];cbn [forallb] in All;apply andb_true_iff in All as [Head _].
  destruct (subgroup_caller_fp32_view _ _ _ _ _ _ _ _ Contract Parameters Head) as [descriptor [Known Shape]].
  exists position,descriptor;split;[reflexivity|split;[|split;[exact Known|exact Shape]]].
  destruct (wf_position_from_sound _ _ _ _ Position) as [_ [ty At]];rewrite Nat.sub_0_r in At.
  destruct (Parameters _ _ _ At) as [binding [Value Bound]];rewrite Known in Bound;injection Bound as <-.
  unfold argument_view;rewrite Value;reflexivity.
Qed.
Lemma rr_views_ready : forall env memory position descriptor some,parameter_environment params values env->
  wf_parameter_position params output=Some position->argument_view values position=Some descriptor->
  subgroup_unchanged_inputs (view_allocation descriptor) memory (listed_memory entries)->(forall view,In view some->In view views)->
  rr_views_hold cfg context (rr_resolve params arguments) read env memory some.
Proof.
  intros env memory position descriptor some Parameters Position Output Frame Inside view Member;apply Inside in Member.
  unfold rr_viewsb in Views;rewrite Position in Views;repeat rewrite andb_true_iff in Views;destruct Views as [[All Apart] Noalias].
  cbn [forallb] in All;apply andb_true_iff in All as [_ All];rewrite forallb_forall in All.
  destruct (subgroup_caller_fp32_view _ _ _ _ _ _ _ _ Contract Parameters (All view Member)) as [d [Known _]].
  exists d;split;[exact Known|intros buffer words Resolved index].
  pose proof (subgroup_parameter_read_view_separated _ _ _ _ _ _ _ _ _ _ _ Contract Noalias Parameters Output Apart view _ d Member Known eq_refl) as Different.
  rewrite (tc_load_word_frame cfg context memory (listed_memory entries) d index (Frame _ Different)).
  pose proof Resolved as Found;unfold rr_resolve in Found;destruct (wf_parameter_position params view) as [at_|] eqn:At;[|discriminate].
  symmetry;apply (Reads view at_ buffer words d At Resolved).
  destruct (wf_position_from_sound _ _ _ _ At) as [_ [ty Where]];rewrite Nat.sub_0_r in Where.
  destruct (Parameters _ _ _ Where) as [binding [Value Bound]];rewrite Known in Bound;injection Bound as <-.
  unfold argument_view;rewrite Value;reflexivity.
Qed.
End Callers.

(** ** Writes *)

Definition rr_source_word columns phase read (index:nat) :=
  rr_phase_word columns phase (fun row column=>rr_phase_value read (fun _ _=>0) (fun _=>0) row (rr_ordered_fold (Z.to_nat columns)) phase column)
    (Z.of_nat index).
Definition rr_source_payload cfg columns phase read index :=
  encode_integer (config_byte_order cfg) Store32 (rr_source_word columns phase read index).

(** The store that ends an iteration. *)
Lemma rr_store_run : forall cfg context fuel env memory returned after view value index binding descriptor address,
  check_execution_context Index64 context=Returned tt->
  env view=Some (FloatingMemrefBinding Binary32 descriptor)->view_element descriptor=Store32->view_offset descriptor=0->
  view_strides descriptor=[1]->env value=Some binding->env index=Some (ScalarBinding (Bits Index address))->
  eval_region_in_context fuel Index64 cfg context YieldExit [] (RegionDo (StoreInstruction view value [index]) (RegionEnd YieldExit []))
    env memory=Returned (returned,after)->
  exists allocation,memory (view_allocation descriptor)=Some allocation /\
  after=subgroup_output_memory memory (view_allocation descriptor) allocation
    (write_bytes (allocation_cells allocation) (4*address) (encode_integer (config_byte_order cfg) Store32 (warp_fold_encode binding))).
Proof.
  intros cfg context fuel env memory returned after view value index binding descriptor address Context View Element Offset Strides Value Address Run.
  destruct (subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ Run) as [f3 [e3 [m3 [_ [I End]]]]].
  destruct (subgroup_source_empty_end _ _ _ _ _ _ _ _ _ End) as [_ ->].
  unfold eval_instruction_in_context in I;rewrite Context in I;cbn [bind_execution] in I.
  unfold lookup_runtime_view in I;rewrite View in I;cbn [bind_execution] in I.
  destruct (lookup_binding env value) as [v|r| |r|r] eqn:Got;cbn [bind_execution] in I;try discriminate.
  assert (Same:v=binding) by (unfold lookup_binding in Got;rewrite Value in Got;destruct binding;congruence);subst v.
  cbn [lookup_scalars] in I;rewrite Address in I;cbn [bind_execution] in I.
  match type of I with context[eval_runtime_memref_store ?a ?b ?c ?d ?e ?f ?g]=>
    destruct (eval_runtime_memref_store a b c d e f g) as [written|r| |r|r] eqn:Written end;cbn [bind_execution] in I;try discriminate.
  injection I as _ <-.
  destruct (subgroup_fp32_store_effect _ _ _ _ _ _ _ Element Offset Strides Written) as [raw [allocation [-> [Range [Present Final]]]]].
  exists allocation;split;[exact Present|exact Final].
Qed.

(** ** One output of a fold stage *)
Section FoldEvent.
Variable cfg:byte_memory_config.
Variable context:thread_execution_context.
Hypothesis Context:check_execution_context Index64 context=Returned tt.
Variable syntax:warp_fold_syntax.
Variable resolve:nat->option (nat*Z).
Variable read:nat->Z->Z.
Variables (columns subs:Z) (space:rr_space) (phase:rr_phase).
Let root := wf_root syntax.
Variables (carry initial total next:nat) (renv env term_env post_env:list (nat*rr_binding)) (rcode ccode:list rr_instruction)
  (op:rr_fold_op) (seed:Z) (term:list structured_instruction) (operands:list nat) (index:rr_index).
Hypothesis SpaceSubs:rrs_subs space=subs.
Hypothesis SpaceColumns:rrs_columns space=columns.
Hypothesis Kind:rrp_kind phase=RrFold op seed.
Hypothesis Prefix:rrp_prefix phase=(rcode++ccode)%list.
Hypothesis Count:ep_root_index_constant root (wf_count syntax)=Some columns.
Hypothesis Arguments:wf_arguments syntax=[carry].
Hypothesis Initial:wf_initial syntax=[initial].
Hypothesis Results:wf_results syntax=[total].
Hypothesis Types:wf_types syntax=[FloatingType Binary32].
Hypothesis Yields:wf_yields syntax=[next].
Hypothesis ColumnsPositive:0<columns.
Hypothesis ColumnsSmall:columns<rr_index_limit.
Hypothesis RowCode:rr_decode_code space root resolve [(wf_row syntax,RrIndexValue (RrLinear 1 0 0 0))] 0 (wf_row_prefix syntax)=Some (renv,rcode).
Hypothesis ColumnCode:rr_decode_code space root resolve ((wf_column syntax,RrIndexValue (RrLinear 0 1 0 0))::renv) (List.length rcode)
  (wf_column_prefix syntax)=Some (env,ccode).
Hypothesis Free:forallb rr_prefix_instructionb (rcode++ccode)=true.
Hypothesis Step:rr_fold_step carry next (wf_body syntax)=Some (op,term,operands).
Hypothesis Seed:ep_root_literal root initial=Some seed.
Hypothesis SeedWord:rr_word seed=FloatingBinding (FloatBits Binary32 seed).
Hypothesis TermCode:rr_decode_code space root resolve ((wf_induction syntax,RrIndexValue (RrLinear 0 0 1 0))::env)
  (List.length (rcode++ccode)) term=Some (term_env,rrp_body phase).
Hypothesis PostCode:rr_decode_code space root resolve ((total,RrWord StableCarry)::env) (List.length (rcode++ccode)) (wf_tail syntax)=
  Some (post_env,rrp_post phase).
Hypothesis Terms:rr_lookup_words root term_env operands=Some (rrp_terms phase).
Hypothesis Value:rr_lookup_word root post_env (wf_value syntax)=Some (rrp_result phase).
Hypothesis Address:rr_lookup_index root post_env (wf_index syntax)=Some index.
Hypothesis Row:rr_to_row subs index=Some rr_row_index.

Let views := rr_load_views (wf_row_prefix syntax++wf_column_prefix syntax++wf_body syntax++wf_tail syntax).

Lemma rr_load_views_app : forall a b,rr_load_views (a++b)=(rr_load_views a++rr_load_views b)%list.
Proof. intros;apply flat_map_app. Qed.
Lemma rr_views_part : forall environment memory some,rr_views_hold cfg context resolve read environment memory views->
  (forall view,In view some->In view views)->rr_views_hold cfg context resolve read environment memory some.
Proof. intros environment memory some Holds Inside view Member;apply Holds,Inside;exact Member. Qed.

Theorem rr_fold_event : forall rootenv entered rowenv parent fuel memory returned after group sub descriptor,
  rr_in_space space group sub 0->
  rr_root_holds root rootenv->
  rootenv (wf_zero syntax)=Some (ScalarBinding (Bits Index 0))->rootenv (wf_one syntax)=Some (ScalarBinding (Bits Index 1))->
  bind_fresh rootenv (wf_row syntax) (ScalarBinding (make_bits Index64 Index group))=Returned entered->
  group<rr_index_limit->sub<rr_index_limit->
  forallb pure_prefix_instruction (wf_row_prefix syntax)=true->
  eval_pure_prefix Index64 context (wf_row_prefix syntax) entered=Returned rowenv->
  bind_fresh rowenv (wf_column syntax) (ScalarBinding (make_bits Index64 Index sub))=Returned parent->
  rr_views_hold cfg context resolve read rootenv memory views->
  rootenv (wf_view syntax)=Some (FloatingMemrefBinding Binary32 descriptor)->view_element descriptor=Store32->view_offset descriptor=0->
  view_strides descriptor=[1]->
  eval_region_in_context fuel Index64 cfg context YieldExit [] (wf_column_region syntax) parent memory=Returned (returned,after)->
  exists allocation,memory (view_allocation descriptor)=Some allocation /\
  after=subgroup_output_memory memory (view_allocation descriptor) allocation
    (write_bytes (allocation_cells allocation) (4*(subs*group+sub)) (encode_integer (config_byte_order cfg) Store32
      (rr_fold_value read (fun _ _=>0) (fun _=>0) (subs*group+sub) (rr_ordered_fold (Z.to_nat columns)) op seed phase))).
Proof.
  intros rootenv entered rowenv parent fuel memory returned after group sub descriptor [Group [Sub _]] Root Zero One Entered GroupSmall SubSmall
    Pure RowRun ColumnBind Views View Element Offset Strides Run.
  set (row:=subs*group+sub).
  assert (Small:forall v,0<=v<rr_index_limit->make_bits Index64 Index v=Bits Index v) by (intros;apply tc_make_index_small;assumption).
  rewrite Small in Entered,ColumnBind by lia.
  pose proof (tc_keeps_fresh _ _ _ _ Entered) as K1.
  assert (K2:tc_keeps entered rowenv) by exact (tc_pure_keeps _ _ _ _ RowRun).
  pose proof (tc_keeps_fresh _ _ _ _ ColumnBind) as K3.
  unfold wf_column_region in Run.
  destruct (region_prefix_returned _ _ _ _ _ _ _ _ _ _ _ _ Run) as [f1 [inner [state1 [ColumnRun Fold]]]];clear Run.
  (* the prefix, for any column and fold result *)
  assert (Slots:forall c carried,rr_run read (fun _ _=>0) (fun _=>0) row carried c [] (rcode++ccode)=
    rr_prefix_slots read (fun _ _=>0) (fun _=>0) row phase).
  { intros c carried;unfold rr_prefix_slots;rewrite Prefix;apply rr_prefix_free;exact Free. }
  assert (Outer:forall c carried,0<=c<columns->
    state1=memory /\ tc_keeps parent inner /\
    List.length (rr_prefix_slots read (fun _ _=>0) (fun _=>0) row phase)=List.length (rcode++ccode) /\
    rr_env_holds group sub c carried (rr_prefix_slots read (fun _ _=>0) (fun _=>0) row phase) inner env).
  { intros c carried C.
    assert (Space:rr_in_space space group sub c) by (split;[exact Group|split;[exact Sub|rewrite SpaceColumns;exact C]]).
    assert (Holds0:rr_env_holds group sub c carried [] entered [(wf_row syntax,RrIndexValue (RrLinear 1 0 0 0))]).
    { intros id binding Found;rewrite rr_find_cons in Found;destruct (Nat.eqb_spec (wf_row syntax) id) as [<-|];[|discriminate].
      injection Found as <-;cbn [rr_binding_holds rr_index_eval];replace (1*group+0*sub+0*c+0) with group by ring.
      split;[exact (tc_fresh _ _ _ _ Entered)|lia]. }
    destruct (rr_code_run cfg context Context space root resolve read group sub c Space _ carried [] _ _ _ _ _ _ _ _ _ RowCode
      (rr_root_keep _ _ _ K1 Root) Holds0
      (rr_views_keep _ _ _ _ _ _ _ _ K1 (rr_views_part _ _ _ Views ltac:(intros v M;unfold views;rewrite !rr_load_views_app;apply in_or_app;left;exact M)))
      (subgroup_pure_prefix_run _ _ cfg _ _ _ memory Context Pure RowRun)) as [_ [_ [L1 [_ Holds1]]]].
    rewrite SpaceSubs in L1,Holds1;fold row in L1,Holds1;cbn [List.length Nat.add] in L1.
    set (slots1:=rr_run read (fun _ _=>0) (fun _=>0) row carried c [] rcode) in *.
    assert (Holds2:rr_env_holds group sub c carried slots1 parent ((wf_column syntax,RrIndexValue (RrLinear 0 1 0 0))::renv)).
    { intros id binding Found;rewrite rr_find_cons in Found;destruct (Nat.eqb_spec (wf_column syntax) id) as [<-|].
      - injection Found as <-;cbn [rr_binding_holds rr_index_eval];replace (0*group+1*sub+0*c+0) with sub by ring.
        split;[exact (tc_fresh _ _ _ _ ColumnBind)|lia].
      - pose proof (rr_env_extend group sub c carried slots1 [] _ _ _ K3 Holds1) as Extended;rewrite app_nil_r in Extended.
        exact (Extended id binding Found). }
    rewrite <-L1 in ColumnCode.
    destruct (rr_code_run cfg context Context space root resolve read group sub c Space _ carried slots1 _ _ _ _ _ _ _ _ _ ColumnCode
      (rr_root_keep _ _ _ K3 (rr_root_keep _ _ _ K2 (rr_root_keep _ _ _ K1 Root))) Holds2
      (rr_views_keep _ _ _ _ _ _ _ _ K3 (rr_views_keep _ _ _ _ _ _ _ _ K2 (rr_views_keep _ _ _ _ _ _ _ _ K1
        (rr_views_part _ _ _ Views ltac:(intros v M;unfold views;rewrite !rr_load_views_app;apply in_or_app;right;apply in_or_app;left;exact M)))))
      ColumnRun) as [State [Keep [L2 [_ Holds3]]]].
    rewrite SpaceSubs in L2,Holds3;fold row in L2,Holds3.
    assert (Whole:rr_run read (fun _ _=>0) (fun _=>0) row carried c slots1 ccode=rr_prefix_slots read (fun _ _=>0) (fun _=>0) row phase).
    { rewrite <-(Slots c carried);unfold slots1;clear;generalize (@nil runtime_binding);induction rcode as [|i rest IH];intros s;[reflexivity|apply IH]. }
    rewrite Whole in L2,Holds3;split;[exact State|split;[exact Keep|split;[rewrite L2,L1,length_app;reflexivity|exact Holds3]]]. }
  set (slots:=rr_prefix_slots read (fun _ _=>0) (fun _=>0) row phase) in *.
  destruct (Outer 0 rr_poison ltac:(lia)) as [-> [K4 [Length _]]].
  assert (KR:tc_keeps rootenv inner) by (intros id v Known;apply K4,K3,K2,K1;exact Known).
  pose proof (rr_root_keep _ _ _ KR Root) as RootInner.
  pose proof (rr_views_keep _ _ _ _ _ _ _ _ KR Views) as ViewsInner.
  assert (Parts:exists steps,wf_body syntax=(term++steps)%list) by (destruct (rr_fold_step_run cfg context _ _ _ _ _ _ Context Step) as [s [E _]];exists s;exact E).
  destruct Parts as [parts Parts].
  assert (TermViews:forall v,In v (rr_load_views term)->In v views).
  { intros v M;unfold views;rewrite Parts,!rr_load_views_app;apply in_or_app;right;apply in_or_app;right;apply in_or_app;left;apply in_or_app;left;exact M. }
  assert (TailViews:forall v,In v (rr_load_views (wf_tail syntax))->In v views).
  { intros v M;unfold views;rewrite !rr_load_views_app;apply in_or_app;right;apply in_or_app;right;apply in_or_app;right;exact M. }
  destruct (subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ Fold) as [f2 [done [state [_ [Loop After]]]]];clear Fold.
  unfold wf_fold_instruction in Loop.
  assert (Half:0<=columns<scalar_half Index64 Index) by (split;[lia|exact ColumnsSmall]).
  destruct (warp_fold_unit_loop _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ columns _ _ (KR _ _ Zero) (proj1 (proj1 RootInner _ _ Count)) (KR _ _ One) Half Loop) as [values [out [Lookup [Typed [Iterate Bound]]]]];clear Loop.
  rewrite Initial in Lookup;cbn [lookup_bindings] in Lookup;rewrite (proj2 RootInner _ _ Seed) in Lookup;cbn [bind_execution] in Lookup.
  injection Lookup as <-;rewrite <-SeedWord,Arguments,Types in Iterate.
  set (contribution:=rr_terms read (fun _ _=>0) (fun _=>0) row phase).
  match type of Iterate with run_runtime_for _ _ _ ?body _ _ _ _ _=Returned _=>
    assert (Body:forall c acc back after,Z.of_nat 0<=c<Z.of_nat (0+Z.to_nat columns)->
      body c [rr_word acc] memory=Returned (back,after)->runtime_arguments_check Index64 [FloatingType Binary32] back=true->
      back=[rr_word ((fun acc c=>rr_step op acc (contribution c)) acc c)] /\ after=memory) end.
  { intros c acc back last Range Iteration _;cbn [Nat.add] in Range;rewrite Z2Nat.id in Range by lia.
    destruct (bind_runtime_values inner [wf_induction syntax;carry] [ScalarBinding (make_bits Index64 Index c);rr_word acc])
      as [local|r| |r|r] eqn:Bind;cbn [bind_execution] in Iteration;try discriminate.
    cbn [bind_runtime_values] in Bind.
    destruct (bind_fresh inner (wf_induction syntax) _) as [middle|r| |r|r] eqn:B1;cbn [bind_execution] in Bind;try discriminate.
    destruct (bind_fresh middle carry _) as [final|r| |r|r] eqn:B2;cbn [bind_execution] in Bind;try discriminate.
    injection Bind as ->;rewrite Small in B1 by lia.
    pose proof (tc_keeps_fresh _ _ _ _ B1) as KB1;pose proof (tc_keeps_fresh _ _ _ _ B2) as KB2.
    pose proof (tc_keeps_trans _ _ _ KB1 KB2) as KB.
    unfold wf_fold_region in Iteration;rewrite Yields in Iteration.
    destruct (region_prefix_returned _ _ _ _ _ _ _ _ _ _ _ _ Iteration) as [f3 [finished [m3 [BodyRun Yield]]]].
    destruct (rr_fold_step_run cfg context _ _ _ _ _ _ Context Step) as [steps [Split Finish]];rewrite Split in BodyRun.
    destruct (rr_prefix_app _ _ _ _ _ _ _ _ _ _ BodyRun) as [f4 [evaluated [m4 [TermRun StepRun]]]].
    destruct (Outer c rr_poison Range) as [_ [_ [_ Holds]]].
    assert (Space:rr_in_space space group sub c) by (split;[exact Group|split;[exact Sub|rewrite SpaceColumns;exact Range]]).
    assert (Inner:rr_env_holds group sub c rr_poison slots local ((wf_induction syntax,RrIndexValue (RrLinear 0 0 1 0))::env)).
    { intros id binding Found;rewrite rr_find_cons in Found;destruct (Nat.eqb_spec (wf_induction syntax) id) as [<-|].
      - injection Found as <-;cbn [rr_binding_holds rr_index_eval];replace (0*group+0*sub+1*c+0) with c by ring.
        split;[exact (KB2 _ _ (tc_fresh _ _ _ _ B1))|lia].
      - pose proof (rr_env_extend group sub c rr_poison slots [] _ _ _ KB Holds) as Extended;rewrite app_nil_r in Extended.
        exact (Extended id binding Found). }
    rewrite <-Length in TermCode.
    destruct (rr_code_run cfg context Context space root resolve read group sub c Space _ rr_poison slots _ _ _ _ _ _ _ _ _ TermCode
      (rr_root_keep _ _ _ KB RootInner) Inner (rr_views_keep _ _ _ _ _ _ _ _ KB (rr_views_part _ _ _ ViewsInner TermViews)) TermRun)
      as [-> [KT [_ [_ HoldsT]]]].
    rewrite SpaceSubs in HoldsT;fold row in HoldsT.
    pose proof (rr_lookup_words_hold _ _ _ _ _ _ _ _ _ _ (rr_root_keep _ _ _ KT (rr_root_keep _ _ _ KB RootInner)) HoldsT Terms) as Operands.
    destruct (Finish _ _ _ _ _ _ _ _ (KT _ _ (tc_fresh _ _ _ _ B2)) Operands StepRun) as [-> Next].
    destruct (warp_fold_yield_result _ _ _ _ _ _ _ _ _ _ Yield) as [Values [-> _]].
    cbn [lookup_bindings] in Values;rewrite Next in Values;cbn [bind_execution] in Values;injection Values as <-.
    split;[|reflexivity];unfold contribution,rr_terms;fold slots;rewrite map_map;reflexivity. }
  replace columns with (Z.of_nat (0+Z.to_nat columns)) in Iterate by (cbn;apply Z2Nat.id;lia).
  change 0 with (Z.of_nat 0) in Iterate at 1.
  destruct (rr_unit_fold _ _ _ _ _ _ _ _ _ Body Iterate) as [-> ->].
  cbn [Nat.add] in *.
  set (sum:=rr_ordered_fold (Z.to_nat columns) op seed contribution).
  change (fold_left _ (seq 0 (Z.to_nat columns)) seed) with sum in Bound.
  rewrite Results in Bound;cbn [bind_runtime_values] in Bound.
  destruct (bind_fresh inner total (rr_word sum)) as [summed|r| |r|r] eqn:BT;cbn [bind_execution] in Bound;try discriminate;injection Bound as ->.
  pose proof (tc_keeps_fresh _ _ _ _ BT) as KT.
  destruct (Outer 0 (rr_word sum) ltac:(lia)) as [_ [_ [_ Holds]]].
  assert (Space:rr_in_space space group sub 0) by (split;[exact Group|split;[exact Sub|rewrite SpaceColumns;lia]]).
  assert (Inner:rr_env_holds group sub 0 (rr_word sum) slots done ((total,RrWord StableCarry)::env)).
  { intros id binding Found;rewrite rr_find_cons in Found;destruct (Nat.eqb_spec total id) as [<-|].
    - injection Found as <-;cbn [rr_binding_holds rr_ref_value];split;[exact (tc_fresh _ _ _ _ BT)|exact I].
    - pose proof (rr_env_extend group sub 0 (rr_word sum) slots [] _ _ _ KT Holds) as Extended;rewrite app_nil_r in Extended.
      exact (Extended id binding Found). }
  unfold wf_after_fold in After.
  destruct (region_prefix_returned _ _ _ _ _ _ _ _ _ _ _ _ After) as [f5 [last [m5 [PostRun Store]]]].
  rewrite <-Length in PostCode.
  destruct (rr_code_run cfg context Context space root resolve read group sub 0 Space _ (rr_word sum) slots _ _ _ _ _ _ _ _ _ PostCode
    (rr_root_keep _ _ _ KT RootInner) Inner (rr_views_keep _ _ _ _ _ _ _ _ KT (rr_views_part _ _ _ ViewsInner TailViews)) PostRun)
    as [-> [KP [_ [_ HoldsP]]]].
  rewrite SpaceSubs in HoldsP;fold row in HoldsP.
  pose proof (rr_root_keep _ _ _ KP (rr_root_keep _ _ _ KT RootInner)) as RootLast.
  pose proof (rr_lookup_word_holds _ _ _ _ _ _ _ _ _ _ RootLast HoldsP Value) as [Stored _].
  pose proof (rr_lookup_index_holds _ _ _ _ _ _ _ _ _ _ RootLast HoldsP Address) as [At _].
  rewrite <-(rr_to_row_eval subs index rr_row_index group sub 0 ltac:(rewrite <-SpaceSubs;exact Sub) Row) in At;cbn [rr_row_index rr_index_eval] in At.
  fold row in At;replace (1*row+0*0+0*0+0) with row in At by ring.
  destruct (rr_store_run _ _ _ _ _ _ _ _ _ _ _ _ _ Context (KP _ _ (KT _ _ (KR _ _ View))) Element Offset Strides Stored At Store)
    as [allocation [Present ->]].
  exists allocation;split;[exact Present|reflexivity].
Qed.
End FoldEvent.

(** ** Map stages *)

Inductive rr_writes output (payload:nat->list Z) : byte_memory->list nat->byte_memory->Prop :=
  | RrWritten : forall memory,rr_writes output payload memory [] memory
  | RrWrite : forall memory index rest allocation final,memory output=Some allocation->
    rr_writes output payload (subgroup_output_memory memory output allocation
      (write_bytes (allocation_cells allocation) (4*Z.of_nat index) (payload index))) rest final->
    rr_writes output payload memory (index::rest) final.
Theorem rr_writes_bytes : forall output payload before indices final allocation active,rr_writes output payload before indices final->
  before output=Some allocation->Permutation indices (seq 0 active)->(forall index,List.length (payload index)=4%nat)->
  byte_memory_equiv final (subgroup_output_memory before output allocation
    (warp_fold_reference_cells payload (seq 0 active) (allocation_cells allocation))).
Proof.
  intros output payload before indices final allocation active Writes Present Coverage Length.
  assert (State:exists last,final output=Some last /\ allocation_header last=allocation_header allocation /\
    (forall address,allocation_cells last address=warp_fold_reference_cells payload (rev indices) (allocation_cells allocation) address) /\
    forall other,other<>output->final other=before other).
  { clear Coverage;revert allocation Present;induction Writes as [memory|memory index rest stored final Stored Writes IH];intros allocation Present.
    - exists allocation;repeat split;try exact Present;reflexivity.
    - rewrite Present in Stored;injection Stored as <-.
      destruct (IH _ (replace_allocation_same _ _ _)) as [last [Last [Header [Cells Frame]]]].
      exists last;split;[exact Last|split;[exact Header|split]].
      + intros address;rewrite Cells;cbn [rev];rewrite wf_reference_cells_append;reflexivity.
      + intros other Different;rewrite (Frame other Different);apply replace_allocation_other;exact Different. }
  destruct State as [last [Last [Header [Cells Frame]]]].
  assert (Order:Permutation (rev indices) (seq 0 active)) by (eapply Permutation_trans;[apply Permutation_sym,Permutation_rev|exact Coverage]).
  intros id;unfold subgroup_output_memory;destruct (Nat.eq_dec id output) as [->|Different].
  - rewrite Last,replace_allocation_same;split;[exact Header|].
    intros address;cbn [allocation_cells with_cells];rewrite Cells;apply warp_fold_reference_cells_permutation;assumption.
  - rewrite (Frame id Different),replace_allocation_other by exact Different;destruct (before id);[apply allocation_equiv_refl|exact I].
Qed.

Theorem rr_map_event : forall cfg context space root resolve read columns phase view value induction code env parent local fuel memory returned after
    index descriptor,
  check_execution_context Index64 context=Returned tt->rrs_subs space=1->rrs_columns space=columns->0<columns->
  0<=index<rr_words_limit->index<rrs_groups space*columns->
  rr_decode_code space root resolve [(induction,RrIndexValue (rr_element_index columns))] 0 code=Some (env,rrp_body phase)->
  rr_lookup_word root env value=Some (rrp_result phase)->rr_root_holds root parent->
  bind_runtime_values parent [induction] [ScalarBinding (make_bits Index64 Index index)]=Returned local->
  rr_views_hold cfg context resolve read parent memory (rr_load_views code)->
  parent view=Some (FloatingMemrefBinding Binary32 descriptor)->view_element descriptor=Store32->view_offset descriptor=0->
  view_strides descriptor=[1]->
  eval_region_in_context fuel Index64 cfg context YieldExit [] (store_region view value induction code) local memory=Returned (returned,after)->
  exists allocation,memory (view_allocation descriptor)=Some allocation /\
  after=subgroup_output_memory memory (view_allocation descriptor) allocation
    (write_bytes (allocation_cells allocation) (4*index) (encode_integer (config_byte_order cfg) Store32
      (rr_map_value read (fun _ _=>0) (fun _=>0) (index/columns) phase (index mod columns)))).
Proof.
  intros cfg context space root resolve read columns phase view value induction code env parent local fuel memory returned after index descriptor
    Context Subs Columns Positive Range Inside Decode Result Root Bind Views View Element Offset Strides Run.
  set (row:=index/columns) in *;set (column:=index mod columns) in *.
  assert (Whole:index=columns*row+column) by (apply Z.div_mod;lia).
  assert (Column:0<=column<columns) by (apply Z.mod_pos_bound;lia).
  assert (Row:0<=row) by (apply Z.div_pos;lia).
  assert (Space:rr_in_space space row 0 column) by (unfold rr_in_space;rewrite Subs,Columns;split;[nia|lia]).
  unfold rr_words_limit in Range;cbn [bind_runtime_values] in Bind.
  destruct (bind_fresh parent induction _) as [next|r| |r|r] eqn:Fresh;cbn [bind_execution] in Bind;try discriminate;injection Bind as ->.
  rewrite tc_make_index_small in Fresh by (change (scalar_half Index64 Index) with 9223372036854775808;lia).
  pose proof (tc_keeps_fresh _ _ _ _ Fresh) as Keep.
  assert (Start:rr_env_holds row 0 column rr_poison [] local [(induction,RrIndexValue (rr_element_index columns))]).
  { intros id binding Found;rewrite rr_find_cons in Found;destruct (Nat.eqb_spec induction id) as [<-|];[|discriminate].
    injection Found as <-;cbn [rr_binding_holds rr_element_index rr_index_eval].
    replace (columns*row+0*0+1*column+0) with index by lia.
    split;[exact (tc_fresh _ _ _ _ Fresh)|unfold rr_index_limit;lia]. }
  unfold store_region in Run;destruct (region_prefix_returned _ _ _ _ _ _ _ _ _ _ _ _ Run) as [f1 [last [m1 [CodeRun Store]]]].
  destruct (rr_code_run cfg context Context space root resolve read row 0 column Space _ rr_poison [] _ _ _ _ _ _ _ _ _ Decode
    (rr_root_keep _ _ _ Keep Root) Start (rr_views_keep _ _ _ _ _ _ _ _ Keep Views) CodeRun) as [-> [Kept [_ [_ Holds]]]].
  rewrite Subs in Holds;replace (1*row+0) with row in Holds by ring.
  destruct (rr_lookup_word_holds _ _ _ _ _ _ _ _ _ _ (rr_root_keep _ _ _ Kept (rr_root_keep _ _ _ Keep Root)) Holds Result) as [Stored _].
  destruct (rr_store_run _ _ _ _ _ _ _ _ _ _ _ _ _ Context (Kept _ _ (Keep _ _ View)) Element Offset Strides Stored
    (Kept _ _ (tc_fresh _ _ _ _ Fresh)) Store) as [allocation [Present ->]].
  exists allocation;split;[exact Present|reflexivity].
Qed.

(** ** Complete stages *)

(** The word of a pipeline buffer as loaded from the caller's memory. *)
Definition rr_pipeline_read cfg context (pipeline:list runtime_binding) entries buffer index := match argument_view pipeline buffer with
  | Some descriptor=>tc_load_word cfg context (listed_memory entries) descriptor index | None=>0 end.
Definition rr_argument_index (pipeline:list runtime_binding) argument : option Z := match argument with
  | PipelineIndex value=>Some value
  | PipelineArgument slot=>match nth_error pipeline slot with Some (ScalarBinding (Bits Index value))=>Some value | _=>None end end.

Lemma rr_bound_argument : forall arguments pipeline values position argument,bind_pipeline_arguments arguments pipeline=Some values->
  nth_error arguments position=Some argument->nth_error values position=match argument with
    | PipelineArgument slot=>nth_error pipeline slot | PipelineIndex value=>Some (ScalarBinding (Bits Index value)) end.
Proof.
  intros arguments;induction arguments as [|head rest IH];intros pipeline values position argument Bound At;[destruct position;discriminate|].
  cbn [bind_pipeline_arguments] in Bound.
  match type of Bound with match ?e with _=>_ end=_=>destruct e as [value|] eqn:Head;[|discriminate] end.
  destruct (bind_pipeline_arguments rest pipeline) as [following|] eqn:Rest;[|discriminate];injection Bound as <-.
  destruct position;[injection At as <-;cbn;symmetry;destruct head;exact Head|exact (IH _ _ _ _ Rest At)].
Qed.
Lemma rr_pipeline_reads : forall cfg context params arguments pipeline values entries,bind_pipeline_arguments arguments pipeline=Some values->
  rr_caller_reads cfg context params arguments values entries (rr_pipeline_read cfg context pipeline entries).
Proof.
  intros cfg context params arguments pipeline values entries Bound view position buffer words descriptor Position Resolved View index.
  unfold rr_resolve in Resolved;rewrite Position in Resolved;destruct (gfw_parameter_extent params position);[|discriminate].
  unfold wgn_pointer_arg in Resolved;destruct (nth_error arguments position) as [[slot|]|] eqn:At;try discriminate.
  injection Resolved as <- _;pose proof (rr_bound_argument _ _ _ _ _ Bound At) as Same;cbn in Same.
  unfold rr_pipeline_read,argument_view in *;rewrite <-Same;destruct (nth_error values position) as [[| | |]|];try discriminate;
    injection View as ->;reflexivity.
Qed.
Lemma rr_count_known : forall params arguments pipeline values root id argument n env,
  bind_pipeline_arguments arguments pipeline=Some values->parameter_environment params values env->rr_root_holds root env->
  rr_count root params arguments id=Some argument->rr_argument_index pipeline argument=Some n->env id=Some (ScalarBinding (Bits Index n)).
Proof.
  intros params arguments pipeline values root id argument n env Bound Parameters [Constants _] Count Value;unfold rr_count in Count.
  destruct (wf_parameter_position params id) as [position|] eqn:Position.
  - destruct (nth_error params position) as [[other ty]|] eqn:At;[|discriminate].
    destruct (wf_position_from_sound _ _ _ _ Position) as [_ [ty' Where]];rewrite Nat.sub_0_r,At in Where;injection Where as -> ->.
    destruct ty' as [[]| | |];try discriminate.
    destruct (Parameters _ _ _ At) as [binding [Same Known]];rewrite (rr_bound_argument _ _ _ _ _ Bound Count) in Same;rewrite Known.
    destruct argument as [slot|k];cbn in Value.
    + rewrite Same in Value;destruct binding as [[[] v|]| | |];try discriminate;injection Value as ->;reflexivity.
    + injection Value as <-;injection Same as <-;reflexivity.
  - destruct (ep_root_index_constant root id) as [k|] eqn:Constant;[|discriminate];injection Count as <-;cbn in Value;injection Value as <-.
    apply Constants;exact Constant.
Qed.

(** The active outputs of a stage that runs [count] outer iterations. *)
Definition rr_stage_words stage count := match rrp_kind (rrg_phase stage) with
  | RrFold _ _=>count*rrg_subs stage | RrMap=>count end.
(** The stage's final memory: the caller's memory with every active word of the
    output replaced by the phase value with the source's fold order. *)
Definition rr_stage_result cfg columns stage count read pipeline entries final := exists descriptor allocation,
  argument_view pipeline (rrp_output (rrg_phase stage))=Some descriptor /\
  listed_memory entries (view_allocation descriptor)=Some allocation /\
  byte_memory_equiv final (subgroup_output_memory (listed_memory entries) (view_allocation descriptor) allocation
    (warp_fold_reference_cells (rr_source_payload cfg columns (rrg_phase stage) read) (seq 0 (Z.to_nat (rr_stage_words stage count)))
      (allocation_cells allocation))).

Lemma rr_resolved_view : forall params arguments pipeline values view position output extent descriptor,
  bind_pipeline_arguments arguments pipeline=Some values->wf_parameter_position params view=Some position->
  rr_resolve params arguments view=Some (output,extent)->argument_view values position=Some descriptor->
  argument_view pipeline output=Some descriptor.
Proof.
  intros params arguments pipeline values view position output extent descriptor Bound Position Resolved View.
  unfold rr_resolve in Resolved;rewrite Position in Resolved;destruct (gfw_parameter_extent params position);[|discriminate].
  unfold wgn_pointer_arg in Resolved;destruct (nth_error arguments position) as [[slot|]|] eqn:At;try discriminate.
  injection Resolved as <- _;pose proof (rr_bound_argument _ _ _ _ _ Bound At) as Same;cbn in Same.
  unfold argument_view in *;rewrite <-Same;exact View.
Qed.

Section Stages.
Variable cfg:byte_memory_config.
Variable context:thread_execution_context.
Hypothesis Context:check_execution_context Index64 context=Returned tt.
Variables (params:list (nat*runtime_type)) (arguments:list source_pipeline_argument) (schema:input_contract_schema).
Variables (pipeline values:list runtime_binding) (entries:list allocation_entry).
Hypothesis Bound:bind_pipeline_arguments arguments pipeline=Some values.
Hypothesis Contract:input_contract_valid Index64 cfg (map snd params) schema values entries.
Let read := rr_pipeline_read cfg context pipeline entries.

Theorem rr_fold_kernel : forall columns body stage count env fuel returned final,
  rr_fold_source params arguments schema columns body stage->parameter_environment params values env->
  rr_argument_index pipeline (rrg_count stage)=Some count->0<=count->count*rrg_subs stage<=rrp_extent (rrg_phase stage)->
  eval_region_in_context fuel Index64 cfg context ReturnExit [] body env (listed_memory entries)=Returned (returned,final)->
  returned=[] /\ rr_stage_result cfg columns stage count read pipeline entries final.
Proof.
  intros columns body stage count env fuel returned final Source Parameters CountValue Count0 Fits Run.
  destruct Source as [syntax subs output extent outer carry initial total next renv rcode benv ccode op term operands seed
    term_env tcode post_env post terms result index root resolve space slots Body CountId SubsId Output Outer Arguments Initial Results Types
    Yields Constants Zero One C0 S0 Area Cells SubsSmall Pure Views RowCode ColumnCode Free Step Seed Seedb TermCode PostCode Terms Value Address Row].
  subst body;unfold wf_kernel in Run;cbn [rrg_count rrg_subs rrg_phase rrp_extent] in CountValue,Fits.
  destruct (successful_pure_prefix_entry _ _ _ _ _ _ _ _ _ _ _ _ Context (tc_root_constants_pure _ Constants) Run) as [remaining [rootenv [RootRun Tail]]].
  pose proof (rr_root_environment _ _ _ _ Context Constants RootRun) as Root.
  assert (Limit:0<=0<rr_index_limit /\ 0<=1<rr_index_limit) by (unfold rr_index_limit;lia).
  pose proof (rr_root_small_constant _ _ _ _ _ _ Context Constants RootRun Zero (proj1 Limit)) as RZero.
  pose proof (rr_root_small_constant _ _ _ _ _ _ Context Constants RootRun One (proj2 Limit)) as ROne.
  assert (RootParameters:parameter_environment params values rootenv)
    by (eapply parameter_environment_preserved;[intros id v Known;exact (tc_pure_keeps _ _ _ _ RootRun _ _ Known)|exact Parameters]).
  pose proof (rr_count_known _ _ _ _ _ _ _ _ _ Bound RootParameters Root Outer CountValue) as RRows.
  destruct (proj1 Root _ _ SubsId) as [RSubs _];destruct (rr_root_constant_binding _ _ _ Constants CountId) as [_ ColumnsLimit].
  unfold rr_words_limit in *.
  assert (Positive:0<extent).
  { unfold resolve,rr_resolve in Output;destruct (wf_parameter_position params (wf_view syntax));[|discriminate].
    unfold gfw_parameter_extent in Output;destruct (nth_error params n) as [[? [| | |[] ty]]|];try discriminate.
    destruct (constraint_extents ty) as [|[e|] [|]];try discriminate;destruct (Z.ltb_spec 0 e);[|discriminate].
    destruct (wgn_pointer_arg arguments n);[|discriminate];injection Output as _ <-;rewrite normalized_natural_integer_correct;lia. }
  assert (CountSmall:0<=count<scalar_half Index64 Index) by (change (scalar_half Index64 Index) with 9223372036854775808;nia).
  assert (SubsHalf:0<=subs<scalar_half Index64 Index) by (change (scalar_half Index64 Index) with 9223372036854775808;lia).
  destruct (wf_kernel_tail_events syntax cfg context rootenv remaining (listed_memory entries) returned final count subs Context
    Pure RZero ROne RRows CountSmall RSubs SubsHalf Tail) as [Returned [events [Chain [Captures Coordinates]]]].
  pose proof (wf_event_bounds _ _ _ Count0 (ltac:(lia):0<=subs) Coordinates) as Bounds.
  pose proof (wf_coordinates_complete _ _ _ Count0 (ltac:(lia):0<=subs) Coordinates) as Coverage.
  destruct (rr_output_view cfg params schema values entries _ _ Contract Views rootenv RootParameters)
    as [position [descriptor [Position [OutputView [View [Element [Offset Strides]]]]]]].
  destruct (caller_argument_view_valid _ _ _ _ _ _ _ _ Contract OutputView) as [Global [Admission [allocation [Present Live]]]].
  split;[exact Returned|].
  assert (SeedWord:rr_word seed=FloatingBinding (FloatBits Binary32 seed)).
  { unfold rr_word,warp_fold_decode;destruct op;cbn [rr_seedb] in Seedb;
      [apply Z.eqb_eq in Seedb;subst;reflexivity|apply Z.eqb_eq in Seedb;subst;reflexivity|].
    repeat rewrite andb_true_iff in Seedb;destruct Seedb as [[Low _] _];rewrite Low;reflexivity. }
  set (stage:={|rrg_phase:=_;rrg_count:=_;rrg_subs:=_|}).
  exists descriptor,allocation;split;[exact (rr_resolved_view _ _ _ _ _ _ _ _ _ Bound Position Output OutputView)|split;[exact Present|]].
  assert (EventWrites:forall memory seen last,wf_chain syntax cfg context memory seen last->Forall (wf_event_capture syntax context rootenv) seen->
    Forall (fun event=>0<=wf_event_row event<count /\ 0<=wf_event_column event<subs) seen->
    subgroup_unchanged_inputs (view_allocation descriptor) memory (listed_memory entries)->
    Forall (wf_event_write (view_allocation descriptor) subs (rr_source_payload cfg columns (rrg_phase stage) read)) seen).
  { intros memory seen last Seen;induction Seen as [memory|event following last Execute Seen IH];intros Captured Bounded Frame;[constructor|].
    inversion Captured as [|? ? Capture MoreCaptured];subst;inversion Bounded as [|? ? [RowBound ColumnBound] MoreBounded];subst.
    unfold wf_event_capture,wf_column_capture in Capture.
    destruct (bind_fresh rootenv (wf_row syntax) _) as [entered| | | |] eqn:Entered;cbn [bind_execution] in Capture;try discriminate.
    destruct (eval_pure_prefix Index64 context (wf_row_prefix syntax) entered) as [rowenv| | | |] eqn:RowRun;cbn [bind_execution] in Capture;try discriminate.
    assert (GroupBound:wf_event_row event<(extent-1)/subs+1)
      by (assert (wf_event_row event<=(extent-1)/subs) by (apply Z.div_le_lower_bound;nia);lia).
    change (scalar_half Index64 Index) with 9223372036854775808 in *.
    destruct (rr_fold_event cfg context Context syntax resolve read columns subs space (rrg_phase stage) carry initial total next renv benv term_env post_env
      rcode ccode op seed term operands index eq_refl eq_refl eq_refl CountId Arguments Initial Results Types Yields C0 (proj2 ColumnsLimit)
      RowCode ColumnCode Free Step Seed SeedWord TermCode PostCode Terms Value Address Row rootenv entered rowenv (wf_event_env event) (wf_event_fuel event)
      (wf_event_before event) [] (wf_event_after event) (wf_event_row event) (wf_event_column event) descriptor
      ltac:(unfold rr_in_space;cbn;lia) Root RZero ROne Entered ltac:(unfold rr_index_limit;lia) ltac:(unfold rr_index_limit;lia) Pure RowRun Capture
      (rr_views_ready cfg context params arguments schema values entries _ _ Contract Views read (rr_pipeline_reads _ _ _ _ _ _ _ Bound)
        rootenv _ position descriptor _ RootParameters Position OutputView Frame (fun view Member=>Member))
      View Element Offset Strides Execute) as [stored [Before After]].
    constructor.
    - exists stored;split;[exact Before|rewrite After;unfold wf_event_output].
      replace (wf_event_row event*subs+wf_event_column event) with (subs*wf_event_row event+wf_event_column event) by ring.
      rewrite Z2Nat.id by nia;unfold rr_source_payload,rr_source_word;cbn [rr_phase_word stage rrg_phase rrp_kind rr_phase_value].
      rewrite Z2Nat.id by nia;reflexivity.
    - apply IH;[exact MoreCaptured|exact MoreBounded|].
      intros id Different;rewrite After;unfold subgroup_output_memory;rewrite replace_allocation_other by exact Different;apply Frame;exact Different. }
  pose proof (EventWrites _ _ _ Chain Captures Bounds ltac:(intros id _;reflexivity)) as Writes.
  eapply wf_source_complete_bytes;[exact Chain|exact Writes|exact Present| |intros;apply encode_integer_length].
  cbn [stage rr_stage_words rrg_phase rrp_kind rrg_subs];rewrite Coverage,Z2Nat.inj_mul by lia;apply Permutation_refl.
Qed.

Theorem rr_map_kernel : forall columns body stage count env fuel returned final,
  rr_map_source params arguments schema columns body stage->parameter_environment params values env->
  rr_argument_index pipeline (rrg_count stage)=Some count->0<=count<=rrp_extent (rrg_phase stage)->
  eval_region_in_context fuel Index64 cfg context ReturnExit [] body env (listed_memory entries)=Returned (returned,final)->
  returned=[] /\ rr_stage_result cfg columns stage count read pipeline entries final.
Proof.
  intros columns body stage count env fuel returned final Source Parameters CountValue Fits Run.
  destruct Source as [loop output extent upper benv code result root resolve space Body Output Upper Constants Zero One C0 Whole Small Views Decode Result].
  subst body;unfold flat_region in Run;cbn [rrg_count rrg_subs rrg_phase rrp_extent] in CountValue,Fits;unfold rr_words_limit in Small.
  destruct (successful_pure_prefix_entry _ _ _ _ _ _ _ _ _ _ _ _ Context (tc_root_constants_pure _ Constants) Run) as [remaining [rootenv [RootRun Tail]]].
  pose proof (rr_root_environment _ _ _ _ Context Constants RootRun) as Root.
  assert (Limit:0<=0<rr_index_limit /\ 0<=1<rr_index_limit) by (unfold rr_index_limit;lia).
  pose proof (rr_root_small_constant _ _ _ _ _ _ Context Constants RootRun Zero (proj1 Limit)) as RZero.
  pose proof (rr_root_small_constant _ _ _ _ _ _ Context Constants RootRun One (proj2 Limit)) as ROne.
  assert (RootParameters:parameter_environment params values rootenv)
    by (eapply parameter_environment_preserved;[intros id v Known;exact (tc_pure_keeps _ _ _ _ RootRun _ _ Known)|exact Parameters]).
  pose proof (rr_count_known _ _ _ _ _ _ _ _ _ Bound RootParameters Root Upper CountValue) as RUpper.
  assert (CountSmall:0<=count<scalar_half Index64 Index) by (change (scalar_half Index64 Index) with 9223372036854775808;lia).
  destruct (subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ Tail) as [body_fuel [after [state [_ [Loop End]]]]].
  destruct (subgroup_source_empty_end _ _ _ _ _ _ _ _ _ End) as [Returned ->].
  pose proof (subgroup_source_bounds_known _ _ _ _ _ RZero RUpper ROne CountSmall) as LoopBounds.
  destruct (subgroup_source_unit_for_run Index64 cfg context body_fuel rootenv (listed_memory entries) _ _ _ _ [] [] [] [] [] _ 0 count after state
    LoopBounds eq_refl Loop) as [out [Runtime _]].
  destruct (collect_empty_source_loop_complete _ _ _ _ _ _ _ _ Runtime) as [_ [visited Collected]].
  destruct (collect_empty_source_loop_sound _ _ _ _ _ _ _ _ Collected) as [_ [Trace _]].
  destruct (rr_output_view cfg params schema values entries _ _ Contract Views rootenv RootParameters)
    as [position [descriptor [Position [OutputView [View [Element [Offset Strides]]]]]]].
  destruct (caller_argument_view_valid _ _ _ _ _ _ _ _ Contract OutputView) as [Global [Admission [allocation [Present Live]]]].
  split;[exact Returned|].
  set (stage:={|rrg_phase:=_;rrg_count:=_;rrg_subs:=_|}).
  exists descriptor,allocation;split;[exact (rr_resolved_view _ _ _ _ _ _ _ _ _ Bound Position Output OutputView)|split;[exact Present|]].
  apply (rr_writes_bytes _ _ _ (seq 0 (Z.to_nat count))) with (allocation:=allocation);
    [|exact Present|apply Permutation_refl|intros;apply encode_integer_length].
  assert (Steps:forall lower limit memory seen last,empty_source_loop_trace Index64
      (empty_source_region_body body_fuel Index64 cfg context rootenv (sl_induction loop)
        (store_region (sl_view loop) (sl_value loop) (sl_induction loop) (sl_body loop))) lower limit memory seen last->
    0<=lower->limit<=extent->subgroup_unchanged_inputs (view_allocation descriptor) memory (listed_memory entries)->
    rr_writes (view_allocation descriptor) (rr_source_payload cfg columns (rrg_phase stage) read) memory
      (seq (Z.to_nat lower) (Z.to_nat (limit-lower))) last).
  { intros lower limit memory seen last Steps;induction Steps as [lower limit memory Done|lower limit memory next following last Active Range Iteration Steps IH];
      intros Low High Frame.
    - replace (Z.to_nat (limit-lower)) with 0%nat by lia;constructor.
    - unfold empty_source_region_body in Iteration.
      destruct (bind_runtime_values rootenv [sl_induction loop] _) as [local|r| |r|r] eqn:Bind;cbn [bind_execution] in Iteration;try discriminate.
      assert (Groups:extent/columns*columns=extent) by (pose proof (Z.div_mod extent columns ltac:(lia));lia).
      destruct (rr_map_event cfg context space root resolve read columns (rrg_phase stage) (sl_view loop) (sl_value loop) (sl_induction loop)
        (sl_body loop) benv rootenv local body_fuel memory [] next lower descriptor Context eq_refl eq_refl C0
        ltac:(unfold rr_words_limit;lia) ltac:(cbn [space rrs_groups];rewrite Groups;lia) Decode Result Root Bind
        (rr_views_ready cfg context params arguments schema values entries _ _ Contract Views read (rr_pipeline_reads _ _ _ _ _ _ _ Bound)
          rootenv _ position descriptor _ RootParameters Position OutputView Frame (fun view Member=>Member))
        View Element Offset Strides Iteration) as [stored [Before ->]].
      replace (Z.to_nat (limit-lower)) with (S (Z.to_nat (limit-(lower+1)))) by lia;cbn [seq].
      apply RrWrite with (allocation:=stored);[exact Before|].
      replace (S (Z.to_nat lower)) with (Z.to_nat (lower+1)) by lia.
      unfold rr_source_payload,rr_source_word in *;rewrite !Z2Nat.id by lia.
      apply IH;[lia|exact High|].
      intros id Different;unfold subgroup_output_memory;rewrite replace_allocation_other by exact Different;apply Frame;exact Different. }
  pose proof (Steps _ _ _ _ _ Trace (Z.le_refl 0) (proj2 Fits) ltac:(intros id _;reflexivity)) as Writes.
  rewrite Z.sub_0_r in Writes;exact Writes.
Qed.
End Stages.

(** An accepted stage runs on every admitted caller and stores, at every active
    output word, the decoded phase's value with the fold in source order. It
    changes nothing else. *)
Theorem rr_stage_execution : forall target columns stage decoded pipeline values entries count,
  rr_decode_stage target columns stage=Some decoded->
  bind_pipeline_arguments (pipeline_arguments _ stage) pipeline=Some values->
  source_api_input_check target (pipeline_session _ stage)
    (initial_source_stage _ _ _ _ (session_admission _ (pipeline_session _ stage))) values entries=true->
  rr_argument_index pipeline (rrg_count decoded)=Some count->0<=count->rr_stage_words decoded count<=rrp_extent (rrg_phase decoded)->
  exists final,source_api_execute target (pipeline_session _ stage)
      (initial_source_stage _ _ _ _ (session_admission _ (pipeline_session _ stage))) values entries=Returned ([],final) /\
    rr_stage_result (source_contract_memory target) columns decoded count
      (rr_pipeline_read (source_contract_memory target) (source_subgroup_context target) pipeline entries) pipeline entries final.
Proof.
  intros target columns stage decoded pipeline values entries count Decoded Bound Input Count Count0 Fits.
  set (session:=pipeline_session _ stage) in *;unfold rr_decode_stage in Decoded;fold session in Decoded.
  set (original:=source_api_native_origin target session) in *.
  destruct (subgroup_origin_index original) eqn:Index;[discriminate|].
  change (source_contract_index target=Index64) in Index.
  destruct (source_api_checked_input_contract _ _ _ _ _ Input) as [Contract Globals].
  change (input_contract_valid (source_contract_index target) (source_contract_memory target)
    (map snd (subgroup_origin_parameters original)) (session_schema _ session) values entries) in Contract.
  rewrite Index in Contract.
  destruct (source_api_execute_total _ _ _ _ _ Input) as [final Execute];exists final;split;[exact Execute|].
  pose proof Execute as Run;unfold source_api_execute in Run;rewrite Input in Run.
  unfold source_api_run in Run;cbn [initial_source_stage stage_checked] in Run.
  destruct (attach_arguments _ values) as [arguments| | | |] eqn:Attached;try discriminate.
  change (attach_arguments (subgroup_origin_parameters original) values=Returned arguments) in Attached.
  destruct (serial_kernel_check_sound _ _ (serial_source_checked _ _ _ _ (session_admission _ session)))
    as [Attributions [Unique [Integers [Identity [Ids [Types [Program [FunctionCheck [Launch Rest]]]]]]]]].
  assert (Parameters:parameter_environment (subgroup_origin_parameters original) values (argument_environment arguments))
    by (eapply attached_parameter_environment;[exact Unique|exact Attached]).
  assert (Context:check_execution_context Index64 (source_subgroup_context target)=Returned tt)
    by (rewrite <-Index;apply serial_execution_context_checked;exact Launch).
  change (eval_region_in_context
    (source_execution_fuel _ _ _ _ _ (plan_execution _ _ _ _ (serial_source_plan _ _ _ _ (session_admission _ session))))
    (source_contract_index target) (source_contract_memory target) (source_subgroup_context target) ReturnExit []
    (subgroup_origin_body original) (argument_environment arguments) (listed_memory entries)=Returned ([],final)) in Run.
  remember (source_execution_fuel _ _ _ _ _ (plan_execution _ _ _ _ (serial_source_plan _ _ _ _ (session_admission _ session)))) as budget eqn:Budget in Run.
  rewrite Index in Run.
  destruct (rr_fold_stage target stage columns) as [fold|] eqn:Fold.
  - injection Decoded as <-;pose proof (rr_fold_stage_source _ _ _ _ Fold) as Source;cbv zeta in Source;fold session original in Source.
    unfold rr_stage_words in Fits.
    assert (Kind:exists op seed,rrp_kind (rrg_phase fold)=RrFold op seed) by (destruct Source;eexists;eexists;reflexivity).
    destruct Kind as [op [seed Kind]];rewrite Kind in Fits.
    exact (proj2 (rr_fold_kernel _ _ Context _ _ _ _ _ _ Bound Contract _ _ _ _ _ _ _ _ Source Parameters Count Count0 Fits Run)).
  - pose proof (rr_map_stage_source _ _ _ _ Decoded) as Source;cbv zeta in Source;fold session original in Source.
    unfold rr_stage_words in Fits.
    assert (Kind:rrp_kind (rrg_phase decoded)=RrMap) by (destruct Source;reflexivity);rewrite Kind in Fits.
    exact (proj2 (rr_map_kernel _ _ Context _ _ _ _ _ _ Bound Contract _ _ _ _ _ _ _ _ Source Parameters Count (conj Count0 Fits) Run)).
Qed.
