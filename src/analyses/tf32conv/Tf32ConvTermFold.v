(** Value and frame of the bias-free convolution term loop, independent of its continuation. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeTypes RuntimeStructured
 StructuredIR FloatingBits FloatingCompute FloatingValue FloatingOps RuntimeMemory.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding LaunchContext Memref.
From Kcert.Spec.target Require Import Tf32Numerics.
From Kcert.Spec.machine Require Import Tf32MmaContraction Tf32ConvContraction.
From Kcert.Analyses.integer Require Import SubgroupSourceExecution I32SubgroupMemory I32SubgroupEpilogue.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax WarpFoldFoldRun.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate Tf32SourceSteps Tf32SourceFold Tf32SourceIteration Tf32SourceEvent.
From Kcert.Analyses.tf32conv Require Import Tf32ConvTemplate Tf32ConvFacts Tf32ConvIteration Tf32ConvShape Tf32ConvWindow
 Tf32ConvBody Tf32ConvEvent.
From Kcert.Analyses.epilogue Require Import ScalarEpilogue ScalarEpilogueWord ScalarEpilogueSource.
Import ListNotations.
Open Scope Z_scope.

Section TermLoop.
Variable syntax:warp_fold_syntax.
Variable ids:tg_ids.
Variable s:tg_shape.
Variable cfg:byte_memory_config.
Variable context:thread_execution_context.
Hypothesis FP:tg_source_facts syntax ids s.
Hypothesis Context:check_execution_context Index64 context=Returned tt.
Let terms:=Z.of_nat (tg_terms s).
Let lout:=Z.of_nat (tg_out_plane s).

Lemma tg_term_loop : forall parent fuel memory local state base wbase j xview wview,
  (forall id v,tc_constant_is (wf_root syntax) id Index v=true -> 0<=v<9223372036854775808 ->
    parent id=Some (ScalarBinding (Bits Index v))) ->
  tc_word_constants (tgi_base ids) parent ->
  parent (wf_zero syntax)=Some (ScalarBinding (Bits Index 0)) -> parent (wf_one syntax)=Some (ScalarBinding (Bits Index 1)) ->
  parent (tid_terms (tgi_base ids))=Some (ScalarBinding (Bits Index terms)) ->
  parent (tid_base (tgi_base ids))=Some (ScalarBinding (Bits Index base)) ->
  parent (tid_wbase (tgi_base ids))=Some (ScalarBinding (Bits Index wbase)) ->
  parent (wf_column syntax)=Some (ScalarBinding (Bits Index j)) ->
  (forall init,wf_initial syntax=[init] -> parent init=Some (FloatingBinding (FloatBits Binary32 0))) ->
  parent (tid_input (tgi_base ids))=Some (FloatingMemrefBinding Binary32 xview) ->
  parent (tid_weight (tgi_base ids))=Some (FloatingMemrefBinding Binary32 wview) ->
  0<=base -> 0<=wbase -> 0<=j<lout ->
  base+Z.of_nat (tg_in_channels s*tg_plane s)<scalar_half Index64 Index ->
  wbase+Z.of_nat (tg_out_channels s*tg_terms s)<scalar_half Index64 Index ->
  4*Z.of_nat (tg_plane s)<scalar_half Index64 Index -> lout<scalar_half Index64 Index ->
  eval_instruction_in_context Index64 cfg context fuel (eval_region_in_context fuel Index64 cfg context)
    (wf_fold_instruction syntax) parent memory=Returned (local,state) ->
  tc_keeps parent local /\ parent (nth 0 (wf_results syntax) 0%nat)=None /\
  local (nth 0 (wf_results syntax) 0%nat)=Some (tc_word_binding (tg_event_chain ids s cfg context memory xview wview base wbase j)) /\
  state=memory.
Proof.
  intros parent fuel memory local state base wbase j xview wview Constant Constants Hzero Hone Hterms
    Hbase Hwbase Hj Hinit Hx Hw B0 W0 J0 AddressBound WeightBound PlaneBound LoutBound Fold.
  pose proof (tg_shape_validb_facts _ (tgf_shape _ _ _ FP)) as Shape.
  pose proof (tg_terms_positive s Shape) as Terms0.
  assert (T0:0<=terms) by (unfold terms;lia).
  assert (Count:wf_count syntax=tid_terms (tgi_base ids)) by exact (tgf_count _ _ _ FP).
  assert (Arguments:wf_arguments syntax=[nth 0 (wf_arguments syntax) 0%nat]) by exact (tgf_arguments _ _ _ FP).
  assert (Results:wf_results syntax=[(nth 0 (wf_results syntax) 0%nat)]) by exact (tgf_results _ _ _ FP).
  destruct (tgf_initial _ _ _ FP) as [init [Init _]];change (wf_initial syntax=[init]) in Init.
  change (scalar_half Index64 Index) with 9223372036854775808 in *.
  unfold wf_fold_instruction in Fold;rewrite Count in Fold.
  assert (TermsRange:0<=terms<scalar_half Index64 Index) by (change (scalar_half Index64 Index) with 9223372036854775808;
    unfold terms;pose proof (tgs_terms _ Shape) as Bound;unfold tg_term_limit in Bound;lia).
  destruct (warp_fold_unit_loop _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ terms _ _ Hzero Hterms Hone TermsRange Fold)
    as [values [out [Initial [Typed [Loop Bound]]]]];clear Fold.
  rewrite Init in Initial;cbn [lookup_bindings] in Initial;rewrite (Hinit init Init) in Initial;cbn [bind_execution] in Initial.
  injection Initial as <-.
  rewrite Arguments in Loop.
  set (acc_id:=nth 0 (wf_arguments syntax) 0%nat) in Loop.
  match type of Loop with run_runtime_for _ _ _ ?body _ _ _ _ _=Returned _=>
    assert (BodyHyp:forall index acc returned next,0<=index<terms -> floating_raw_valid Binary32 acc ->
      body index [tc_word_binding acc] memory=Returned (returned,next) ->
      returned=[tc_word_binding (tg_event_step ids s cfg context memory xview wview base wbase j index acc)] /\
      next=memory) end.
  { intros index acc returned next IndexRange Valid Body.
    destruct (bind_runtime_values parent [wf_induction syntax;acc_id] [ScalarBinding (make_bits Index64 Index index);
      tc_word_binding acc]) as [env|r| |r|r] eqn:Bind;cbn [bind_execution] in Body;try discriminate.
    destruct (tc_bind_two _ _ _ _ _ _ Bind) as [Ht [Hacc Keep]].
    rewrite tc_index_value in Ht by (change (scalar_half Index64 Index) with 9223372036854775808 in *;lia).
    destruct (tg_iteration cfg context Context syntax ids s _ env memory _ returned next index acc base wbase j xview wview FP
      (fun id v C V=>Keep _ _ (Constant id v C V)) (tc_word_constants_keep _ _ _ Constants Keep) Ht Hacc Valid
      (Keep _ _ Hbase) (Keep _ _ Hwbase) (Keep _ _ Hj) (Keep _ _ Hx) (Keep _ _ Hw)
      ltac:(unfold terms in IndexRange;lia) ltac:(unfold lout in J0;lia) B0 W0 AddressBound WeightBound
      PlaneBound ltac:(unfold lout in LoutBound;lia) Body) as [Returned Same].
    split;[rewrite Returned;reflexivity|exact Same]. }
  assert (SeedValid:floating_raw_valid Binary32 0) by (unfold floating_raw_valid;cbn;lia).
  assert (StepValid:forall index acc,floating_raw_valid Binary32 acc ->
    floating_raw_valid Binary32 (tg_event_step ids s cfg context memory xview wview base wbase j index acc)).
  { intros index acc V;unfold tg_event_step;destruct (tg_zinside _ _ _ _);[apply tg_fp32_fma_word_valid|exact V]. }
  destruct (tc_unit_fold (floating_raw_valid Binary32) _ _ _ _ terms
    (tg_event_step ids s cfg context memory xview wview base wbase j)
    memory 0 0 out state StepValid BodyHyp SeedValid Loop) as [Out State].
  subst state;rewrite Z.sub_0_r in Out.
  rewrite Results in Bound;subst out.
  cbn [bind_runtime_values] in Bound.
  destruct (bind_fresh parent ((nth 0 (wf_results syntax) 0%nat)) _) as [bound|r| |r|r] eqn:BindDot;cbn [bind_execution] in Bound;try discriminate.
  injection Bound as <-.
  split; [exact (tc_keeps_fresh _ _ _ _ BindDot)|split; [exact (ep_bind_fresh_unbound _ _ _ _ BindDot)|]].
  split; [exact (tc_fresh _ _ _ _ BindDot)|reflexivity].
Qed.
End TermLoop.
