(** One output event of the strict grouped phase-convolution source (#453): the column region
    computes the declared sequential FP32 chain of the present terms and stores it at [obase + j]. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeTypes RuntimeStructured
 StructuredIR FloatingBits FloatingCompute FloatingValue FloatingOps RuntimeMemory.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding LaunchContext Memref.
From Kcert.Spec.machine Require Import Tf32MmaContraction Tf32ConvContraction Tf32PhaseConvContraction OrderedPhaseConv.
From Kcert.Analyses.integer Require Import SubgroupSourceExecution I32SubgroupMemory I32SubgroupEpilogue.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax WarpFoldFoldRun.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate Tf32SourceSteps Tf32SourceFold Tf32SourceIteration Tf32SourceEvent.
From Kcert.Analyses.tf32conv Require Import Tf32ConvTemplate Tf32ConvEvent.
From Kcert.Analyses.tf32phase Require Import Tf32PhaseTemplate Tf32PhaseWindow Tf32PhaseBody.
From Kcert.Analyses.ordered_phase Require Import OrderedPhaseShape OrderedPhaseTemplate OrderedPhaseFacts OrderedPhaseBody.
Import ListNotations.
Open Scope Z_scope.

Section Event.
Variable syntax:warp_fold_syntax.
Variable ids:xq_ids.
Variable s:xq_shape.
Variable cfg:byte_memory_config.
Variable context:thread_execution_context.
Hypothesis Facts:xq_source_facts syntax ids s.
Hypothesis Small:tq_axes_small (xq_group s).
Hypothesis Square:Z.of_nat (tq_out_channels (xq_group s)*tq_terms (xq_group s))*Z.of_nat (tq_terms (xq_group s))<9223372036854775808.
Hypothesis Context:check_execution_context Index64 context=Returned tt.

Definition xq_event_step memory xview wview base wbase j t acc :=
  if tq_zinside syntax (xqi_tq ids) (xq_group s) j t then
    fp32_fma_word (tc_load_word cfg context memory wview (wbase+tq_zweight (xq_group s) t))
      (tc_load_word cfg context memory xview (base+tq_zlocal syntax (xqi_tq ids) (xq_group s) j t)) acc
  else acc.
Definition xq_event_word memory xview wview base wbase j :=
  tc_zfold (xq_event_step memory xview wview base wbase j) 0 (Z.to_nat (Z.of_nat (tq_terms (xq_group s)))) 0.

Theorem xq_event_store : forall parent fuel memory after base wbase obase j xview wview oview,
  (forall id v,tc_constant_is (wf_root syntax) id Index v=true -> 0<=v<9223372036854775808 -> parent id=Some (ScalarBinding (Bits Index v))) ->
  parent (wf_zero syntax)=Some (ScalarBinding (Bits Index 0)) -> parent (wf_one syntax)=Some (ScalarBinding (Bits Index 1)) ->
  parent (tid_terms (tqi_base (xqi_tq ids)))=Some (ScalarBinding (Bits Index (Z.of_nat (tq_terms (xq_group s))))) ->
  parent (tid_base (tqi_base (xqi_tq ids)))=Some (ScalarBinding (Bits Index base)) ->
  parent (tid_wbase (tqi_base (xqi_tq ids)))=Some (ScalarBinding (Bits Index wbase)) ->
  parent (tid_obase (tqi_base (xqi_tq ids)))=Some (ScalarBinding (Bits Index obase)) ->
  parent (wf_column syntax)=Some (ScalarBinding (Bits Index j)) ->
  (forall init,wf_initial syntax=[init] -> parent init=Some (FloatingBinding (FloatBits Binary32 0))) ->
  parent (tid_input (tqi_base (xqi_tq ids)))=Some (FloatingMemrefBinding Binary32 xview) ->
  parent (tid_weight (tqi_base (xqi_tq ids)))=Some (FloatingMemrefBinding Binary32 wview) ->
  parent (wf_view syntax)=Some (FloatingMemrefBinding Binary32 oview) ->
  view_element oview=Store32 -> view_offset oview=0 -> view_strides oview=[1] ->
  0<=base -> 0<=wbase -> 0<=obase -> 0<=j<Z.of_nat (tq_out_plane (xq_group s)) ->
  base+Z.of_nat (tq_in_channels (xq_group s)*tq_plane (xq_group s))<scalar_half Index64 Index ->
  wbase+Z.of_nat (tq_out_channels (xq_group s)*tq_terms (xq_group s))<scalar_half Index64 Index ->
  obase+j<scalar_half Index64 Index -> 4*Z.of_nat (tq_plane (xq_group s))<scalar_half Index64 Index ->
  Z.of_nat (tq_out_plane (xq_group s))<scalar_half Index64 Index ->
  eval_region_in_context fuel Index64 cfg context YieldExit [] (wf_column_region syntax) parent memory=Returned ([],after) ->
  exists allocation,memory (view_allocation oview)=Some allocation /\
  after=subgroup_output_memory memory (view_allocation oview) allocation
    (write_bytes (allocation_cells allocation) (4*(obase+j))
      (encode_integer (config_byte_order cfg) Store32 (xq_event_word memory xview wview base wbase j))).
Proof.
  intros parent fuel memory after base wbase obase j xview wview oview Constant Hzero Hone Hterms
    Hbase Hwbase Hobase Hj Hinit Hx Hw Hout Element Offset Strides B0 W0 O0 J0 AddressBound WeightBound OutputBound PlaneBound
    LoutBound Run.
  pose proof (xq_shape_validb_facts _ (xqf_shape _ _ _ Facts)) as Shape.
  pose proof (xq_terms_positive s Shape) as Terms0.
  set (terms:=Z.of_nat (tq_terms (xq_group s))) in *.
  assert (T0:0<=terms) by (unfold terms;lia).
  change (scalar_half Index64 Index) with 9223372036854775808 in *.
  unfold wf_column_region in Run;rewrite (xqf_column _ _ _ Facts) in Run;cbn [fold_right] in Run.
  destruct (subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ Run) as [f1 [local [state [_ [Fold After]]]]];clear Run.
  unfold wf_fold_instruction in Fold;rewrite (xqf_count _ _ _ Facts) in Fold.
  assert (TermsRange:0<=terms<scalar_half Index64 Index).
  { change (scalar_half Index64 Index) with 9223372036854775808.
    pose proof (xqs_ocg _ Shape);unfold xq_ocg in *;rewrite Nat2Z.inj_mul in Square.
    assert (terms<=Z.of_nat (tq_out_channels (xq_group s))*terms*terms);[|lia].
    assert (1<=terms) by (unfold terms;lia).
    assert (1<=Z.of_nat (tq_out_channels (xq_group s))) by lia.
    nia. }
  destruct (warp_fold_unit_loop _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ terms _ _ Hzero Hterms Hone TermsRange Fold)
    as [values [out [Initial [Typed [Loop Results]]]]];clear Fold.
  destruct (xqf_initial _ _ _ Facts) as [init [Init _]].
  rewrite Init in Initial;cbn [lookup_bindings] in Initial;rewrite (Hinit init Init) in Initial;cbn [bind_execution] in Initial.
  injection Initial as <-.
  rewrite (xqf_arguments _ _ _ Facts) in Loop.
  set (acc_id:=nth 0 (wf_arguments syntax) 0%nat) in Loop.
  match type of Loop with run_runtime_for _ _ _ ?body _ _ _ _ _=Returned _=>
    assert (BodyHyp:forall index acc returned next,0<=index<terms -> floating_raw_valid Binary32 acc ->
      body index [tc_word_binding acc] memory=Returned (returned,next) ->
      returned=[tc_word_binding (xq_event_step memory xview wview base wbase j index acc)] /\ next=memory) end.
  { intros index acc returned next IndexRange Valid Body.
    destruct (bind_runtime_values parent [wf_induction syntax;acc_id] [ScalarBinding (make_bits Index64 Index index);
      tc_word_binding acc]) as [env|r| |r|r] eqn:Bind;cbn [bind_execution] in Body;try discriminate.
    destruct (tc_bind_two _ _ _ _ _ _ Bind) as [Ht [Hacc Keep]].
    rewrite tc_index_value in Ht by (change (scalar_half Index64 Index) with 9223372036854775808 in *;lia).
    destruct (xq_iteration cfg context Context syntax (xqi_tq ids) (xq_group s) _ env memory _ returned next index acc base wbase j
      xview wview (xq_body_facts_of _ _ _ Facts) Small Square
      (fun id v C V=>Keep _ _ (Constant id v C V)) Ht Hacc Valid
      (Keep _ _ Hbase) (Keep _ _ Hwbase) (Keep _ _ Hj) (Keep _ _ Hx) (Keep _ _ Hw)
      ltac:(unfold terms in IndexRange;lia) J0 B0 W0 AddressBound WeightBound
      PlaneBound LoutBound Body) as [Returned Same].
    split;[rewrite Returned;reflexivity|exact Same]. }
  assert (SeedValid:floating_raw_valid Binary32 0) by (unfold floating_raw_valid;cbn;lia).
  assert (StepValid:forall index acc,floating_raw_valid Binary32 acc ->
    floating_raw_valid Binary32 (xq_event_step memory xview wview base wbase j index acc)).
  { intros index acc V;unfold xq_event_step;destruct (tq_zinside _ _ _ _ _);[apply tg_fp32_fma_word_valid|exact V]. }
  destruct (tc_unit_fold (floating_raw_valid Binary32) _ _ _ _ terms (xq_event_step memory xview wview base wbase j)
    memory 0 0 out state StepValid BodyHyp SeedValid Loop) as [Out State].
  subst state;rewrite Z.sub_0_r in Out.
  pose proof (xqf_results _ _ _ Facts) as ResultsEq;rewrite ResultsEq in Results;subst out.
  cbn [bind_runtime_values] in Results.
  destruct (bind_fresh parent (nth 0 (wf_results syntax) 0%nat) _) as [bound|r| |r|r] eqn:BindSum;cbn [bind_execution] in Results;
    try discriminate.
  injection Results as <-.
  pose proof (tc_fresh _ _ _ _ BindSum) as Hsum;pose proof (tc_keeps_fresh _ _ _ _ BindSum) as K1.
  fold (xq_event_word memory xview wview base wbase j) in Hsum.
  unfold wf_after_fold in After.
  pose proof (xqf_tail _ _ _ Facts) as Tail;unfold tq_tail_template in Tail.
  pose proof (xqf_value _ _ _ Facts) as Value.
  rewrite <-Value in Hsum.
  destruct (wf_tail syntax) as [|tail0 [|]];cbn [map] in Tail;try discriminate.
  injection Tail as Tail0.
  destruct (tc_erase_scalar_inv _ _ _ _ Tail0) as [o [-> [O Rs]]];cbn in O,Rs.
  cbn [fold_right] in After.
  destruct (subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ After) as [f2 [e3 [m3 [_ [I Store]]]]];clear After.
  destruct (tc_scalar_instruction _ _ _ _ _ _ _ _ _ _ _ Context I) as [vs [v [L [V [B ->]]]]];clear I.
  cbn [lookup_scalars] in L;rewrite (K1 _ _ Hobase),(K1 _ _ Hj) in L;cbn [bind_execution] in L;injection L as <-.
  apply (tc_eval_binary _ _ Add) in V;[|exact O|cbn;tauto].
  rewrite Rs,tc_index_value in V by (cbn [tc_binary_value];change (scalar_half Index64 Index) with 9223372036854775808;lia).
  cbn [tc_binary_value] in V;subst v.
  pose proof (tc_fresh _ _ _ _ B) as Hidx;pose proof (tc_keeps_fresh _ _ _ _ B) as K3;clear B.
  destruct (subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ Store) as [f4 [e4 [m4 [_ [I End]]]]];clear Store.
  destruct (subgroup_source_empty_end _ _ _ _ _ _ _ _ _ End) as [_ ->];clear End.
  unfold wf_store,eval_instruction_in_context in I;rewrite Context in I;cbn [bind_execution] in I.
  unfold lookup_runtime_view in I;rewrite (K3 _ _ (K1 _ _ Hout)) in I;cbn [bind_execution] in I.
  unfold lookup_binding in I;rewrite (K3 _ _ Hsum) in I;cbn [bind_execution] in I.
  rewrite (xqf_index _ _ _ Facts) in I;cbn [lookup_scalars] in I;unfold xqi_base in I;rewrite Hidx in I;cbn [bind_execution] in I.
  unfold tc_word_binding in I;cbn [bind_execution] in I.
  match type of I with context[eval_runtime_memref_store ?a ?b ?c ?d ?e ?f ?g]=>
    destruct (eval_runtime_memref_store a b c d e f g) as [written|r| |r|r] eqn:Written end;
    cbn [bind_execution] in I;try discriminate.
  injection I as _ <-.
  destruct (subgroup_fp32_store_effect _ _ _ _ _ _ _ Element Offset Strides Written)
    as [raw [allocation [Binding [Range [Present Final]]]]].
  injection Binding as <-.
  exists allocation;split;[exact Present|rewrite Final;reflexivity].
Qed.
End Event.
