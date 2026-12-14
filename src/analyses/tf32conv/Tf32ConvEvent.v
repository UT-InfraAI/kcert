(** One output event of the TF32 convolution source: the column region computes the declared
    sequential TF32 chain of the inside terms, adds the bias word of the channel with a bias, and
    stores it at [obase + j]. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeTypes RuntimeStructured
 StructuredIR FloatingBits FloatingCompute FloatingValue FloatingOps RuntimeMemory.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding LaunchContext Memref.
From Kcert.Spec.target Require Import Tf32Numerics.
From Kcert.Spec.machine Require Import Tf32MmaContraction Tf32ConvContraction.
From Kcert.Analyses.integer Require Import SubgroupSourceExecution I32SubgroupMemory I32SubgroupEpilogue.
From Kcert.Analyses.software Require Import FloatingSoftwareExecution.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax WarpFoldFoldRun.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate Tf32SourceSteps Tf32SourceFold Tf32SourceIteration Tf32SourceEvent.
From Kcert.Analyses.tf32conv Require Import Tf32ConvTemplate Tf32ConvFacts Tf32ConvIteration Tf32ConvShape Tf32ConvWindow
 Tf32ConvBody.
Import ListNotations.
Open Scope Z_scope.

Lemma tg_fp32_fma_word_valid : forall a b c,floating_raw_valid Binary32 (fp32_fma_word a b c).
Proof.
  intros a b c;unfold fp32_fma_word.
  destruct (floating_compute_fma Binary32 NearestEven a b c) eqn:E;[eapply floating_compute_fma_valid;exact E|].
  unfold floating_raw_valid;cbn;lia.
Qed.

Lemma tg_zfold_keeps : forall (P:Z->Prop) step iv count acc,(forall index a,P a -> P (step index a)) -> P acc ->
  P (tc_zfold step iv count acc).
Proof.
  intros P step iv count;revert iv;induction count as [|count IH];intros iv acc Keep A;cbn [tc_zfold];[exact A|].
  apply IH;[exact Keep|apply Keep,A].
Qed.

Section Event.
Variable syntax:warp_fold_syntax.
Variable ids:tg_ids.
Variable s:tg_shape.
Variable cfg:byte_memory_config.
Variable context:thread_execution_context.
Hypothesis Facts:tg_source_facts syntax ids s.
Hypothesis Context:check_execution_context Index64 context=Returned tt.
Let terms:=Z.of_nat (tg_terms s).
Let lout:=Z.of_nat (tg_out_plane s).

Definition tg_event_step memory xview wview base wbase j t acc :=
  if tg_zinside ids s j t then
    fp32_fma_word (tf32_rna_word (tc_load_word cfg context memory wview (wbase+tg_zweight s t)))
      (tf32_rna_word (tc_load_word cfg context memory xview (base+tg_zlocal ids s j t))) acc
  else acc.
Definition tg_event_chain memory xview wview base wbase j :=
  tc_zfold (tg_event_step memory xview wview base wbase j) 0 (Z.to_nat terms) 0.
(** With a bias, the stored word is one FP32 addition of the bias word of the channel. *)
Definition tg_event_word memory xview wview bview channel base wbase j :=
  if tg_bias s then fp32_add_word (tg_event_chain memory xview wview base wbase j) (tc_load_word cfg context memory bview channel)
  else tg_event_chain memory xview wview base wbase j.

Lemma tg_add_bits : forall iw x y,floating_raw_valid Binary32 x -> floating_raw_valid Binary32 y ->
  eval_floating iw (FloatBinary Binary32 NearestEven ComputeAdd) [FloatingBinding (FloatBits Binary32 x);FloatingBinding (FloatBits Binary32 y)]=
  Returned (FloatingBinding (FloatBits Binary32 (fp32_add_word x y))).
Proof.
  intros iw x y Vx Vy.
  destruct (floating_compute_binary_total Binary32 NearestEven ComputeAdd x y Vx Vy) as [r R].
  rewrite (eval_floating_binary_bits iw Binary32 NearestEven ComputeAdd x y r Vx Vy R).
  unfold fp32_add_word;rewrite R;reflexivity.
Qed.

Theorem tg_event_store : forall parent fuel memory after channel base wbase obase j xview wview bview oview,
  (forall id v,tc_constant_is (wf_root syntax) id Index v=true -> 0<=v<9223372036854775808 -> parent id=Some (ScalarBinding (Bits Index v))) ->
  tc_word_constants (tgi_base ids) parent ->
  parent (wf_zero syntax)=Some (ScalarBinding (Bits Index 0)) -> parent (wf_one syntax)=Some (ScalarBinding (Bits Index 1)) ->
  parent (tid_terms (tgi_base ids))=Some (ScalarBinding (Bits Index terms)) ->
  parent (tid_channel (tgi_base ids))=Some (ScalarBinding (Bits Index channel)) ->
  parent (tid_base (tgi_base ids))=Some (ScalarBinding (Bits Index base)) ->
  parent (tid_wbase (tgi_base ids))=Some (ScalarBinding (Bits Index wbase)) ->
  parent (tid_obase (tgi_base ids))=Some (ScalarBinding (Bits Index obase)) ->
  parent (wf_column syntax)=Some (ScalarBinding (Bits Index j)) ->
  (forall init,wf_initial syntax=[init] -> parent init=Some (FloatingBinding (FloatBits Binary32 0))) ->
  parent (tid_input (tgi_base ids))=Some (FloatingMemrefBinding Binary32 xview) ->
  parent (tid_weight (tgi_base ids))=Some (FloatingMemrefBinding Binary32 wview) ->
  (tg_bias s=true -> parent (tgi_bias ids)=Some (FloatingMemrefBinding Binary32 bview)) ->
  parent (wf_view syntax)=Some (FloatingMemrefBinding Binary32 oview) ->
  view_element oview=Store32 -> view_offset oview=0 -> view_strides oview=[1] ->
  0<=base -> 0<=wbase -> 0<=obase -> 0<=j<lout -> 0<=channel ->
  base+Z.of_nat (tg_in_channels s*tg_plane s)<scalar_half Index64 Index ->
  wbase+Z.of_nat (tg_out_channels s*tg_terms s)<scalar_half Index64 Index ->
  obase+j<scalar_half Index64 Index -> 4*Z.of_nat (tg_plane s)<scalar_half Index64 Index -> lout<scalar_half Index64 Index ->
  eval_region_in_context fuel Index64 cfg context YieldExit [] (wf_column_region syntax) parent memory=Returned ([],after) ->
  exists allocation,memory (view_allocation oview)=Some allocation /\
  after=subgroup_output_memory memory (view_allocation oview) allocation
    (write_bytes (allocation_cells allocation) (4*(obase+j))
      (encode_integer (config_byte_order cfg) Store32 (tg_event_word memory xview wview bview channel base wbase j))).
Proof.
  intros parent fuel memory after channel base wbase obase j xview wview bview oview Constant Constants Hzero Hone Hterms Hchannel
    Hbase Hwbase Hobase Hj Hinit Hx Hw Hb Hout Element Offset Strides B0 W0 O0 J0 C0 AddressBound WeightBound OutputBound PlaneBound
    LoutBound Run.
  pose proof (tg_shape_validb_facts _ (tgf_shape _ _ _ Facts)) as Shape.
  pose proof (tg_terms_positive s Shape) as Terms0.
  assert (T0:0<=terms) by (unfold terms;lia).
  change (scalar_half Index64 Index) with 9223372036854775808 in *.
  unfold wf_column_region in Run;rewrite (tgf_column _ _ _ Facts) in Run;cbn [fold_right] in Run.
  destruct (subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ Run) as [f1 [local [state [_ [Fold After]]]]];clear Run.
  unfold wf_fold_instruction in Fold;rewrite (tgf_count _ _ _ Facts) in Fold.
  assert (TermsRange:0<=terms<scalar_half Index64 Index) by (change (scalar_half Index64 Index) with 9223372036854775808;
    unfold terms;pose proof (tgs_terms _ Shape) as Bound;unfold tg_term_limit in Bound;lia).
  destruct (warp_fold_unit_loop _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ terms _ _ Hzero Hterms Hone TermsRange Fold)
    as [values [out [Initial [Typed [Loop Results]]]]];clear Fold.
  destruct (tgf_initial _ _ _ Facts) as [init [Init _]].
  rewrite Init in Initial;cbn [lookup_bindings] in Initial;rewrite (Hinit init Init) in Initial;cbn [bind_execution] in Initial.
  injection Initial as <-.
  rewrite (tgf_arguments _ _ _ Facts) in Loop.
  set (acc_id:=nth 0 (wf_arguments syntax) 0%nat) in Loop.
  match type of Loop with run_runtime_for _ _ _ ?body _ _ _ _ _=Returned _=>
    assert (BodyHyp:forall index acc returned next,0<=index<terms -> floating_raw_valid Binary32 acc ->
      body index [tc_word_binding acc] memory=Returned (returned,next) ->
      returned=[tc_word_binding (tg_event_step memory xview wview base wbase j index acc)] /\ next=memory) end.
  { intros index acc returned next IndexRange Valid Body.
    destruct (bind_runtime_values parent [wf_induction syntax;acc_id] [ScalarBinding (make_bits Index64 Index index);
      tc_word_binding acc]) as [env|r| |r|r] eqn:Bind;cbn [bind_execution] in Body;try discriminate.
    destruct (tc_bind_two _ _ _ _ _ _ Bind) as [Ht [Hacc Keep]].
    rewrite tc_index_value in Ht by (change (scalar_half Index64 Index) with 9223372036854775808 in *;lia).
    destruct (tg_iteration cfg context Context syntax ids s _ env memory _ returned next index acc base wbase j xview wview Facts
      (fun id v C V=>Keep _ _ (Constant id v C V)) (tc_word_constants_keep _ _ _ Constants Keep) Ht Hacc Valid
      (Keep _ _ Hbase) (Keep _ _ Hwbase) (Keep _ _ Hj) (Keep _ _ Hx) (Keep _ _ Hw)
      ltac:(unfold terms in IndexRange;lia) ltac:(unfold lout in J0;lia) B0 W0 AddressBound WeightBound
      PlaneBound ltac:(unfold lout in LoutBound;lia) Body) as [Returned Same].
    split;[rewrite Returned;reflexivity|exact Same]. }
  assert (SeedValid:floating_raw_valid Binary32 0) by (unfold floating_raw_valid;cbn;lia).
  assert (StepValid:forall index acc,floating_raw_valid Binary32 acc ->
    floating_raw_valid Binary32 (tg_event_step memory xview wview base wbase j index acc)).
  { intros index acc V;unfold tg_event_step;destruct (tg_zinside _ _ _ _);[apply tg_fp32_fma_word_valid|exact V]. }
  destruct (tc_unit_fold (floating_raw_valid Binary32) _ _ _ _ terms (tg_event_step memory xview wview base wbase j)
    memory 0 0 out state StepValid BodyHyp SeedValid Loop) as [Out State].
  subst state;rewrite Z.sub_0_r in Out.
  pose proof (tgf_results _ _ _ Facts) as ResultsEq;rewrite ResultsEq in Results;subst out.
  cbn [bind_runtime_values] in Results.
  destruct (bind_fresh parent (nth 0 (wf_results syntax) 0%nat) _) as [bound|r| |r|r] eqn:BindSum;cbn [bind_execution] in Results;
    try discriminate.
  injection Results as <-.
  pose proof (tc_fresh _ _ _ _ BindSum) as Hsum;pose proof (tc_keeps_fresh _ _ _ _ BindSum) as K1.
  pose proof (tg_zfold_keeps _ _ 0 (Z.to_nat terms) 0 StepValid SeedValid) as ChainValid.
  fold (tg_event_chain memory xview wview base wbase j) in Hsum,ChainValid.
  unfold wf_after_fold in After.
  pose proof (tgf_tail _ _ _ Facts) as Tail;unfold tg_tail_template in Tail;rewrite (tgf_bias _ _ _ Facts) in Tail.
  pose proof (tgf_value _ _ _ Facts) as Value;rewrite (tgf_bias _ _ _ Facts) in Value.
  assert (Store:forall rest e2 m2 word,tc_keeps parent e2 -> e2 (wf_value syntax)=Some (FloatingBinding (FloatBits Binary32 word)) ->
    map tc_erase rest=[ScalarInstruction (tid_outidx (tgi_base ids)) (tc_index_op Add) [tid_obase (tgi_base ids);wf_column syntax]] ->
    eval_region_in_context m2 Index64 cfg context YieldExit [] (fold_right RegionDo (RegionDo (wf_store syntax) (RegionEnd YieldExit [])) rest)
      e2 memory=Returned ([],after) ->
    exists allocation,memory (view_allocation oview)=Some allocation /\
    after=subgroup_output_memory memory (view_allocation oview) allocation
      (write_bytes (allocation_cells allocation) (4*(obase+j)) (encode_integer (config_byte_order cfg) Store32 word))).
  { intros rest e2 m2 word K2 Hword Rest After'.
    destruct rest as [|tail0 [|]];cbn [map] in Rest;try discriminate.
    injection Rest as Tail0.
    destruct (tc_erase_scalar_inv _ _ _ _ Tail0) as [o [-> [O Rs]]];cbn in O,Rs.
    cbn [fold_right] in After'.
    destruct (subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ After') as [f2 [e3 [m3 [_ [I Store]]]]];clear After'.
    destruct (tc_scalar_instruction _ _ _ _ _ _ _ _ _ _ _ Context I) as [vs [v [L [V [B ->]]]]];clear I.
    cbn [lookup_scalars] in L;rewrite (K2 _ _ Hobase),(K2 _ _ Hj) in L;cbn [bind_execution] in L;injection L as <-.
    apply (tc_eval_binary _ _ Add) in V;[|exact O|cbn;tauto].
    rewrite Rs,tc_index_value in V by (cbn [tc_binary_value];change (scalar_half Index64 Index) with 9223372036854775808;lia).
    cbn [tc_binary_value] in V;subst v.
    pose proof (tc_fresh _ _ _ _ B) as Hidx;pose proof (tc_keeps_fresh _ _ _ _ B) as K3;clear B.
    destruct (subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ Store) as [f4 [e4 [m4 [_ [I End]]]]];clear Store.
    destruct (subgroup_source_empty_end _ _ _ _ _ _ _ _ _ End) as [_ ->];clear End.
    unfold wf_store,eval_instruction_in_context in I;rewrite Context in I;cbn [bind_execution] in I.
    unfold lookup_runtime_view in I;rewrite (K3 _ _ (K2 _ _ Hout)) in I;cbn [bind_execution] in I.
    unfold lookup_binding in I;rewrite (K3 _ _ Hword) in I;cbn [bind_execution] in I.
    rewrite (tgf_index _ _ _ Facts) in I;cbn [lookup_scalars] in I;rewrite Hidx in I;cbn [bind_execution] in I.
    match type of I with context[eval_runtime_memref_store ?a ?b ?c ?d ?e ?f ?g]=>
      destruct (eval_runtime_memref_store a b c d e f g) as [written|r| |r|r] eqn:Written end;
      cbn [bind_execution] in I;try discriminate.
    injection I as _ <-.
    destruct (subgroup_fp32_store_effect _ _ _ _ _ _ _ Element Offset Strides Written)
      as [raw [allocation [Binding [Range [Present Final]]]]].
    injection Binding as <-.
    exists allocation;split;[exact Present|rewrite Final;reflexivity]. }
  unfold tg_event_word.
  destruct (tg_bias s) eqn:Bias.
  - destruct (wf_tail syntax) as [|t0 [|t1 rest]];cbn [map app] in Tail;try discriminate.
    injection Tail as Tl0 Tl1 Rest.
    apply tc_erase_load_inv in Tl0;apply tc_erase_floating_inv in Tl1;subst t0 t1.
    cbn [fold_right] in After.
    destruct (subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ After) as [f2 [e2 [m2 [_ [I After2]]]]];clear After.
    destruct (tc_load_instruction _ _ _ _ _ _ _ _ _ _ _ Context I) as [d [vs [v [Lv [Li [Ld [B ->]]]]]]];clear I.
    unfold lookup_runtime_view in Lv;rewrite (K1 _ _ (Hb eq_refl)) in Lv;injection Lv as <-.
    cbn [lookup_scalars] in Li;rewrite (K1 _ _ Hchannel) in Li;cbn [bind_execution] in Li;injection Li as <-.
    destruct (tc_floating_load_word _ _ _ _ _ _ Ld) as [-> ValidB];clear Ld.
    pose proof (tc_fresh _ _ _ _ B) as Hbv;pose proof (tc_keeps_fresh _ _ _ _ B) as K2;clear B.
    destruct (subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ After2) as [f3 [e3 [m3 [_ [I After3]]]]];clear After2.
    destruct (tc_floating_instruction _ _ _ _ _ _ _ _ _ _ _ Context I) as [vs [v [L [V [B ->]]]]];floating_in_reduce_in V;clear I.
    cbn [lookup_bindings] in L;rewrite (K2 _ _ Hsum),Hbv in L;cbn [bind_execution] in L;injection L as <-.
    unfold tc_word_binding in V;rewrite (tg_add_bits _ _ _ ChainValid ValidB) in V;injection V as <-.
    pose proof (tc_fresh _ _ _ _ B) as Hbiased;pose proof (tc_keeps_fresh _ _ _ _ B) as K3;clear B.
    rewrite <-Value in Hbiased.
    exact (Store rest e3 f3 _ (tc_keeps_trans _ _ _ K1 (tc_keeps_trans _ _ _ K2 K3)) Hbiased Rest After3).
  - cbn [app] in Tail.
    rewrite <-Value in Hsum.
    exact (Store _ bound f1 _ K1 Hsum Tail After).
Qed.
End Event.
