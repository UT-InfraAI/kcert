(** One output event of the TF32 source: the column region computes the
    declared sequential TF32 chain and stores it at [obase + j]. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeTypes RuntimeStructured
 StructuredIR FloatingBits FloatingCompute FloatingValue FloatingOps RuntimeMemory.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding LaunchContext Memref.
From Kcert.Spec.target Require Import Tf32Numerics.
From Kcert.Spec.machine Require Import Tf32MmaContraction.
From Kcert.Analyses.integer Require Import SubgroupSourceExecution I32SubgroupMemory I32SubgroupEpilogue.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax WarpFoldFoldRun.
From Kcert.Analyses.tf32mma Require Import Tf32MmaOutput Tf32SourceTemplate Tf32SourceSteps Tf32SourceFold Tf32SourceIteration Tf32SourceFacts.
Import ListNotations.
Open Scope Z_scope.

Section Event.
Variable syntax:warp_fold_syntax.
Variable ids:tc_ids.
Variable s:tc_shape.
Variable cfg:byte_memory_config.
Variable context:thread_execution_context.
Hypothesis Facts:tc_source_facts syntax ids s.
Hypothesis Context:check_execution_context Index64 context=Returned tt.
Let kw:=Z.of_nat (tc_kernel s).
Let len:=Z.of_nat (tc_length s).
Let terms:=Z.of_nat (tc_terms s).

Definition tc_event_step memory xview wview base wbase j t acc :=
  fp32_fma_word (tf32_rna_word (tc_load_word cfg context memory wview (wbase+t)))
    (tf32_rna_word (tc_load_word cfg context memory xview (base+(t/kw)*len+(j+t mod kw)))) acc.
Definition tc_event_word memory xview wview base wbase j :=
  tc_zfold (tc_event_step memory xview wview base wbase j) 0 (Z.to_nat terms) 0.

Lemma tc_fp32_fma_word_valid : forall a b c,floating_raw_valid Binary32 (fp32_fma_word a b c).
Proof.
  intros a b c;unfold fp32_fma_word.
  destruct (floating_compute_fma Binary32 NearestEven a b c) eqn:E;[eapply floating_compute_fma_valid;exact E|].
  unfold floating_raw_valid;cbn;lia.
Qed.
Lemma tc_bind_two : forall env first second a b next,
  bind_runtime_values env [first;second] [a;b]=Returned next ->
  next first=Some a /\ next second=Some b /\ tc_keeps env next.
Proof.
  intros env first second a b next Bind;cbn [bind_runtime_values] in Bind.
  destruct (bind_fresh env first a) as [middle|r| |r|r] eqn:B1;cbn [bind_execution] in Bind;try discriminate.
  destruct (bind_fresh middle second b) as [last|r| |r|r] eqn:B2;cbn [bind_execution] in Bind;try discriminate.
  injection Bind as <-.
  split;[exact (tc_fresh_keep _ _ _ _ _ _ B2 (tc_fresh _ _ _ _ B1))|].
  split;[exact (tc_fresh _ _ _ _ B2)|].
  exact (tc_keeps_trans _ _ _ (tc_keeps_fresh _ _ _ _ B1) (tc_keeps_fresh _ _ _ _ B2)).
Qed.

Theorem tc_event_store : forall parent fuel memory after base wbase obase j xview wview oview,
  tc_word_constants ids parent ->
  parent (wf_zero syntax)=Some (ScalarBinding (Bits Index 0)) -> parent (wf_one syntax)=Some (ScalarBinding (Bits Index 1)) ->
  parent (tid_terms ids)=Some (ScalarBinding (Bits Index terms)) ->
  parent (tid_kw ids)=Some (ScalarBinding (Bits Index kw)) -> parent (tid_len ids)=Some (ScalarBinding (Bits Index len)) ->
  parent (tid_base ids)=Some (ScalarBinding (Bits Index base)) -> parent (tid_wbase ids)=Some (ScalarBinding (Bits Index wbase)) ->
  parent (tid_obase ids)=Some (ScalarBinding (Bits Index obase)) ->
  parent (wf_column syntax)=Some (ScalarBinding (Bits Index j)) ->
  (forall init,wf_initial syntax=[init] -> parent init=Some (FloatingBinding (FloatBits Binary32 0))) ->
  parent (tid_input ids)=Some (FloatingMemrefBinding Binary32 xview) ->
  parent (tid_weight ids)=Some (FloatingMemrefBinding Binary32 wview) ->
  parent (wf_view syntax)=Some (FloatingMemrefBinding Binary32 oview) ->
  view_element oview=Store32 -> view_offset oview=0 -> view_strides oview=[1] ->
  0<=base -> 0<=wbase -> 0<=obase -> 0<=j ->
  base+terms*len+j+kw<scalar_half Index64 Index -> wbase+terms<scalar_half Index64 Index ->
  obase+j<scalar_half Index64 Index ->
  eval_region_in_context fuel Index64 cfg context YieldExit [] (wf_column_region syntax) parent memory=Returned ([],after) ->
  exists allocation,memory (view_allocation oview)=Some allocation /\
  after=subgroup_output_memory memory (view_allocation oview) allocation
    (write_bytes (allocation_cells allocation) (4*(obase+j))
      (encode_integer (config_byte_order cfg) Store32 (tc_event_word memory xview wview base wbase j))).
Proof.
  intros parent fuel memory after base wbase obase j xview wview oview Constants Hzero Hone Hterms Hkw Hlen Hbase Hwbase Hobase
    Hj Hinit Hx Hw Hout Element Offset Strides B0 W0 O0 J0 AddressBound WeightBound OutputBound Run.
  pose proof (tcs_kernel _ (Tf32MmaOutput.tc_shape_validb_facts _ (tsf_shape _ _ _ Facts))) as KwRange.
  assert (Kw0:0<kw) by (unfold kw;lia).
  assert (L0:0<=len) by (unfold len;lia).
  assert (T0:0<=terms) by (unfold terms;lia).
  change (scalar_half Index64 Index) with 9223372036854775808 in *.
  unfold wf_column_region in Run;rewrite (tsf_column _ _ _ Facts) in Run;cbn [fold_right] in Run.
  destruct (subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ Run) as [f1 [local [state [_ [Fold After]]]]];clear Run.
  unfold wf_fold_instruction in Fold;rewrite (tsf_count _ _ _ Facts) in Fold.
  assert (TermsRange:0<=terms<scalar_half Index64 Index) by (change (scalar_half Index64 Index) with 9223372036854775808;lia).
  destruct (warp_fold_unit_loop _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ terms _ _ Hzero Hterms Hone TermsRange Fold)
    as [values [out [Initial [Typed [Loop Results]]]]];clear Fold.
  destruct (tsf_initial _ _ _ Facts) as [init [Init _]].
  rewrite Init in Initial;cbn [lookup_bindings] in Initial;rewrite (Hinit init Init) in Initial;cbn [bind_execution] in Initial.
  injection Initial as <-.
  rewrite (tsf_arguments _ _ _ Facts) in Loop.
  set (acc_id:=nth 0 (wf_arguments syntax) 0%nat) in Loop.
  match type of Loop with run_runtime_for _ _ _ ?body _ _ _ _ _=Returned _=>
    assert (BodyHyp:forall index acc returned next,0<=index<terms -> floating_raw_valid Binary32 acc ->
      body index [tc_word_binding acc] memory=Returned (returned,next) ->
      returned=[tc_word_binding (tc_event_step memory xview wview base wbase j index acc)] /\ next=memory) end.
  { intros index acc returned next IndexRange Valid Body.
    destruct (bind_runtime_values parent [wf_induction syntax;acc_id] [ScalarBinding (make_bits Index64 Index index);
      tc_word_binding acc]) as [env|r| |r|r] eqn:Bind;cbn [bind_execution] in Body;try discriminate.
    destruct (tc_bind_two _ _ _ _ _ _ Bind) as [Ht [Hacc Keep]].
    rewrite tc_index_value in Ht by (change (scalar_half Index64 Index) with 9223372036854775808;lia).
    assert (Q:index/kw<=terms/kw) by (apply Z.div_le_mono;lia).
    assert (TQ:terms/kw*len<=terms*len) by (apply Z.mul_le_mono_nonneg_r;[lia|apply Z.div_le_upper_bound;nia]).
    assert (R:0<=index mod kw<kw) by (apply Z.mod_pos_bound;lia).
    assert (QL:index/kw*len<=terms/kw*len) by (apply Z.mul_le_mono_nonneg_r;lia).
    destruct (tc_iteration cfg context ids Context syntax _ env memory _ returned next index acc kw len base wbase j xview wview
      (tsf_body _ _ _ Facts) (tsf_yields _ _ _ Facts) (tc_word_constants_keep _ _ _ Constants Keep) Ht Hacc Valid
      (Keep _ _ Hkw) (Keep _ _ Hlen) (Keep _ _ Hbase) (Keep _ _ Hwbase) (Keep _ _ Hj) (Keep _ _ Hx) (Keep _ _ Hw)
      ltac:(lia) Kw0 L0 B0 W0 J0 ltac:(change (scalar_half Index64 Index) with 9223372036854775808;nia)
      ltac:(change (scalar_half Index64 Index) with 9223372036854775808;lia) Body) as [Returned Same].
    split;[rewrite Returned;reflexivity|exact Same]. }
  assert (SeedValid:floating_raw_valid Binary32 0) by (unfold floating_raw_valid;cbn;lia).
  destruct (tc_unit_fold (floating_raw_valid Binary32) _ _ _ _ terms (tc_event_step memory xview wview base wbase j)
    memory 0 0 out state (fun index acc _=>tc_fp32_fma_word_valid _ _ _) BodyHyp SeedValid Loop) as [Out State].
  { subst state;rewrite Z.sub_0_r in Out.
    (* the fold result *)
    rewrite (tsf_results _ _ _ Facts) in Results;subst out.
    cbn [bind_runtime_values] in Results.
    destruct (bind_fresh parent (wf_value syntax) _) as [bound|r| |r|r] eqn:BindSum;cbn [bind_execution] in Results;try discriminate.
    injection Results as <-.
    pose proof (tc_fresh _ _ _ _ BindSum) as Hsum;pose proof (tc_keeps_fresh _ _ _ _ BindSum) as K1.
    (* the output index *)
    unfold wf_after_fold in After.
    pose proof (tsf_tail _ _ _ Facts) as Tail.
    destruct (wf_tail syntax) as [|tail0 [|]];cbn [map] in Tail;try discriminate.
    injection Tail as Tail0.
    destruct (tc_erase_scalar_inv _ _ _ _ Tail0) as [o [-> [O Rs]]];cbn in O,Rs.
    cbn [fold_right] in After.
    destruct (subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ After) as [f2 [e2 [m2 [_ [I Store]]]]];clear After.
    destruct (tc_scalar_instruction _ _ _ _ _ _ _ _ _ _ _ Context I) as [vs [v [L [V [B ->]]]]];clear I.
    cbn [lookup_scalars] in L;rewrite (K1 _ _ Hobase),(K1 _ _ Hj) in L;cbn [bind_execution] in L;injection L as <-.
    apply (tc_eval_binary _ _ Add) in V;[|exact O|cbn;tauto].
    rewrite Rs,tc_index_value in V by (cbn [tc_binary_value];change (scalar_half Index64 Index) with 9223372036854775808;lia).
    cbn [tc_binary_value] in V;subst v.
    pose proof (tc_fresh _ _ _ _ B) as Hidx;pose proof (tc_keeps_fresh _ _ _ _ B) as K2;clear B.
    (* the store *)
    destruct (subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ Store) as [f3 [e3 [m3 [_ [I End]]]]];clear Store.
    destruct (subgroup_source_empty_end _ _ _ _ _ _ _ _ _ End) as [_ ->];clear End.
    unfold wf_store,eval_instruction_in_context in I;rewrite Context in I;cbn [bind_execution] in I.
    unfold lookup_runtime_view in I;rewrite (K2 _ _ (K1 _ _ Hout)) in I;cbn [bind_execution] in I.
    unfold lookup_binding in I;rewrite (K2 _ _ Hsum) in I;cbn [bind_execution] in I.
    rewrite (tsf_index _ _ _ Facts) in I;cbn [lookup_scalars] in I;rewrite Hidx in I;cbn [bind_execution] in I.
    unfold tc_word_binding in I;cbn [bind_execution] in I.
    match type of I with context[eval_runtime_memref_store ?a ?b ?c ?d ?e ?f ?g]=>
      destruct (eval_runtime_memref_store a b c d e f g) as [written|r| |r|r] eqn:Written end;
      cbn [bind_execution] in I;try discriminate.
    injection I as _ <-.
    destruct (subgroup_fp32_store_effect _ _ _ _ _ _ _ Element Offset Strides Written)
      as [raw [allocation [Binding [Range [Present Final]]]]].
    injection Binding as <-.
    exists allocation;split;[exact Present|rewrite Final;reflexivity]. }
Qed.
End Event.
