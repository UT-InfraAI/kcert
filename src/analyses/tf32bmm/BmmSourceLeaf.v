(** One output of the batched product source: the leaf region folds the declared chain of its batch, row and column
    from the current A and B words and stores it at [b*SC + m*N + n]. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeTypes RuntimeStructured
 StructuredIR FloatingBits FloatingCompute FloatingValue FloatingOps RuntimeMemory.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding LaunchContext Memref OrderedTileGemm.
From Kcert.Analyses.prefix Require Import PurePrefix PurePrefixCorrespondence FloatingPrefixExecution.
From Kcert.Analyses.integer Require Import SubgroupSourceExecution I32SubgroupMemory I32SubgroupEpilogue.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax WarpFoldLoop WarpFoldFoldRun.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate Tf32SourceSteps Tf32SourceFold Tf32SourceIteration Tf32SourcePrefix Tf32SourceEvent.
From Kcert.Analyses.ordered_gemm Require Import GemmSourceTemplate GemmSourceIteration GemmSourceFacts GemmSourcePrefix GemmSourceEvent.
From Kcert.Analyses.tf32bmm Require Import BmmSourceTemplate BmmSourceValues.
Import ListNotations.
Open Scope Z_scope.

(** The declared chain of output [(b,m,n)] over A and B words given by their index. *)
Definition bm_step d arith (a bw:Z->Z) b m n k acc := gm_word_step arith (a (bd_a_index d b m k)) (bw (bd_b_index d b n k)) acc.
Definition bm_chain d arith (a bw:Z->Z) b m n := tc_zfold (bm_step d arith a bw b m n) 0 (Z.to_nat (bd_k d)) 0.

(** The facts [bm_source_checkb] establishes. *)
Definition bm_inner_facts nest d : Prop := let s:=bn_syntax nest in let cols:=bd_n d in let g:=bd_g d in
  match bn_inner nest with
  | None=>In (wf_columns s,bl_const (bd_m d*cols)) (bm_root_syms nest cols g)
  | Some i=>bm_scalarsb (bi_prefix i)=true /\ In (wf_columns s,bl_const (bd_m d)) (bm_root_syms nest cols g) /\
    In (bi_columns i,bl_const cols) (bm_root_syms nest cols g) /\
    bs_frozenb bl_rowb (bs_run cols g (bm_column_syms nest cols g) (bi_prefix i))=true end.
Record bm_facts nest body arith d : Prop := {
  bmf_root:tc_root_constantsb (wf_root (bn_syntax nest))=true;
  bmf_row:bm_scalarsb (wf_row_prefix (bn_syntax nest))=true;
  bmf_column:bm_scalarsb (wf_column_prefix (bn_syntax nest))=true;
  bmf_tail:bm_scalarsb (wf_tail (bn_syntax nest))=true;
  bmf_first:bm_scalarsb (bb_first body)=true;bmf_second:bm_scalarsb (bb_second body)=true;
  bmf_inner:bm_inner_facts nest d;
  bmf_zero:In (wf_zero (bn_syntax nest),bl_const 0) (bm_root_syms nest (bd_n d) (bd_g d));
  bmf_one:In (wf_one (bn_syntax nest),bl_const 1) (bm_root_syms nest (bd_n d) (bd_g d));
  bmf_count:In (wf_count (bn_syntax nest),bl_const (bd_k d)) (bm_root_syms nest (bd_n d) (bd_g d));
  bmf_root_frozen:bs_frozenb bl_rootb (bm_root_syms nest (bd_n d) (bd_g d))=true;
  bmf_row_frozen:bs_frozenb bl_batchb (bm_row_syms nest (bd_n d) (bd_g d))=true;
  bmf_leaf_frozen:bs_frozenb bl_outputb (bm_leaf_syms nest (bd_n d) (bd_g d))=true;
  bmf_body:wf_body (bn_syntax nest)=bm_body_list body;
  bmf_arith:map tc_erase (bb_arith body)=gm_arith_template arith (bn_syntax nest) (bm_arith_ids body);
  bmf_arith_kind:arith=GtFma \/ arith=GtTf32;
  bmf_split:gm_split_checkb arith (wf_root (bn_syntax nest)) (bm_arith_ids body)=true;
  bmf_arguments:wf_arguments (bn_syntax nest)=[nth 0 (wf_arguments (bn_syntax nest)) 0%nat];
  bmf_yields:wf_yields (bn_syntax nest)=[gid_next (bm_arith_ids body)];
  bmf_results:wf_results (bn_syntax nest)=[wf_value (bn_syntax nest)];
  bmf_initial:exists init,wf_initial (bn_syntax nest)=[init] /\ tc_root_float_zero (wf_root (bn_syntax nest)) init=true;
  bmf_a:In (bb_aidx body,bd_a_form d) (bm_first_syms nest (bd_n d) (bd_g d) body);
  bmf_b:In (bb_bidx body,bd_b_form d) (bm_second_syms nest (bd_n d) (bd_g d) body);
  bmf_c:In (wf_index (bn_syntax nest),bd_c_form d) (bm_tail_syms nest (bd_n d) (bd_g d))}.
Lemma bm_nat_listb_spec : forall a b,tc_nat_listb a b=true -> a=b.
Proof. intros a b;unfold tc_nat_listb;destruct (list_eq_dec Nat.eq_dec a b);[trivial|discriminate]. Qed.
Theorem bm_source_checkb_sound : forall nest body arith d,bm_source_checkb nest body arith d=true -> bm_facts nest body arith d.
Proof.
  intros nest body arith d Checked;unfold bm_source_checkb in Checked;cbv zeta in Checked.
  repeat match type of Checked with _ && _=true=>let H:=fresh "H" in apply Bool.andb_true_iff in Checked as [Checked H] end.
  constructor;try assumption;try (apply bs_is_in;assumption);try (apply tc_instructions_equalb_spec;assumption);
    try (apply bm_nat_listb_spec;assumption).
  - unfold bm_inner_facts;destruct (bn_inner nest) as [i|];[|apply bs_is_in;assumption].
    repeat match goal with H:_ && _=true |- _=>apply Bool.andb_true_iff in H as [? ?] end.
    repeat split;try assumption;apply bs_is_in;assumption.
  - destruct arith;try discriminate;tauto.
  - destruct (wf_initial (bn_syntax nest)) as [|init [|]];try discriminate;exists init;split;[reflexivity|assumption].
Qed.

Lemma bm_scalars_pure : forall prefix,bm_scalarsb prefix=true -> forallb pure_prefix_instruction prefix=true.
Proof.
  induction prefix as [|head rest IH];intros Scalars;[reflexivity|].
  cbn in Scalars|-*;apply Bool.andb_true_iff in Scalars as [Head Rest];rewrite (IH Rest).
  destruct head;try discriminate;reflexivity.
Qed.

Section Leaf.
Variable nest:bm_nest.
Variable body:bm_body.
Variable arith:gt_arithmetic.
Variable d:bm_dims.
Variable cfg:byte_memory_config.
Variable context:thread_execution_context.
Variable cap ea eb ec:Z.
Hypothesis Facts:bm_facts nest body arith d.
Hypothesis Sizes:bd_sizes d cap ea eb ec.
Hypothesis Context:check_execution_context Index64 context=Returned tt.
Let syntax:=bn_syntax nest.
Let cols:=bd_n d.
Let g:=bd_g d.

Theorem bm_iteration : forall fuel env memory types returned final b m n k acc aview bview,
  0<=b<cap -> 0<=m<bd_m d -> 0<=n<bd_n d -> 0<=k<bd_k d ->
  bs_ok g ((wf_induction syntax,bl_depth)::bm_leaf_syms nest cols g) b m n k env ->
  (gm_roundedb arith=true -> tc_word_constants (gm_word_ids (gid_split (bm_arith_ids body))) env) ->
  env (nth 0 (wf_arguments syntax) 0%nat)=Some (FloatingBinding (FloatBits Binary32 acc)) -> floating_raw_valid Binary32 acc ->
  env (bb_a body)=Some (FloatingMemrefBinding Binary32 aview) -> env (bb_b body)=Some (FloatingMemrefBinding Binary32 bview) ->
  eval_region_in_context fuel Index64 cfg context YieldExit types (wf_fold_region syntax) env memory=Returned (returned,final) ->
  returned=[FloatingBinding (FloatBits Binary32 (bm_step d arith (tc_load_word cfg context memory aview)
    (tc_load_word cfg context memory bview) b m n k acc))] /\ final=memory.
Proof.
  intros fuel env memory types returned final b m n k acc aview bview B M N K Ok Words Hacc Vacc Ha Hb Run.
  pose proof (bm_atoms_of _ _ _ _ _ _ _ _ Sizes B M N) as Atoms.
  unfold wf_fold_region in Run;unfold syntax in *;rewrite (bmf_body _ _ _ _ Facts) in Run.
  unfold bm_body_list in Run;rewrite fold_right_app in Run;cbn [fold_right] in Run;rewrite fold_right_app in Run;cbn [fold_right] in Run.
  (* the A index *)
  destruct (successful_pure_prefix_entry _ _ _ _ _ _ _ _ _ _ _ _ Context (bm_scalars_pure _ (bmf_first _ _ _ _ Facts)) Run)
    as [f1 [e1 [P1 Run1]]];clear Run.
  pose proof (bs_run_ok _ _ _ _ _ _ _ _ _ _ _ Context Atoms Ok P1) as Ok1.
  change (bs_ok g (bm_first_syms nest cols g body) b m n k e1) in Ok1.
  pose proof (tc_pure_keeps _ _ _ _ P1) as K1.
  pose proof (Ok1 _ _ (bmf_a _ _ _ _ Facts)) as Haidx;unfold g in Haidx;rewrite bd_a_form_value in Haidx.
  pose proof (bd_a_index_range _ _ _ _ _ _ _ _ Sizes B M K) as ARange.
  rewrite bm_bits_small in Haidx by (destruct Sizes;lia).
  destruct (subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ Run1) as [f4 [e4 [m4 [_ [I Run4]]]]];clear Run1.
  destruct (tc_load_instruction _ _ _ _ _ _ _ _ _ _ _ Context I) as [ds [vs [v [Lv [Li [Ld [Bd ->]]]]]]];clear I.
  unfold lookup_runtime_view in Lv;rewrite (K1 _ _ Ha) in Lv;injection Lv as <-.
  cbn [lookup_scalars] in Li;rewrite Haidx in Li;cbn [bind_execution] in Li;injection Li as <-.
  destruct (tc_floating_load_word _ _ _ _ _ _ Ld) as [-> ValidA];clear Ld.
  pose proof (tc_fresh _ _ _ _ Bd) as Hav;pose proof (tc_keeps_fresh _ _ _ _ Bd) as K2;clear Bd.
  (* the B index *)
  destruct (successful_pure_prefix_entry _ _ _ _ _ _ _ _ _ _ _ _ Context (bm_scalars_pure _ (bmf_second _ _ _ _ Facts)) Run4)
    as [f5 [e5 [P5 Run5]]];clear Run4.
  pose proof (bs_run_ok _ _ _ _ _ _ _ _ _ _ _ Context Atoms (bs_ok_keeps _ _ _ _ _ _ _ _ Ok1 K2) P5) as Ok5.
  change (bs_ok g (bm_second_syms nest cols g body) b m n k e5) in Ok5.
  pose proof (tc_pure_keeps _ _ _ _ P5) as K5.
  pose proof (Ok5 _ _ (bmf_b _ _ _ _ Facts)) as Hbidx;unfold g in Hbidx;rewrite bd_b_form_value in Hbidx.
  pose proof (bd_b_index_range _ _ _ _ _ _ _ _ Sizes B N K) as BRange.
  rewrite bm_bits_small in Hbidx by (destruct Sizes;lia).
  destruct (subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ Run5) as [f6 [e6 [m6 [_ [I Run6]]]]];clear Run5.
  destruct (tc_load_instruction _ _ _ _ _ _ _ _ _ _ _ Context I) as [ds [vs [v [Lv [Li [Ld [Bd ->]]]]]]];clear I.
  unfold lookup_runtime_view in Lv;rewrite (K5 _ _ (K2 _ _ (K1 _ _ Hb))) in Lv;injection Lv as <-.
  cbn [lookup_scalars] in Li;rewrite Hbidx in Li;cbn [bind_execution] in Li;injection Li as <-.
  destruct (tc_floating_load_word _ _ _ _ _ _ Ld) as [-> ValidB];clear Ld.
  pose proof (tc_fresh _ _ _ _ Bd) as Hbv;pose proof (tc_keeps_fresh _ _ _ _ Bd) as K6;clear Bd.
  assert (Keep:tc_keeps env e6) by (intros id value Known;apply K6,K5,K2,K1,Known).
  apply K5,K6 in Hav;apply Keep in Hacc.
  unfold bm_step.
  set (aw:=tc_load_word cfg context memory aview (bd_a_index d b m k)) in *.
  set (bw:=tc_load_word cfg context memory bview (bd_b_index d b n k)) in *.
  pose proof (bmf_arith _ _ _ _ Facts) as Arith;pose proof (bmf_yields _ _ _ _ Facts) as Yields.
  destruct (bmf_arith_kind _ _ _ _ Facts) as [Kind|Kind];rewrite Kind in Arith|-*;cbn [gm_arith_template gm_word_step] in Arith|-*.
  - rewrite Yields in Run6.
    assert (Av:gid_av (bm_arith_ids body)=bb_av body) by reflexivity;assert (Bv:gid_bv (bm_arith_ids body)=bb_bv body) by reflexivity.
    clear Words Yields;set (ids:=bm_arith_ids body) in *;clearbody ids.
    destruct (bb_arith body) as [|i5 [|]] eqn:List;cbn [map] in Arith;try discriminate;injection Arith as E5.
    apply tc_erase_floating_inv in E5;subst i5;cbn [fold_right] in Run6.
    destruct (subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ Run6) as [f7 [e7 [m7 [_ [I Run7]]]]];clear Run6.
    destruct (tc_floating_instruction _ _ _ _ _ _ _ _ _ _ _ Context I) as [vs [v [L [V [Bd ->]]]]];clear I;floating_in_reduce_in V.
    rewrite Av,Bv in L;cbn [lookup_bindings] in L;rewrite Hav,Hbv,Hacc in L;cbn [bind_execution] in L;injection L as <-.
    destruct (floating_compute_fma_total Binary32 NearestEven _ _ _ ValidA ValidB Vacc) as [result Computed].
    rewrite (eval_floating_fma_bits Index64 Binary32 NearestEven _ _ _ result ValidA ValidB Vacc Computed) in V;injection V as <-.
    pose proof (tc_fresh _ _ _ _ Bd) as Hnext;clear Bd.
    destruct f7 as [|f8];cbn [eval_region_in_context] in Run7;rewrite Context in Run7;cbn [bind_execution exit_eqb] in Run7;
      [discriminate|].
    cbn [lookup_bindings] in Run7;rewrite Hnext in Run7;cbn [bind_execution] in Run7.
    unfold check_runtime_region_result,check_typed_region_result in Run7;cbn [bind_execution] in Run7.
    destruct (runtime_arguments_check _ _ _);[|discriminate].
    injection Run7 as <- <-;split;[|reflexivity].
    unfold gt_fma_word;rewrite Computed;reflexivity.
  - exact (gm_tf32_steps cfg context (bm_arith_ids body) Context (bn_syntax nest) (bb_arith body) _ e6 memory types returned final aw bw acc
      Arith Yields (tc_word_constants_keep _ _ _ (Words ltac:(rewrite Kind;reflexivity)) Keep) Hav ValidA Hbv ValidB Hacc Vacc Run6).
Qed.

(** The leaf: [parent] knows the nest's values at batch [b], row [m] and column [n]. *)
Theorem bm_leaf_store : forall parent fuel memory after b m n aview bview oview,
  0<=b<cap -> 0<=m<bd_m d -> 0<=n<bd_n d ->
  bs_ok g (bm_entry_syms nest cols g) b m n 0 parent ->
  bs_ok g (bm_root_syms nest cols g) b m n 0 parent ->
  (forall init,wf_initial syntax=[init] -> parent init=Some (FloatingBinding (FloatBits Binary32 0))) ->
  (gm_roundedb arith=true -> tc_word_constants (gm_word_ids (gid_split (bm_arith_ids body))) parent) ->
  parent (bb_a body)=Some (FloatingMemrefBinding Binary32 aview) -> parent (bb_b body)=Some (FloatingMemrefBinding Binary32 bview) ->
  parent (wf_view syntax)=Some (FloatingMemrefBinding Binary32 oview) ->
  view_element oview=Store32 -> view_offset oview=0 -> view_strides oview=[1] ->
  eval_region_in_context fuel Index64 cfg context YieldExit [] (wf_column_region syntax) parent memory=Returned ([],after) ->
  exists allocation,memory (view_allocation oview)=Some allocation /\
  after=subgroup_output_memory memory (view_allocation oview) allocation
    (write_bytes (allocation_cells allocation) (4*bd_c_index d b m n)
      (encode_integer (config_byte_order cfg) Store32
        (bm_chain d arith (tc_load_word cfg context memory aview) (tc_load_word cfg context memory bview) b m n))).
Proof.
  intros entry fuel memory after b m n aview bview oview B M N OkEntry OkRoot Hinit0 Hwords0 Ha0 Hb0 Hout0 Element Offset Strides Run.
  unfold syntax in *.
  pose proof (bm_atoms_of _ _ _ _ _ _ _ _ Sizes B M N) as Atoms.
  unfold wf_column_region in Run.
  destruct (successful_pure_prefix_entry _ _ _ _ _ _ _ _ _ _ _ _ Context (bm_scalars_pure _ (bmf_column _ _ _ _ Facts)) Run)
    as [f0 [parent [P0 Run0]]];clear Run.
  pose proof (bs_run_ok _ _ _ _ _ _ _ _ _ _ _ Context Atoms OkEntry P0) as Ok.
  change (bs_ok g (bm_leaf_syms nest cols g) b m n 0 parent) in Ok.
  pose proof (tc_pure_keeps _ _ _ _ P0) as KP.
  assert (Constant:forall id c,In (id,bl_const c) (bm_root_syms nest cols g) -> 0<=c<bd_limit ->
    parent id=Some (ScalarBinding (Bits Index c))).
  { intros id c Member Range;apply KP;rewrite (OkRoot _ _ Member).
    unfold bl_value,bl_const;cbn [bl_b bl_q bl_m bl_n bl_k bl_c].
    replace (0*b+0*(b/g)+0*m+0*n+0*0+c) with c by ring;rewrite bm_bits_small by exact Range;reflexivity. }
  assert (Hzero:=Constant _ _ (bmf_zero _ _ _ _ Facts) ltac:(unfold bd_limit;lia)).
  assert (Hone:=Constant _ _ (bmf_one _ _ _ _ Facts) ltac:(unfold bd_limit;lia)).
  assert (KR:0<bd_k d<bd_limit) by (destruct Sizes;lia).
  assert (Hcount:=Constant _ _ (bmf_count _ _ _ _ Facts) ltac:(lia)).
  pose proof (KP _ _ Ha0) as Ha;pose proof (KP _ _ Hb0) as Hb;pose proof (KP _ _ Hout0) as Hout.
  destruct (subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ Run0) as [f1 [local [state [_ [Fold After]]]]];clear Run0.
  unfold wf_fold_instruction in Fold.
  assert (CountRange:0<=bd_k d<scalar_half Index64 Index)
    by (change (scalar_half Index64 Index) with 9223372036854775808;unfold bd_limit in KR;lia).
  destruct (warp_fold_unit_loop _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (bd_k d) _ _ Hzero Hcount Hone CountRange Fold)
    as [values [out [Initial [Typed [Loop Results]]]]];clear Fold.
  destruct (bmf_initial _ _ _ _ Facts) as [init [Init _]].
  rewrite Init in Initial;cbn [lookup_bindings] in Initial;rewrite (KP _ _ (Hinit0 init Init)) in Initial;cbn [bind_execution] in Initial.
  injection Initial as <-.
  rewrite (bmf_arguments _ _ _ _ Facts) in Loop.
  match type of Loop with run_runtime_for _ _ _ ?body _ _ _ _ _=Returned _=>
    assert (BodyHyp:forall index acc returned next,0<=index<bd_k d -> floating_raw_valid Binary32 acc ->
      body index [tc_word_binding acc] memory=Returned (returned,next) ->
      returned=[tc_word_binding (bm_step d arith (tc_load_word cfg context memory aview) (tc_load_word cfg context memory bview)
        b m n index acc)] /\ next=memory) end.
  { intros index acc returned next IndexRange Valid Body.
    match type of Body with context[bind_runtime_values parent ?ids ?vals]=>
      destruct (bind_runtime_values parent ids vals) as [env|e| |e|e] eqn:Bind;cbn [bind_execution] in Body;try discriminate end.
    destruct (tc_bind_two _ _ _ _ _ _ Bind) as [Ht [Hacc Keep]].
    refine (bm_iteration _ env memory _ returned next b m n index acc aview bview B M N IndexRange _
      (fun E=>tc_word_constants_keep _ _ _ (tc_word_constants_keep _ _ _ (Hwords0 E) KP) Keep) Hacc Valid (Keep _ _ Ha) (Keep _ _ Hb) Body).
    apply bs_ok_cons.
    - apply (bs_frozen_ok bl_outputb g _ b m n 0 b m n index env (bmf_leaf_frozen _ _ _ _ Facts)
        ltac:(intros x E;apply bl_outputb_value;exact E)).
      exact (bs_ok_keeps _ _ _ _ _ _ _ _ Ok Keep).
    - etransitivity;[exact Ht|];unfold bl_value,bl_depth,bm_bits;cbn [bl_b bl_q bl_m bl_n bl_k bl_c].
      do 3 f_equal;ring. }
  assert (SeedValid:floating_raw_valid Binary32 0) by (unfold floating_raw_valid;cbn;lia).
  destruct (tc_unit_fold (floating_raw_valid Binary32) _ _ _ _ (bd_k d) (bm_step d arith (tc_load_word cfg context memory aview)
    (tc_load_word cfg context memory bview) b m n)
    memory 0 0 out state (fun index acc _=>gm_word_step_valid _ _ _ _) BodyHyp SeedValid Loop) as [Out State].
  subst state;rewrite Z.sub_0_r in Out.
  rewrite (bmf_results _ _ _ _ Facts) in Results;subst out.
  cbn [bind_runtime_values] in Results.
  destruct (bind_fresh parent (wf_value (bn_syntax nest)) _) as [bound|x| |x|x] eqn:BindSum;
    cbn [bind_execution] in Results;try discriminate.
  injection Results as <-.
  pose proof (tc_fresh _ _ _ _ BindSum) as Hsum;pose proof (tc_keeps_fresh _ _ _ _ BindSum) as K1.
  fold (bm_chain d arith (tc_load_word cfg context memory aview) (tc_load_word cfg context memory bview) b m n) in Hsum.
  set (word:=bm_chain d arith _ _ b m n) in *.
  unfold wf_after_fold in After.
  destruct (successful_pure_prefix_entry _ _ _ _ _ _ _ _ _ _ _ _ Context (bm_scalars_pure _ (bmf_tail _ _ _ _ Facts)) After)
    as [f2 [e2 [P2 Store]]];clear After.
  pose proof (bs_run_ok _ _ _ _ _ _ _ _ _ _ _ Context Atoms (bs_ok_keeps _ _ _ _ _ _ _ _ Ok K1) P2) as Ok2.
  pose proof (tc_pure_keeps _ _ _ _ P2) as K2.
  pose proof (Ok2 _ _ (bmf_c _ _ _ _ Facts)) as Hidx;unfold g in Hidx;rewrite bd_c_form_value in Hidx.
  pose proof (bd_c_index_range _ _ _ _ _ _ _ _ Sizes B M N) as CRange.
  rewrite bm_bits_small in Hidx by (destruct Sizes;lia).
  destruct (subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ Store) as [f3 [e3 [m3 [_ [I End]]]]];clear Store.
  destruct (subgroup_source_empty_end _ _ _ _ _ _ _ _ _ End) as [_ ->];clear End.
  unfold wf_store,eval_instruction_in_context in I;rewrite Context in I;cbn [bind_execution] in I.
  unfold lookup_runtime_view in I;rewrite (K2 _ _ (K1 _ _ Hout)) in I;cbn [bind_execution] in I.
  unfold lookup_binding in I;rewrite (K2 _ _ Hsum) in I;cbn [bind_execution] in I.
  cbn [lookup_scalars] in I;rewrite Hidx in I;cbn [bind_execution] in I.
  unfold tc_word_binding in I;cbn [bind_execution] in I.
  match type of I with context[eval_runtime_memref_store ?a ?b ?c ?d ?e ?f ?g]=>
    destruct (eval_runtime_memref_store a b c d e f g) as [written|x| |x|x] eqn:Written end;
    cbn [bind_execution] in I;try discriminate.
  injection I as _ <-.
  destruct (subgroup_fp32_store_effect _ _ _ _ _ _ _ Element Offset Strides Written)
    as [raw [allocation [Binding [Range [Present Final]]]]].
  injection Binding as <-.
  exists allocation;split;[exact Present|rewrite Final;reflexivity].
Qed.
End Leaf.
