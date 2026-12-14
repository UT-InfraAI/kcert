(** The complete pre-split GEMM source kernel (#798, part B2): every output
    event writes the declared pre-split chain [gps_bchain] of its row and
    column (the chain [gps_chain] over the B words of the row's batch, L1 #3;
    the workspace itself when the source is not batched), computed from the
    caller's initial workspace words, and nothing else changes
    ([gps_source_kernel_bytes], [gps_source_word_value]). *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat Lia Sorting.Permutation.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeTypes RuntimeStructured
 StructuredIR FloatingBits FloatingCompute FloatingValue FloatingOps RuntimeMemory.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding LaunchContext Memref MemoryEquivalence FiniteMemory.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Spec.machine Require Import OrderedTileGemm PresplitTf32Gemm.
From Kcert.Analyses.prefix Require Import PrefixExecution PurePrefix PurePrefixCorrespondence FloatingPrefixExecution.
From Kcert.Analyses.execution Require Import IterationControl.
From Kcert.Analyses.readonly Require Import ReadonlyAllocationLocalTransport.
From Kcert.Analyses.base Require Import NativeArgumentSeparation.
From Kcert.Analyses.correspondence Require Import OriginalInputOutputEvents.
From Kcert.Analyses.integer Require Import SubgroupSourceExecution I32SubgroupMemory I32SubgroupEpilogue SubgroupCallerViews
 SubgroupContractInputs SubgroupInputPositions.
From Kcert.Analyses.halfdot Require Import HalfDotLoopCoverage.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax WarpFoldSourceEvents WarpFoldWrites WarpFoldLaunch WarpFoldKernelBytes
 WarpFoldFoldRun.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate Tf32SourceSteps Tf32SourceFold Tf32SourceIteration Tf32SourcePrefix
 Tf32SourceEvent Tf32SourceKernel Tf32SourceValues.
From Kcert.Analyses.ordered_gemm Require Import GemmSourceTemplate GemmSourceIteration GemmSourcePrefix GemmSourceKernel
 GemmPresplitTemplate GemmPresplitIteration.
Import ListNotations.
Open Scope Z_scope.

Section Event.
Variable syntax:warp_fold_syntax.
Variable ids:gps_ids.
Variable d:gps_dims.
Variable cfg:byte_memory_config.
Variable context:thread_execution_context.
Hypothesis Facts:gps_source_facts syntax ids d.
Hypothesis Context:check_execution_context Index64 context=Returned tt.

Definition gps_event_step memory aview bview abase pitch alo blo bb c t acc :=
  gps_step (tc_load_word cfg context memory aview (abase+t)) (tc_load_word cfg context memory aview (abase+t+alo))
    (tc_load_word cfg context memory bview (bb+c*pitch+t)) (tc_load_word cfg context memory bview (bb+c*pitch+t+blo)) acc.
Definition gps_event_word memory aview bview kact abase pitch alo blo bb c :=
  tc_zfold (gps_event_step memory aview bview abase pitch alo blo bb c) 0 (Z.to_nat kact) 0.

Theorem gps_event_store : forall parent fuel memory after kact abase pitch n alo blo bb cbase c aview bview oview,
  parent (wf_zero syntax)=Some (ScalarBinding (Bits Index 0)) -> parent (wf_one syntax)=Some (ScalarBinding (Bits Index 1)) ->
  parent (wf_count syntax)=Some (ScalarBinding (Bits Index kact)) ->
  parent (gid_columns (gpi_core ids))=Some (ScalarBinding (Bits Index n)) ->
  parent (gid_abase (gpi_core ids))=Some (ScalarBinding (Bits Index abase)) ->
  parent (gid_pitch (gpi_core ids))=Some (ScalarBinding (Bits Index pitch)) ->
  parent (gpi_alo ids)=Some (ScalarBinding (Bits Index alo)) ->
  parent (gpi_blo ids)=Some (ScalarBinding (Bits Index blo)) ->
  parent (gid_cbase (gpi_core ids))=Some (ScalarBinding (Bits Index cbase)) ->
  parent (wf_column syntax)=Some (ScalarBinding (Bits Index c)) ->
  (gpi_batched ids=true -> parent (gid_bbat (gpi_core ids))=Some (ScalarBinding (Bits Index bb))) ->
  (gpi_batched ids=false -> bb=0) ->
  (forall init,wf_initial syntax=[init] -> parent init=Some (FloatingBinding (FloatBits Binary32 0))) ->
  tc_word_constants (gm_word_ids (gid_split (gpi_core ids))) parent ->
  parent (gid_a (gpi_core ids))=Some (FloatingMemrefBinding Binary32 aview) ->
  parent (gid_b (gpi_core ids))=Some (FloatingMemrefBinding Binary32 bview) ->
  parent (wf_view syntax)=Some (FloatingMemrefBinding Binary32 oview) ->
  view_element oview=Store32 -> view_offset oview=0 -> view_strides oview=[1] ->
  0<=kact<scalar_half Index64 Index -> 0<=abase -> 0<=pitch -> 0<=n -> 0<=alo -> 0<=blo -> 0<=bb -> 0<=cbase -> 0<=c ->
  abase+kact+alo<scalar_half Index64 Index -> bb+c*pitch+kact+blo<scalar_half Index64 Index ->
  cbase+c<scalar_half Index64 Index ->
  eval_region_in_context fuel Index64 cfg context YieldExit [] (wf_column_region syntax) parent memory=Returned ([],after) ->
  exists allocation,memory (view_allocation oview)=Some allocation /\
  after=subgroup_output_memory memory (view_allocation oview) allocation
    (write_bytes (allocation_cells allocation) (4*(cbase+c))
      (encode_integer (config_byte_order cfg) Store32 (gps_event_word memory aview bview kact abase pitch alo blo bb c))).
Proof.
  intros parent fuel memory after kact abase pitch n alo blo bb cbase c aview bview oview Hzero Hone Hcount Hn Habase Hpitch
    Halo Hblo Hcbase Hc Hbb Bb0 Hinit Hwords Ha Hb Hout Element Offset Strides K0 A0 P0 N0 AL0 BL0 BB0 CB0 C0 ABound BBound
    OutputBound Run.
  change (scalar_half Index64 Index) with 9223372036854775808 in *.
  unfold wf_column_region in Run;rewrite (gpf_column _ _ _ Facts) in Run;cbn [fold_right] in Run.
  destruct (subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ Run) as [f1 [local [state [_ [Fold After]]]]];clear Run.
  unfold wf_fold_instruction in Fold.
  assert (CountRange:0<=kact<scalar_half Index64 Index) by (change (scalar_half Index64 Index) with 9223372036854775808;lia).
  destruct (warp_fold_unit_loop _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ kact _ _ Hzero Hcount Hone CountRange Fold)
    as [values [out [Initial [Typed [Loop Results]]]]];clear Fold.
  destruct (gpf_initial _ _ _ Facts) as [init [Init _]].
  rewrite Init in Initial;cbn [lookup_bindings] in Initial;rewrite (Hinit init Init) in Initial;cbn [bind_execution] in Initial.
  injection Initial as <-.
  rewrite (gpf_arguments _ _ _ Facts) in Loop.
  set (acc_id:=nth 0 (wf_arguments syntax) 0%nat) in Loop.
  match type of Loop with run_runtime_for _ _ _ ?body _ _ _ _ _=Returned _=>
    assert (BodyHyp:forall index acc returned next,0<=index<kact -> floating_raw_valid Binary32 acc ->
      body index [tc_word_binding acc] memory=Returned (returned,next) ->
      returned=[tc_word_binding (gps_event_step memory aview bview abase pitch alo blo bb c index acc)] /\ next=memory) end.
  { intros index acc returned next IndexRange Valid Body.
    destruct (bind_runtime_values parent [wf_induction syntax;acc_id] [ScalarBinding (make_bits Index64 Index index);
      tc_word_binding acc]) as [env|e| |e|e] eqn:Bind;cbn [bind_execution] in Body;try discriminate.
    destruct (tc_bind_two _ _ _ _ _ _ Bind) as [Ht [Hacc Keep]].
    rewrite tc_index_value in Ht by (change (scalar_half Index64 Index) with 9223372036854775808;lia).
    destruct (gps_iteration cfg context ids Context syntax _ env memory _ returned next index acc abase pitch n alo blo bb c
      aview bview (gpf_body _ _ _ Facts) (gpf_yields _ _ _ Facts) (gpf_bpitch _ _ _ Facts)
      (tc_word_constants_keep _ _ _ Hwords Keep) Ht Hacc Valid
      (Keep _ _ Habase) (Keep _ _ Hpitch) (Keep _ _ Hn) (Keep _ _ Halo) (Keep _ _ Hblo) (Keep _ _ Hc)
      (fun E=>Keep _ _ (Hbb E)) Bb0
      (Keep _ _ Ha) (Keep _ _ Hb) ltac:(lia) A0 P0 N0 AL0 BL0 BB0 C0
      ltac:(change (scalar_half Index64 Index) with 9223372036854775808;lia)
      ltac:(change (scalar_half Index64 Index) with 9223372036854775808;nia) Body) as [Returned Same].
    split;[rewrite Returned;reflexivity|exact Same]. }
  assert (SeedValid:floating_raw_valid Binary32 0) by (unfold floating_raw_valid;cbn;lia).
  destruct (tc_unit_fold (floating_raw_valid Binary32) _ _ _ _ kact (gps_event_step memory aview bview abase pitch alo blo bb c)
    memory 0 0 out state (fun index acc _=>gps_step_valid _ _ _ _ _) BodyHyp SeedValid Loop) as [Out State].
  subst state;rewrite Z.sub_0_r in Out.
  (* the fold result *)
  rewrite (gpf_results _ _ _ Facts) in Results;subst out.
  cbn [bind_runtime_values] in Results.
  destruct (bind_fresh parent (wf_value syntax) _) as [bound|x| |x|x] eqn:BindSum;
    cbn [bind_execution] in Results;try discriminate.
  injection Results as <-.
  pose proof (tc_fresh _ _ _ _ BindSum) as Hsum;pose proof (tc_keeps_fresh _ _ _ _ BindSum) as K1.
  set (word:=tc_zfold (gps_event_step memory aview bview abase pitch alo blo bb c) 0 (Z.to_nat kact) 0) in *.
  change (gps_event_word memory aview bview kact abase pitch alo blo bb c) with word.
  unfold wf_after_fold in After.
  pose proof (gpf_tail _ _ _ Facts) as Tail;cbn [gm_tail_template app] in Tail.
  (* the stored word is the fold result *)
  destruct (wf_tail syntax) as [|tail0 [|]];cbn [map] in Tail;try discriminate.
  injection Tail as Tail0.
  destruct (tc_erase_scalar_inv _ _ _ _ Tail0) as [o [-> [O Rs]]];cbn in O,Rs.
  cbn [fold_right] in After.
  destruct (subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ After) as [f2 [e2 [m2 [_ [I Store]]]]];clear After.
  destruct (tc_scalar_instruction _ _ _ _ _ _ _ _ _ _ _ Context I) as [vs [v [L [V [B ->]]]]];clear I.
  cbn [lookup_scalars] in L;rewrite (K1 _ _ Hcbase),(K1 _ _ Hc) in L;cbn [bind_execution] in L;injection L as <-.
  apply (tc_eval_binary _ _ Add) in V;[|exact O|cbn;tauto].
  rewrite Rs,tc_index_value in V by (cbn [tc_binary_value];change (scalar_half Index64 Index) with 9223372036854775808;lia).
  cbn [tc_binary_value] in V;subst v.
  pose proof (tc_fresh _ _ _ _ B) as Hidx;pose proof (tc_keeps_fresh _ _ _ _ B) as K2;clear B.
  destruct (subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ Store) as [f3 [e3 [m3 [_ [I End]]]]];clear Store.
  destruct (subgroup_source_empty_end _ _ _ _ _ _ _ _ _ End) as [_ ->];clear End.
  unfold wf_store,eval_instruction_in_context in I;rewrite Context in I;cbn [bind_execution] in I.
  unfold lookup_runtime_view in I;rewrite (K2 _ _ (K1 _ _ Hout)) in I;cbn [bind_execution] in I.
  unfold lookup_binding in I;rewrite (K2 _ _ Hsum) in I;cbn [bind_execution] in I.
  rewrite (gpf_index _ _ _ Facts) in I;cbn [lookup_scalars] in I;rewrite Hidx in I;cbn [bind_execution] in I.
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
End Event.

Section Kernel.
Variable syntax:warp_fold_syntax.
Variable ids:gps_ids.
Variable d:gps_dims.
Variable parameters:list (nat*runtime_type).
Variable out_position:nat.
Variable cfg:byte_memory_config.
Variable context:thread_execution_context.
Hypothesis Facts:gps_source_facts syntax ids d.
Hypothesis AView:subgroup_caller_fp32_viewb parameters (gid_a (gpi_core ids))=true.
Hypothesis BView:subgroup_caller_fp32_viewb parameters (gid_b (gpi_core ids))=true.
Hypothesis OutputView:subgroup_caller_fp32_viewb parameters (wf_view syntax)=true.
Hypothesis ReadViews:subgroup_parameter_read_views_checkb parameters out_position [gid_a (gpi_core ids);gid_b (gpi_core ids)]=true.
Hypothesis OutputAt:exists ty,nth_error parameters out_position=Some (wf_view syntax,ty).
Let pitch:=Z.of_nat (gpd_pitch d).
Let n:=Z.of_nat (gpd_columns d).
Let alo:=Z.of_nat (gpd_a_lo d).
Let blo:=Z.of_nat (gpd_b_lo d).
Let rb:=Z.of_nat (gpd_batch_rows d).
Let sb:=Z.of_nat (gpd_batch_stride d).

(** The source word of output element [idx = r*N + c]; [r/RB*SB] is [0] for an unbatched source ([RB = 0]). *)
Definition gps_source_word snapshot aview bview kact (idx:nat) : Z :=
  let r:=Z.of_nat idx/n in let c:=Z.of_nat idx mod n in
  gps_event_word cfg context snapshot aview bview kact (r*pitch) pitch alo blo (r/rb*sb) c.
Definition gps_source_payload snapshot aview bview kact (idx:nat) :=
  encode_integer (config_byte_order cfg) Store32 (gps_source_word snapshot aview bview kact idx).

(** Size bound: every index the source computes stays below [2^62]. *)
Definition gps_source_sizes rows kact :=
  pitch+n+alo+blo+rows+rows*pitch+rows*n+n+kact+n*pitch+rows*sb+rb+sb<4611686018427387904.

(** The batch offset of a row is at most [r*SB]. *)
Lemma gps_batch_offset_bound : forall x q y,0<=x -> 0<=q -> 0<=y -> 0<=x/q*y<=x*y.
Proof.
  intros x q y R B S;destruct (Z.eq_dec q 0) as [->|Nz];[rewrite Zdiv_0_r;nia|].
  assert (0<=x/q<=x) by (split;[apply Z.div_pos;lia|apply Z.div_le_upper_bound;nia]);nia.
Qed.

Theorem gps_source_event_writes : forall env root snapshot schema values entries output_view aview bview rows kact events memory final,
  input_contract_valid Index64 cfg (map snd parameters) schema values entries ->
  native_argument_noaliasb (map snd parameters) schema out_position=true ->
  parameter_environment parameters values env -> argument_view values out_position=Some output_view ->
  check_execution_context Index64 context=Returned tt ->
  env (gid_a (gpi_core ids))=Some (FloatingMemrefBinding Binary32 aview) ->
  env (gid_b (gpi_core ids))=Some (FloatingMemrefBinding Binary32 bview) ->
  env (wf_count syntax)=Some (ScalarBinding (Bits Index kact)) ->
  eval_pure_prefix Index64 context (wf_root syntax) env=Returned root ->
  wf_chain syntax cfg context memory events final ->
  Forall (wf_event_capture syntax context root) events ->
  Forall (fun event=>0<=wf_event_row event<rows /\ 0<=wf_event_column event<n) events ->
  0<=rows -> 0<=kact -> gps_source_sizes rows kact ->
  subgroup_unchanged_inputs (view_allocation output_view) memory snapshot ->
  Forall (wf_event_write (view_allocation output_view) n (gps_source_payload snapshot aview bview kact)) events /\
  subgroup_unchanged_inputs (view_allocation output_view) final snapshot.
Proof.
  intros env root snapshot schema values entries output_view aview bview rows kact events memory final Contract Noalias Parameters
    Output Context Ha Hb Hcount Root Chain.
  assert (RootKept:tc_keeps env root) by exact (tc_pure_keeps _ _ _ _ Root).
  assert (RootParameters:parameter_environment parameters values root)
    by (eapply parameter_environment_preserved;[intros id value Known;exact (RootKept _ _ Known)|exact Parameters]).
  assert (Constant:forall id value,tc_constant_is (wf_root syntax) id Index value=true ->
    root id=Some (ScalarBinding (make_bits Index64 Index value))).
  { intros id value Is;unfold tc_constant_is in Is.
    destruct (tc_root_constant (wf_root syntax) id Index) as [found|] eqn:Found;[|discriminate].
    apply Z.eqb_eq in Is;subst found.
    destruct (tc_root_constant_member _ _ _ _ (gpf_root _ _ _ Facts) Found) as [instruction [Member Binding]].
    exact (tc_root_prefix _ _ _ _ Context (gpf_root _ _ _ Facts) Root _ _ _ Member Binding). }
  assert (Small:forall value,0<=value<4611686018427387904 -> make_bits Index64 Index value=Bits Index value).
  { intros value Range;unfold make_bits;rewrite normalize_bits_small;[reflexivity|].
    change (scalar_modulus Index64 Index) with 18446744073709551616;lia. }
  assert (N0:0<n) by (unfold n;pose proof (gpf_columns_positive _ _ _ Facts);lia).
  assert (P0:0<=pitch) by (unfold pitch;lia).
  assert (AL0:0<=alo) by (unfold alo;lia).
  assert (BL0:0<=blo) by (unfold blo;lia).
  assert (RZero:root (wf_zero syntax)=Some (ScalarBinding (Bits Index 0))) by (rewrite (Constant _ _ (gpf_zero _ _ _ Facts));reflexivity).
  assert (ROne:root (wf_one syntax)=Some (ScalarBinding (Bits Index 1))) by (rewrite (Constant _ _ (gpf_one _ _ _ Facts));reflexivity).
  assert (RCount:root (wf_count syntax)=Some (ScalarBinding (Bits Index kact))) by exact (RootKept _ _ Hcount).
  induction Chain as [memory|event following final Execute Chain IH];intros Captures Bounds Rows Kact Sizes Frame.
  - split;[constructor|exact Frame].
  - inversion Captures as [|? ? Capture TailCaptures];subst.
    inversion Bounds as [|? ? Bound TailBounds];subst;destruct Bound as [RowBound ColumnBound].
    unfold wf_event_capture,wf_column_capture in Capture.
    set (row:=wf_event_row event) in *;set (column:=wf_event_column event) in *.
    unfold gps_source_sizes in Sizes.
    assert (RP:row*pitch<=rows*pitch) by (apply Z.mul_le_mono_nonneg_r;lia).
    assert (RN:row*n+n<=rows*n) by (pose proof (Z.mul_le_mono_nonneg_r (row+1) rows n ltac:(lia) ltac:(lia));lia).
    assert (CP:column*pitch<=n*pitch) by (apply Z.mul_le_mono_nonneg_r;lia).
    assert (RP0:0<=row*pitch) by nia;assert (RN0:0<=row*n) by nia;assert (CP0:0<=column*pitch) by nia.
    destruct (bind_fresh root (wf_row syntax) (ScalarBinding (make_bits Index64 Index row))) as [entered| | | |] eqn:Entered;
      cbn [bind_execution] in Capture;try discriminate.
    destruct (eval_pure_prefix Index64 context (wf_row_prefix syntax) entered) as [rowenv| | | |] eqn:RowEnv;
      cbn [bind_execution] in Capture;try discriminate.
    pose proof (tc_keeps_fresh _ _ _ _ Entered) as KE.
    assert (Hrow:entered (wf_row syntax)=Some (ScalarBinding (Bits Index row))).
    { rewrite (bind_fresh_lookup _ _ _ _ Entered),Small by lia;reflexivity. }
    assert (Hpitch:root (gid_pitch (gpi_core ids))=Some (ScalarBinding (Bits Index pitch))).
    { rewrite (Constant _ _ (gpf_pitch _ _ _ Facts)),Small by lia;reflexivity. }
    assert (Hn:root (gid_columns (gpi_core ids))=Some (ScalarBinding (Bits Index n))).
    { rewrite (Constant _ _ (gpf_columns_constant _ _ _ Facts)),Small by lia;reflexivity. }
    assert (Halo:root (gpi_alo ids)=Some (ScalarBinding (Bits Index alo))).
    { rewrite (Constant _ _ (gpf_a_lo _ _ _ Facts)),Small by lia;reflexivity. }
    assert (Hblo:root (gpi_blo ids)=Some (ScalarBinding (Bits Index blo))).
    { rewrite (Constant _ _ (gpf_b_lo _ _ _ Facts)),Small by lia;reflexivity. }
    (* the batch constants of a batched source (L1 #3) *)
    assert (Hrb:gpi_batched ids=true -> root (gid_brows (gpi_core ids))=Some (ScalarBinding (Bits Index rb))).
    { intros E;pose proof (gpf_batch _ _ _ Facts) as Bt;rewrite E in Bt;destruct Bt as [R _].
      rewrite (Constant _ _ R),Small by (unfold rb;lia);reflexivity. }
    assert (Hsb:gpi_batched ids=true -> root (gid_bstride (gpi_core ids))=Some (ScalarBinding (Bits Index sb))).
    { intros E;pose proof (gpf_batch _ _ _ Facts) as Bt;rewrite E in Bt;destruct Bt as [_ [S _]].
      rewrite (Constant _ _ S),Small by (unfold sb;lia);reflexivity. }
    assert (Rb:gpi_batched ids=true -> 0<rb).
    { intros E;pose proof (gpf_batch _ _ _ Facts) as Bt;rewrite E in Bt;destruct Bt as [_ [_ P]];unfold rb;lia. }
    assert (Unbatched:gpi_batched ids=false -> row/rb*sb=0).
    { intros E;pose proof (gpf_batch _ _ _ Facts) as Bt;rewrite E in Bt;destruct Bt as [R _].
      unfold rb;rewrite R;cbn [Z.of_nat];rewrite Zdiv_0_r;lia. }
    assert (RB0:0<=rb) by (unfold rb;lia);assert (SB0:0<=sb) by (unfold sb;lia).
    destruct (gps_batch_offset_bound row rb sb ltac:(lia) RB0 SB0) as [BB0 BBr].
    assert (RS:row*sb<=rows*sb) by (apply Z.mul_le_mono_nonneg_r;lia).
    destruct (gm_row_prefix (gps_bform (gpi_batched ids)) syntax (gpi_core ids) context entered rowenv row pitch n rb sb 0 Context
      (gpf_row _ _ _ Facts) Hrow (KE _ _ Hpitch) (KE _ _ Hn)
      (fun E=>KE _ _ (Hrb E)) (fun E=>KE _ _ (Hsb E)) Rb (fun E=>ltac:(discriminate E))
      (fun E=>ltac:(discriminate E))
      ltac:(change (scalar_half Index64 Index) with 9223372036854775808;lia) P0 ltac:(lia) RB0 SB0 ltac:(lia)
      ltac:(unfold gm_a_row_term,gm_abase,gm_at_row;cbn [gps_bform gf_at gf_ab andb negb];
        change (scalar_half Index64 Index) with 9223372036854775808;lia) RowEnv)
      as [KR [Habase [Hbbat Hcbase]]].
    specialize (Habase eq_refl);unfold gm_abase in Habase;cbn [gps_bform gf_ab] in Habase.
    pose proof (tc_keeps_fresh _ _ _ _ Capture) as KC.
    set (parent:=wf_event_env event) in *.
    assert (Kept:tc_keeps root parent) by (intros id value Known;apply KC,KR,KE,Known).
    assert (Hc:parent (wf_column syntax)=Some (ScalarBinding (Bits Index column))).
    { rewrite (bind_fresh_lookup _ _ _ _ Capture),Small by lia;reflexivity. }
    assert (ParentParameters:parameter_environment parameters values parent)
      by (eapply parameter_environment_preserved;[intros id value Known;exact (Kept _ _ Known)|exact RootParameters]).
    destruct (subgroup_caller_fp32_view _ _ _ _ _ _ _ _ Contract ParentParameters OutputView)
      as [actual [ParentView [Width [Offset Strides]]]].
    assert (SameOutput:actual=output_view).
    { destruct OutputAt as [ty At].
      destruct (ParentParameters _ _ _ At) as [binding [Value Known]].
      rewrite ParentView in Known;injection Known as <-.
      unfold argument_view in Output;rewrite Value in Output;injection Output as Same;exact Same. }
    subst actual.
    (* the source loads only read inputs separated from the output *)
    assert (InputsApart:forall id view,In id [gid_a (gpi_core ids);gid_b (gpi_core ids)] ->
      env id=Some (FloatingMemrefBinding Binary32 view) -> view_allocation view<>view_allocation output_view).
    { intros id view Member Known.
      exact (subgroup_parameter_read_view_separated _ _ _ _ _ _ _ _ _ _ _ Contract Noalias Parameters Output ReadViews
        id _ view Member Known eq_refl). }
    assert (FrameA:wf_event_before event (view_allocation aview)=snapshot (view_allocation aview))
      by (apply Frame;apply (InputsApart _ _ (or_introl eq_refl) Ha)).
    assert (FrameB:wf_event_before event (view_allocation bview)=snapshot (view_allocation bview))
      by (apply Frame;apply (InputsApart _ _ (or_intror (or_introl eq_refl)) Hb)).
    destruct (gpf_initial _ _ _ Facts) as [init [Init InitZero]].
    assert (HInit:root init=Some (FloatingBinding (FloatBits Binary32 0))).
    { exact (tc_root_prefix _ _ _ _ Context (gpf_root _ _ _ Facts) Root _ init _ (tc_root_float_zero_member _ _ InitZero) eq_refl). }
    (* the word constants of the four roundings *)
    assert (Words:tc_word_constants (gm_word_ids (gid_split (gpi_core ids))) parent).
    { pose proof (gpf_split _ _ _ Facts) as Checked;unfold gm_split_checkb in Checked;cbv zeta in Checked.
      repeat rewrite Bool.andb_true_iff in Checked;destruct Checked as [[[[Mag Inf] Half] Keep] Nan].
      assert (Word:forall id value,tc_constant_is (wf_root syntax) id (Integer W32) value=true -> 0<=value<4294967296 ->
        parent id=Some (ScalarBinding (Bits (Integer W32) value))).
      { intros id value Is Range;unfold tc_constant_is in Is.
        destruct (tc_root_constant (wf_root syntax) id (Integer W32)) as [found|] eqn:Found;[|discriminate].
        apply Z.eqb_eq in Is;subst found.
        destruct (tc_root_constant_member _ _ _ _ (gpf_root _ _ _ Facts) Found) as [instruction [Member Binding]].
        apply Kept;rewrite (tc_root_prefix _ _ _ _ Context (gpf_root _ _ _ Facts) Root _ _ _ Member Binding).
        rewrite tc_make_word_small by lia;reflexivity. }
      constructor;cbn [gm_word_ids tid_mag tid_inf tid_half tid_keep tid_nan];apply Word;
        first [assumption|lia]. }
    destruct (gps_event_store syntax ids d cfg context Facts Context parent (wf_event_fuel event) (wf_event_before event)
      (wf_event_after event) kact (row*pitch) pitch n alo blo (row/rb*sb) (row*n) column aview bview output_view
      (Kept _ _ RZero) (Kept _ _ ROne) (Kept _ _ RCount) (Kept _ _ Hn) (KC _ _ Habase) (Kept _ _ Hpitch)
      (Kept _ _ Halo) (Kept _ _ Hblo) (KC _ _ Hcbase) Hc (fun E=>KC _ _ (Hbbat E)) Unbatched
      ltac:(intros i E;rewrite Init in E;injection E as <-;exact (Kept _ _ HInit)) Words
      (Kept _ _ (RootKept _ _ Ha)) (Kept _ _ (RootKept _ _ Hb)) ParentView Width Offset Strides
      ltac:(change (scalar_half Index64 Index) with 9223372036854775808;lia)
      RP0 P0 ltac:(lia) AL0 BL0 BB0 RN0 ltac:(lia)
      ltac:(change (scalar_half Index64 Index) with 9223372036854775808;lia)
      ltac:(change (scalar_half Index64 Index) with 9223372036854775808;lia)
      ltac:(change (scalar_half Index64 Index) with 9223372036854775808;lia)
      Execute) as [allocation [Present Written]].
    assert (Write:wf_event_write (view_allocation output_view) n (gps_source_payload snapshot aview bview kact) event).
    { exists allocation;split;[exact Present|rewrite Written].
      unfold wf_event_output;fold row column.
      rewrite Z2Nat.id by lia.
      remember (gps_event_word cfg context (wf_event_before event) aview bview kact (row*pitch) pitch alo blo (row/rb*sb) column)
        as W eqn:EW.
      f_equal;f_equal.
      unfold gps_source_payload,gps_source_word;rewrite Z2Nat.id by lia.
      replace ((row*n+column)/n) with row by (apply Z.div_unique with (r:=column);lia).
      replace ((row*n+column) mod n) with column by (apply Z.mod_unique with (q:=row);lia).
      f_equal;rewrite EW;unfold gps_event_word;apply tc_zfold_ext;intros t a;unfold gps_event_step.
      rewrite !(tc_load_word_frame _ _ _ _ aview _ FrameA),!(tc_load_word_frame _ _ _ _ bview _ FrameB);reflexivity. }
    assert (NextFrame:subgroup_unchanged_inputs (view_allocation output_view) (wf_event_after event) snapshot).
    { intros id Different;rewrite Written;unfold subgroup_output_memory;rewrite replace_allocation_other by exact Different.
      apply Frame;exact Different. }
    destruct (IH TailCaptures TailBounds Rows Kact Sizes NextFrame) as [Writes FinalFrame].
    split;[constructor;[exact Write|exact Writes]|exact FinalFrame].
Qed.

(** The complete source run: the caller memory with every output element
    [idx < rows*N] replaced by its declared source word. *)
Theorem gps_source_kernel_bytes : forall env schema values entries output_view aview bview rows kact fuel returned final,
  input_contract_valid Index64 cfg (map snd parameters) schema values entries ->
  native_argument_noaliasb (map snd parameters) schema out_position=true ->
  parameter_environment parameters values env -> argument_view values out_position=Some output_view ->
  check_execution_context Index64 context=Returned tt ->
  env (gid_a (gpi_core ids))=Some (FloatingMemrefBinding Binary32 aview) ->
  env (gid_b (gpi_core ids))=Some (FloatingMemrefBinding Binary32 bview) ->
  env (wf_rows syntax)=Some (ScalarBinding (Bits Index rows)) -> 0<=rows ->
  env (wf_count syntax)=Some (ScalarBinding (Bits Index kact)) -> 0<=kact ->
  gps_source_sizes rows kact ->
  eval_region_in_context fuel Index64 cfg context ReturnExit [] (wf_kernel syntax) env (listed_memory entries)=Returned (returned,final) ->
  returned=[] /\ exists allocation,listed_memory entries (view_allocation output_view)=Some allocation /\
  byte_memory_equiv final (subgroup_output_memory (listed_memory entries) (view_allocation output_view) allocation
    (warp_fold_reference_cells (gps_source_payload (listed_memory entries) aview bview kact) (seq 0 (Z.to_nat (rows*n)))
      (allocation_cells allocation))).
Proof.
  intros env schema values entries output_view aview bview rows kact fuel returned final Contract Noalias Parameters Output Context
    Ha Hb Rows RowsNonnegative Count CountNonnegative Sizes Run.
  unfold wf_kernel in Run.
  destruct (successful_pure_prefix_entry _ _ _ _ _ _ _ _ _ _ _ _ Context (gm_root_constants_pure _ (gpf_root _ _ _ Facts)) Run)
    as [remaining [root [Root Tail]]].
  assert (Constant:forall id value,tc_constant_is (wf_root syntax) id Index value=true ->
    root id=Some (ScalarBinding (make_bits Index64 Index value))).
  { intros id value Is;unfold tc_constant_is in Is.
    destruct (tc_root_constant (wf_root syntax) id Index) as [found|] eqn:Found;[|discriminate].
    apply Z.eqb_eq in Is;subst found.
    destruct (tc_root_constant_member _ _ _ _ (gpf_root _ _ _ Facts) Found) as [instruction [Member Binding]].
    exact (tc_root_prefix _ _ _ _ Context (gpf_root _ _ _ Facts) Root _ _ _ Member Binding). }
  assert (N0:0<n) by (unfold n;pose proof (gpf_columns_positive _ _ _ Facts);lia).
  unfold gps_source_sizes in Sizes.
  assert (0<=pitch) by (unfold pitch;lia).
  assert (0<=alo) by (unfold alo;lia);assert (0<=blo) by (unfold blo;lia).
  assert (0<=rows*pitch) by (apply Z.mul_nonneg_nonneg;lia).
  assert (0<=rows*n) by (apply Z.mul_nonneg_nonneg;lia).
  assert (0<=n*pitch) by (apply Z.mul_nonneg_nonneg;lia).
  assert (Zero:root (wf_zero syntax)=Some (ScalarBinding (Bits Index 0))) by (rewrite (Constant _ _ (gpf_zero _ _ _ Facts));reflexivity).
  assert (One:root (wf_one syntax)=Some (ScalarBinding (Bits Index 1))) by (rewrite (Constant _ _ (gpf_one _ _ _ Facts));reflexivity).
  assert (Columns:root (wf_columns syntax)=Some (ScalarBinding (Bits Index n))).
  { rewrite (gpf_columns _ _ _ Facts),(Constant _ _ (gpf_columns_constant _ _ _ Facts));unfold make_bits;rewrite normalize_bits_small;
      [reflexivity|].
    change (scalar_modulus Index64 Index) with 18446744073709551616;fold n;lia. }
  assert (RootRows:root (wf_rows syntax)=Some (ScalarBinding (Bits Index rows)))
    by (eapply pure_prefix_preserves_existing;[exact Root|exact Rows]).
  assert (RowsRange:0<=rows<scalar_half Index64 Index).
  { change (scalar_half Index64 Index) with 9223372036854775808.
    pose proof (Z.mul_le_mono_nonneg_l 1 n rows ltac:(lia) ltac:(lia));lia. }
  assert (ColumnsHalf:0<=n<scalar_half Index64 Index) by (change (scalar_half Index64 Index) with 9223372036854775808;lia).
  assert (RowPure:forallb pure_prefix_instruction (wf_row_prefix syntax)=true).
  { assert (Erase:forall l,forallb pure_prefix_instruction (map tc_erase l)=forallb pure_prefix_instruction l).
    { induction l as [|i rest IH];[reflexivity|cbn;rewrite IH;destruct i;reflexivity]. }
    rewrite <-Erase,(gpf_row _ _ _ Facts);destruct (gpi_batched ids);reflexivity. }
  destruct (wf_kernel_tail_events syntax cfg context root remaining (listed_memory entries) returned final rows n Context
    RowPure Zero One RootRows RowsRange Columns ColumnsHalf Tail) as [Returned [events [Chain [Captures Coordinates]]]].
  pose proof (wf_event_bounds _ _ _ RowsNonnegative (ltac:(lia):0<=n) Coordinates) as Bounds.
  pose proof (wf_coordinates_complete _ _ _ RowsNonnegative (ltac:(lia):0<=n) Coordinates) as Coverage.
  destruct (gps_source_event_writes env root (listed_memory entries) schema values entries output_view aview bview rows kact events
    (listed_memory entries) final Contract Noalias Parameters Output Context Ha Hb Count Root Chain Captures Bounds RowsNonnegative
    CountNonnegative ltac:(unfold gps_source_sizes;exact Sizes) ltac:(intros id Different;reflexivity)) as [Writes _].
  destruct (caller_argument_view_valid _ _ _ _ _ _ _ _ Contract Output) as [Global [Admission [allocation [Present Live]]]].
  split;[exact Returned|exists allocation;split;[exact Present|]].
  eapply wf_source_complete_bytes;[exact Chain|exact Writes|exact Present| |intros;apply encode_integer_length].
  rewrite Coverage,Z2Nat.inj_mul by lia;apply Permutation_refl.
Qed.
End Kernel.

(** The source word is the declared pre-split chain over the caller's initial
    workspace words: the chain of its row over the B words of the row's batch
    ([gps_bchain]; for an unbatched source, [RB = 0], the workspace itself). *)
Theorem gps_source_word_value : forall d rows_cap cfg context memory aview bview kact idx,
  (0<gpd_columns d)%nat ->
  gps_source_word d cfg context memory aview bview (Z.of_nat kact) idx=
  gps_bchain (gps_machine_shape d rows_cap) (tc_view_words cfg context memory aview)
    (tc_view_words cfg context memory bview) kact (idx/gpd_columns d) (idx mod gpd_columns d).
Proof.
  intros d rows_cap cfg context memory aview bview kact idx N.
  unfold gps_source_word;cbv zeta.
  rewrite <-Nat2Z.inj_div,<-Nat2Z.inj_mod,<-Nat2Z.inj_div,<-Nat2Z.inj_mul.
  unfold gps_event_word,gps_bchain,gps_chain.
  change 0 with (Z.of_nat 0) at 1;rewrite tc_zfold_seq,Nat2Z.id.
  apply tc_fold_left_ext;intros acc t.
  unfold gps_event_step,tc_view_words,gps_b_at,gps_b_batch,gps_a_index,gps_b_index;
    cbn [gps_machine_shape gps_pitch gps_columns gps_a_lo gps_b_lo gps_batch_rows gps_batch_stride].
  set (r:=(idx/gpd_columns d)%nat);set (c:=(idx mod gpd_columns d)%nat).
  f_equal;f_equal;lia.
Qed.
