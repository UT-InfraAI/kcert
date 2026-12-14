(** The complete ordered GEMM source kernel with a general epilogue: every
    output event writes the epilogue's word of the declared chain of its row
    and column, computed from the caller's initial words, and nothing else
    changes. Adapted from GemmSourceKernel.v through the projection's facts. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat Lia Sorting.Permutation.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeTypes RuntimeStructured
 StructuredIR FloatingBits FloatingValue FloatingOps RuntimeMemory.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding LaunchContext Memref MemoryEquivalence FiniteMemory.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Spec.machine Require Import OrderedTileGemm.
From Kcert.Analyses.prefix Require Import PrefixExecution PurePrefix PurePrefixCorrespondence FloatingPrefixExecution.
From Kcert.Analyses.execution Require Import IterationControl.
From Kcert.Analyses.readonly Require Import ReadonlyAllocationLocalTransport.
From Kcert.Analyses.base Require Import NativeArgumentSeparation.
From Kcert.Analyses.correspondence Require Import OriginalInputOutputEvents.
From Kcert.Analyses.integer Require Import SubgroupSourceExecution I32SubgroupMemory SubgroupCallerViews SubgroupContractInputs
 SubgroupInputPositions.
From Kcert.Analyses.halfdot Require Import HalfDotLoopCoverage.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax WarpFoldSourceEvents WarpFoldWrites WarpFoldLaunch WarpFoldKernelBytes.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate Tf32SourceSteps Tf32SourceFold Tf32SourceIteration Tf32SourcePrefix Tf32SourceEvent Tf32SourceKernel.
From Kcert.Analyses.ordered_gemm Require Import GemmSourceTemplate GemmSourceIteration GemmSourceFacts
 GemmSourcePrefix GemmSourceEvent GemmSourceKernel
 GemmEpilogueTemplate GemmEpilogueWord GemmEpilogueSource GemmEpilogueEvent.
Import ListNotations.
Open Scope Z_scope.

Section Kernel.
Variable f:gm_form.
Variable arith:gt_arithmetic.
Variable syntax:warp_fold_syntax.
Variable ids:gm_ids.
Variable d:gm_dims.
Variable parameters:list (nat*runtime_type).
Variable out_position:nat.
Variable cfg:byte_memory_config.
Variable context:thread_execution_context.
Variable epilogue:list structured_instruction.
Hypothesis Facts:ge_source_facts f arith syntax ids d epilogue.
Lemma FactsP:gm_source_facts f arith (ge_projection syntax ids) ids d.
Proof. exact (gef_gemm _ _ _ _ _ _ Facts). Qed.
(* The projection's facts, stated at the source's own fields. *)
Lemma Froot:tc_root_constantsb (wf_root syntax)=true.
Proof. exact (gsf_root _ _ _ _ _ FactsP). Qed.
Lemma Fzero:tc_constant_is (wf_root syntax) (wf_zero syntax) Index 0=true.
Proof. exact (gsf_zero _ _ _ _ _ FactsP). Qed.
Lemma Fone:tc_constant_is (wf_root syntax) (wf_one syntax) Index 1=true.
Proof. exact (gsf_one _ _ _ _ _ FactsP). Qed.
Lemma Fpitch:tc_constant_is (wf_root syntax) (gid_pitch ids) Index (Z.of_nat (gmd_pitch d))=true.
Proof. exact (gsf_pitch _ _ _ _ _ FactsP). Qed.
Lemma Fcolumns_constant:tc_constant_is (wf_root syntax) (gid_columns ids) Index (Z.of_nat (gmd_columns d))=true.
Proof. exact (gsf_columns_constant _ _ _ _ _ FactsP). Qed.
Lemma Fbpitch:gf_bt f=true -> tc_constant_is (wf_root syntax) (gid_bpitch ids) Index (Z.of_nat (gmd_bpitch d))=true.
Proof. exact (gsf_bpitch _ _ _ _ _ FactsP). Qed.
Lemma Fbrows:gf_batched f=true -> tc_constant_is (wf_root syntax) (gid_brows ids) Index (Z.of_nat (gmd_brows d))=true.
Proof. exact (gsf_brows _ _ _ _ _ FactsP). Qed.
Lemma Fbstride:gf_batched f=true -> tc_constant_is (wf_root syntax) (gid_bstride ids) Index (Z.of_nat (gmd_bstride d))=true.
Proof. exact (gsf_bstride _ _ _ _ _ FactsP). Qed.
Lemma Fbrows_positive:gf_batched f=true -> (0<gmd_brows d)%nat.
Proof. exact (gsf_brows_positive _ _ _ _ _ FactsP). Qed.
Lemma Fastride:gf_ab f=true -> tc_constant_is (wf_root syntax) (gid_astride ids) Index (Z.of_nat (gmd_astride d))=true.
Proof. exact (gsf_astride _ _ _ _ _ FactsP). Qed.
Lemma Fab_batched:gf_ab f=true -> gf_batched f=true.
Proof. exact (gsf_ab_batched _ _ _ _ _ FactsP). Qed.
Lemma Frow:map tc_erase (wf_row_prefix syntax)=gm_row_template f syntax ids.
Proof. exact (gsf_row _ _ _ _ _ FactsP). Qed.
Lemma Finitial:exists init,wf_initial syntax=[init] /\ tc_root_float_zero (wf_root syntax) init=true.
Proof. exact (gsf_initial _ _ _ _ _ FactsP). Qed.
Lemma Fsplit:gm_split_checkb arith (wf_root syntax) ids=true.
Proof. exact (gsf_split _ _ _ _ _ FactsP). Qed.
Lemma Fcolumns:wf_columns syntax=gid_columns ids.
Proof. exact (gsf_columns _ _ _ _ _ FactsP). Qed.
Lemma Fcolumns_positive:(0<gmd_columns d)%nat.
Proof. exact (gsf_columns_positive _ _ _ _ _ FactsP). Qed.
Hypothesis AView:subgroup_caller_fp32_viewb parameters (gid_a ids)=true.
Hypothesis BView:subgroup_caller_fp32_viewb parameters (gid_b ids)=true.
Hypothesis OutputView:subgroup_caller_fp32_viewb parameters (wf_view syntax)=true.
Hypothesis ReadViews:subgroup_parameter_read_views_checkb parameters out_position [gid_a ids;gid_b ids]=true.
Hypothesis OutputAt:exists ty,nth_error parameters out_position=Some (wf_view syntax,ty).
Hypothesis TailViews:forallb (subgroup_caller_fp32_viewb parameters) (ge_tail_views epilogue)=true.
Hypothesis TailRead:subgroup_parameter_read_views_checkb parameters out_position (ge_tail_views epilogue)=true.
Let pitch:=Z.of_nat (gmd_pitch d).
Let n:=Z.of_nat (gmd_columns d).
Let q:=Z.of_nat (gmd_bpitch d).
Let rb:=Z.of_nat (gmd_brows d).
Let sb:=Z.of_nat (gmd_bstride d).
Let sa:=Z.of_nat (gmd_astride d).

(** The source word of output element [idx = r*N + c]: the epilogue's word of the chain. *)
Definition ge_source_word load snapshot aview bview kact (idx:nat) : Z :=
  let r:=Z.of_nat idx/n in let c:=Z.of_nat idx mod n in
  ge_word (wf_root syntax) epilogue (ge_dot syntax) (wf_row syntax) (wf_column syntax) (Z.to_nat n) load (Z.to_nat r) (Z.to_nat c)
    (gm_event_word f arith cfg context snapshot aview bview kact (gm_abase f r pitch rb sa) r pitch (r/rb*sb) n q c).
Definition ge_source_payload load snapshot aview bview kact (idx:nat) :=
  encode_integer (config_byte_order cfg) Store32 (ge_source_word load snapshot aview bview kact idx).

(** An upper bound of the A row base of every row below [rows]. *)
Definition gm_a_bound rows :=
  if gm_at_row f then 0 else if gf_ab f then rows/rb*sa+(if gf_at f then rb else rb*pitch) else rows*pitch.
(** Size bound: every index the source computes stays below [2^62]. *)
Definition gm_source_sizes rows kact :=
  pitch+q+rb+sb+sa+rows+gm_a_bound rows+rows*n+n+kact+gm_a_word f (gm_a_bound rows) rows pitch kact+
  gm_b_word f (rows/rb*sb) n q n kact+rows/rb*sb<4611686018427387904.

Theorem ge_source_event_writes : forall env root snapshot schema values entries output_view aview bview rows kact events memory final,
  input_contract_valid Index64 cfg (map snd parameters) schema values entries ->
  native_argument_noaliasb (map snd parameters) schema out_position=true ->
  parameter_environment parameters values env -> argument_view values out_position=Some output_view ->
  check_execution_context Index64 context=Returned tt ->
  env (gid_a ids)=Some (FloatingMemrefBinding Binary32 aview) -> env (gid_b ids)=Some (FloatingMemrefBinding Binary32 bview) ->
  env (wf_count syntax)=Some (ScalarBinding (Bits Index kact)) ->
  eval_pure_prefix Index64 context (wf_root syntax) env=Returned root ->
  wf_chain syntax cfg context memory events final ->
  Forall (wf_event_capture syntax context root) events ->
  Forall (fun event=>0<=wf_event_row event<rows /\ 0<=wf_event_column event<n) events ->
  0<=rows -> 0<=kact -> gm_source_sizes rows kact ->
  subgroup_unchanged_inputs (view_allocation output_view) memory snapshot ->
  Forall (wf_event_write (view_allocation output_view) n
    (ge_source_payload (ge_event_load cfg context env snapshot) snapshot aview bview kact)) events /\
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
    destruct (tc_root_constant_member _ _ _ _ Froot Found) as [instruction [Member Binding]].
    exact (tc_root_prefix _ _ _ _ Context Froot Root _ _ _ Member Binding). }
  assert (Small:forall value,0<=value<4611686018427387904 -> make_bits Index64 Index value=Bits Index value).
  { intros value Range;unfold make_bits;rewrite normalize_bits_small;[reflexivity|].
    change (scalar_modulus Index64 Index) with 18446744073709551616;lia. }
  assert (N0:0<n) by (unfold n;pose proof Fcolumns_positive;lia).
  assert (P0:0<=pitch) by (unfold pitch;lia).
  assert (RZero:root (wf_zero syntax)=Some (ScalarBinding (Bits Index 0))) by (rewrite (Constant _ _ Fzero);reflexivity).
  assert (ROne:root (wf_one syntax)=Some (ScalarBinding (Bits Index 1))) by (rewrite (Constant _ _ Fone);reflexivity).
  assert (RCount:root (wf_count syntax)=Some (ScalarBinding (Bits Index kact))) by exact (RootKept _ _ Hcount).
  induction Chain as [memory|event following final Execute Chain IH];intros Captures Bounds Rows Kact Sizes Frame.
  - split;[constructor|exact Frame].
  - inversion Captures as [|? ? Capture TailCaptures];subst.
    inversion Bounds as [|? ? Bound TailBounds];subst;destruct Bound as [RowBound ColumnBound].
    unfold wf_event_capture,wf_column_capture in Capture.
    set (row:=wf_event_row event) in *;set (column:=wf_event_column event) in *.
    unfold gm_source_sizes in Sizes.
    assert (Q0:0<=q) by (unfold q;lia);assert (RB0:0<=rb) by (unfold rb;lia);assert (SB0:0<=sb) by (unfold sb;lia).
    assert (RP:row*pitch<=rows*pitch) by (apply Z.mul_le_mono_nonneg_r;lia).
    assert (RN:row*n+n<=rows*n) by (pose proof (Z.mul_le_mono_nonneg_r (row+1) rows n ltac:(lia) ltac:(lia));lia).
    assert (RP0:0<=row*pitch) by nia;assert (RN0:0<=row*n) by nia;assert (KN0:0<=kact*n) by nia.
    assert (RQ0:0<=row/rb*sb) by (apply Z.mul_nonneg_nonneg;[apply Z_div_nonneg_nonneg|];lia).
    assert (RQ:row/rb*sb<=rows/rb*sb).
    { apply Z.mul_le_mono_nonneg_r;[lia|].
      destruct (Z.eq_dec rb 0) as [Zero|Nonzero];[rewrite Zero,!Z.div_0_r;lia|apply Z.div_le_mono;lia]. }
    assert (SA0:0<=sa) by (unfold sa;lia).
    (* the A row base of [row] (#425: a batched A reads [(row/RB)*SA + (row mod RB)*P]) *)
    (* (#457: a batched transposed A reads [k*P + (row/RB)*SA + row mod RB]) *)
    assert (ABase:gm_at_row f=false -> 0<=gm_abase f row pitch rb sa<=gm_a_bound rows).
    { intros AtRow;unfold gm_abase,gm_a_bound;rewrite AtRow;destruct (gf_ab f) eqn:Ab;
        [|unfold gm_at_row in AtRow;rewrite Ab in AtRow;destruct (gf_at f);[discriminate|nia]].
      pose proof (Fbrows_positive (Fab_batched Ab)) as Rb;fold rb in Rb.
      assert (Rb':0<rb) by (unfold rb;lia).
      assert (D:row/rb<=rows/rb) by (apply Z.div_le_mono;lia).
      assert (D0:0<=row/rb) by (apply Z_div_nonneg_nonneg;lia).
      pose proof (Z.mod_pos_bound row rb Rb') as M.
      assert (DS:row/rb*sa<=rows/rb*sa) by (apply Z.mul_le_mono_nonneg_r;lia).
      assert (MP:row mod rb*pitch<=rb*pitch) by (apply Z.mul_le_mono_nonneg_r;lia).
      assert (MP0:0<=row mod rb*pitch) by nia.
      assert (DS0:0<=row/rb*sa) by nia.
      destruct (gf_at f);lia. }
    assert (ABase0:0<=gm_abase f row pitch rb sa).
    { unfold gm_abase;destruct (gf_ab f) eqn:Ab;[|nia].
      pose proof (Fbrows_positive (Fab_batched Ab)) as Rb.
      assert (Rb':0<rb) by (unfold rb;lia).
      pose proof (Z.mod_pos_bound row rb Rb');assert (0<=row/rb) by (apply Z_div_nonneg_nonneg;lia);destruct (gf_at f);nia. }
    assert (AtRowFalse:gf_at f=false \/ gf_ab f=true -> gm_at_row f=false).
    { unfold gm_at_row;intros [E|E];rewrite E;[reflexivity|apply Bool.andb_false_r]. }
    assert (AW:gm_a_word f (gm_abase f row pitch rb sa) row pitch kact<=gm_a_word f (gm_a_bound rows) rows pitch kact).
    { unfold gm_a_word;destruct (gf_at f) eqn:At;[destruct (gf_ab f) eqn:Ab;[|lia]|];
        specialize (ABase (AtRowFalse ltac:(tauto)));lia. }
    assert (BW:gm_b_word f (row/rb*sb) n q column kact<=gm_b_word f (rows/rb*sb) n q n kact)
      by (unfold gm_b_word,gm_b_inner;destruct (gf_bt f),(gf_batched f);nia).
    assert (AW0:0<=gm_a_word f (gm_abase f row pitch rb sa) row pitch kact).
    { unfold gm_a_word;destruct (gf_at f) eqn:At;[destruct (gf_ab f) eqn:Ab;[|nia]|];
        specialize (ABase (AtRowFalse ltac:(tauto)));nia. }
    assert (BW0:0<=gm_b_word f (row/rb*sb) n q column kact) by (unfold gm_b_word,gm_b_inner;destruct (gf_bt f),(gf_batched f);nia).
    assert (AR:gm_a_bound rows>=gm_a_row_term f row pitch rb sa).
    { unfold gm_a_row_term;destruct (gm_at_row f) eqn:AtRow;[unfold gm_a_bound;rewrite AtRow;lia|specialize (ABase eq_refl);lia]. }
    assert (AR0:0<=gm_a_row_term f row pitch rb sa).
    { unfold gm_a_row_term;destruct (gm_at_row f) eqn:AtRow;[lia|specialize (ABase eq_refl);lia]. }
    assert (RowSmall:gm_a_row_term f row pitch rb sa+row*n+row/rb*sb<scalar_half Index64 Index)
      by (change (scalar_half Index64 Index) with 9223372036854775808;lia).
    destruct (bind_fresh root (wf_row syntax) (ScalarBinding (make_bits Index64 Index row))) as [entered| | | |] eqn:Entered;
      cbn [bind_execution] in Capture;try discriminate.
    destruct (eval_pure_prefix Index64 context (wf_row_prefix syntax) entered) as [rowenv| | | |] eqn:RowEnv;
      cbn [bind_execution] in Capture;try discriminate.
    pose proof (tc_keeps_fresh _ _ _ _ Entered) as KE.
    assert (Hrow:entered (wf_row syntax)=Some (ScalarBinding (Bits Index row))).
    { rewrite (bind_fresh_lookup _ _ _ _ Entered),Small by lia;reflexivity. }
    assert (Hpitch:root (gid_pitch ids)=Some (ScalarBinding (Bits Index pitch))).
    { rewrite (Constant _ _ Fpitch),Small by lia;reflexivity. }
    assert (Hn:root (gid_columns ids)=Some (ScalarBinding (Bits Index n))).
    { rewrite (Constant _ _ Fcolumns_constant),Small by lia;reflexivity. }
    assert (Hq:gf_bt f=true -> root (gid_bpitch ids)=Some (ScalarBinding (Bits Index q))).
    { intros Bt;rewrite (Constant _ _ (Fbpitch Bt)),Small by lia;reflexivity. }
    assert (Hrb:gf_batched f=true -> root (gid_brows ids)=Some (ScalarBinding (Bits Index rb))).
    { intros Batched;rewrite (Constant _ _ (Fbrows Batched)),Small by lia;reflexivity. }
    assert (Hsb:gf_batched f=true -> root (gid_bstride ids)=Some (ScalarBinding (Bits Index sb))).
    { intros Batched;rewrite (Constant _ _ (Fbstride Batched)),Small by lia;reflexivity. }
    assert (RbPositive:gf_batched f=true -> 0<rb) by (intros Batched;pose proof (Fbrows_positive Batched);unfold rb;lia).
    assert (Hsa:gf_ab f=true -> root (gid_astride ids)=Some (ScalarBinding (Bits Index sa))).
    { intros Ab;rewrite (Constant _ _ (Fastride Ab)),Small by lia;reflexivity. }
    destruct (gm_row_prefix f syntax ids context entered rowenv row pitch n rb sb sa Context Frow Hrow
      (KE _ _ Hpitch) (KE _ _ Hn) (fun E=>KE _ _ (Hrb E)) (fun E=>KE _ _ (Hsb E)) RbPositive (fun E=>KE _ _ (Hsa E))
      Fab_batched
      ltac:(change (scalar_half Index64 Index) with 9223372036854775808;lia) P0 ltac:(lia) RB0 SB0 SA0 RowSmall RowEnv)
      as [KR [Habase [Hbbat Hcbase]]].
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
    assert (InputsApart:forall id view,In id [gid_a ids;gid_b ids] -> env id=Some (FloatingMemrefBinding Binary32 view) ->
      view_allocation view<>view_allocation output_view).
    { intros id view Member Known.
      exact (subgroup_parameter_read_view_separated _ _ _ _ _ _ _ _ _ _ _ Contract Noalias Parameters Output ReadViews
        id _ view Member Known eq_refl). }
    assert (FrameA:wf_event_before event (view_allocation aview)=snapshot (view_allocation aview))
      by (apply Frame;apply (InputsApart _ _ (or_introl eq_refl) Ha)).
    assert (FrameB:wf_event_before event (view_allocation bview)=snapshot (view_allocation bview))
      by (apply Frame;apply (InputsApart _ _ (or_intror (or_introl eq_refl)) Hb)).
    destruct Finitial as [init [Init InitZero]].
    assert (HInit:root init=Some (FloatingBinding (FloatBits Binary32 0))).
    { exact (tc_root_prefix _ _ _ _ Context Froot Root _ init _ (tc_root_float_zero_member _ _ InitZero) eq_refl). }
    (* the split body's word constants (#433) *)
    assert (Words:gm_roundedb arith=true -> tc_word_constants (gm_word_ids (gid_split ids)) parent).
    { intros Rounded;pose proof Fsplit as Checked.
      assert (Checked':let sp:=gid_split ids in
        tc_constant_is (wf_root syntax) (gs_mag sp) (Integer W32) 2147483647 &&
        tc_constant_is (wf_root syntax) (gs_inf sp) (Integer W32) 2139095040 &&
        tc_constant_is (wf_root syntax) (gs_half sp) (Integer W32) 4096 &&
        tc_constant_is (wf_root syntax) (gs_keep sp) (Integer W32) 4294959104 &&
        tc_constant_is (wf_root syntax) (gs_nan sp) (Integer W32) 2143289344=true)
        by (destruct arith;try discriminate;exact Checked).
      clear Checked;rename Checked' into Checked;cbv zeta in Checked.
      repeat rewrite Bool.andb_true_iff in Checked;destruct Checked as [[[[Mag Inf] Half] Keep] Nan].
      assert (Word:forall id value,tc_constant_is (wf_root syntax) id (Integer W32) value=true -> 0<=value<4294967296 ->
        parent id=Some (ScalarBinding (Bits (Integer W32) value))).
      { intros id value Is Range;unfold tc_constant_is in Is.
        destruct (tc_root_constant (wf_root syntax) id (Integer W32)) as [found|] eqn:Found;[|discriminate].
        apply Z.eqb_eq in Is;subst found.
        destruct (tc_root_constant_member _ _ _ _ Froot Found) as [instruction [Member Binding]].
        apply Kept;rewrite (tc_root_prefix _ _ _ _ Context Froot Root _ _ _ Member Binding).
        rewrite tc_make_word_small by lia;reflexivity. }
      constructor;cbn [gm_word_ids tid_mag tid_inf tid_half tid_keep tid_nan];apply Word;
        first [assumption|lia]. }
    (* the root literals and the epilogue's views *)
    assert (LiteralsBound:ge_root_literals_bound (wf_root syntax) parent).
    { intros id L;destruct (ge_root_environment_member _ _ L) as [instruction [b [Member [Binding Env]]]].
      exists b;split;[apply Kept;exact (tc_root_prefix _ _ _ _ Context Froot Root _ _ _ Member Binding)
        |exact Env]. }
    assert (TailBound:forall view,In view (ge_tail_views epilogue) ->
      exists descriptor,env view=Some (FloatingMemrefBinding Binary32 descriptor)).
    { intros view Member;pose proof TailViews as All;rewrite forallb_forall in All.
      destruct (subgroup_caller_fp32_view _ _ _ _ _ _ _ _ Contract Parameters (All view Member)) as [descriptor [Known _]].
      exists descriptor;exact Known. }
    assert (TailApart:forall view descriptor,In view (ge_tail_views epilogue) ->
      env view=Some (FloatingMemrefBinding Binary32 descriptor) -> view_allocation descriptor<>view_allocation output_view).
    { intros view descriptor Member Known.
      exact (subgroup_parameter_read_view_separated _ _ _ _ _ _ _ _ _ _ _ Contract Noalias Parameters Output TailRead
        view _ descriptor Member Known eq_refl). }
    destruct (ge_event_store f arith syntax ids d epilogue cfg context Facts Context parent (wf_event_fuel event)
      (wf_event_before event) (wf_event_after event) kact (gm_abase f row pitch rb sa) row pitch (row/rb*sb) n q (row*n) column
      aview bview output_view
      (Kept _ _ RZero) (Kept _ _ ROne) (Kept _ _ RCount) (Kept _ _ Hn)
      (fun E=>KC _ _ (Habase E)) (fun _=>Kept _ _ Hpitch) (KC _ _ (KR _ _ Hrow)) (fun E=>Kept _ _ (Hq E))
      (fun E=>KC _ _ (Hbbat E)) (KC _ _ Hcbase) Hc
      ltac:(intros i E;rewrite Init in E;injection E as <-;exact (Kept _ _ HInit)) Words
      (Kept _ _ (RootKept _ _ Ha)) (Kept _ _ (RootKept _ _ Hb)) ParentView Width Offset Strides
      LiteralsBound
      ltac:(intros view M;destruct (TailBound view M) as [descriptor Known];exists descriptor;exact (Kept _ _ (RootKept _ _ Known)))
      ltac:(change (scalar_half Index64 Index) with 9223372036854775808;lia)
      ABase0 ltac:(lia) P0 RQ0 ltac:(lia) Q0 ltac:(lia) eq_refl
      ltac:(change (scalar_half Index64 Index) with 9223372036854775808;lia)
      ltac:(change (scalar_half Index64 Index) with 9223372036854775808;lia)
      ltac:(change (scalar_half Index64 Index) with 9223372036854775808;lia)
      ltac:(change (scalar_half Index64 Index) with 9223372036854775808;lia)
      Execute) as [allocation [Present Written]].
    assert (Write:wf_event_write (view_allocation output_view) n
      (ge_source_payload (ge_event_load cfg context env snapshot) snapshot aview bview kact) event).
    { exists allocation;split;[exact Present|rewrite Written].
      unfold wf_event_output;fold row column.
      rewrite Z2Nat.id by lia.
      remember (gm_event_word f arith cfg context (wf_event_before event) aview bview kact (gm_abase f row pitch rb sa) row
        pitch (row/rb*sb) n q column) as W eqn:EW.
      f_equal;f_equal.
      unfold ge_source_payload,ge_source_word;rewrite Z2Nat.id by lia.
      replace ((row*n+column)/n) with row by (apply Z.div_unique with (r:=column);lia).
      replace ((row*n+column) mod n) with column by (apply Z.mod_unique with (q:=row);lia).
      assert (SameWord:W=gm_event_word f arith cfg context snapshot aview bview kact (gm_abase f row pitch rb sa) row pitch
        (row/rb*sb) n q column).
      { rewrite EW;unfold gm_event_word;apply tc_zfold_ext;intros t a;unfold gm_event_step.
        rewrite (tc_load_word_frame _ _ _ _ aview _ FrameA),(tc_load_word_frame _ _ _ _ bview _ FrameB);reflexivity. }
      rewrite <-SameWord.
      f_equal;apply ge_word_load_ext;intros view m Member.
      destruct (TailBound view Member) as [descriptor Known].
      unfold ge_event_load;rewrite (Kept _ _ (RootKept _ _ Known)),Known.
      rewrite (tc_load_word_frame _ _ _ _ descriptor _ (Frame _ (TailApart _ _ Member Known)));reflexivity. }
    assert (NextFrame:subgroup_unchanged_inputs (view_allocation output_view) (wf_event_after event) snapshot).
    { intros id Different;rewrite Written;unfold subgroup_output_memory;rewrite replace_allocation_other by exact Different.
      apply Frame;exact Different. }
    destruct (IH TailCaptures TailBounds Rows Kact Sizes NextFrame) as [Writes FinalFrame].
    split;[constructor;[exact Write|exact Writes]|exact FinalFrame].
Qed.

Lemma ge_root_constants_pure : forall root,tc_root_constantsb root=true -> forallb pure_prefix_instruction root=true.
Proof.
  induction root as [|head rest IH];intros Constants;[reflexivity|].
  cbn [tc_root_constantsb forallb] in Constants|-*;apply Bool.andb_true_iff in Constants as [Head Rest].
  rewrite (IH Rest);destruct head;cbn in Head|-*;try discriminate;first [reflexivity|pure_prefix_floating].
Qed.

(** The complete source run: the caller memory with every output element
    [idx < rows*N] replaced by its declared source word. *)
Theorem ge_source_kernel_bytes : forall env schema values entries output_view aview bview rows kact fuel returned final,
  input_contract_valid Index64 cfg (map snd parameters) schema values entries ->
  native_argument_noaliasb (map snd parameters) schema out_position=true ->
  parameter_environment parameters values env -> argument_view values out_position=Some output_view ->
  check_execution_context Index64 context=Returned tt ->
  env (gid_a ids)=Some (FloatingMemrefBinding Binary32 aview) -> env (gid_b ids)=Some (FloatingMemrefBinding Binary32 bview) ->
  env (wf_rows syntax)=Some (ScalarBinding (Bits Index rows)) -> 0<=rows ->
  env (wf_count syntax)=Some (ScalarBinding (Bits Index kact)) -> 0<=kact ->
  gm_source_sizes rows kact ->
  eval_region_in_context fuel Index64 cfg context ReturnExit [] (wf_kernel syntax) env (listed_memory entries)=Returned (returned,final) ->
  returned=[] /\ exists allocation,listed_memory entries (view_allocation output_view)=Some allocation /\
  byte_memory_equiv final (subgroup_output_memory (listed_memory entries) (view_allocation output_view) allocation
    (warp_fold_reference_cells (ge_source_payload (ge_event_load cfg context env (listed_memory entries)) (listed_memory entries)
      aview bview kact) (seq 0 (Z.to_nat (rows*n)))
      (allocation_cells allocation))).
Proof.
  intros env schema values entries output_view aview bview rows kact fuel returned final Contract Noalias Parameters Output Context
    Ha Hb Rows RowsNonnegative Count CountNonnegative Sizes Run.
  unfold wf_kernel in Run.
  destruct (successful_pure_prefix_entry _ _ _ _ _ _ _ _ _ _ _ _ Context (ge_root_constants_pure _ Froot) Run)
    as [remaining [root [Root Tail]]].
  assert (Constant:forall id value,tc_constant_is (wf_root syntax) id Index value=true ->
    root id=Some (ScalarBinding (make_bits Index64 Index value))).
  { intros id value Is;unfold tc_constant_is in Is.
    destruct (tc_root_constant (wf_root syntax) id Index) as [found|] eqn:Found;[|discriminate].
    apply Z.eqb_eq in Is;subst found.
    destruct (tc_root_constant_member _ _ _ _ Froot Found) as [instruction [Member Binding]].
    exact (tc_root_prefix _ _ _ _ Context Froot Root _ _ _ Member Binding). }
  assert (N0:0<n) by (unfold n;pose proof Fcolumns_positive;lia).
  unfold gm_source_sizes in Sizes.
  assert (0<=q) by (unfold q;lia);assert (0<=rb) by (unfold rb;lia);assert (0<=sb) by (unfold sb;lia).
  assert (0<=pitch) by (unfold pitch;lia).
  assert (0<=rows/rb*sb) by (apply Z.mul_nonneg_nonneg;[apply Z_div_nonneg_nonneg|];lia).
  assert (0<=sa) by (unfold sa;lia).
  assert (0<=rows/rb) by (apply Z_div_nonneg_nonneg;lia).
  assert (0<=gm_a_bound rows) by (unfold gm_a_bound,gm_at_row;destruct (gf_at f),(gf_ab f);cbn [andb negb];nia).
  assert (0<=gm_a_word f (gm_a_bound rows) rows pitch kact) by (unfold gm_a_word;destruct (gf_at f),(gf_ab f);nia).
  assert (0<=gm_b_word f (rows/rb*sb) n q n kact) by (unfold gm_b_word,gm_b_inner;destruct (gf_bt f),(gf_batched f);nia).
  assert (0<=rows*pitch) by (apply Z.mul_nonneg_nonneg;unfold pitch;lia).
  assert (0<=rows*n) by (apply Z.mul_nonneg_nonneg;lia).
  assert (0<=kact*n) by (apply Z.mul_nonneg_nonneg;lia).
  assert (Zero:root (wf_zero syntax)=Some (ScalarBinding (Bits Index 0))) by (rewrite (Constant _ _ Fzero);reflexivity).
  assert (One:root (wf_one syntax)=Some (ScalarBinding (Bits Index 1))) by (rewrite (Constant _ _ Fone);reflexivity).
  assert (Columns:root (wf_columns syntax)=Some (ScalarBinding (Bits Index n))).
  { rewrite Fcolumns,(Constant _ _ Fcolumns_constant);unfold make_bits;rewrite normalize_bits_small;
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
    rewrite <-Erase,Frow.
    unfold gm_row_template,gm_batch_row_template,gm_a_row_template;destruct (gf_batched f),(gf_at f),(gf_ab f);reflexivity. }
  destruct (wf_kernel_tail_events syntax cfg context root remaining (listed_memory entries) returned final rows n Context
    RowPure Zero One RootRows RowsRange Columns ColumnsHalf Tail) as [Returned [events [Chain [Captures Coordinates]]]].
  pose proof (wf_event_bounds _ _ _ RowsNonnegative (ltac:(lia):0<=n) Coordinates) as Bounds.
  pose proof (wf_coordinates_complete _ _ _ RowsNonnegative (ltac:(lia):0<=n) Coordinates) as Coverage.
  destruct (ge_source_event_writes env root (listed_memory entries) schema values entries output_view aview bview rows kact events
    (listed_memory entries) final Contract Noalias Parameters Output Context Ha Hb Count Root Chain Captures Bounds RowsNonnegative
    CountNonnegative ltac:(unfold gm_source_sizes;exact Sizes) ltac:(intros id Different;reflexivity)) as [Writes _].
  destruct (caller_argument_view_valid _ _ _ _ _ _ _ _ Contract Output) as [Global [Admission [allocation [Present Live]]]].
  split;[exact Returned|exists allocation;split;[exact Present|]].
  eapply wf_source_complete_bytes;[exact Chain|exact Writes|exact Present| |intros;apply encode_integer_length].
  rewrite Coverage,Z2Nat.inj_mul by lia;apply Permutation_refl.
Qed.
End Kernel.
