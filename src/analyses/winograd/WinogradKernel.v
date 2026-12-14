(** * The complete Winograd source kernel (#466): every output event writes the strict Winograd
    word of its row and position, computed from the caller's initial input and weight words, and
    nothing else changes; that word is the machine's declared [wg_value] ([wg_source_word_value]). *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat Lia Sorting.Permutation.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeTypes RuntimeStructured
 StructuredIR FloatingBits FloatingValue FloatingOps RuntimeMemory.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding LaunchContext Memref MemoryEquivalence FiniteMemory WinogradConv.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Spec.numerics Require Import PolicyOperations PolicyChains PolicyWinograd.
From Kcert.Analyses.prefix Require Import PrefixExecution PurePrefix PurePrefixCorrespondence FloatingPrefixExecution.
From Kcert.Analyses.execution Require Import IterationControl.
From Kcert.Analyses.readonly Require Import ReadonlyAllocationLocalTransport.
From Kcert.Analyses.base Require Import NativeArgumentSeparation.
From Kcert.Analyses.correspondence Require Import OriginalInputOutputEvents.
From Kcert.Analyses.integer Require Import SubgroupSourceExecution I32SubgroupMemory SubgroupCallerViews SubgroupContractInputs
 SubgroupInputPositions.
From Kcert.Analyses.halfdot Require Import HalfDotLoopCoverage.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax WarpFoldSourceEvents WarpFoldWrites WarpFoldLaunch WarpFoldKernelBytes.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate Tf32SourceSteps Tf32SourceFold Tf32SourceIteration Tf32SourceFacts
 Tf32SourcePrefix Tf32SourceEvent Tf32SourceKernel Tf32SourceValues.
From Kcert.Analyses.winograd Require Import WinogradBlock WinogradPrograms WinogradTemplate WinogradFacts WinogradValues
 WinogradEvent.
Import ListNotations.
Open Scope Z_scope.

(** ** Extensionality of the value function in the words it reads *)
Lemma wg_fold_ext : forall step step' acc n,(forall k a,(k<n)%nat -> step k a=step' k a) ->
  policy_fold step acc n=policy_fold step' acc n.
Proof. intros step step' acc n E;induction n as [|n IH];cbn;[reflexivity|rewrite IH by (intros;apply E;lia);apply E;lia]. Qed.
Lemma wg_chain_ext : forall (a b a' b':nat->Z) n,(forall k,(k<n)%nat -> a k=a' k /\ b k=b' k) ->
  policy_fma_chain a b n=policy_fma_chain a' b' n.
Proof.
  intros a b a' b' n E;unfold policy_fma_chain;apply wg_fold_ext;intros k acc K.
  destruct (E k K) as [-> ->];reflexivity.
Qed.
Lemma wg_V_ext : forall (d d':nat->nat->Z) a b,(forall i j,(i<4)%nat -> (j<4)%nat -> d i j=d' i j) -> wg_V d a b=wg_V d' a b.
Proof.
  intros d d' a b E;unfold wg_V;pose proof (wg_bt_range a) as Ra;pose proof (wg_bt_range b) as Rb.
  destruct (wg_bt a) as [[i1 i2] sa];destruct (wg_bt b) as [[j1 j2] sb].
  rewrite (E i1 j1),(E i2 j1),(E i1 j2),(E i2 j2) by lia;reflexivity.
Qed.
Lemma wg_T_ext : forall (g g':nat->nat->Z) a l,(forall k l,(k<3)%nat -> (l<3)%nat -> g k l=g' k l) -> (l<3)%nat ->
  wg_T g a l=wg_T g' a l.
Proof. intros g g' a l E L;unfold wg_T;rewrite (E 0%nat l),(E 1%nat l),(E 2%nat l) by lia;reflexivity. Qed.
Lemma wg_U_ext : forall (g g':nat->nat->Z) a b,(forall k l,(k<3)%nat -> (l<3)%nat -> g k l=g' k l) -> wg_U g a b=wg_U g' a b.
Proof.
  intros g g' a b E;unfold wg_U.
  rewrite (wg_T_ext g g' a 0),(wg_T_ext g g' a 1),(wg_T_ext g g' a 2) by (auto||lia);reflexivity.
Qed.

(** The event word depends on the memory only through the words of the two read views. *)
Lemma wg_event_word_frame : forall s cfg context m1 m2 xview wview base wbase j,
  (forall i,tc_load_word cfg context m1 xview i=tc_load_word cfg context m2 xview i) ->
  (forall i,tc_load_word cfg context m1 wview i=tc_load_word cfg context m2 wview i) ->
  wg_event_word s cfg context m1 xview wview base wbase j=wg_event_word s cfg context m2 xview wview base wbase j.
Proof.
  intros s cfg context m1 m2 xview wview base wbase j X W;unfold wg_event_word.
  apply wg_Y_ext;intros a b A B;unfold wg_event_M;apply wg_chain_ext;intros ic _.
  unfold wg_V_of,wg_U_of;split.
  - apply wg_V_ext;intros i k _ _;unfold wg_body_d;rewrite X;reflexivity.
  - apply wg_U_ext;intros k l _ _;unfold wg_body_g;rewrite W;reflexivity.
Qed.

(** ** Root constants *)
Lemma wg_root_float_member : forall root id raw,wg_root_float root id raw=true ->
  exists instruction,In instruction root /\ tc_root_binding instruction=Some (id,FloatingBinding (FloatBits Binary32 raw)).
Proof.
  induction root as [|head rest IH];intros id raw Found;cbn in Found;[discriminate|].
  destruct head as [| | | | | | | | | |r op os|];try (destruct (IH _ _ Found) as [i [M B]];exists i;split;[right;exact M|exact B]).
  destruct op as [f raw'| | | | | | | | | | | | | | | | ];
    try (destruct (IH _ _ Found) as [i [M B]];exists i;split;[right;exact M|exact B]).
  destruct f;try (destruct (IH _ _ Found) as [i [M B]];exists i;split;[right;exact M|exact B]).
  destruct os;[|destruct (IH _ _ Found) as [i [M B]];exists i;split;[right;exact M|exact B]].
  apply Bool.orb_true_iff in Found as [Here|There].
  - apply Bool.andb_true_iff in Here as [E1 E2];apply Nat.eqb_eq in E1;apply Z.eqb_eq in E2;subst.
    exists (FloatingInstruction id (FloatConstant Binary32 raw) []);split;[left;reflexivity|reflexivity].
  - destruct (IH _ _ There) as [i [M B]];exists i;split;[right;exact M|exact B].
Qed.

Section Kernel.
Variable syntax:warp_fold_syntax.
Variable ids:wg_ids.
Variable s:wg_shape.
Variable parameters:list (nat*runtime_type).
Variable out_position:nat.
Variable cfg:byte_memory_config.
Variable context:thread_execution_context.
Hypothesis Facts:wg_source_facts syntax ids s.
Hypothesis Links:wg_link_facts syntax ids.
Hypothesis Ranges:wg_ranges s.
Hypothesis InputView:subgroup_caller_fp32_viewb parameters (wg_input_view ids)=true.
Hypothesis WeightView:subgroup_caller_fp32_viewb parameters (wg_weight_view ids)=true.
Hypothesis OutputView:subgroup_caller_fp32_viewb parameters (wf_view syntax)=true.
Hypothesis ReadViews:subgroup_parameter_read_views_checkb parameters out_position [wg_input_view ids;wg_weight_view ids]=true.
Hypothesis OutputAt:exists ty,nth_error parameters out_position=Some (wf_view syntax,ty).
Let OC:=Z.of_nat (wg_oc s).
Let IC:=Z.of_nat (wg_ic s).
Let PL:=Z.of_nat (wg_plane s).
Let OP:=Z.of_nat (wg_out_plane s).

(** The source word of output element [idx = r*OP + j]. *)
Definition wg_source_word snapshot xview wview (idx:nat) : Z :=
  let r:=Z.of_nat idx/OP in let j:=Z.of_nat idx mod OP in
  wg_event_word s cfg context snapshot xview wview (r/OC*(IC*PL)) (r mod OC*9) j.
Definition wg_source_payload snapshot xview wview (idx:nat) :=
  encode_integer (config_byte_order cfg) Store32 (wg_source_word snapshot xview wview idx).
(** Size bound: every index the source computes stays below [2^62]. *)
Definition wg_source_sizes rows := rows*(IC*PL)+rows*OP+2*(OC*9*IC)+64<wg_bound.

Theorem wg_source_event_writes : forall env root snapshot schema values entries output_view xview wview rows events memory final,
  input_contract_valid Index64 cfg (map snd parameters) schema values entries ->
  native_argument_noaliasb (map snd parameters) schema out_position=true ->
  parameter_environment parameters values env -> argument_view values out_position=Some output_view ->
  check_execution_context Index64 context=Returned tt ->
  env (wg_input_view ids)=Some (FloatingMemrefBinding Binary32 xview) ->
  env (wg_weight_view ids)=Some (FloatingMemrefBinding Binary32 wview) ->
  eval_pure_prefix Index64 context (wf_root syntax) env=Returned root ->
  wf_chain syntax cfg context memory events final ->
  Forall (wf_event_capture syntax context root) events ->
  Forall (fun event=>0<=wf_event_row event<rows /\ 0<=wf_event_column event<OP) events ->
  0<=rows -> wg_source_sizes rows ->
  subgroup_unchanged_inputs (view_allocation output_view) memory snapshot ->
  Forall (wf_event_write (view_allocation output_view) OP (wg_source_payload snapshot xview wview)) events /\
  subgroup_unchanged_inputs (view_allocation output_view) final snapshot.
Proof using Facts Links Ranges InputView WeightView OutputView ReadViews OutputAt.
  intros env root snapshot schema values entries output_view xview wview rows events memory final Contract Noalias Parameters
    Output Context Hx Hw Root Chain.
  assert (RootKept:tc_keeps env root) by exact (tc_pure_keeps _ _ _ _ Root).
  assert (RootParameters:parameter_environment parameters values root)
    by (eapply parameter_environment_preserved;[intros id value Known;exact (RootKept _ _ Known)|exact Parameters]).
  pose proof (wsf_root _ _ _ Facts) as RootC.
  assert (Constant:forall id ty value,tc_constant_is (wf_root syntax) id ty value=true ->
    root id=Some (ScalarBinding (make_bits Index64 ty value))).
  { intros id ty value Is;unfold tc_constant_is in Is.
    destruct (tc_root_constant (wf_root syntax) id ty) as [found|] eqn:Found;[|discriminate].
    apply Z.eqb_eq in Is;subst found.
    destruct (tc_root_constant_member _ _ _ _ RootC Found) as [instruction [Member Binding]].
    exact (tc_root_prefix _ _ _ _ Context RootC Root _ _ _ Member Binding). }
  assert (ConstantI:forall id v,tc_constant_is (wf_root syntax) id Index v=true -> 0<=v<wg_bound -> root id=Some (wg_index v)).
  { intros id v C V;rewrite (Constant _ _ _ C);unfold make_bits,wg_index;rewrite normalize_bits_small;[reflexivity|].
    rewrite wg_modulus;unfold wg_bound in V;lia. }
  assert (Float:forall id raw,wg_root_float (wf_root syntax) id raw=true -> root id=Some (wg_word raw)).
  { intros id raw F;destruct (wg_root_float_member _ _ _ F) as [instruction [Member Binding]].
    exact (tc_root_prefix _ _ _ _ Context RootC Root _ _ _ Member Binding). }
  pose proof (wg_constants_sound _ _ _ (wsf_constants _ _ _ Facts)) as CF.
  pose proof Ranges as [[O [Ic [Hh [Ww [Ph [Pw [Ph2 [Pw2 [Ow Op]]]]]]]]] Small].
  induction Chain as [memory|event following final Execute Chain IH];intros Captures Bounds Rows Sizes Frame.
  - split;[constructor|exact Frame].
  - inversion Captures as [|? ? Capture TailCaptures];subst.
    inversion Bounds as [|? ? Bound TailBounds];subst;destruct Bound as [RowBound ColumnBound].
    unfold wf_event_capture,wf_column_capture in Capture.
    set (row:=wf_event_row event) in *;set (column:=wf_event_column event) in *.
    unfold wg_source_sizes in Sizes.
    destruct (bind_fresh root (wf_row syntax) (ScalarBinding (make_bits Index64 Index row))) as [entered| | | |] eqn:Entered;
      cbn [bind_execution] in Capture;try discriminate.
    destruct (eval_pure_prefix Index64 context (wf_row_prefix syntax) entered) as [rowenv| | | |] eqn:RowEnv;
      cbn [bind_execution] in Capture;try discriminate.
    pose proof (tc_keeps_fresh _ _ _ _ Entered) as KE.
    assert (Hrow:entered (wf_row syntax)=Some (wg_index row)).
    { rewrite (bind_fresh_lookup _ _ _ _ Entered);unfold make_bits,wg_index;rewrite normalize_bits_small;[reflexivity|].
      rewrite wg_modulus;assert (row<=rows*OP) by nia;unfold wg_bound in *;lia. }
    (* the row block *)
    destruct (wsf_row _ _ _ Facts) as [RL0 [RW0 [RLen RE]]].
    assert (RowScalar:forallb wb_scalar_instrb (wf_row_prefix syntax)=true).
    { assert (G:forall l,forallb wb_scalar_instrb (map tc_erase l)=forallb wb_scalar_instrb l).
      { induction l as [|i rest IHl];[reflexivity|cbn;rewrite IHl;destruct i;reflexivity]. }
      rewrite <-G,RE;reflexivity. }
    pose proof (wb_pure_prefix cfg context _ _ _ (wf_event_before event) Context RowScalar RowEnv) as RowRun.
    set (rins:=[wg_index row;wg_index OC;wg_index (IC*PL);wg_index 9;wg_index OP]).
    assert (RInputs:forall k,(k<List.length (wgi_row ids))%nat -> entered (nth k (wgi_row ids) 0%nat)=Some (nth k rins wb_default)).
    { rewrite RL0;unfold wg_row_program_inputs,rins;destruct CF.
      pose proof (wl_row0 _ _ Links) as R0;unfold wg_row_input in *.
      intros k K.
      destruct k as [|k];[cbn [nth];rewrite R0;exact Hrow|].
      destruct k as [|k];[cbn [nth];apply KE,ConstantI;[exact wc0|unfold OC;unfold OC in Small;nia]|].
      destruct k as [|k];[cbn [nth];apply KE;unfold IC,PL;rewrite <-Nat2Z.inj_mul;apply ConstantI;
        [exact wc1|rewrite Nat2Z.inj_mul;fold IC PL;nia]|].
      destruct k as [|k];[cbn [nth];apply KE,ConstantI;[exact wc2|unfold wg_bound;lia]|].
      destruct k as [|k];[cbn [nth];apply KE,ConstantI;[exact wc3|unfold OP in *;nia]|].
      lia. }
    destruct (wb_execution cfg context Context (wgi_row ids) rins (wb_results (wf_row_prefix syntax))
      ltac:(rewrite RL0;reflexivity) wg_row_program (wf_row_prefix syntax) _ entered (wf_event_before event) 0%nat rowenv _
      ltac:(rewrite RL0;exact RW0) ltac:(symmetry;exact RLen) RE RInputs RowRun) as [_ [KR [RValues _]]].
    unfold rins in RValues;rewrite (wg_row_eval cfg context (wf_event_before event) row OC (IC*PL) OP) in RValues
      by (unfold wg_bound,OC,IC,PL,OP in *;nia).
    pose proof (tc_keeps_fresh _ _ _ _ Capture) as KC.
    set (parent:=wf_event_env event) in *.
    assert (Kept:tc_keeps root parent) by (intros id value Known;apply KC,KR,KE,Known).
    assert (Hj:parent (wf_column syntax)=Some (wg_index column)).
    { rewrite (bind_fresh_lookup _ _ _ _ Capture);unfold make_bits,wg_index;rewrite normalize_bits_small;[reflexivity|].
      rewrite wg_modulus;unfold wg_bound in *;lia. }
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
    assert (InputsApart:forall id view,In id [wg_input_view ids;wg_weight_view ids] ->
      env id=Some (FloatingMemrefBinding Binary32 view) -> view_allocation view<>view_allocation output_view).
    { intros id view Member Known.
      exact (subgroup_parameter_read_view_separated _ _ _ _ _ _ _ _ _ _ _ Contract Noalias Parameters Output ReadViews
        id _ view Member Known eq_refl). }
    assert (FrameX:wf_event_before event (view_allocation xview)=snapshot (view_allocation xview))
      by (apply Frame;apply (InputsApart _ _ (or_introl eq_refl) Hx)).
    assert (FrameW:wf_event_before event (view_allocation wview)=snapshot (view_allocation wview))
      by (apply Frame;apply (InputsApart _ _ (or_intror (or_introl eq_refl)) Hw)).
    set (base:=row/OC*(IC*PL));set (wbase:=row mod OC*9);set (obase:=row*OP).
    assert (Hbase:parent (nth 2 (wb_results (wf_row_prefix syntax)) 0%nat)=Some (wg_index base))
      by (apply KC,(RValues 2%nat);rewrite RLen;cbn;lia).
    assert (Hwbase:parent (nth 3 (wb_results (wf_row_prefix syntax)) 0%nat)=Some (wg_index wbase))
      by (apply KC,(RValues 3%nat);rewrite RLen;cbn;lia).
    assert (Hobase:parent (nth 4 (wb_results (wf_row_prefix syntax)) 0%nat)=Some (wg_index obase))
      by (apply KC,(RValues 4%nat);rewrite RLen;cbn;lia).
    assert (Parent:wg_parent syntax ids parent base wbase obase column xview wview).
    { constructor.
      - intros id v C V;apply Kept,ConstantI;assumption.
      - intros id raw F;apply Kept,Float,F.
      - exact Hbase.
      - exact Hwbase.
      - exact Hobase.
      - exact Hj.
      - exact (Kept _ _ (RootKept _ _ Hx)).
      - exact (Kept _ _ (RootKept _ _ Hw)). }
    assert (Q:0<=row/OC<=row) by (split;[apply Z.div_pos;lia|apply Z.div_le_upper_bound;unfold OC in *;nia]).
    assert (M:0<=row mod OC<OC) by (apply Z.mod_pos_bound;unfold OC in *;lia).
    assert (B1:0<=base) by (unfold base;apply Z.mul_nonneg_nonneg;[lia|unfold IC,PL;lia]).
    assert (B2:base+IC*PL+8<wg_bound).
    { unfold base;assert (row/OC*(IC*PL)+IC*PL<=rows*(IC*PL));[|lia].
      assert ((row/OC+1)*(IC*PL)<=rows*(IC*PL)) by (apply Z.mul_le_mono_nonneg_r;[unfold IC,PL;lia|lia]);lia. }
    assert (W1:0<=wbase) by (unfold wbase;lia).
    assert (W2:wbase+IC*(OC*9)+8<wg_bound).
    { unfold wbase;assert (row mod OC*9<=OC*9*IC) by (unfold IC in *;nia);lia. }
    assert (O1:0<=obase) by (unfold obase;apply Z.mul_nonneg_nonneg;unfold OP in *;lia).
    assert (O2:obase+OP<wg_bound).
    { unfold obase;assert ((row+1)*OP<=rows*OP) by (apply Z.mul_le_mono_nonneg_r;[unfold OP in *;lia|lia]);lia. }
    destruct (wg_event_store syntax ids s cfg context Facts Links Context Ranges parent (wf_event_fuel event)
      (wf_event_before event) (wf_event_after event) base wbase obase column xview wview output_view
      Parent ParentView Width Offset Strides ColumnBound B1 B2 W1 W2 O1 O2 Execute) as [allocation [Present Written]].
    assert (Write:wf_event_write (view_allocation output_view) OP (wg_source_payload snapshot xview wview) event).
    { exists allocation;split;[exact Present|rewrite Written].
      assert (Idx:Z.of_nat (wf_event_output OP event)=row*OP+column)
        by (unfold wf_event_output;fold row column;rewrite Z2Nat.id;[reflexivity|unfold OP in *;nia]).
      assert (Dv:(row*OP+column)/OP=row) by (symmetry;apply Z.div_unique with (r:=column);lia).
      assert (Md:(row*OP+column) mod OP=column) by (symmetry;apply Z.mod_unique with (q:=row);lia).
      unfold wg_source_payload,wg_source_word;rewrite Idx,Dv,Md.
      rewrite (wg_event_word_frame s cfg context (wf_event_before event) snapshot xview wview base wbase column)
        by (intros i;apply tc_load_word_frame;assumption).
      reflexivity. }
    assert (NextFrame:subgroup_unchanged_inputs (view_allocation output_view) (wf_event_after event) snapshot).
    { intros id Different;rewrite Written;unfold subgroup_output_memory;rewrite replace_allocation_other by exact Different.
      apply Frame;exact Different. }
    destruct (IH TailCaptures TailBounds Rows Sizes NextFrame) as [Writes FinalFrame].
    split;[constructor;[exact Write|exact Writes]|exact FinalFrame].
Qed.

(** The complete source run: the caller memory with every output element [idx < rows*OP] replaced by
    its source word. *)
Theorem wg_source_kernel_bytes : forall env schema values entries output_view xview wview rows fuel returned final,
  input_contract_valid Index64 cfg (map snd parameters) schema values entries ->
  native_argument_noaliasb (map snd parameters) schema out_position=true ->
  parameter_environment parameters values env -> argument_view values out_position=Some output_view ->
  check_execution_context Index64 context=Returned tt ->
  env (wg_input_view ids)=Some (FloatingMemrefBinding Binary32 xview) ->
  env (wg_weight_view ids)=Some (FloatingMemrefBinding Binary32 wview) ->
  env (wf_rows syntax)=Some (ScalarBinding (Bits Index rows)) -> 0<=rows -> wg_source_sizes rows ->
  eval_region_in_context fuel Index64 cfg context ReturnExit [] (wf_kernel syntax) env (listed_memory entries)=Returned (returned,final) ->
  returned=[] /\ exists allocation,listed_memory entries (view_allocation output_view)=Some allocation /\
  byte_memory_equiv final (subgroup_output_memory (listed_memory entries) (view_allocation output_view) allocation
    (warp_fold_reference_cells (wg_source_payload (listed_memory entries) xview wview) (seq 0 (Z.to_nat (rows*OP)))
      (allocation_cells allocation))).
Proof using Facts Links Ranges InputView WeightView OutputView ReadViews OutputAt.
  intros env schema values entries output_view xview wview rows fuel returned final Contract Noalias Parameters Output Context
    Hx Hw Rows RowsNonnegative Sizes Run.
  unfold wf_kernel in Run.
  pose proof (wsf_root _ _ _ Facts) as RootC.
  destruct (successful_pure_prefix_entry _ _ _ _ _ _ _ _ _ _ _ _ Context (tc_root_constants_pure _ RootC) Run)
    as [remaining [root [Root Tail]]].
  assert (Constant:forall id ty value,tc_constant_is (wf_root syntax) id ty value=true ->
    root id=Some (ScalarBinding (make_bits Index64 ty value))).
  { intros id ty value Is;unfold tc_constant_is in Is.
    destruct (tc_root_constant (wf_root syntax) id ty) as [found|] eqn:Found;[|discriminate].
    apply Z.eqb_eq in Is;subst found.
    destruct (tc_root_constant_member _ _ _ _ RootC Found) as [instruction [Member Binding]].
    exact (tc_root_prefix _ _ _ _ Context RootC Root _ _ _ Member Binding). }
  pose proof (wg_constants_sound _ _ _ (wsf_constants _ _ _ Facts)) as CF.
  pose proof Ranges as [[O [Ic [Hh [Ww [Ph [Pw [Ph2 [Pw2 [Ow Op]]]]]]]]] Small].
  unfold wg_source_sizes in Sizes.
  assert (OPb:OP<wg_bound) by (unfold OP in *;lia).
  assert (Zero:root (wf_zero syntax)=Some (ScalarBinding (Bits Index 0))) by (rewrite (Constant _ _ _ (wc35 _ _ _ CF));reflexivity).
  assert (One:root (wf_one syntax)=Some (ScalarBinding (Bits Index 1))) by (rewrite (Constant _ _ _ (wc36 _ _ _ CF));reflexivity).
  assert (Columns:root (wf_columns syntax)=Some (ScalarBinding (Bits Index OP))).
  { rewrite (Constant _ _ _ (wc34 _ _ _ CF));unfold make_bits;rewrite normalize_bits_small;[reflexivity|].
    rewrite wg_modulus;unfold wg_bound in *;lia. }
  assert (RootRows:root (wf_rows syntax)=Some (ScalarBinding (Bits Index rows)))
    by (eapply pure_prefix_preserves_existing;[exact Root|exact Rows]).
  assert (RowsRange:0<=rows<scalar_half Index64 Index).
  { change (scalar_half Index64 Index) with 9223372036854775808.
    assert (rows<=rows*OP) by (clear -Op RowsNonnegative;unfold OP in *;nia);unfold wg_bound in *;lia. }
  assert (ColumnsHalf:0<=OP<scalar_half Index64 Index)
    by (change (scalar_half Index64 Index) with 9223372036854775808;unfold wg_bound in *;lia).
  assert (RowPure:forallb pure_prefix_instruction (wf_row_prefix syntax)=true).
  { destruct (wsf_row _ _ _ Facts) as [_ [_ [_ RE]]].
    assert (Erase:forall l,forallb pure_prefix_instruction (map tc_erase l)=forallb pure_prefix_instruction l).
    { induction l as [|i rest IH];[reflexivity|cbn;rewrite IH;destruct i;reflexivity]. }
    rewrite <-Erase,RE;reflexivity. }
  destruct (wf_kernel_tail_events syntax cfg context root remaining (listed_memory entries) returned final rows OP Context
    RowPure Zero One RootRows RowsRange Columns ColumnsHalf Tail) as [Returned [events [Chain [Captures Coordinates]]]].
  pose proof (wf_event_bounds _ _ _ RowsNonnegative (ltac:(lia):0<=OP) Coordinates) as Bounds.
  pose proof (wf_coordinates_complete _ _ _ RowsNonnegative (ltac:(lia):0<=OP) Coordinates) as Coverage.
  destruct (wg_source_event_writes env root (listed_memory entries) schema values entries output_view xview wview rows events
    (listed_memory entries) final Contract Noalias Parameters Output Context Hx Hw Root Chain Captures Bounds RowsNonnegative
    ltac:(unfold wg_source_sizes;exact Sizes) ltac:(intros id Different;reflexivity)) as [Writes _].
  destruct (caller_argument_view_valid _ _ _ _ _ _ _ _ Contract Output) as [Global [Admission [allocation [Present Live]]]].
  split;[exact Returned|exists allocation;split;[exact Present|]].
  eapply wf_source_complete_bytes;[exact Chain|exact Writes|exact Present| |intros;apply encode_integer_length].
  rewrite Coverage,Z2Nat.inj_mul by lia;apply Permutation_refl.
Qed.
End Kernel.

(** ** The source word is the machine's declared word *)
Lemma wg_shift_mod : forall (P H R:nat),(P<=H)%nat -> (P<=R<P+H)%nat ->
  (Z.of_nat R+Z.of_nat (wg_shift P H)) mod Z.of_nat H=Z.of_nat R-Z.of_nat P.
Proof.
  intros P H R Pr Rr;unfold wg_shift;destruct (Nat.eqb_spec P 0) as [->|NZ].
  - rewrite Z.add_0_r,Z.mod_small by lia;lia.
  - symmetry;apply Z.mod_unique with (q:=1);rewrite ?Nat2Z.inj_sub by lia;lia.
Qed.

Lemma wg_inside_value : forall (P lim p:Z),wg_inside P lim p=if (P<=?p)%Z && (p<=?lim)%Z then 1 else 0.
Proof. intros;unfold wg_inside,wg_ge,wg_le;destruct (P<=?p)%Z,(p<=?lim)%Z;reflexivity. Qed.

Theorem wg_source_word_value : forall s cfg context memory xview wview idx,wg_shape_validb s=true ->
  wg_source_word s cfg context memory xview wview idx=
  wg_value s (tc_view_words cfg context memory wview) (tc_view_words cfg context memory xview) idx.
Proof.
  intros s cfg context memory xview wview idx Valid.
  unfold wg_shape_validb in Valid;repeat rewrite Bool.andb_true_iff in Valid.
  destruct Valid as [[[[[[[[[O I] Hh] Ww] Ph] Pw] PhH] PwW] Oh] Owp].
  apply Nat.ltb_lt in O,I,Hh,Ww,Oh,Owp;apply Nat.leb_le in Ph,Pw,PhH,PwW.
  set (OPn:=wg_out_plane s);set (OWn:=wg_out_w s).
  assert (OWpos:(0<OWn)%nat) by (unfold OWn,wg_out_w;lia).
  assert (OPpos:(0<OPn)%nat) by (unfold OPn,wg_out_plane,wg_out_h,wg_out_w;fold OWn;nia).
  set (r:=(idx/OPn)%nat);set (p:=(idx mod OPn)%nat);set (oh:=(p/OWn)%nat);set (ow:=(p mod OWn)%nat).
  set (b:=(r/wg_oc s)%nat);set (oc:=(r mod wg_oc s)%nat).
  unfold wg_source_word,wg_value,wg_output,wg_event_word;fold OPn OWn r p oh ow b oc.
  assert (Er:Z.of_nat idx/Z.of_nat OPn=Z.of_nat r) by (unfold r;symmetry;apply Nat2Z.inj_div).
  assert (Ep:Z.of_nat idx mod Z.of_nat OPn=Z.of_nat p) by (unfold p;symmetry;apply Nat2Z.inj_mod).
  assert (Eb:Z.of_nat r/Z.of_nat (wg_oc s)=Z.of_nat b) by (unfold b;symmetry;apply Nat2Z.inj_div).
  assert (Eoc:Z.of_nat r mod Z.of_nat (wg_oc s)=Z.of_nat oc) by (unfold oc;symmetry;apply Nat2Z.inj_mod).
  assert (Eoh:Z.of_nat p/Z.of_nat OWn=Z.of_nat oh) by (unfold oh;symmetry;apply Nat2Z.inj_div).
  assert (Eow:Z.of_nat p mod Z.of_nat OWn=Z.of_nat ow) by (unfold ow;symmetry;apply Nat2Z.inj_mod).
  rewrite Er,Ep,Eb,Eoc,Eoh,Eow.
  assert (Pq:forall n:nat,Z.to_nat (Z.of_nat n mod 2)=(n mod 2)%nat) by (intros n;change 2%Z with (Z.of_nat 2);rewrite <-Nat2Z.inj_mod;apply Nat2Z.id).
  rewrite !Pq.
  apply wg_Y_ext;intros a bb A B.
  unfold wg_event_M,wg_M;apply wg_chain_ext;intros ic ICk.
  unfold wg_V_of,wg_U_of;split.
  - apply wg_V_ext;intros m n M N.
    unfold wg_body_d,wg_patch,wg_input_at,wg_eflag,wg_eoff,wg_h0,wg_w0.
    fold OWn;rewrite Eoh,Eow,!wg_inside_value.
    assert (H0:Z.of_nat oh/2*2+Z.of_nat m=Z.of_nat (2*(oh/2)+m)).
    { rewrite Nat2Z.inj_add,Nat2Z.inj_mul,Nat2Z.inj_div;lia. }
    assert (W0:Z.of_nat ow/2*2+Z.of_nat n=Z.of_nat (2*(ow/2)+n)).
    { rewrite Nat2Z.inj_add,Nat2Z.inj_mul,Nat2Z.inj_div;lia. }
    rewrite H0,W0.
    remember (2*(oh/2)+m)%nat as R eqn:ER;remember (2*(ow/2)+n)%nat as C eqn:EC.
    destruct (Nat.leb_spec (wg_pad_h s) R) as [R1|R1];destruct (Nat.ltb_spec R (wg_pad_h s+wg_height s)) as [R2|R2];
    destruct (Nat.leb_spec (wg_pad_w s) C) as [C1|C1];destruct (Nat.ltb_spec C (wg_pad_w s+wg_width s)) as [C2|C2];
    cbn [andb];
    repeat match goal with |- context [(?x<=??y)%Z]=>
      destruct (Z.leb_spec x y);try (exfalso;lia) end;cbn;try reflexivity.
    unfold tc_view_words;f_equal.
    rewrite (wg_shift_mod (wg_pad_h s) (wg_height s) R),(wg_shift_mod (wg_pad_w s) (wg_width s) C) by lia.
    rewrite !Nat2Z.inj_add,!Nat2Z.inj_mul,!Nat2Z.inj_sub by lia;ring.
  - apply wg_U_ext;intros k l K L.
    unfold wg_body_g,wg_filter,tc_view_words;f_equal.
    rewrite !Nat2Z.inj_add,!Nat2Z.inj_mul,Nat2Z.inj_sub,Nat2Z.inj_add,Nat2Z.inj_mul by lia;lia.
Qed.
