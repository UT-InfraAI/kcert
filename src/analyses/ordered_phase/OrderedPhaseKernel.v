(** The complete strict grouped phase-convolution source kernel (#453): every output event writes
    the declared sequential FP32 chain of its row and position, computed from the caller's initial
    input and weight words, and nothing else changes; that word is the machine's declared chain
    [xq_chain] ([xq_source_word_value]). *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat Lia Sorting.Permutation.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeTypes RuntimeStructured
 StructuredIR FloatingBits FloatingValue FloatingOps RuntimeMemory.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding LaunchContext Memref MemoryEquivalence FiniteMemory.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Spec.machine Require Import Tf32MmaContraction Tf32ConvContraction Tf32PhaseConvContraction OrderedPhaseConv.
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
From Kcert.Analyses.tf32conv Require Import Tf32ConvTemplate Tf32ConvValues.
From Kcert.Analyses.tf32phase Require Import Tf32PhaseTemplate Tf32PhaseShape Tf32PhaseWindow Tf32PhaseBody Tf32PhaseValues.
From Kcert.Analyses.ordered_phase Require Import OrderedPhaseShape OrderedPhaseTemplate OrderedPhaseFacts OrderedPhaseWindow
 OrderedPhasePrefix OrderedPhaseBody OrderedPhaseEvent.
Import ListNotations.
Open Scope Z_scope.

Lemma xq_le_mul : forall a b,0<=a -> 1<=b -> a<=a*b.
Proof. intros;nia. Qed.
Lemma xq_le_mul_l : forall a b,0<=a -> 1<=b -> a<=b*a.
Proof. intros;nia. Qed.

(** The row bases stay inside the views: for [r < rows], the group's input block ends within
    [rows*(IC*PLANE)] and the channel's weight row within [OC*TERMS + OCg*TAPS]. *)
Lemma xq_row_bounds : forall r rows G ocg gs taps terms,
  0<=r<rows -> 0<G -> 0<ocg -> 0<=gs -> 0<=taps<=terms ->
  xq_row_base r (G*ocg) ocg (G*gs) gs+gs<=rows*(G*gs) /\
  xq_row_wbase r (G*ocg) ocg (ocg*terms) taps+ocg*terms<=G*ocg*terms+ocg*taps /\
  0<=xq_row_base r (G*ocg) ocg (G*gs) gs /\ 0<=xq_row_wbase r (G*ocg) ocg (ocg*terms) taps.
Proof.
  intros r rows G ocg gs taps terms R G0 O0 S0 T0;unfold xq_row_base,xq_row_wbase.
  assert (OC0:0<G*ocg) by nia.
  set (b:=r/(G*ocg));set (c:=r mod (G*ocg)).
  assert (Cr:0<=c<G*ocg) by (apply Z.mod_pos_bound;lia).
  assert (Bd:r=G*ocg*b+c) by (apply Z.div_mod;lia).
  assert (B0:0<=b) by (apply Z.div_pos;lia).
  assert (Bl:b+1<=rows) by nia.
  set (g:=c/ocg);set (l:=c mod ocg).
  assert (Lr:0<=l<ocg) by (apply Z.mod_pos_bound;lia).
  assert (Cd:c=ocg*g+l) by (apply Z.div_mod;lia).
  assert (Gr:0<=g<G) by (split;[apply Z.div_pos;lia|apply Z.div_lt_upper_bound;nia]).
  assert (A1:(g+1)*gs<=G*gs) by (apply Z.mul_le_mono_nonneg_r;lia).
  assert (A2:(b+1)*(G*gs)<=rows*(G*gs)) by (apply Z.mul_le_mono_nonneg_r;nia).
  assert (A3:(g+1)*(ocg*terms)<=G*(ocg*terms)) by (apply Z.mul_le_mono_nonneg_r;nia).
  assert (A4:l*taps<=ocg*taps) by (apply Z.mul_le_mono_nonneg_r;lia).
  assert (A5:0<=b*(G*gs)) by nia.
  assert (A6:0<=g*gs) by nia.
  assert (A7:0<=g*(ocg*terms)) by nia.
  assert (A8:0<=l*taps) by nia.
  rewrite Z.mul_add_distr_r,Z.mul_1_l in A1,A2,A3.
  split;[lia|split;[rewrite Z.mul_assoc in A3;lia|split;lia]].
Qed.

Section Kernel.
Variable syntax:warp_fold_syntax.
Variable ids:xq_ids.
Variable s:xq_shape.
Variable parameters:list (nat*runtime_type).
Variable out_position:nat.
Variable cfg:byte_memory_config.
Variable context:thread_execution_context.
Hypothesis Facts:xq_source_facts syntax ids s.
Hypothesis SmallAxes:tq_axes_small (xq_group s).
Hypothesis InputView:subgroup_caller_fp32_viewb parameters (tid_input (tqi_base (xqi_tq ids)))=true.
Hypothesis WeightView:subgroup_caller_fp32_viewb parameters (tid_weight (tqi_base (xqi_tq ids)))=true.
Hypothesis OutputView:subgroup_caller_fp32_viewb parameters (wf_view syntax)=true.
Hypothesis ReadViews:subgroup_parameter_read_views_checkb parameters out_position
  [tid_input (tqi_base (xqi_tq ids));tid_weight (tqi_base (xqi_tq ids))]=true.
Hypothesis OutputAt:exists ty,nth_error parameters out_position=Some (wf_view syntax,ty).
Let G:=Z.of_nat (xq_groups s).
Let oc:=Z.of_nat (xq_oc s).
Let ocg:=Z.of_nat (xq_ocg s).
Let lout:=Z.of_nat (tq_out_plane (xq_group s)).
Let plane:=Z.of_nat (tq_plane (xq_group s)).
Let gs:=Z.of_nat (xq_icg s*tq_plane (xq_group s)).
Let bstride:=Z.of_nat (xq_ic s*tq_plane (xq_group s)).
Let taps:=Z.of_nat (tq_taps (xq_group s)).
Let terms:=Z.of_nat (tq_terms (xq_group s)).
Let gweights:=Z.of_nat (xq_icg s*xq_ocg s*tq_taps (xq_group s)).

(** The source word of output element [idx = r*OP + j]. *)
Definition xq_source_word snapshot xview wview (idx:nat) : Z :=
  let r:=Z.of_nat idx/lout in let j:=Z.of_nat idx mod lout in
  xq_event_word syntax ids s cfg context snapshot xview wview (xq_row_base r oc ocg bstride gs) (xq_row_wbase r oc ocg gweights taps) j.
Definition xq_source_payload snapshot xview wview (idx:nat) :=
  encode_integer (config_byte_order cfg) Store32 (xq_source_word snapshot xview wview idx).

(** Size bound: every index the source computes stays below [2^62]. *)
Definition xq_source_sizes rows :=
  rows*bstride+oc*terms+ocg*taps+rows*lout+terms*plane+plane+terms+lout+ocg*terms*terms<4611686018427387904.

Lemma xq_kernel_identities :
  oc=G*ocg /\ bstride=G*gs /\ gweights=ocg*terms /\ 0<G /\ 0<ocg /\ 0<lout /\ 0<plane /\ 0<taps<=terms /\
  Z.of_nat (tq_out_channels (xq_group s)*tq_terms (xq_group s))=ocg*terms /\
  Z.of_nat (tq_in_channels (xq_group s)*tq_plane (xq_group s))=gs.
Proof using Facts.
  pose proof (xq_shape_validb_facts _ (xqf_shape _ _ _ Facts)) as Shape.
  pose proof (xqs_groups _ Shape);pose proof (xqs_ocg _ Shape);pose proof (xqs_icg _ Shape).
  pose proof (xq_out_plane_positive s Shape);pose proof (xq_plane_positive s Shape);pose proof (xq_taps_positive s Shape).
  unfold G,oc,ocg,lout,plane,gs,bstride,taps,terms,gweights,xq_oc,xq_ic,xq_icg,xq_ocg,tq_terms in *.
  rewrite !Nat2Z.inj_mul.
  repeat split;nia.
Qed.

Theorem xq_source_event_writes : forall env root snapshot schema values entries output_view xview wview rows events memory final,
  input_contract_valid Index64 cfg (map snd parameters) schema values entries ->
  native_argument_noaliasb (map snd parameters) schema out_position=true ->
  parameter_environment parameters values env -> argument_view values out_position=Some output_view ->
  check_execution_context Index64 context=Returned tt ->
  env (tid_input (tqi_base (xqi_tq ids)))=Some (FloatingMemrefBinding Binary32 xview) ->
  env (tid_weight (tqi_base (xqi_tq ids)))=Some (FloatingMemrefBinding Binary32 wview) ->
  eval_pure_prefix Index64 context (wf_root syntax) env=Returned root ->
  wf_chain syntax cfg context memory events final ->
  Forall (wf_event_capture syntax context root) events ->
  Forall (fun event=>0<=wf_event_row event<rows /\ 0<=wf_event_column event<lout) events ->
  0<=rows -> xq_source_sizes rows ->
  subgroup_unchanged_inputs (view_allocation output_view) memory snapshot ->
  Forall (wf_event_write (view_allocation output_view) lout (xq_source_payload snapshot xview wview)) events /\
  subgroup_unchanged_inputs (view_allocation output_view) final snapshot.
Proof.
  intros env root snapshot schema values entries output_view xview wview rows events memory final Contract Noalias Parameters
    Output Context Hx Hw Root Chain.
  assert (RootKept:tc_keeps env root) by exact (tc_pure_keeps _ _ _ _ Root).
  assert (RootParameters:parameter_environment parameters values root)
    by (eapply parameter_environment_preserved;[intros id value Known;exact (RootKept _ _ Known)|exact Parameters]).
  assert (Constant:forall id ty value,tc_constant_is (wf_root syntax) id ty value=true ->
    root id=Some (ScalarBinding (make_bits Index64 ty value))).
  { intros id ty value Is;unfold tc_constant_is in Is.
    destruct (tc_root_constant (wf_root syntax) id ty) as [found|] eqn:Found;[|discriminate].
    apply Z.eqb_eq in Is;subst found.
    destruct (tc_root_constant_member _ _ _ _ (xqf_root _ _ _ Facts) Found) as [instruction [Member Binding]].
    exact (tc_root_prefix _ _ _ _ Context (xqf_root _ _ _ Facts) Root _ _ _ Member Binding). }
  assert (Small:forall value,0<=value<9223372036854775808 -> make_bits Index64 Index value=Bits Index value).
  { intros value Range;unfold make_bits;rewrite normalize_bits_small;[reflexivity|].
    change (scalar_modulus Index64 Index) with 18446744073709551616;lia. }
  assert (ConstantI:forall id v,tc_constant_is (wf_root syntax) id Index v=true -> 0<=v<9223372036854775808 ->
    root id=Some (ScalarBinding (Bits Index v))) by (intros id v C V;rewrite (Constant _ _ _ C),Small by exact V;reflexivity).
  destruct xq_kernel_identities as [OcE [BsE [GwE [G0 [Ocg0 [Lout0 [Plane0 [TapsR [OCT ICP]]]]]]]]].
  assert (Gs0:0<=gs) by (unfold gs;lia).
  assert (Terms1:1<=terms) by lia.
  assert (RZero:root (wf_zero syntax)=Some (ScalarBinding (Bits Index 0))) by (rewrite (Constant _ _ _ (xqf_zero _ _ _ Facts));reflexivity).
  assert (ROne:root (wf_one syntax)=Some (ScalarBinding (Bits Index 1))) by (rewrite (Constant _ _ _ (xqf_one _ _ _ Facts));reflexivity).
  induction Chain as [memory|event following final Execute Chain IH];intros Captures Bounds Rows Sizes Frame.
  - split;[constructor|exact Frame].
  - inversion Captures as [|? ? Capture TailCaptures];subst.
    inversion Bounds as [|? ? Bound TailBounds];subst;destruct Bound as [RowBound ColumnBound].
    unfold wf_event_capture,wf_column_capture in Capture.
    set (row:=wf_event_row event) in *;set (column:=wf_event_column event) in *.
    unfold xq_source_sizes in Sizes.
    assert (TP0:0<=terms*plane) by (apply Z.mul_nonneg_nonneg;lia).
    assert (OT0:0<=oc*terms) by (apply Z.mul_nonneg_nonneg;lia).
    assert (OG0:0<=ocg*taps) by (apply Z.mul_nonneg_nonneg;lia).
    assert (OTT:0<=ocg*terms*terms) by (apply Z.mul_nonneg_nonneg;[apply Z.mul_nonneg_nonneg|];lia).
    assert (RB0:0<=rows*bstride) by (apply Z.mul_nonneg_nonneg;lia).
    assert (RL0:0<=rows*lout) by (apply Z.mul_nonneg_nonneg;lia).
    assert (Rows1:1<=rows) by lia.
    assert (RowsBound:rows<=rows*lout) by (apply xq_le_mul;lia).
    assert (BsBound:bstride<=rows*bstride) by (apply xq_le_mul_l;lia).
    assert (GsBound:gs<=bstride) by (rewrite BsE;apply xq_le_mul_l;lia).
    assert (OcgBound:ocg<=oc) by (rewrite OcE;apply xq_le_mul_l;lia).
    assert (OcBound:oc<=oc*terms) by (apply xq_le_mul;lia).
    assert (GwBound:gweights<=oc*terms) by (rewrite GwE;apply Z.mul_le_mono_nonneg_r;lia).
    destruct (xq_row_bounds row rows G ocg gs taps terms ltac:(lia) G0 Ocg0 Gs0 ltac:(lia)) as [BaseIn [WbaseIn [Base0 Wbase0]]].
    rewrite <-OcE,<-BsE in BaseIn,Base0.
    rewrite <-OcE,<-GwE in WbaseIn,Wbase0.
    assert (RowLout:row*lout+lout<=rows*lout).
    { pose proof (Z.mul_le_mono_nonneg_r (row+1) rows lout ltac:(lia) ltac:(lia)) as M;rewrite Z.mul_add_distr_r,Z.mul_1_l in M;lia. }
    assert (RL1:0<=row*lout) by (apply Z.mul_nonneg_nonneg;lia).
    destruct (bind_fresh root (wf_row syntax) (ScalarBinding (make_bits Index64 Index row))) as [entered| | | |] eqn:Entered;
      cbn [bind_execution] in Capture;try discriminate.
    destruct (eval_pure_prefix Index64 context (wf_row_prefix syntax) entered) as [rowenv| | | |] eqn:RowEnv;
      cbn [bind_execution] in Capture;try discriminate.
    pose proof (tc_keeps_fresh _ _ _ _ Entered) as KE.
    assert (Hrow:entered (wf_row syntax)=Some (ScalarBinding (Bits Index row))).
    { rewrite (bind_fresh_lookup _ _ _ _ Entered),Small by lia;reflexivity. }
    destruct (xq_row_prefix syntax ids context entered rowenv row oc ocg bstride gs gweights taps lout Context (xqf_row _ _ _ Facts) Hrow
      (KE _ _ (ConstantI _ _ (xqf_oc _ _ _ Facts) ltac:(fold oc;lia)))
      (KE _ _ (ConstantI _ _ (xqf_group_channels _ _ _ Facts) ltac:(fold ocg;lia)))
      (KE _ _ (ConstantI _ _ (xqf_bstride _ _ _ Facts) ltac:(fold bstride;lia)))
      (KE _ _ (ConstantI _ _ (xqf_group_stride _ _ _ Facts) ltac:(fold gs;lia)))
      (KE _ _ (ConstantI _ _ (xqf_group_weights _ _ _ Facts) ltac:(fold gweights;lia)))
      (KE _ _ (ConstantI _ _ (xqf_taps _ _ _ Facts) ltac:(fold taps;lia)))
      (KE _ _ (ConstantI _ _ (xqf_lout _ _ _ Facts) ltac:(fold lout;lia)))
      ltac:(lia) ltac:(change (scalar_half Index64 Index) with 9223372036854775808;lia) ltac:(lia) Ocg0 ltac:(lia) Gs0
      ltac:(lia) ltac:(lia) ltac:(lia)
      ltac:(change (scalar_half Index64 Index) with 9223372036854775808;lia)
      ltac:(change (scalar_half Index64 Index) with 9223372036854775808;lia)
      ltac:(change (scalar_half Index64 Index) with 9223372036854775808;lia) RowEnv) as [KR [Hbase [Hwbase Hobase]]].
    pose proof (tc_keeps_fresh _ _ _ _ Capture) as KC.
    set (parent:=wf_event_env event) in *.
    assert (Kept:tc_keeps root parent) by (intros id value Known;apply KC,KR,KE,Known).
    assert (Hj:parent (wf_column syntax)=Some (ScalarBinding (Bits Index column))).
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
    assert (InputsApart:forall id view,In id [tid_input (tqi_base (xqi_tq ids));tid_weight (tqi_base (xqi_tq ids))] ->
      env id=Some (FloatingMemrefBinding Binary32 view) -> view_allocation view<>view_allocation output_view).
    { intros id view Member Known.
      exact (subgroup_parameter_read_view_separated _ _ _ _ _ _ _ _ _ _ _ Contract Noalias Parameters Output ReadViews
        id _ view Member Known eq_refl). }
    assert (FrameX:wf_event_before event (view_allocation xview)=snapshot (view_allocation xview))
      by (apply Frame;apply (InputsApart _ _ (or_introl eq_refl) Hx)).
    assert (FrameW:wf_event_before event (view_allocation wview)=snapshot (view_allocation wview))
      by (apply Frame;apply (InputsApart _ _ (or_intror (or_introl eq_refl)) Hw)).
    destruct (xqf_initial _ _ _ Facts) as [init [Init InitZero]].
    assert (HInit:root init=Some (FloatingBinding (FloatBits Binary32 0))).
    { exact (tc_root_prefix _ _ _ _ Context (xqf_root _ _ _ Facts) Root _ init _ (tc_root_float_zero_member _ _ InitZero) eq_refl). }
    destruct (xq_event_store syntax ids s cfg context Facts SmallAxes ltac:(rewrite OCT;fold terms;lia) Context parent (wf_event_fuel event)
      (wf_event_before event) (wf_event_after event) (xq_row_base row oc ocg bstride gs) (xq_row_wbase row oc ocg gweights taps)
      (row*lout) column xview wview output_view
      (fun id v C V=>Kept _ _ (ConstantI id v C V)) (Kept _ _ RZero) (Kept _ _ ROne)
      (Kept _ _ (ConstantI _ _ (xqf_terms _ _ _ Facts) ltac:(fold terms;lia)))
      (KC _ _ Hbase) (KC _ _ Hwbase) (KC _ _ Hobase) Hj
      ltac:(intros i E;rewrite Init in E;injection E as <-;exact (Kept _ _ HInit))
      (Kept _ _ (RootKept _ _ Hx)) (Kept _ _ (RootKept _ _ Hw)) ParentView Width Offset Strides
      Base0 Wbase0 RL1 ltac:(fold lout;lia)
      ltac:(change (scalar_half Index64 Index) with 9223372036854775808;rewrite ICP;lia)
      ltac:(change (scalar_half Index64 Index) with 9223372036854775808;rewrite OCT;lia)
      ltac:(change (scalar_half Index64 Index) with 9223372036854775808;lia)
      ltac:(change (scalar_half Index64 Index) with 9223372036854775808;fold plane;lia)
      ltac:(change (scalar_half Index64 Index) with 9223372036854775808;fold lout;lia)
      Execute) as [allocation [Present Written]].
    assert (Write:wf_event_write (view_allocation output_view) lout (xq_source_payload snapshot xview wview) event).
    { exists allocation;split;[exact Present|rewrite Written].
      unfold wf_event_output;fold row column.
      rewrite Z2Nat.id by lia.
      f_equal;f_equal.
      unfold xq_source_payload,xq_source_word;rewrite Z2Nat.id by lia.
      replace ((row*lout+column)/lout) with row by (apply Z.div_unique with (r:=column);lia).
      replace ((row*lout+column) mod lout) with column by (apply Z.mod_unique with (q:=row);lia).
      f_equal;unfold xq_event_word.
      apply tc_zfold_ext;intros t a;unfold xq_event_step.
      rewrite (tc_load_word_frame _ _ _ _ wview _ FrameW),(tc_load_word_frame _ _ _ _ xview _ FrameX);reflexivity. }
    assert (NextFrame:subgroup_unchanged_inputs (view_allocation output_view) (wf_event_after event) snapshot).
    { intros id Different;rewrite Written;unfold subgroup_output_memory;rewrite replace_allocation_other by exact Different.
      apply Frame;exact Different. }
    destruct (IH TailCaptures TailBounds Rows Sizes NextFrame) as [Writes FinalFrame].
    split;[constructor;[exact Write|exact Writes]|exact FinalFrame].
Qed.

(** The complete source run: the caller memory with every output element [idx < rows*OP] replaced by
    its declared source word. *)
Theorem xq_source_kernel_bytes : forall env schema values entries output_view xview wview rows fuel returned final,
  input_contract_valid Index64 cfg (map snd parameters) schema values entries ->
  native_argument_noaliasb (map snd parameters) schema out_position=true ->
  parameter_environment parameters values env -> argument_view values out_position=Some output_view ->
  check_execution_context Index64 context=Returned tt ->
  env (tid_input (tqi_base (xqi_tq ids)))=Some (FloatingMemrefBinding Binary32 xview) ->
  env (tid_weight (tqi_base (xqi_tq ids)))=Some (FloatingMemrefBinding Binary32 wview) ->
  env (wf_rows syntax)=Some (ScalarBinding (Bits Index rows)) -> 0<=rows -> xq_source_sizes rows ->
  eval_region_in_context fuel Index64 cfg context ReturnExit [] (wf_kernel syntax) env (listed_memory entries)=Returned (returned,final) ->
  returned=[] /\ exists allocation,listed_memory entries (view_allocation output_view)=Some allocation /\
  byte_memory_equiv final (subgroup_output_memory (listed_memory entries) (view_allocation output_view) allocation
    (warp_fold_reference_cells (xq_source_payload (listed_memory entries) xview wview) (seq 0 (Z.to_nat (rows*lout)))
      (allocation_cells allocation))).
Proof.
  intros env schema values entries output_view xview wview rows fuel returned final Contract Noalias Parameters Output Context
    Hx Hw Rows RowsNonnegative Sizes Run.
  unfold wf_kernel in Run.
  destruct (successful_pure_prefix_entry _ _ _ _ _ _ _ _ _ _ _ _ Context (tc_root_constants_pure _ (xqf_root _ _ _ Facts)) Run)
    as [remaining [root [Root Tail]]].
  assert (Constant:forall id ty value,tc_constant_is (wf_root syntax) id ty value=true ->
    root id=Some (ScalarBinding (make_bits Index64 ty value))).
  { intros id ty value Is;unfold tc_constant_is in Is.
    destruct (tc_root_constant (wf_root syntax) id ty) as [found|] eqn:Found;[|discriminate].
    apply Z.eqb_eq in Is;subst found.
    destruct (tc_root_constant_member _ _ _ _ (xqf_root _ _ _ Facts) Found) as [instruction [Member Binding]].
    exact (tc_root_prefix _ _ _ _ Context (xqf_root _ _ _ Facts) Root _ _ _ Member Binding). }
  destruct xq_kernel_identities as [OcE [BsE [GwE [G0 [Ocg0 [Lout0 [Plane0 [TapsR [OCT ICP]]]]]]]]].
  unfold xq_source_sizes in Sizes.
  assert (0<=terms*plane) by (apply Z.mul_nonneg_nonneg;lia).
  assert (0<=rows*bstride) by (apply Z.mul_nonneg_nonneg;unfold bstride;lia).
  assert (0<=oc*terms) by (apply Z.mul_nonneg_nonneg;lia).
  assert (0<=ocg*taps) by (apply Z.mul_nonneg_nonneg;lia).
  assert (0<=ocg*terms*terms) by (apply Z.mul_nonneg_nonneg;[apply Z.mul_nonneg_nonneg|];lia).
  assert (0<=rows*lout) by (apply Z.mul_nonneg_nonneg;lia).
  assert (LoutSmall:lout<4611686018427387904) by lia.
  assert (Zero:root (wf_zero syntax)=Some (ScalarBinding (Bits Index 0))) by (rewrite (Constant _ _ _ (xqf_zero _ _ _ Facts));reflexivity).
  assert (One:root (wf_one syntax)=Some (ScalarBinding (Bits Index 1))) by (rewrite (Constant _ _ _ (xqf_one _ _ _ Facts));reflexivity).
  assert (Columns:root (wf_columns syntax)=Some (ScalarBinding (Bits Index lout))).
  { rewrite (Constant _ _ _ (xqf_columns _ _ _ Facts));unfold make_bits;rewrite normalize_bits_small;[reflexivity|].
    change (scalar_modulus Index64 Index) with 18446744073709551616;fold lout;lia. }
  assert (RootRows:root (wf_rows syntax)=Some (ScalarBinding (Bits Index rows)))
    by (eapply pure_prefix_preserves_existing;[exact Root|exact Rows]).
  assert (RowsRange:0<=rows<scalar_half Index64 Index).
  { change (scalar_half Index64 Index) with 9223372036854775808.
    pose proof (Z.mul_le_mono_nonneg_l 1 lout rows ltac:(lia) ltac:(lia));lia. }
  assert (ColumnsHalf:0<=lout<scalar_half Index64 Index) by (change (scalar_half Index64 Index) with 9223372036854775808;lia).
  assert (RowPure:forallb pure_prefix_instruction (wf_row_prefix syntax)=true).
  { assert (Erase:forall l,forallb pure_prefix_instruction (map tc_erase l)=forallb pure_prefix_instruction l).
    { induction l as [|i rest IH];[reflexivity|cbn;rewrite IH;destruct i;reflexivity]. }
    rewrite <-Erase,(xqf_row _ _ _ Facts);reflexivity. }
  destruct (wf_kernel_tail_events syntax cfg context root remaining (listed_memory entries) returned final rows lout Context
    RowPure Zero One RootRows RowsRange Columns ColumnsHalf Tail) as [Returned [events [Chain [Captures Coordinates]]]].
  pose proof (wf_event_bounds _ _ _ RowsNonnegative (ltac:(lia):0<=lout) Coordinates) as Bounds.
  pose proof (wf_coordinates_complete _ _ _ RowsNonnegative (ltac:(lia):0<=lout) Coordinates) as Coverage.
  destruct (xq_source_event_writes env root (listed_memory entries) schema values entries output_view xview wview rows events
    (listed_memory entries) final Contract Noalias Parameters Output Context Hx Hw Root Chain Captures Bounds RowsNonnegative
    ltac:(unfold xq_source_sizes;exact Sizes) ltac:(intros id Different;reflexivity)) as [Writes _].
  destruct (caller_argument_view_valid _ _ _ _ _ _ _ _ Contract Output) as [Global [Admission [allocation [Present Live]]]].
  split;[exact Returned|exists allocation;split;[exact Present|]].
  eapply wf_source_complete_bytes;[exact Chain|exact Writes|exact Present| |intros;apply encode_integer_length].
  rewrite Coverage,Z2Nat.inj_mul by lia;apply Permutation_refl.
Qed.
End Kernel.

(** The source word of each output is the machine's declared chain [xq_chain] over the caller's
    initial weight and input words. *)
Theorem xq_source_word_value : forall syntax ids s cfg context memory xview wview idx,
  xq_source_facts syntax ids s ->
  let r:=(idx/xq_out_plane s)%nat in
  xq_source_word syntax ids s cfg context memory xview wview idx=
  xq_chain s (tc_view_words cfg context memory wview) (tc_view_words cfg context memory xview) r (idx mod xq_out_plane s).
Proof.
  intros syntax ids s cfg context memory xview wview idx Facts r.
  pose proof (xq_shape_validb_facts _ (xqf_shape _ _ _ Facts)) as Shape.
  pose proof (xq_out_plane_positive s Shape) as Lp;pose proof (xq_oc_positive s Shape) as Oc.
  pose proof (xqs_ocg _ Shape) as Ocg;pose proof (xqs_groups _ Shape) as G0.
  pose proof (xq_taps_positive s Shape) as T0.
  unfold xq_source_word,xq_event_word,xq_chain,xq_out_plane,xq_terms in *.
  set (q:=xq_group s) in *.
  rewrite <-Nat2Z.inj_div,<-Nat2Z.inj_mod.
  fold r.
  change 0 with (Z.of_nat 0) at 1;rewrite tc_zfold_seq,Nat2Z.id.
  apply tg_fold_left_ext_in;intros acc t Member;apply in_seq in Member;fold q in Member.
  unfold xq_event_step,xq_step,tc_view_words;fold q.
  assert (J:(idx mod tq_out_plane q<tq_out_plane q)%nat) by (apply Nat.mod_upper_bound;lia).
  destruct (xq_zwindow_index syntax ids s (idx mod tq_out_plane q) t Facts J ltac:(fold q;lia)) as [Inside [_ Index]].
  fold q in Inside,Index.
  rewrite Inside.
  destruct (tq_insideb q (idx mod tq_out_plane q) t) eqn:In;[|reflexivity].
  set (oc:=(r mod xq_oc s)%nat).
  assert (OcE:xq_oc s=(xq_groups s*xq_ocg s)%nat) by reflexivity.
  assert (Ocl:(oc<xq_oc s)%nat) by (apply Nat.mod_upper_bound;lia).
  set (g:=(oc/xq_ocg s)%nat);set (l:=(oc mod xq_ocg s)%nat).
  assert (Od:oc=(xq_ocg s*g+l)%nat) by (apply Nat.div_mod;lia).
  assert (Ll:(l<xq_ocg s)%nat) by (apply Nat.mod_upper_bound;lia).
  (* the row bases as natural numbers *)
  assert (RowZ:Z.of_nat r/Z.of_nat (xq_oc s)=Z.of_nat (r/xq_oc s) /\ Z.of_nat r mod Z.of_nat (xq_oc s)=Z.of_nat oc).
  { split;[symmetry;apply Nat2Z.inj_div|unfold oc;symmetry;apply Nat2Z.inj_mod]. }
  assert (OcZ:Z.of_nat oc/Z.of_nat (xq_ocg s)=Z.of_nat g /\ Z.of_nat oc mod Z.of_nat (xq_ocg s)=Z.of_nat l).
  { split;[unfold g;symmetry;apply Nat2Z.inj_div|unfold l;symmetry;apply Nat2Z.inj_mod]. }
  unfold xq_row_base,xq_row_wbase;rewrite (proj1 RowZ),(proj2 RowZ),(proj1 OcZ),(proj2 OcZ).
  f_equal.
  - (* the weight address *)
    unfold xq_weight_index;fold q oc g l.
    pose proof (tq_zweight_index q l t T0) as Wi.
    unfold xq_taps;fold q.
    f_equal;rewrite Nat2Z.inj_add,<-Wi,!Nat2Z.inj_mul;lia.
  - (* the input address *)
    rewrite (Index eq_refl).
    unfold xq_input_index;fold q oc g.
    unfold tq_input_index,tq_input_at.
    f_equal;unfold xq_ic,xq_icg;fold q.
    rewrite !Nat2Z.inj_add,!Nat2Z.inj_mul;lia.
Qed.
