(** The complete block-tap [packed_conv] source kernel: every output event writes the sequential TF32
    chain of its row and position over the packed weights ([tb_zweight]), computed from the
    caller's initial input and packed weight words, and nothing else changes. Copies of the phase
    window, event and kernel theorems (Tf32PhaseWindow.v, Tf32PhaseEvent.v, Tf32PhaseKernel.v) over
    the block-tap template facts. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat Lia Sorting.Permutation.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeTypes RuntimeStructured
 StructuredIR FloatingBits FloatingValue FloatingOps RuntimeMemory.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding LaunchContext Memref MemoryEquivalence FiniteMemory.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Spec.machine Require Import Tf32MmaContraction Tf32ConvContraction.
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
 Tf32SourcePrefix Tf32SourceEvent Tf32SourceKernel.
From Kcert.Analyses.tf32conv Require Import Tf32ConvTemplate Tf32ConvIteration Tf32ConvBody Tf32ConvEvent Tf32ConvRecipe
 Tf32ConvKernel.
From Kcert.Spec.machine Require Import Tf32PhaseConvContraction Tf32PhaseBlockTapContraction.
From Kcert.Analyses.tf32phase Require Import Tf32PhaseTemplate Tf32PhaseFacts Tf32PhaseIteration Tf32PhaseShape Tf32PhaseWindow
 Tf32PhaseBody Tf32PhaseEvent Tf32PhaseBlockTapTemplate Tf32PhaseBlockTapFacts Tf32PhaseBlockTapBody.
From Kcert.Spec.target Require Import Tf32Numerics.
From Kcert.Analyses.software Require Import FloatingSoftwareExecution.
From Kcert.Analyses.warpfold Require Import WarpFoldFoldRun.
From Kcert.Analyses.integer Require Import I32SubgroupEpilogue.
From Kcert.Analyses.tf32conv Require Import Tf32ConvWindow.
From Kcert.Analyses.tf32mma Require Import Tf32SourceEvent.
Import ListNotations.
Open Scope Z_scope.

(** ** The window *)
Theorem tb_zwindow_index : forall syntax pk s (p k:nat),tb_source_facts syntax pk s ->
  (p<tq_out_plane s)%nat -> (k<tq_terms s)%nat ->
  tq_zinside syntax (tbi_tq pk) s (Z.of_nat p) (Z.of_nat k)=tq_insideb s p k /\
  0<=tq_zlocal syntax (tbi_tq pk) s (Z.of_nat p) (Z.of_nat k)<Z.of_nat (tq_in_channels s*tq_plane s) /\
  (tq_insideb s p k=true -> tq_zlocal syntax (tbi_tq pk) s (Z.of_nat p) (Z.of_nat k)=Z.of_nat (tq_input_index s 0 p k)).
Proof.
  intros syntax pk s p k Facts P K.
  pose proof (tb_facts_shape _ _ _ Facts) as Shape.
  pose proof (tq_taps_positive s Shape) as T0.
  destruct (tqs_d _ Shape) as [Ed0 Kd0 Sd0 Dd0 Od0];destruct (tqs_h _ Shape) as [Eh0 Kh0 Sh0 Dh0 Oh0];
    destruct (tqs_w _ Shape) as [Ew0 Kw0 Sw0 Dw0 Ow0].
  destruct (tq_term_ranges s Shape k K) as [Ic [Kd [Kh Kw]]];destruct (tq_pos_ranges s Shape p P) as [Pd [Ph Pw]].
  assert (RowRange:(k/tq_taps s+1<=tq_in_channels s)%nat).
  { assert ((k/tq_taps s<tq_in_channels s)%nat) by (apply Nat.Div0.div_lt_upper_bound;unfold tq_terms in K;nia);lia. }
  unfold tq_zlocal,tq_zcolumn,tq_zinside,tq_zflags,tq_insideb,tq_input_index,tq_input_at.
  unfold tq_spread_d,tq_spread_h,tq_spread_w,tq_term_channel.
  destruct (tbf_dims _ _ _ Facts) as [One|[Two|Three]].
  - destruct (tq_window_flat1 _ _ _ One (tbf_window _ _ _ Facts)) as (_&D1&KD1&SD1&DD1&PD0&OD1&H1&KH1&SH1&DH1&PH0&OH1&CAw&_).
    destruct (tq_axis_shift_facts _ _ _ _ _ _ CAw) as [ShW WrW].
    unfold tq_zwindow;rewrite One;cbn [tq_zaxis_of flat_map app].
    repeat first [rewrite <-Nat2Z.inj_div|rewrite <-Nat2Z.inj_mod].
    assert (Taps:tq_taps s=tq_kernel_w s) by (unfold tq_taps;rewrite KD1,KH1;lia).
    assert (Pl:tq_plane s=tq_width s) by (unfold tq_plane;rewrite D1,H1;lia).
    assert (Pq:(p<tq_out_w s)%nat) by (unfold tq_out_plane in P;rewrite OD1,OH1 in P;lia).
    assert (Hpw:tq_pos_w s p=p) by (unfold tq_pos_w;apply Nat.mod_small,Pq).
    assert (Hph:tq_pos_h s p=0%nat) by (unfold tq_pos_h;rewrite OH1;apply Nat.mod_1_r).
    assert (Hpd:tq_pos_d s p=0%nat) by (unfold tq_pos_d;rewrite OH1,Nat.div_1_r,(Nat.div_small p) by exact Pq;reflexivity).
    assert (Kq:(k mod tq_taps s<tq_kernel_w s)%nat) by (rewrite <-Taps;apply Nat.mod_upper_bound;lia).
    assert (Hkw:tq_term_kw s k=(k mod tq_taps s)%nat) by (unfold tq_term_kw;apply Nat.mod_small,Kq).
    assert (Hkh:tq_term_kh s k=0%nat) by (unfold tq_term_kh;rewrite KH1;apply Nat.mod_1_r).
    assert (Hkd:tq_term_kd s k=0%nat) by (unfold tq_term_kd;rewrite KH1,Nat.div_1_r,(Nat.div_small (k mod tq_taps s)) by exact Kq;reflexivity).
    rewrite Hpw,Hph,Hpd,Hkw,Hkh,Hkd,PD0,PH0,SD1,SH1,D1,H1.
    destruct (tq_axis_link (tq_width s) (tq_step_w s) (tq_dilation_w s) (tq_pad_w s) _ p (k mod tq_taps s) Sw0 Ew0 ShW WrW) as [In [Range Index]].
    cbn [fold_left];rewrite In.
    assert (U:tq_axis_inb 0 1 1 (0+0*tq_dilation_d s)=true) by reflexivity.
    assert (U':tq_axis_inb 0 1 1 (0+0*tq_dilation_h s)=true) by reflexivity.
    rewrite U,U';cbn [andb].
    split;[reflexivity|split].
    + rewrite Pl;nia.
    + intros Inside;rewrite (Index Inside),Pl.
      rewrite (tq_unit_coord (tq_dilation_d s)),(tq_unit_coord (tq_dilation_h s));lia.
  - destruct (tq_window_flat2 _ _ _ Two (tbf_window _ _ _ Facts)) as (_&_&_&_&D1&KD1&SD1&DD1&PD0&OD1&CAh&CAw).
    destruct (tq_axis_shift_facts _ _ _ _ _ _ CAh) as [ShH WrH];destruct (tq_axis_shift_facts _ _ _ _ _ _ CAw) as [ShW WrW].
    unfold tq_zwindow;rewrite Two;cbn [tq_zaxis_of flat_map app].
    assert (Taps:tq_taps s=(tq_kernel_h s*tq_kernel_w s)%nat) by (unfold tq_taps;rewrite KD1;lia).
    assert (Pl:tq_plane s=(tq_height s*tq_width s)%nat) by (unfold tq_plane;rewrite D1;lia).
    assert (Pq:(p/tq_out_w s<tq_out_h s)%nat).
    { apply Nat.Div0.div_lt_upper_bound;unfold tq_out_plane in P;rewrite OD1 in P;nia. }
    assert (Kq:((k mod tq_taps s)/tq_kernel_w s<tq_kernel_h s)%nat).
    { apply Nat.Div0.div_lt_upper_bound;pose proof (Nat.mod_upper_bound k (tq_taps s) ltac:(lia));rewrite Taps in *;nia. }
    assert (Hph:tq_pos_h s p=(p/tq_out_w s)%nat) by (unfold tq_pos_h;apply Nat.mod_small,Pq).
    assert (Hpd:tq_pos_d s p=0%nat) by (unfold tq_pos_d;apply Nat.div_small,Pq).
    assert (Hkh:tq_term_kh s k=((k mod tq_taps s)/tq_kernel_w s)%nat) by (unfold tq_term_kh;apply Nat.mod_small,Kq).
    assert (Hkd:tq_term_kd s k=0%nat) by (unfold tq_term_kd;apply Nat.div_small,Kq).
    rewrite Hph,Hpd,Hkh,Hkd,PD0,SD1,D1.
    unfold tq_pos_w,tq_term_kw.
    repeat first [rewrite <-Nat2Z.inj_div|rewrite <-Nat2Z.inj_mod].
    destruct (tq_axis_link (tq_height s) (tq_step_h s) (tq_dilation_h s) (tq_pad_h s) _ (p/tq_out_w s) ((k mod tq_taps s)/tq_kernel_w s) Sh0 Eh0 ShH WrH) as [InH [RangeH IndexH]].
    destruct (tq_axis_link (tq_width s) (tq_step_w s) (tq_dilation_w s) (tq_pad_w s) _ (p mod tq_out_w s) ((k mod tq_taps s) mod tq_kernel_w s) Sw0 Ew0 ShW WrW)
      as [InW [RangeW IndexW]].
    cbn [fold_left].
    replace (((qz_inside _ && qz_aligned _) && qz_inside _) && qz_aligned _) with
      ((qz_inside (tq_zaxis_of syntax (tbi_tq pk) s 1 (Z.of_nat (p/tq_out_w s)) (Z.of_nat ((k mod tq_taps s)/tq_kernel_w s))) &&
        qz_aligned (tq_zaxis_of syntax (tbi_tq pk) s 1 (Z.of_nat (p/tq_out_w s)) (Z.of_nat ((k mod tq_taps s)/tq_kernel_w s)))) &&
       (qz_inside (tq_zaxis_of syntax (tbi_tq pk) s 2 (Z.of_nat (p mod tq_out_w s)) (Z.of_nat ((k mod tq_taps s) mod tq_kernel_w s))) &&
        qz_aligned (tq_zaxis_of syntax (tbi_tq pk) s 2 (Z.of_nat (p mod tq_out_w s)) (Z.of_nat ((k mod tq_taps s) mod tq_kernel_w s)))))
      by (rewrite !Bool.andb_assoc;reflexivity).
    cbn [tq_zaxis_of] in InH,InW,RangeH,RangeW,IndexH,IndexW|-*.
    rewrite InH,InW.
    assert (U:tq_axis_inb 0 1 1 (0+0*tq_dilation_d s)=true) by reflexivity.
    rewrite U;cbn [andb].
    split;[reflexivity|split].
    + rewrite Pl;nia.
    + intros Inside;apply Bool.andb_true_iff in Inside as [Ih Iw].
      rewrite (IndexH Ih),(IndexW Iw),Pl,(tq_unit_coord (tq_dilation_d s));lia.
  - destruct (tq_window_flat3 _ _ _ Three (tbf_window _ _ _ Facts)) as (_&_&_&_&_&_&_&CAd&CAh&CAw).
    destruct (tq_axis_shift_facts _ _ _ _ _ _ CAd) as [ShD WrD];destruct (tq_axis_shift_facts _ _ _ _ _ _ CAh) as [ShH WrH].
    destruct (tq_axis_shift_facts _ _ _ _ _ _ CAw) as [ShW WrW].
    unfold tq_zwindow;rewrite Three;cbn [tq_zaxis_of flat_map app].
    unfold tq_pos_d,tq_pos_h,tq_pos_w,tq_term_kd,tq_term_kh,tq_term_kw in *.
    repeat first [rewrite <-Nat2Z.inj_div|rewrite <-Nat2Z.inj_mod].
    destruct (tq_axis_link (tq_depth s) (tq_step_d s) (tq_dilation_d s) (tq_pad_d s) _ ((p/tq_out_w s)/tq_out_h s) (((k mod tq_taps s)/tq_kernel_w s)/tq_kernel_h s) Sd0 Ed0 ShD WrD) as [InD [RangeD IndexD]].
    destruct (tq_axis_link (tq_height s) (tq_step_h s) (tq_dilation_h s) (tq_pad_h s) _ ((p/tq_out_w s) mod tq_out_h s) (((k mod tq_taps s)/tq_kernel_w s) mod tq_kernel_h s) Sh0 Eh0 ShH WrH) as [InH [RangeH IndexH]].
    destruct (tq_axis_link (tq_width s) (tq_step_w s) (tq_dilation_w s) (tq_pad_w s) _ (p mod tq_out_w s) ((k mod tq_taps s) mod tq_kernel_w s) Sw0 Ew0 ShW WrW) as [InW [RangeW IndexW]].
    cbn [fold_left].
    match goal with |- context[((((?a && ?b) && ?c) && ?d) && ?e) && ?f] =>
      replace (((((a && b) && c) && d) && e) && f) with ((a && b) && (c && d) && (e && f)) by (rewrite !Bool.andb_assoc;reflexivity) end.
    rewrite InD,InH,InW.
    split;[reflexivity|split].
    + unfold tq_plane;rewrite !Nat2Z.inj_mul.
      apply tg_offset3_bound;lia.
    + intros Inside;apply Bool.andb_true_iff in Inside as [Inside Iw];apply Bool.andb_true_iff in Inside as [Id Ih].
      rewrite (IndexD Id),(IndexH Ih),(IndexW Iw);unfold tq_plane;lia.
Qed.

(** ** The row prefix, with the channel *)
Theorem tb_row_prefix : forall syntax ids context entered rowenv r oc bstride terms lout,
  check_execution_context Index64 context=Returned tt ->
  map tc_erase (wf_row_prefix syntax)=tc_row_template syntax ids ->
  entered (wf_row syntax)=Some (ScalarBinding (Bits Index r)) ->
  entered (tid_oc ids)=Some (ScalarBinding (Bits Index oc)) -> entered (tid_bstride ids)=Some (ScalarBinding (Bits Index bstride)) ->
  entered (tid_terms ids)=Some (ScalarBinding (Bits Index terms)) -> entered (tid_lout ids)=Some (ScalarBinding (Bits Index lout)) ->
  0<=r -> 0<oc -> 0<=bstride -> 0<=terms -> 0<lout ->
  r*bstride+oc*terms+r*lout<scalar_half Index64 Index ->
  eval_pure_prefix Index64 context (wf_row_prefix syntax) entered=Returned rowenv ->
  tc_keeps entered rowenv /\
  rowenv (tid_base ids)=Some (ScalarBinding (Bits Index (r/oc*bstride))) /\
  rowenv (tid_wbase ids)=Some (ScalarBinding (Bits Index (r mod oc*terms))) /\
  rowenv (tid_obase ids)=Some (ScalarBinding (Bits Index (r*lout))) /\
  rowenv (tid_channel ids)=Some (ScalarBinding (Bits Index (r mod oc))).
Proof.
  intros syntax ids context entered rowenv r oc bstride terms lout Context Row Hr Hoc Hbs Hterms Hlout R0 O0 B0 T0 L0 Bound Run.
  split;[exact (tc_pure_keeps _ _ _ _ Run)|].
  assert (Q:0<=r/oc<=r) by (split;[apply Z.div_pos;lia|apply Z.div_le_upper_bound;nia]).
  assert (M:0<=r mod oc<oc) by (apply Z.mod_pos_bound;lia).
  assert (MR:r mod oc<=r) by (apply Z.mod_le;lia).
  assert (RL:r<=r*lout) by nia.
  change (scalar_half Index64 Index) with 9223372036854775808 in Bound.
  assert (QB:r/oc*bstride<=r*bstride) by (apply Z.mul_le_mono_nonneg_r;lia).
  assert (MT:r mod oc*terms<=oc*terms) by (apply Z.mul_le_mono_nonneg_r;lia).
  unfold tc_row_template in Row.
  destruct (wf_row_prefix syntax) as [|i0 [|i1 [|i2 [|i3 [|i4 [|i5 rest]]]]]];cbn [map] in Row;try discriminate.
  injection Row as E0 E1 E2 E3 E4.
  destruct (tc_erase_scalar_inv _ _ _ _ E0) as [o0 [-> [O0' R0']]];destruct (tc_erase_scalar_inv _ _ _ _ E1) as [o1 [-> [O1 R1]]].
  destruct (tc_erase_scalar_inv _ _ _ _ E2) as [o2 [-> [O2 R2]]];destruct (tc_erase_scalar_inv _ _ _ _ E3) as [o3 [-> [O3 R3]]].
  destruct (tc_erase_scalar_inv _ _ _ _ E4) as [o4 [-> [O4 R4]]].
  cbn in O0',R0',O1,R1,O2,R2,O3,R3,O4,R4.
  cbn [eval_pure_prefix] in Run.
  destruct (eval_pure_instruction Index64 context (ScalarInstruction _ o0 _) entered) as [e1|x| |x|x] eqn:I0;
    cbn [bind_execution] in Run;try discriminate.
  destruct (tc_pure_scalar _ _ _ _ _ _ Context I0) as [vs [v [L [V B]]]].
  cbn [lookup_scalars] in L;rewrite Hr,Hoc in L;cbn [bind_execution] in L;injection L as <-.
  apply (tc_eval_binary _ _ DivU) in V;[|exact O0'|cbn;tauto].
  rewrite R0',tc_make_index_small in V by (cbn [tc_binary_value];change (scalar_half Index64 Index) with 9223372036854775808;nia).
  cbn [tc_binary_value] in V;subst v.
  pose proof (tc_fresh _ _ _ _ B) as Hbatch;pose proof (tc_keeps_fresh _ _ _ _ B) as K1;clear B.
  destruct (eval_pure_instruction Index64 context (ScalarInstruction _ o1 _) e1) as [e2|x| |x|x] eqn:I1;
    cbn [bind_execution] in Run;try discriminate.
  destruct (tc_pure_scalar _ _ _ _ _ _ Context I1) as [vs [v [L [V B]]]].
  cbn [lookup_scalars] in L;rewrite (K1 _ _ Hr),(K1 _ _ Hoc) in L;cbn [bind_execution] in L;injection L as <-.
  apply (tc_eval_binary _ _ RemU) in V;[|exact O1|cbn;tauto].
  rewrite R1,tc_make_index_small in V by (cbn [tc_binary_value];change (scalar_half Index64 Index) with 9223372036854775808;nia).
  cbn [tc_binary_value] in V;subst v.
  pose proof (tc_fresh _ _ _ _ B) as Hchannel;pose proof (tc_keeps_fresh _ _ _ _ B) as K2;clear B.
  destruct (eval_pure_instruction Index64 context (ScalarInstruction _ o2 _) e2) as [e3|x| |x|x] eqn:I2;
    cbn [bind_execution] in Run;try discriminate.
  destruct (tc_pure_scalar _ _ _ _ _ _ Context I2) as [vs [v [L [V B]]]].
  cbn [lookup_scalars] in L;rewrite (K2 _ _ Hbatch),(K2 _ _ (K1 _ _ Hbs)) in L;cbn [bind_execution] in L;injection L as <-.
  apply (tc_eval_binary _ _ Mul) in V;[|exact O2|cbn;tauto].
  rewrite R2,tc_make_index_small in V by (cbn [tc_binary_value];change (scalar_half Index64 Index) with 9223372036854775808;nia).
  cbn [tc_binary_value] in V;subst v.
  pose proof (tc_fresh _ _ _ _ B) as Hbase;pose proof (tc_keeps_fresh _ _ _ _ B) as K3;clear B.
  destruct (eval_pure_instruction Index64 context (ScalarInstruction _ o3 _) e3) as [e4|x| |x|x] eqn:I3;
    cbn [bind_execution] in Run;try discriminate.
  destruct (tc_pure_scalar _ _ _ _ _ _ Context I3) as [vs [v [L [V B]]]].
  cbn [lookup_scalars] in L;rewrite (K3 _ _ Hchannel),(K3 _ _ (K2 _ _ (K1 _ _ Hterms))) in L;cbn [bind_execution] in L;injection L as <-.
  apply (tc_eval_binary _ _ Mul) in V;[|exact O3|cbn;tauto].
  rewrite R3,tc_make_index_small in V by (cbn [tc_binary_value];change (scalar_half Index64 Index) with 9223372036854775808;nia).
  cbn [tc_binary_value] in V;subst v.
  pose proof (tc_fresh _ _ _ _ B) as Hwbase;pose proof (tc_keeps_fresh _ _ _ _ B) as K4;clear B.
  destruct (eval_pure_instruction Index64 context (ScalarInstruction _ o4 _) e4) as [e5|x| |x|x] eqn:I4;
    cbn [bind_execution] in Run;try discriminate.
  destruct (tc_pure_scalar _ _ _ _ _ _ Context I4) as [vs [v [L [V B]]]].
  cbn [lookup_scalars] in L;rewrite (K4 _ _ (K3 _ _ (K2 _ _ (K1 _ _ Hr)))),(K4 _ _ (K3 _ _ (K2 _ _ (K1 _ _ Hlout)))) in L;
    cbn [bind_execution] in L;injection L as <-.
  apply (tc_eval_binary _ _ Mul) in V;[|exact O4|cbn;tauto].
  rewrite R4,tc_make_index_small in V by (cbn [tc_binary_value];change (scalar_half Index64 Index) with 9223372036854775808;nia).
  cbn [tc_binary_value] in V;subst v.
  pose proof (tc_fresh _ _ _ _ B) as Hobase;pose proof (tc_keeps_fresh _ _ _ _ B) as K5;clear B.
  cbn [eval_pure_prefix] in Run;injection Run as <-.
  split;[exact (K5 _ _ (K4 _ _ Hbase))|split;[exact (K5 _ _ Hwbase)|split;[exact Hobase|exact (K5 _ _ (K4 _ _ (K3 _ _ Hchannel)))]]].
Qed.

(** ** One output event *)
Section Event.
Variable syntax:warp_fold_syntax.
Variable pk:tb_ids.
Variable s:tq_shape.
Variable cfg:byte_memory_config.
Variable context:thread_execution_context.
Hypothesis Facts:tb_source_facts syntax pk s.
Hypothesis Small:tq_axes_small s.
Hypothesis Context:check_execution_context Index64 context=Returned tt.
Let terms:=Z.of_nat (tq_terms s).
Let lout:=Z.of_nat (tq_out_plane s).

Definition tb_event_step memory xview wview base c j t acc :=
  if tq_zinside syntax (tbi_tq pk) s j t then
    fp32_fma_word (tf32_rna_word (tc_load_word cfg context memory wview (tb_zweight s c t)))
      (tf32_rna_word (tc_load_word cfg context memory xview (base+tq_zlocal syntax (tbi_tq pk) s j t))) acc
  else acc.
Definition tb_event_word memory xview wview base c j :=
  tc_zfold (tb_event_step memory xview wview base c j) 0 (Z.to_nat terms) 0.

Theorem tb_event_store : forall parent fuel memory after base c obase j xview wview oview,
  (forall id v,tc_constant_is (wf_root syntax) id Index v=true -> 0<=v<9223372036854775808 -> parent id=Some (ScalarBinding (Bits Index v))) ->
  tc_word_constants (tqi_base (tbi_tq pk)) parent ->
  parent (wf_zero syntax)=Some (ScalarBinding (Bits Index 0)) -> parent (wf_one syntax)=Some (ScalarBinding (Bits Index 1)) ->
  parent (tid_terms (tqi_base (tbi_tq pk)))=Some (ScalarBinding (Bits Index terms)) ->
  parent (tid_base (tqi_base (tbi_tq pk)))=Some (ScalarBinding (Bits Index base)) ->
  parent (tid_channel (tqi_base (tbi_tq pk)))=Some (ScalarBinding (Bits Index c)) ->
  parent (tid_obase (tqi_base (tbi_tq pk)))=Some (ScalarBinding (Bits Index obase)) ->
  parent (wf_column syntax)=Some (ScalarBinding (Bits Index j)) ->
  (forall init,wf_initial syntax=[init] -> parent init=Some (FloatingBinding (FloatBits Binary32 0))) ->
  parent (tid_input (tqi_base (tbi_tq pk)))=Some (FloatingMemrefBinding Binary32 xview) ->
  parent (tid_weight (tqi_base (tbi_tq pk)))=Some (FloatingMemrefBinding Binary32 wview) ->
  parent (wf_view syntax)=Some (FloatingMemrefBinding Binary32 oview) ->
  view_element oview=Store32 -> view_offset oview=0 -> view_strides oview=[1] ->
  0<=base -> 0<=c<Z.of_nat (tq_out_channels s) -> 0<=obase -> 0<=j<lout ->
  base+Z.of_nat (tq_in_channels s*tq_plane s)<scalar_half Index64 Index ->
  obase+j<scalar_half Index64 Index -> 4*Z.of_nat (tq_plane s)<scalar_half Index64 Index -> lout<scalar_half Index64 Index ->
  eval_region_in_context fuel Index64 cfg context YieldExit [] (wf_column_region syntax) parent memory=Returned ([],after) ->
  exists allocation,memory (view_allocation oview)=Some allocation /\
  after=subgroup_output_memory memory (view_allocation oview) allocation
    (write_bytes (allocation_cells allocation) (4*(obase+j))
      (encode_integer (config_byte_order cfg) Store32 (tb_event_word memory xview wview base c j))).
Proof.
  intros parent fuel memory after base c obase j xview wview oview Constant Constants Hzero Hone Hterms
    Hbase Hc Hobase Hj Hinit Hx Hw Hout Element Offset Strides B0 C0 O0 J0 AddressBound OutputBound PlaneBound
    LoutBound Run.
  pose proof (tb_facts_shape _ _ _ Facts) as Shape.
  pose proof (tq_terms_positive s Shape) as Terms0.
  assert (T0:0<=terms) by (unfold terms;lia).
  change (scalar_half Index64 Index) with 9223372036854775808 in *.
  unfold wf_column_region in Run;rewrite (tbf_column _ _ _ Facts) in Run;cbn [fold_right] in Run.
  destruct (subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ Run) as [f1 [local [state [_ [Fold After]]]]];clear Run.
  unfold wf_fold_instruction in Fold;rewrite (tbf_count _ _ _ Facts) in Fold.
  assert (TermsRange:0<=terms<scalar_half Index64 Index) by (change (scalar_half Index64 Index) with 9223372036854775808;
    unfold terms;pose proof (tqs_terms _ Shape);lia).
  destruct (warp_fold_unit_loop _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ terms _ _ Hzero Hterms Hone TermsRange Fold)
    as [values [out [Initial [Typed [Loop Results]]]]];clear Fold.
  destruct (tbf_initial _ _ _ Facts) as [init [Init _]].
  rewrite Init in Initial;cbn [lookup_bindings] in Initial;rewrite (Hinit init Init) in Initial;cbn [bind_execution] in Initial.
  injection Initial as <-.
  rewrite (tbf_arguments _ _ _ Facts) in Loop.
  set (acc_id:=nth 0 (wf_arguments syntax) 0%nat) in Loop.
  match type of Loop with run_runtime_for _ _ _ ?body _ _ _ _ _=Returned _=>
    assert (BodyHyp:forall index acc returned next,0<=index<terms -> floating_raw_valid Binary32 acc ->
      body index [tc_word_binding acc] memory=Returned (returned,next) ->
      returned=[tc_word_binding (tb_event_step memory xview wview base c j index acc)] /\ next=memory) end.
  { intros index acc returned next IndexRange Valid Body.
    destruct (bind_runtime_values parent [wf_induction syntax;acc_id] [ScalarBinding (make_bits Index64 Index index);
      tc_word_binding acc]) as [env|r| |r|r] eqn:Bind;cbn [bind_execution] in Body;try discriminate.
    destruct (tc_bind_two _ _ _ _ _ _ Bind) as [Ht [Hacc Keep]].
    rewrite tc_index_value in Ht by (change (scalar_half Index64 Index) with 9223372036854775808 in *;lia).
    destruct (tb_iteration cfg context Context syntax pk s _ env memory _ returned next index acc base c j xview wview Facts Small
      (fun id v C V=>Keep _ _ (Constant id v C V)) (tc_word_constants_keep _ _ _ Constants Keep) Ht Hacc Valid
      (Keep _ _ Hbase) (Keep _ _ Hc) (Keep _ _ Hj) (Keep _ _ Hx) (Keep _ _ Hw)
      ltac:(unfold terms in IndexRange;lia) ltac:(unfold lout in J0;lia) B0 C0 AddressBound
      PlaneBound ltac:(unfold lout in LoutBound;lia) Body) as [Returned Same].
    split;[rewrite Returned;reflexivity|exact Same]. }
  assert (SeedValid:floating_raw_valid Binary32 0) by (unfold floating_raw_valid;cbn;lia).
  assert (StepValid:forall index acc,floating_raw_valid Binary32 acc ->
    floating_raw_valid Binary32 (tb_event_step memory xview wview base c j index acc)).
  { intros index acc V;unfold tb_event_step;destruct (tq_zinside _ _ _ _ _);[apply tg_fp32_fma_word_valid|exact V]. }
  destruct (tc_unit_fold (floating_raw_valid Binary32) _ _ _ _ terms (tb_event_step memory xview wview base c j)
    memory 0 0 out state StepValid BodyHyp SeedValid Loop) as [Out State].
  subst state;rewrite Z.sub_0_r in Out.
  pose proof (tbf_results _ _ _ Facts) as ResultsEq;rewrite ResultsEq in Results;subst out.
  cbn [bind_runtime_values] in Results.
  destruct (bind_fresh parent (nth 0 (wf_results syntax) 0%nat) _) as [bound|r| |r|r] eqn:BindSum;cbn [bind_execution] in Results;
    try discriminate.
  injection Results as <-.
  pose proof (tc_fresh _ _ _ _ BindSum) as Hsum;pose proof (tc_keeps_fresh _ _ _ _ BindSum) as K1.
  fold (tb_event_word memory xview wview base c j) in Hsum.
  unfold wf_after_fold in After.
  pose proof (tbf_tail _ _ _ Facts) as Tail;unfold tq_tail_template in Tail.
  pose proof (tbf_value _ _ _ Facts) as Value.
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
  rewrite (tbf_index _ _ _ Facts) in I;cbn [lookup_scalars] in I;rewrite Hidx in I;cbn [bind_execution] in I.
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

(** ** The kernel *)
(** The weight row stride of a channel, [TAPS], is a root constant of the row prefix and lies in [0, K]. *)
Lemma tb_row_terms_constant : forall syntax pk s,tb_source_facts syntax pk s ->
  tc_constant_is (wf_root syntax) (tid_terms (tq_row_base (tbi_tq pk))) Index (Z.of_nat (tq_taps s))=true.
Proof. intros syntax pk s Facts;unfold tq_row_base,tc_with_terms;cbn [tid_terms];exact (tbf_taps _ _ _ Facts). Qed.
Lemma tq_wterms_range : forall s,tq_shape_facts s ->
  0<=Z.of_nat (tq_taps s)<=Z.of_nat (tq_terms s) /\ Z.of_nat (tq_terms s)<=4096.
Proof.
  intros s Shape;pose proof (tqs_ic _ Shape);pose proof (tqs_terms _ Shape).
  assert ((tq_taps s<=tq_terms s)%nat) by (unfold tq_terms;nia);lia.
Qed.

Section Kernel.
Variable syntax:warp_fold_syntax.
Variable pk:tb_ids.
Variable s:tq_shape.
Variable parameters:list (nat*runtime_type).
Variable out_position:nat.
Variable cfg:byte_memory_config.
Variable context:thread_execution_context.
Hypothesis Facts:tb_source_facts syntax pk s.
Hypothesis SmallAxes:tq_axes_small s.
Hypothesis InputView:subgroup_caller_fp32_viewb parameters (tid_input (tqi_base (tbi_tq pk)))=true.
Hypothesis WeightView:subgroup_caller_fp32_viewb parameters (tid_weight (tqi_base (tbi_tq pk)))=true.
Hypothesis OutputView:subgroup_caller_fp32_viewb parameters (wf_view syntax)=true.
(** The views read by the source: input and weight. *)
Definition tb_read_ids := tg_read_views (tq_load_ids (tbi_tq pk)).
Hypothesis ReadViews:subgroup_parameter_read_views_checkb parameters out_position tb_read_ids=true.
Hypothesis OutputAt:exists ty,nth_error parameters out_position=Some (wf_view syntax,ty).
Let oc:=Z.of_nat (tq_out_channels s).
Let lout:=Z.of_nat (tq_out_plane s).
Let bstride:=Z.of_nat (tq_in_channels s*tq_plane s).
Let terms:=Z.of_nat (tq_terms s).
Let plane:=Z.of_nat (tq_plane s).
(** The weight row stride of a channel: [TAPS]. *)
Let wterms:=Z.of_nat (tq_taps s).

(** The source word of output element [idx = r*OP + j]. *)
Definition tb_source_word snapshot xview wview (idx:nat) : Z :=
  let r:=Z.of_nat idx/lout in let j:=Z.of_nat idx mod lout in
  tb_event_word syntax pk s cfg context snapshot xview wview (r/oc*bstride) (r mod oc) j.
Definition tb_source_payload snapshot xview wview (idx:nat) :=
  encode_integer (config_byte_order cfg) Store32 (tb_source_word snapshot xview wview idx).

(** Size bound: every index the source computes stays below [2^62]. *)
Definition tb_source_sizes rows :=
  rows*bstride+oc*terms+rows*lout+terms*plane+plane+terms+lout<4611686018427387904.

Theorem tb_source_event_writes : forall env root snapshot schema values entries output_view xview wview rows events memory final,
  input_contract_valid Index64 cfg (map snd parameters) schema values entries ->
  native_argument_noaliasb (map snd parameters) schema out_position=true ->
  parameter_environment parameters values env -> argument_view values out_position=Some output_view ->
  check_execution_context Index64 context=Returned tt ->
  env (tid_input (tqi_base (tbi_tq pk)))=Some (FloatingMemrefBinding Binary32 xview) ->
  env (tid_weight (tqi_base (tbi_tq pk)))=Some (FloatingMemrefBinding Binary32 wview) ->
  eval_pure_prefix Index64 context (wf_root syntax) env=Returned root ->
  wf_chain syntax cfg context memory events final ->
  Forall (wf_event_capture syntax context root) events ->
  Forall (fun event=>0<=wf_event_row event<rows /\ 0<=wf_event_column event<lout) events ->
  0<=rows -> tb_source_sizes rows ->
  subgroup_unchanged_inputs (view_allocation output_view) memory snapshot ->
  Forall (wf_event_write (view_allocation output_view) lout (tb_source_payload snapshot xview wview)) events /\
  subgroup_unchanged_inputs (view_allocation output_view) final snapshot.
Proof.
  intros env root snapshot schema values entries output_view xview wview rows events memory final Contract Noalias Parameters
    Output Context Hx Hw Root Chain.
  assert (RootKept:tc_keeps env root) by exact (tc_pure_keeps _ _ _ _ Root).
  assert (RootParameters:parameter_environment parameters values root)
    by (eapply parameter_environment_preserved;[intros id value Known;exact (RootKept _ _ Known)|exact Parameters]).
  pose proof (tb_facts_shape _ _ _ Facts) as Shape.
  assert (Constant:forall id ty value,tc_constant_is (wf_root syntax) id ty value=true ->
    root id=Some (ScalarBinding (make_bits Index64 ty value))).
  { intros id ty value Is;unfold tc_constant_is in Is.
    destruct (tc_root_constant (wf_root syntax) id ty) as [found|] eqn:Found;[|discriminate].
    apply Z.eqb_eq in Is;subst found.
    destruct (tc_root_constant_member _ _ _ _ (tbf_root _ _ _ Facts) Found) as [instruction [Member Binding]].
    exact (tc_root_prefix _ _ _ _ Context (tbf_root _ _ _ Facts) Root _ _ _ Member Binding). }
  assert (Small:forall value,0<=value<9223372036854775808 -> make_bits Index64 Index value=Bits Index value).
  { intros value Range;unfold make_bits;rewrite normalize_bits_small;[reflexivity|].
    change (scalar_modulus Index64 Index) with 18446744073709551616;lia. }
  assert (ConstantI:forall id v,tc_constant_is (wf_root syntax) id Index v=true -> 0<=v<9223372036854775808 ->
    root id=Some (ScalarBinding (Bits Index v))) by (intros id v C V;rewrite (Constant _ _ _ C),Small by exact V;reflexivity).
  assert (Word:forall value,0<=value<4294967296 -> make_bits Index64 (Integer W32) value=Bits (Integer W32) value)
    by (intros;apply tc_make_word_small;assumption).
  pose proof (tq_terms_positive s Shape) as TermsPos;pose proof (tq_out_plane_positive s Shape) as LoutPos.
  pose proof (tq_plane_positive s Shape) as PlanePos;pose proof (tqs_oc _ Shape) as OcRange.
  assert (Lout0:0<lout) by (unfold lout;lia).
  assert (Oc0:0<oc) by (unfold oc;lia).
  assert (Terms0:0<=terms) by (unfold terms;lia).
  assert (Terms1:1<=terms) by (unfold terms;lia).
  assert (Bs0:0<=bstride) by (unfold bstride;lia).
  assert (BsTerms:bstride<=terms*plane).
  { unfold bstride,terms,plane,tq_terms;rewrite <-Nat2Z.inj_mul;apply Nat2Z.inj_le.
    pose proof (tq_taps_positive s Shape);nia. }
  assert (RZero:root (wf_zero syntax)=Some (ScalarBinding (Bits Index 0))) by (rewrite (Constant _ _ _ (tbf_zero _ _ _ Facts));reflexivity).
  assert (ROne:root (wf_one syntax)=Some (ScalarBinding (Bits Index 1))) by (rewrite (Constant _ _ _ (tbf_one _ _ _ Facts));reflexivity).
  induction Chain as [memory|event following final Execute Chain IH];intros Captures Bounds Rows Sizes Frame.
  - split;[constructor|exact Frame].
  - inversion Captures as [|? ? Capture TailCaptures];subst.
    inversion Bounds as [|? ? Bound TailBounds];subst;destruct Bound as [RowBound ColumnBound].
    unfold wf_event_capture,wf_column_capture in Capture.
    set (row:=wf_event_row event) in *;set (column:=wf_event_column event) in *.
    unfold tb_source_sizes in Sizes.
    assert (TP0:0<=terms*plane) by (apply Z.mul_nonneg_nonneg;unfold terms,plane;lia).
    assert (BsBound:bstride<=rows*bstride) by (pose proof (Z.mul_le_mono_nonneg_r 1 rows bstride ltac:(lia) ltac:(lia));lia).
    assert (LoutBound:lout<=rows*lout) by (pose proof (Z.mul_le_mono_nonneg_r 1 rows lout ltac:(lia) ltac:(lia));lia).
    assert (OcBound:oc<=oc*terms) by (pose proof (Z.mul_le_mono_nonneg_l 1 terms oc ltac:(lia) ltac:(lia));lia).
    assert (RowsBound:rows<=rows*lout) by (pose proof (Z.mul_le_mono_nonneg_l 1 lout rows ltac:(lia) ltac:(lia));lia).
    assert (PlaneTerms:plane<=terms*plane) by (pose proof (Z.mul_le_mono_nonneg_r 1 terms plane ltac:(lia) ltac:(unfold plane;lia));lia).
    assert (RL0:0<=row*lout) by (apply Z.mul_nonneg_nonneg;lia).
    assert (RowSmall:row*bstride+oc*terms+row*lout<scalar_half Index64 Index).
    { change (scalar_half Index64 Index) with 9223372036854775808.
      assert (row*bstride<=rows*bstride) by (apply Z.mul_le_mono_nonneg_r;lia).
      assert (row*lout<=rows*lout) by (apply Z.mul_le_mono_nonneg_r;lia);lia. }
    destruct (bind_fresh root (wf_row syntax) (ScalarBinding (make_bits Index64 Index row))) as [entered| | | |] eqn:Entered;
      cbn [bind_execution] in Capture;try discriminate.
    destruct (eval_pure_prefix Index64 context (wf_row_prefix syntax) entered) as [rowenv| | | |] eqn:RowEnv;
      cbn [bind_execution] in Capture;try discriminate.
    pose proof (tc_keeps_fresh _ _ _ _ Entered) as KE.
    assert (Hrow:entered (wf_row syntax)=Some (ScalarBinding (Bits Index row))).
    { rewrite (bind_fresh_lookup _ _ _ _ Entered),Small by lia;reflexivity. }
    assert (Hoc:entered (tid_oc (tqi_base (tbi_tq pk)))=Some (ScalarBinding (Bits Index oc)))
      by (apply KE;rewrite (Constant _ _ _ (tbf_oc _ _ _ Facts)),Small by lia;reflexivity).
    destruct (tq_wterms_range s Shape) as [WT WT4];fold wterms terms in WT,WT4.
    assert (Hwterms:entered (tid_terms (tq_row_base (tbi_tq pk)))=Some (ScalarBinding (Bits Index wterms))).
    { apply KE;rewrite (Constant _ _ _ (tb_row_terms_constant _ _ _ Facts)),Small;[reflexivity|].
      fold wterms;split;[apply WT|apply (Z.le_lt_trans _ _ _ (proj2 WT));apply (Z.le_lt_trans _ _ _ WT4);reflexivity]. }
    assert (OW:oc*wterms<=oc*terms) by (apply Z.mul_le_mono_nonneg_l;[apply Z.lt_le_incl,Oc0|apply WT]).
    assert (WRowSmall:row*bstride+oc*wterms+row*lout<scalar_half Index64 Index) by lia.
    destruct (tb_row_prefix syntax (tq_row_base (tbi_tq pk)) context entered rowenv row oc bstride wterms lout Context (tbf_row _ _ _ Facts) Hrow
      Hoc (KE _ _ ltac:(rewrite (Constant _ _ _ (tbf_bstride _ _ _ Facts)),Small by lia;reflexivity))
      Hwterms
      (KE _ _ ltac:(rewrite (Constant _ _ _ (tbf_lout _ _ _ Facts)),Small by lia;reflexivity))
      ltac:(lia) Oc0 Bs0 (proj1 WT) Lout0 WRowSmall RowEnv) as [KR [Hbase [Hwbase [Hobase Hchannel]]]].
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
    assert (InputsApart:forall id view,In id tb_read_ids ->
      env id=Some (FloatingMemrefBinding Binary32 view) -> view_allocation view<>view_allocation output_view).
    { intros id view Member Known.
      exact (subgroup_parameter_read_view_separated _ _ _ _ _ _ _ _ _ _ _ Contract Noalias Parameters Output ReadViews
        id _ view Member Known eq_refl). }
    assert (FrameX:wf_event_before event (view_allocation xview)=snapshot (view_allocation xview))
      by (apply Frame;apply (InputsApart _ _ (or_introl eq_refl) Hx)).
    assert (FrameW:wf_event_before event (view_allocation wview)=snapshot (view_allocation wview))
      by (apply Frame;apply (InputsApart _ _ (or_intror (or_introl eq_refl)) Hw)).
    destruct (tbf_initial _ _ _ Facts) as [init [Init InitZero]].
    assert (HInit:root init=Some (FloatingBinding (FloatBits Binary32 0))).
    { exact (tc_root_prefix _ _ _ _ Context (tbf_root _ _ _ Facts) Root _ init _ (tc_root_float_zero_member _ _ InitZero) eq_refl). }
    assert (WordConstants:tc_word_constants (tqi_base (tbi_tq pk)) parent).
    { constructor;apply Kept;[rewrite (Constant _ _ _ (tbf_mag _ _ _ Facts))|rewrite (Constant _ _ _ (tbf_inf _ _ _ Facts))|
        rewrite (Constant _ _ _ (tbf_half _ _ _ Facts))|rewrite (Constant _ _ _ (tbf_keep _ _ _ Facts))|
        rewrite (Constant _ _ _ (tbf_nan _ _ _ Facts))];rewrite Word by lia;reflexivity. }
    assert (Qb:0<=row/oc*bstride) by (apply Z.mul_nonneg_nonneg;[apply Z.div_pos;lia|lia]).
    assert (Mt:0<=row mod oc*wterms) by (apply Z.mul_nonneg_nonneg;[apply Z.mod_pos_bound;lia|lia]).
    assert (QB:row/oc*bstride<=rows*bstride).
    { apply Z.mul_le_mono_nonneg_r;[lia|].
      assert (row/oc<=row) by (apply Z.div_le_upper_bound;[lia|pose proof (Z.mul_le_mono_nonneg_r 1 oc row ltac:(lia) ltac:(lia));lia]);lia. }
    assert (MT:row mod oc*wterms<=oc*terms).
    { apply Z.mul_le_mono_nonneg;[apply (Z.mod_pos_bound row oc Oc0)|apply Z.lt_le_incl,(Z.mod_pos_bound row oc Oc0)|apply WT|apply WT]. }
    assert (OCT:Z.of_nat (tq_out_channels s*tq_terms s)=oc*terms) by (unfold oc,terms;apply Nat2Z.inj_mul).
    assert (OB:row*lout+column<rows*lout).
    { assert (row*lout+lout<=rows*lout) by (pose proof (Z.mul_le_mono_nonneg_r (row+1) rows lout ltac:(lia) ltac:(lia));lia);lia. }
    assert (Mc:0<=row mod oc) by (apply Z.mod_pos_bound;lia).
    destruct (tb_event_store syntax pk s cfg context Facts SmallAxes Context parent (wf_event_fuel event) (wf_event_before event)
      (wf_event_after event) (row/oc*bstride) (row mod oc) (row*lout) column xview wview output_view
      (fun id v C V=>Kept _ _ (ConstantI id v C V)) WordConstants (Kept _ _ RZero) (Kept _ _ ROne)
      (Kept _ _ ltac:(rewrite (Constant _ _ _ (tbf_terms _ _ _ Facts)),Small by lia;reflexivity))
      (KC _ _ Hbase) (KC _ _ Hchannel) (KC _ _ Hobase) Hj
      ltac:(intros i E;rewrite Init in E;injection E as <-;exact (Kept _ _ HInit))
      (Kept _ _ (RootKept _ _ Hx)) (Kept _ _ (RootKept _ _ Hw)) ParentView Width Offset Strides
      Qb (Z.mod_pos_bound row oc Oc0) RL0 ltac:(unfold lout in *;lia)
      ltac:(change (scalar_half Index64 Index) with 9223372036854775808;unfold bstride in *;lia)
      ltac:(change (scalar_half Index64 Index) with 9223372036854775808;lia)
      ltac:(change (scalar_half Index64 Index) with 9223372036854775808;unfold plane in *;lia)
      ltac:(change (scalar_half Index64 Index) with 9223372036854775808;lia)
      Execute) as [allocation [Present Written]].
    assert (Write:wf_event_write (view_allocation output_view) lout (tb_source_payload snapshot xview wview) event).
    { exists allocation;split;[exact Present|rewrite Written].
      unfold wf_event_output;fold row column.
      rewrite Z2Nat.id by lia.
      f_equal;f_equal.
      unfold tb_source_payload,tb_source_word;rewrite Z2Nat.id by lia.
      replace ((row*lout+column)/lout) with row by (apply Z.div_unique with (r:=column);lia).
      replace ((row*lout+column) mod lout) with column by (apply Z.mod_unique with (q:=row);lia).
      f_equal;unfold tb_event_word.
      apply tc_zfold_ext;intros t a;unfold tb_event_step.
      rewrite (tc_load_word_frame _ _ _ _ wview _ FrameW),(tc_load_word_frame _ _ _ _ xview _ FrameX);reflexivity. }
    assert (NextFrame:subgroup_unchanged_inputs (view_allocation output_view) (wf_event_after event) snapshot).
    { intros id Different;rewrite Written;unfold subgroup_output_memory;rewrite replace_allocation_other by exact Different.
      apply Frame;exact Different. }
    destruct (IH TailCaptures TailBounds Rows Sizes NextFrame) as [Writes FinalFrame].
    split;[constructor;[exact Write|exact Writes]|exact FinalFrame].
Qed.

(** The complete source run: the caller memory with every output element [idx < rows*OP] replaced by
    its declared source word. *)
Theorem tb_source_kernel_bytes : forall env schema values entries output_view xview wview rows fuel returned final,
  input_contract_valid Index64 cfg (map snd parameters) schema values entries ->
  native_argument_noaliasb (map snd parameters) schema out_position=true ->
  parameter_environment parameters values env -> argument_view values out_position=Some output_view ->
  check_execution_context Index64 context=Returned tt ->
  env (tid_input (tqi_base (tbi_tq pk)))=Some (FloatingMemrefBinding Binary32 xview) ->
  env (tid_weight (tqi_base (tbi_tq pk)))=Some (FloatingMemrefBinding Binary32 wview) ->
  env (wf_rows syntax)=Some (ScalarBinding (Bits Index rows)) -> 0<=rows -> tb_source_sizes rows ->
  eval_region_in_context fuel Index64 cfg context ReturnExit [] (wf_kernel syntax) env (listed_memory entries)=Returned (returned,final) ->
  returned=[] /\ exists allocation,listed_memory entries (view_allocation output_view)=Some allocation /\
  byte_memory_equiv final (subgroup_output_memory (listed_memory entries) (view_allocation output_view) allocation
    (warp_fold_reference_cells (tb_source_payload (listed_memory entries) xview wview) (seq 0 (Z.to_nat (rows*lout)))
      (allocation_cells allocation))).
Proof.
  intros env schema values entries output_view xview wview rows fuel returned final Contract Noalias Parameters Output Context
    Hx Hw Rows RowsNonnegative Sizes Run.
  unfold wf_kernel in Run.
  destruct (successful_pure_prefix_entry _ _ _ _ _ _ _ _ _ _ _ _ Context (tc_root_constants_pure _ (tbf_root _ _ _ Facts)) Run)
    as [remaining [root [Root Tail]]].
  assert (Constant:forall id ty value,tc_constant_is (wf_root syntax) id ty value=true ->
    root id=Some (ScalarBinding (make_bits Index64 ty value))).
  { intros id ty value Is;unfold tc_constant_is in Is.
    destruct (tc_root_constant (wf_root syntax) id ty) as [found|] eqn:Found;[|discriminate].
    apply Z.eqb_eq in Is;subst found.
    destruct (tc_root_constant_member _ _ _ _ (tbf_root _ _ _ Facts) Found) as [instruction [Member Binding]].
    exact (tc_root_prefix _ _ _ _ Context (tbf_root _ _ _ Facts) Root _ _ _ Member Binding). }
  pose proof (tb_facts_shape _ _ _ Facts) as Shape.
  pose proof (tq_out_plane_positive s Shape) as LoutPos.
  assert (Lout0:0<lout) by (unfold lout;lia).
  unfold tb_source_sizes in Sizes.
  assert (LoutSmall:lout<4611686018427387904).
  { assert (0<=terms*plane) by (apply Z.mul_nonneg_nonneg;unfold terms,plane;lia).
    assert (0<=rows*bstride) by (apply Z.mul_nonneg_nonneg;unfold bstride;lia).
    assert (0<=oc*terms) by (apply Z.mul_nonneg_nonneg;unfold oc,terms;lia).
    assert (0<=rows*lout) by (apply Z.mul_nonneg_nonneg;lia).
    unfold plane,terms in *;lia. }
  assert (Zero:root (wf_zero syntax)=Some (ScalarBinding (Bits Index 0))) by (rewrite (Constant _ _ _ (tbf_zero _ _ _ Facts));reflexivity).
  assert (One:root (wf_one syntax)=Some (ScalarBinding (Bits Index 1))) by (rewrite (Constant _ _ _ (tbf_one _ _ _ Facts));reflexivity).
  assert (Columns:root (wf_columns syntax)=Some (ScalarBinding (Bits Index lout))).
  { rewrite (Constant _ _ _ (tbf_columns _ _ _ Facts));unfold make_bits;rewrite normalize_bits_small;[reflexivity|].
    change (scalar_modulus Index64 Index) with 18446744073709551616;fold lout;lia. }
  assert (RootRows:root (wf_rows syntax)=Some (ScalarBinding (Bits Index rows)))
    by (eapply pure_prefix_preserves_existing;[exact Root|exact Rows]).
  assert (RowsRange:0<=rows<scalar_half Index64 Index).
  { change (scalar_half Index64 Index) with 9223372036854775808.
    pose proof (Z.mul_le_mono_nonneg_l 1 lout rows ltac:(lia) ltac:(lia)).
    assert (0<=rows*bstride) by (apply Z.mul_nonneg_nonneg;unfold bstride;lia).
    assert (0<=oc*terms) by (apply Z.mul_nonneg_nonneg;unfold oc,terms;lia).
    assert (0<=terms*plane) by (apply Z.mul_nonneg_nonneg;unfold terms,plane;lia).
    unfold plane,terms in *;lia. }
  assert (ColumnsHalf:0<=lout<scalar_half Index64 Index) by (change (scalar_half Index64 Index) with 9223372036854775808;lia).
  assert (RowPure:forallb pure_prefix_instruction (wf_row_prefix syntax)=true).
  { assert (Erase:forall l,forallb pure_prefix_instruction (map tc_erase l)=forallb pure_prefix_instruction l).
    { induction l as [|i rest IH];[reflexivity|cbn;rewrite IH;destruct i;reflexivity]. }
    rewrite <-Erase,(tbf_row _ _ _ Facts);reflexivity. }
  destruct (wf_kernel_tail_events syntax cfg context root remaining (listed_memory entries) returned final rows lout Context
    RowPure Zero One RootRows RowsRange Columns ColumnsHalf Tail) as [Returned [events [Chain [Captures Coordinates]]]].
  pose proof (wf_event_bounds _ _ _ RowsNonnegative (ltac:(lia):0<=lout) Coordinates) as Bounds.
  pose proof (wf_coordinates_complete _ _ _ RowsNonnegative (ltac:(lia):0<=lout) Coordinates) as Coverage.
  destruct (tb_source_event_writes env root (listed_memory entries) schema values entries output_view xview wview rows events
    (listed_memory entries) final Contract Noalias Parameters Output Context Hx Hw Root Chain Captures Bounds RowsNonnegative
    ltac:(unfold tb_source_sizes;exact Sizes) ltac:(intros id Different;reflexivity)) as [Writes _].
  destruct (caller_argument_view_valid _ _ _ _ _ _ _ _ Contract Output) as [Global [Admission [allocation [Present Live]]]].
  split;[exact Returned|exists allocation;split;[exact Present|]].
  eapply wf_source_complete_bytes;[exact Chain|exact Writes|exact Present| |intros;apply encode_integer_length].
  rewrite Coverage,Z2Nat.inj_mul by lia;apply Permutation_refl.
Qed.
End Kernel.
