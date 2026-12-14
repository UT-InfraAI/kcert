(** One iteration of the strict 2D or 3D convolution fold body (#434). A successful iteration
    returns [fma(w[wbase+t], x[base + local], acc)], where [local] is the in-batch input offset the
    window decomposition computes ([cs_zlocal2] or [cs_zlocal3]) and the words are the source's own
    loads, and leaves memory unchanged. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeTypes RuntimeStructured
 StructuredIR FloatingBits FloatingCompute FloatingValue FloatingOps RuntimeMemory.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext Memref TypedMemory TypedStorage TypedMemref.
From Kcert.Spec.machine Require Import Tf32MmaContraction.
From Kcert.Analyses.correspondence Require Import SourceLoadedBits.
From Kcert.Analyses.integer Require Import SubgroupSourceExecution.
From Kcert.Analyses.software Require Import SoftwareApproxSteps.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate Tf32SourceSteps Tf32SourceFold Tf32SourceIteration.
From Kcert.Analyses.ordered_conv Require Import ConvSourceTemplate.
Import ListNotations.
Open Scope Z_scope.

(** In-batch input offsets of position [j] and term [t]. *)
Definition cs_zlocal2 taps plane kw ow sh (j t:Z) :=
  (t/taps)*plane+((j/ow+(t mod taps)/kw)*sh+(j mod ow+(t mod taps) mod kw)).
Definition cs_zlocal3 taps plane kw kh ow oh sh sd (j t:Z) :=
  (t/taps)*plane+((((j/ow)/oh+((t mod taps)/kw)/kh)*sd+((j/ow) mod oh+((t mod taps)/kw) mod kh)*sh)+
    (j mod ow+(t mod taps) mod kw)).

Section Graph.
Variable cfg:byte_memory_config.
Variable context:thread_execution_context.
Variable ids:cs_ids.
Hypothesis Context:check_execution_context Index64 context=Returned tt.

Ltac cs_transport B :=
  match type of B with bind_fresh ?env _ _=Returned ?next=>
    repeat match goal with H:env ?x=Some ?b |- _=>apply (tc_fresh_keep _ _ _ _ _ _ B) in H end
  end.
Ltac cs_scalar_head E Run Run' V B :=
  let o:=fresh "o" in let O:=fresh "O" in let Rs:=fresh "Rs" in
  destruct (tc_erase_scalar_inv _ _ _ _ E) as [o [-> [O Rs]]];cbn in O,Rs;
  let f:=fresh "f" in let e:=fresh "e" in let m:=fresh "m" in let I:=fresh "I" in
  destruct (subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ Run) as [f [e [m [_ [I Run']]]]];clear Run;
  let vs:=fresh "vs" in let v:=fresh "v" in let L:=fresh "L" in
  destruct (tc_scalar_instruction _ _ _ _ _ _ _ _ _ _ _ Context I) as [vs [v [L [V [B ->]]]]];clear I;
  cbn [lookup_scalars] in L;
  repeat match goal with H:?env ?x=Some (ScalarBinding _) |- _=>
    match type of L with context[?env x] =>rewrite H in L end end;
  cbn [bind_execution] in L;injection L as <-;
  first [apply (tc_eval_binary _ _ (match scalar_instruction o with Binary c=>c | _=>Add end)) in V;
    [|rewrite O;reflexivity|rewrite O;cbn;tauto]|idtac];
  try rewrite O in V;rewrite Rs in V;cbn [tc_binary_value] in V.
Ltac cs_finish_scalar V B H :=
  subst;pose proof (tc_fresh _ _ _ _ B) as H;cs_transport B;clear B.
Ltac cs_index_step E Run Run' H :=
  let V:=fresh "V" in let B:=fresh "B" in
  cs_scalar_head E Run Run' V B;
  rewrite tc_index_value in V by (change (scalar_half Index64 Index) with 9223372036854775808;nia);
  cs_finish_scalar V B H.
Ltac cs_index_step_linear E Run Run' H :=
  let V:=fresh "V" in let B:=fresh "B" in
  cs_scalar_head E Run Run' V B;
  rewrite tc_index_value in V by (change (scalar_half Index64 Index) with 9223372036854775808;lia);
  cs_finish_scalar V B H.

(** The loads and the fused multiply-add after the address, shared by both windows. *)
Lemma cs_load_tail : forall fuel env memory types returned final i0 i1 i2 i3 i4 i5 col t acc base wbase xview wview row syntax,
  map tc_erase [i0;i1;i2;i3;i4;i5]=cs_load_template syntax ids ->
  env (wf_induction syntax)=Some (ScalarBinding (Bits Index t)) ->
  env (nth 0 (wf_arguments syntax) 0%nat)=Some (FloatingBinding (FloatBits Binary32 acc)) -> floating_raw_valid Binary32 acc ->
  env (tid_rowv (csi_base ids))=Some (ScalarBinding (Bits Index row)) ->
  env (tid_col (csi_base ids))=Some (ScalarBinding (Bits Index col)) ->
  env (tid_base (csi_base ids))=Some (ScalarBinding (Bits Index base)) ->
  env (tid_wbase (csi_base ids))=Some (ScalarBinding (Bits Index wbase)) ->
  env (tid_input (csi_base ids))=Some (FloatingMemrefBinding Binary32 xview) ->
  env (tid_weight (csi_base ids))=Some (FloatingMemrefBinding Binary32 wview) ->
  0<=t -> 0<=row -> 0<=col -> 0<=base -> 0<=wbase ->
  base+(row+col)<scalar_half Index64 Index -> wbase+t<scalar_half Index64 Index ->
  eval_region_in_context fuel Index64 cfg context YieldExit types
    (fold_right RegionDo (RegionEnd YieldExit [tid_next (csi_base ids)]) [i0;i1;i2;i3;i4;i5]) env memory=Returned (returned,final) ->
  returned=[FloatingBinding (FloatBits Binary32 (fp32_fma_word
    (tc_load_word cfg context memory wview (wbase+t)) (tc_load_word cfg context memory xview (base+(row+col))) acc))] /\
  final=memory.
Proof.
  intros fuel env memory types returned final i0 i1 i2 i3 i4 i5 col t acc base wbase xview wview row syntax Body Ht Hacc Vacc
    Hrow Hcol Hbase Hwbase Hx Hw T0 R0 C0 B0 W0 AddressBound WeightBound Run.
  unfold cs_load_template in Body;cbv zeta in Body;cbn [map app] in Body.
  injection Body as E0 E1 E2 E3 E4 E5.
  cbn [fold_right] in Run.
  change (scalar_half Index64 Index) with 9223372036854775808 in *.
  cs_index_step E0 Run Run1 Hlocal.
  cs_index_step E1 Run1 Run2 Haddr.
  apply tc_erase_load_inv in E2;subst i2.
  destruct (subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ Run2) as [f3 [e3 [m3 [_ [I Run3]]]]];clear Run2.
  destruct (tc_load_instruction _ _ _ _ _ _ _ _ _ _ _ Context I) as [d [vs [v [Lv [Li [Ld [B ->]]]]]]];clear I.
  unfold lookup_runtime_view in Lv;rewrite Hx in Lv;injection Lv as <-.
  cbn [lookup_scalars] in Li;rewrite Haddr in Li;cbn [bind_execution] in Li;injection Li as <-.
  destruct (tc_floating_load_word _ _ _ _ _ _ Ld) as [-> ValidX];clear Ld.
  pose proof (tc_fresh _ _ _ _ B) as Hxv;cs_transport B;clear B.
  cs_index_step E3 Run3 Run4 Hwidx.
  apply tc_erase_load_inv in E4;subst i4.
  destruct (subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ Run4) as [f5 [e5 [m5 [_ [I Run5]]]]];clear Run4.
  destruct (tc_load_instruction _ _ _ _ _ _ _ _ _ _ _ Context I) as [d [vs [v [Lv [Li [Ld [B ->]]]]]]];clear I.
  unfold lookup_runtime_view in Lv;rewrite Hw in Lv;injection Lv as <-.
  cbn [lookup_scalars] in Li;rewrite Hwidx in Li;cbn [bind_execution] in Li;injection Li as <-.
  destruct (tc_floating_load_word _ _ _ _ _ _ Ld) as [-> ValidW];clear Ld.
  pose proof (tc_fresh _ _ _ _ B) as Hwv;cs_transport B;clear B.
  apply tc_erase_floating_inv in E5;subst i5.
  destruct (subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ Run5) as [f6 [e6 [m6 [_ [I Run6]]]]];clear Run5.
  destruct (tc_floating_instruction _ _ _ _ _ _ _ _ _ _ _ Context I) as [vs [v [L [V [B ->]]]]];floating_in_reduce_in V;clear I.
  cbn [lookup_bindings] in L;rewrite Hwv,Hxv,Hacc in L;cbn [bind_execution] in L;injection L as <-.
  destruct (floating_compute_fma_total Binary32 NearestEven _ _ _ ValidW ValidX Vacc) as [result Computed].
  rewrite (eval_floating_fma_bits Index64 Binary32 NearestEven _ _ _ result ValidW ValidX Vacc Computed) in V;injection V as <-.
  pose proof (tc_fresh _ _ _ _ B) as Hnext;clear B.
  destruct f6 as [|f7];cbn [eval_region_in_context] in Run6;rewrite Context in Run6;cbn [bind_execution exit_eqb] in Run6;
    [discriminate|].
  cbn [lookup_bindings] in Run6;rewrite Hnext in Run6;cbn [bind_execution] in Run6.
  unfold check_runtime_region_result,check_typed_region_result in Run6;cbn [bind_execution] in Run6.
  destruct (runtime_arguments_check _ _ _);[|discriminate].
  injection Run6 as <- <-;split;[|reflexivity].
  unfold fp32_fma_word;rewrite Computed;reflexivity.
Qed.

(** The 2D window: [ic, tap, row, kw, kh, ow, oh, ch, cw, offset_h, column]. *)
Theorem cs_iteration2 : forall syntax fuel env memory types returned final t acc taps plane kw ow sh base wbase j xview wview,
  map tc_erase (wf_body syntax)=cs_window2_template syntax ids++cs_load_template syntax ids ->
  wf_yields syntax=[tid_next (csi_base ids)] ->
  env (wf_induction syntax)=Some (ScalarBinding (Bits Index t)) ->
  env (nth 0 (wf_arguments syntax) 0%nat)=Some (FloatingBinding (FloatBits Binary32 acc)) -> floating_raw_valid Binary32 acc ->
  env (tid_kw (csi_base ids))=Some (ScalarBinding (Bits Index taps)) ->
  env (tid_len (csi_base ids))=Some (ScalarBinding (Bits Index plane)) ->
  env (csi_kernel_w ids)=Some (ScalarBinding (Bits Index kw)) ->
  env (csi_out_w ids)=Some (ScalarBinding (Bits Index ow)) ->
  env (csi_stride_h ids)=Some (ScalarBinding (Bits Index sh)) ->
  env (tid_base (csi_base ids))=Some (ScalarBinding (Bits Index base)) ->
  env (tid_wbase (csi_base ids))=Some (ScalarBinding (Bits Index wbase)) ->
  env (wf_column syntax)=Some (ScalarBinding (Bits Index j)) ->
  env (tid_input (csi_base ids))=Some (FloatingMemrefBinding Binary32 xview) ->
  env (tid_weight (csi_base ids))=Some (FloatingMemrefBinding Binary32 wview) ->
  0<=t -> 0<taps -> 0<=plane -> 0<kw -> 0<ow -> 0<sh -> 0<=base -> 0<=wbase -> 0<=j<scalar_half Index64 Index ->
  base+cs_zlocal2 taps plane kw ow sh j t<scalar_half Index64 Index -> wbase+t<scalar_half Index64 Index ->
  eval_region_in_context fuel Index64 cfg context YieldExit types (wf_fold_region syntax) env memory=Returned (returned,final) ->
  returned=[FloatingBinding (FloatBits Binary32 (fp32_fma_word
    (tc_load_word cfg context memory wview (wbase+t))
    (tc_load_word cfg context memory xview (base+cs_zlocal2 taps plane kw ow sh j t)) acc))] /\ final=memory.
Proof.
  intros syntax fuel env memory types returned final t acc taps plane kw ow sh base wbase j xview wview Body Yields
    Ht Hacc Vacc Htaps Hplane Hkw How Hsh Hbase Hwbase Hj Hx Hw T0 Taps0 P0 Kw0 Ow0 Sh0 B0 W0 J0 AddressBound WeightBound Run.
  unfold wf_fold_region in Run;rewrite Yields in Run.
  unfold cs_window2_template,cs_load_template in Body;cbv zeta in Body.
  destruct (wf_body syntax) as [|i0 [|i1 [|i2 [|i3 [|i4 [|i5 [|i6 [|i7 [|i8 [|i9 [|i10 [|i11 [|i12 [|i13 [|i14 [|i15
    [|i16 [|i17 rest]]]]]]]]]]]]]]]]]];
    cbn [map app] in Body;try discriminate.
  injection Body as E0 E1 E2 E3 E4 E5 E6 E7 E8 E9 E10 E11 E12 E13 E14 E15 E16.
  assert (Tail:map tc_erase [i11;i12;i13;i14;i15;i16]=cs_load_template syntax ids).
  { cbn [map];rewrite E11,E12,E13,E14,E15,E16;unfold cs_load_template;reflexivity. }
  cbn [fold_right] in Run.
  change (scalar_half Index64 Index) with 9223372036854775808 in *.
  unfold cs_zlocal2 in AddressBound|-*.
  assert (Q:0<=t/taps<=t) by (split;[apply Z.div_pos;lia|apply Z.div_le_upper_bound;nia]).
  assert (M:0<=t mod taps<=t) by (split;[apply Z.mod_pos_bound;lia|apply Z.mod_le;lia]).
  assert (MW:0<=(t mod taps) mod kw<=t mod taps) by (split;[apply Z.mod_pos_bound;lia|apply Z.mod_le;lia]).
  assert (DW:0<=(t mod taps)/kw<=t mod taps) by (split;[apply Z.div_pos;lia|apply Z.div_le_upper_bound;nia]).
  assert (JM:0<=j mod ow<=j) by (split;[apply Z.mod_pos_bound;lia|apply Z.mod_le;lia]).
  assert (JD:0<=j/ow<=j) by (split;[apply Z.div_pos;lia|apply Z.div_le_upper_bound;nia]).
  assert (RowN:0<=t/taps*plane) by nia.
  assert (OffH:j/ow+(t mod taps)/kw<=(j/ow+(t mod taps)/kw)*sh) by nia.
  cs_index_step E0 Run Run1 Hic.
  cs_index_step E1 Run1 Run2 Htap.
  cs_index_step E2 Run2 Run3 Hrow.
  cs_index_step E3 Run3 Run4 Hkw_.
  cs_index_step E4 Run4 Run5 Hkh_.
  cs_index_step E5 Run5 Run6 How_.
  cs_index_step E6 Run6 Run7 Hoh_.
  cs_index_step E7 Run7 Run8 Hch.
  cs_index_step E8 Run8 Run9 Hcw.
  cs_index_step E9 Run9 Run10 Hoffh.
  cs_index_step E10 Run10 Run11 Hcol.
  refine (cs_load_tail _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ syntax Tail Ht Hacc Vacc Hrow Hcol
    Hbase Hwbase Hx Hw T0 RowN _ B0 W0 _ _ Run11);change (scalar_half Index64 Index) with 9223372036854775808;nia.
Qed.

(** The 3D window: [ic, tap, row, kw, kr, kh, kd, ow, or, oh, od, cd, ch, cw, offset_d, offset_h, partial, column]. *)
Theorem cs_iteration3 : forall syntax fuel env memory types returned final t acc taps plane kw kh ow oh sh sd base wbase j
  xview wview,
  map tc_erase (wf_body syntax)=cs_window3_template syntax ids++cs_load_template syntax ids ->
  wf_yields syntax=[tid_next (csi_base ids)] ->
  env (wf_induction syntax)=Some (ScalarBinding (Bits Index t)) ->
  env (nth 0 (wf_arguments syntax) 0%nat)=Some (FloatingBinding (FloatBits Binary32 acc)) -> floating_raw_valid Binary32 acc ->
  env (tid_kw (csi_base ids))=Some (ScalarBinding (Bits Index taps)) ->
  env (tid_len (csi_base ids))=Some (ScalarBinding (Bits Index plane)) ->
  env (csi_kernel_w ids)=Some (ScalarBinding (Bits Index kw)) ->
  env (csi_kernel_h ids)=Some (ScalarBinding (Bits Index kh)) ->
  env (csi_out_w ids)=Some (ScalarBinding (Bits Index ow)) ->
  env (csi_out_h ids)=Some (ScalarBinding (Bits Index oh)) ->
  env (csi_stride_h ids)=Some (ScalarBinding (Bits Index sh)) ->
  env (csi_stride_d ids)=Some (ScalarBinding (Bits Index sd)) ->
  env (tid_base (csi_base ids))=Some (ScalarBinding (Bits Index base)) ->
  env (tid_wbase (csi_base ids))=Some (ScalarBinding (Bits Index wbase)) ->
  env (wf_column syntax)=Some (ScalarBinding (Bits Index j)) ->
  env (tid_input (csi_base ids))=Some (FloatingMemrefBinding Binary32 xview) ->
  env (tid_weight (csi_base ids))=Some (FloatingMemrefBinding Binary32 wview) ->
  0<=t -> 0<taps -> 0<=plane -> 0<kw -> 0<kh -> 0<ow -> 0<oh -> 0<sh -> 0<sd -> 0<=base -> 0<=wbase ->
  0<=j<scalar_half Index64 Index ->
  base+cs_zlocal3 taps plane kw kh ow oh sh sd j t<scalar_half Index64 Index -> wbase+t<scalar_half Index64 Index ->
  eval_region_in_context fuel Index64 cfg context YieldExit types (wf_fold_region syntax) env memory=Returned (returned,final) ->
  returned=[FloatingBinding (FloatBits Binary32 (fp32_fma_word
    (tc_load_word cfg context memory wview (wbase+t))
    (tc_load_word cfg context memory xview (base+cs_zlocal3 taps plane kw kh ow oh sh sd j t)) acc))] /\
  final=memory.
Proof.
  intros syntax fuel env memory types returned final t acc taps plane kw kh ow oh sh sd base wbase j xview wview Body Yields
    Ht Hacc Vacc Htaps Hplane Hkw Hkh How Hoh Hsh Hsd Hbase Hwbase Hj Hx Hw T0 Taps0 P0 Kw0 Kh0 Ow0 Oh0 Sh0 Sd0 B0 W0
    J0 AddressBound WeightBound Run.
  unfold wf_fold_region in Run;rewrite Yields in Run.
  unfold cs_window3_template,cs_load_template in Body;cbv zeta in Body.
  destruct (wf_body syntax) as [|i0 [|i1 [|i2 [|i3 [|i4 [|i5 [|i6 [|i7 [|i8 [|i9 [|i10 [|i11 [|i12 [|i13 [|i14 [|i15
    [|i16 [|i17 [|i18 [|i19 [|i20 [|i21 [|i22 [|i23 [|i24 rest]]]]]]]]]]]]]]]]]]]]]]]]];
    cbn [map app] in Body;try discriminate.
  injection Body as E0 E1 E2 E3 E4 E5 E6 E7 E8 E9 E10 E11 E12 E13 E14 E15 E16 E17 E18 E19 E20 E21 E22 E23.
  assert (Tail:map tc_erase [i18;i19;i20;i21;i22;i23]=cs_load_template syntax ids).
  { cbn [map];rewrite E18,E19,E20,E21,E22,E23;unfold cs_load_template;reflexivity. }
  cbn [fold_right] in Run.
  change (scalar_half Index64 Index) with 9223372036854775808 in *.
  unfold cs_zlocal3 in AddressBound|-*.
  assert (Q:0<=t/taps<=t) by (split;[apply Z.div_pos;lia|apply Z.div_le_upper_bound;nia]).
  assert (M:0<=t mod taps<=t) by (split;[apply Z.mod_pos_bound;lia|apply Z.mod_le;lia]).
  assert (MW:0<=(t mod taps) mod kw<=t mod taps) by (split;[apply Z.mod_pos_bound;lia|apply Z.mod_le;lia]).
  assert (DW:0<=(t mod taps)/kw<=t mod taps) by (split;[apply Z.div_pos;lia|apply Z.div_le_upper_bound;nia]).
  assert (KH1:0<=((t mod taps)/kw) mod kh<=(t mod taps)/kw) by (split;[apply Z.mod_pos_bound;lia|apply Z.mod_le;lia]).
  assert (KD1:0<=((t mod taps)/kw)/kh<=(t mod taps)/kw) by (split;[apply Z.div_pos;lia|apply Z.div_le_upper_bound;nia]).
  assert (JM:0<=j mod ow<=j) by (split;[apply Z.mod_pos_bound;lia|apply Z.mod_le;lia]).
  assert (JD:0<=j/ow<=j) by (split;[apply Z.div_pos;lia|apply Z.div_le_upper_bound;nia]).
  assert (OH1:0<=(j/ow) mod oh<=j/ow) by (split;[apply Z.mod_pos_bound;lia|apply Z.mod_le;lia]).
  assert (OD1:0<=(j/ow)/oh<=j/ow) by (split;[apply Z.div_pos;lia|apply Z.div_le_upper_bound;nia]).
  assert (RowN:0<=t/taps*plane) by (apply Z.mul_nonneg_nonneg;lia).
  assert (OffD:(j/ow)/oh+((t mod taps)/kw)/kh<=((j/ow)/oh+((t mod taps)/kw)/kh)*sd).
  { pose proof (Z.mul_le_mono_nonneg_l 1 sd ((j/ow)/oh+((t mod taps)/kw)/kh) ltac:(lia) ltac:(lia));lia. }
  assert (OffH:(j/ow) mod oh+((t mod taps)/kw) mod kh<=((j/ow) mod oh+((t mod taps)/kw) mod kh)*sh).
  { pose proof (Z.mul_le_mono_nonneg_l 1 sh ((j/ow) mod oh+((t mod taps)/kw) mod kh) ltac:(lia) ltac:(lia));lia. }
  cs_index_step_linear E0 Run Run1 Hic.
  cs_index_step_linear E1 Run1 Run2 Htap.
  cs_index_step_linear E2 Run2 Run3 Hrow.
  cs_index_step_linear E3 Run3 Run4 Hkw_.
  cs_index_step_linear E4 Run4 Run5 Hkr_.
  cs_index_step_linear E5 Run5 Run6 Hkh_.
  cs_index_step_linear E6 Run6 Run7 Hkd_.
  cs_index_step_linear E7 Run7 Run8 How_.
  cs_index_step_linear E8 Run8 Run9 Hor_.
  cs_index_step_linear E9 Run9 Run10 Hoh_.
  cs_index_step_linear E10 Run10 Run11 Hod_.
  cs_index_step_linear E11 Run11 Run12 Hcd.
  cs_index_step_linear E12 Run12 Run13 Hch.
  cs_index_step_linear E13 Run13 Run14 Hcw.
  cs_index_step_linear E14 Run14 Run15 Hoffd.
  cs_index_step_linear E15 Run15 Run16 Hoffh.
  cs_index_step_linear E16 Run16 Run17 Hpartial.
  cs_index_step_linear E17 Run17 Run18 Hcol.
  refine (cs_load_tail _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ syntax Tail Ht Hacc Vacc
    Hrow Hcol Hbase Hwbase Hx Hw T0 RowN _ B0 W0 _ _ Run18);change (scalar_half Index64 Index) with 9223372036854775808;lia.
Qed.
End Graph.
