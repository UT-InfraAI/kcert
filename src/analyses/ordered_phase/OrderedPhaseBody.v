(** One iteration of the strict phase-convolution fold body (#453): the prefix, the window
    decomposition, the phased axes, the flag conjunction and the offset of the TF32 phase body
    (Tf32PhaseBody.v), then the strict loads and the selected FMA of the raw words. A successful
    iteration returns [fma(w[wbase + tq_zweight t], x[base + tq_zlocal j t], acc)] for a present
    term and [acc] for an absent one, and leaves memory unchanged. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeTypes RuntimeStructured
 StructuredIR FloatingBits FloatingCompute FloatingValue FloatingOps RuntimeMemory.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding LaunchContext Memref.
From Kcert.Spec.machine Require Import Tf32MmaContraction Tf32ConvContraction Tf32PhaseConvContraction OrderedPhaseConv.
From Kcert.Analyses.integer Require Import SubgroupSourceExecution.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate Tf32SourceSteps Tf32SourceFold Tf32SourceIteration.
From Kcert.Analyses.tf32conv Require Import Tf32ConvTemplate Tf32ConvIteration Tf32ConvWindow Tf32ConvBody Tf32ConvEvent.
From Kcert.Analyses.tf32phase Require Import Tf32PhaseTemplate Tf32PhaseFacts Tf32PhaseIteration Tf32PhaseShape Tf32PhaseWindow
 Tf32PhaseBody.
From Kcert.Analyses.ordered_phase Require Import OrderedPhaseShape OrderedPhaseTemplate OrderedPhaseFacts.
Import ListNotations.
Open Scope Z_scope.

(** What one iteration needs, over the TF32 phase identities [ids] and the group shape [s]. *)
Record xq_body_facts syntax (ids:tq_ids) (s:tq_shape) : Prop := {
  xbf_dims:tqi_dims ids=1%nat \/ tqi_dims ids=2%nat \/ tqi_dims ids=3%nat;
  xbf_body:map tc_erase (wf_body syntax)=xq_phase_body_template syntax ids;
  xbf_yields:wf_yields syntax=[tid_next (tqi_base ids)];
  xbf_taps:tc_constant_is (wf_root syntax) (tid_kw (tqi_base ids)) Index (Z.of_nat (tq_taps s))=true;
  xbf_plane:tc_constant_is (wf_root syntax) (tid_len (tqi_base ids)) Index (Z.of_nat (tq_plane s))=true;
  xbf_zero:tc_constant_is (wf_root syntax) (wf_zero syntax) Index 0=true;
  xbf_one:tc_constant_is (wf_root syntax) (wf_one syntax) Index 1=true;
  xbf_window:tq_window_constantsb syntax ids s=true;
  xbf_wstride:tc_constant_is (wf_root syntax) (tqi_wstride ids) Index (Z.of_nat (tq_out_channels s*tq_taps s))=true;
  xbf_last_tap:tc_constant_is (wf_root syntax) (tqi_last_tap ids) Index (Z.of_nat (tq_taps s-1))=true;
  xbf_ic:(0<tq_in_channels s)%nat;
  xbf_oc:(0<tq_out_channels s)%nat;
  xbf_d:tq_axis_facts (tq_depth s) (tq_kernel_d s) (tq_step_d s) (tq_dilation_d s) (tq_out_d s);
  xbf_h:tq_axis_facts (tq_height s) (tq_kernel_h s) (tq_step_h s) (tq_dilation_h s) (tq_out_h s);
  xbf_w:tq_axis_facts (tq_width s) (tq_kernel_w s) (tq_step_w s) (tq_dilation_w s) (tq_out_w s)}.
Lemma xq_body_facts_of : forall syntax ids s,xq_source_facts syntax ids s -> xq_body_facts syntax (xqi_tq ids) (xq_group s).
Proof.
  intros syntax ids s Facts;pose proof (xq_shape_validb_facts _ (xqf_shape _ _ _ Facts)) as Shape.
  constructor;try exact (xqs_d _ Shape);try exact (xqs_h _ Shape);try exact (xqs_w _ Shape).
  - exact (xqf_dims _ _ _ Facts).
  - exact (xqf_body _ _ _ Facts).
  - exact (xqf_yields _ _ _ Facts).
  - exact (xqf_taps _ _ _ Facts).
  - exact (xqf_plane _ _ _ Facts).
  - exact (xqf_zero _ _ _ Facts).
  - exact (xqf_one _ _ _ Facts).
  - exact (xqf_window _ _ _ Facts).
  - exact (xqf_wstride _ _ _ Facts).
  - exact (xqf_last_tap _ _ _ Facts).
  - exact (xqs_icg _ Shape).
  - exact (xqs_ocg _ Shape).
Qed.

Section Facts.
Variable syntax:warp_fold_syntax.
Variable ids:tq_ids.
Variable s:tq_shape.
Hypothesis Facts:xq_body_facts syntax ids s.
Lemma xbf_taps_positive : (0<tq_taps s)%nat.
Proof using Facts.
  unfold tq_taps;pose proof (tqx_kernel _ _ _ _ _ (xbf_d _ _ _ Facts));pose proof (tqx_kernel _ _ _ _ _ (xbf_h _ _ _ Facts)).
  pose proof (tqx_kernel _ _ _ _ _ (xbf_w _ _ _ Facts));apply Nat.mul_pos_pos;[apply Nat.mul_pos_pos|];lia.
Qed.
Lemma xbf_plane_positive : (0<tq_plane s)%nat.
Proof using Facts.
  unfold tq_plane;pose proof (tqx_extent _ _ _ _ _ (xbf_d _ _ _ Facts));pose proof (tqx_extent _ _ _ _ _ (xbf_h _ _ _ Facts)).
  pose proof (tqx_extent _ _ _ _ _ (xbf_w _ _ _ Facts));apply Nat.mul_pos_pos;[apply Nat.mul_pos_pos|];lia.
Qed.
End Facts.

(** The weight address is ready once the prefix bound [ic] and [tap]. *)
Lemma xq_weight_ready_of : forall syntax ids s env t wbase,
  xq_body_facts syntax ids s ->
  (forall id v,tc_constant_is (wf_root syntax) id Index v=true -> 0<=v<9223372036854775808 -> env id=Some (ScalarBinding (Bits Index v))) ->
  env (wf_induction syntax)=Some (ScalarBinding (Bits Index t)) ->
  env (tid_wbase (tqi_base ids))=Some (ScalarBinding (Bits Index wbase)) ->
  env (tid_ic (tqi_base ids))=Some (ScalarBinding (Bits Index (t/Z.of_nat (tq_taps s)))) ->
  env (tid_tap (tqi_base ids))=Some (ScalarBinding (Bits Index (t mod Z.of_nat (tq_taps s)))) ->
  env (tid_kw (tqi_base ids))=Some (ScalarBinding (Bits Index (Z.of_nat (tq_taps s)))) ->
  0<=t<Z.of_nat (tq_terms s) -> 0<=wbase -> wbase+Z.of_nat (tq_out_channels s*tq_terms s)<9223372036854775808 ->
  Z.of_nat (tq_out_channels s*tq_terms s)*Z.of_nat (tq_terms s)<9223372036854775808 ->
  tg_weight_ready syntax (tq_load_ids ids) env t wbase (tq_zweight s t).
Proof.
  intros syntax ids s env t wbase Facts Constant Ht Hw Hic Htap Htaps T W0 WB Square.
  pose proof (xbf_taps_positive _ _ _ Facts) as T0;pose proof (xbf_oc _ _ _ Facts) as Oc;pose proof (xbf_ic _ _ _ Facts) as Ic.
  assert (TapsT:(tq_taps s<=tq_terms s)%nat) by (unfold tq_terms;nia).
  assert (OT:(tq_taps s<=tq_out_channels s*tq_terms s)%nat) by nia.
  pose proof (tq_zweight_range s t ltac:(lia) T0 T) as ZR.
  rewrite Nat2Z.inj_mul in Square,ZR,WB.
  constructor;[exact Ht|exact Hw|lia|].
  cbn [tgi_flipped tq_load_ids].
  assert (TT:Z.of_nat (tq_taps s)*Z.of_nat (tq_taps s)<=Z.of_nat (tq_out_channels s)*Z.of_nat (tq_terms s)*Z.of_nat (tq_terms s))
    by (apply Z.mul_le_mono_nonneg;lia).
  assert (OCT:(tq_out_channels s*tq_taps s<=tq_out_channels s*tq_terms s)%nat) by nia.
  exists (t/Z.of_nat (tq_taps s)),(t mod Z.of_nat (tq_taps s)),(Z.of_nat (tq_taps s)),(Z.of_nat (tq_out_channels s*tq_taps s)).
  split;[exact Hic|];split;[exact Htap|];split;[exact Htaps|].
  split;[apply Constant;[exact (xbf_wstride _ _ _ Facts)|nia]|].
  split;[replace (Z.of_nat (tq_taps s)-1) with (Z.of_nat (tq_taps s-1)) by lia;apply Constant;[exact (xbf_last_tap _ _ _ Facts)|nia]|].
  split;[apply Constant;[exact (xbf_one _ _ _ Facts)|lia]|].
  split;[apply Z.div_pos;lia|].
  split;[apply Z.mod_pos_bound;lia|].
  split;[lia|split;[lia|reflexivity]].
Qed.

Section Iteration.
Variable cfg:byte_memory_config.
Variable context:thread_execution_context.
Hypothesis Context:check_execution_context Index64 context=Returned tt.
Local Ltac tg_step E Run Run' H := tg_step_in Context E Run Run' H.
Local Ltac tq_steps := tg_steps_in Context.

(** ** The strict loads and the selected FMA after the address *)
Theorem xq_load_exec : forall syntax ids (flag:bool) fuel env memory types returned final instructions
  col t woff acc base wbase xview wview row,
  map tc_erase instructions=xq_load_template syntax ids ->
  tg_weight_ready syntax (tq_load_ids ids) env t wbase woff ->
  env (nth 0 (wf_arguments syntax) 0%nat)=Some (FloatingBinding (FloatBits Binary32 acc)) -> floating_raw_valid Binary32 acc ->
  env (tid_rowv (tqi_base ids))=Some (ScalarBinding (Bits Index row)) ->
  env (tid_col (tqi_base ids))=Some (ScalarBinding (Bits Index col)) ->
  env (tid_base (tqi_base ids))=Some (ScalarBinding (Bits Index base)) ->
  env (tid_input (tqi_base ids))=Some (FloatingMemrefBinding Binary32 xview) ->
  env (tid_weight (tqi_base ids))=Some (FloatingMemrefBinding Binary32 wview) ->
  env (tq_inside_id ids)=Some (ScalarBinding (Bits (Integer W1) (tg_flag flag))) ->
  0<=row -> 0<=col -> 0<=base ->
  base+(row+col)<scalar_half Index64 Index ->
  eval_region_in_context fuel Index64 cfg context YieldExit types
    (fold_right RegionDo (RegionEnd YieldExit [tid_next (tqi_base ids)]) instructions) env memory=Returned (returned,final) ->
  returned=[FloatingBinding (FloatBits Binary32 (if flag then fp32_fma_word
    (tc_load_word cfg context memory wview (wbase+woff)) (tc_load_word cfg context memory xview (base+(row+col))) acc else acc))] /\
  final=memory.
Proof.
  intros syntax ids flag fuel env memory types returned final instructions col t woff acc base wbase xview wview row
    Body Weight Hacc Vacc Hrow Hcol Hbase Hx Hw Hflag R0 C0 B0 AddressBound Run.
  unfold xq_load_template in Body;cbv zeta in Body.
  destruct (map_eq_app _ _ _ _ Body) as [first [rest0 [-> [First Rest0]]]];clear Body.
  destruct (map_eq_app _ _ _ _ Rest0) as [wis [rest2 [-> [Wis Rest2]]]];clear Rest0.
  destruct first as [|i0 [|i1 [|i2 [|]]]];cbn [map] in First;try discriminate.
  injection First as E0 E1 E2.
  rewrite !fold_right_app in Run;cbn [fold_right] in Run.
  change (scalar_half Index64 Index) with 9223372036854775808 in *.
  assert (Keep0:tc_keeps env env) by (intros ? ? X;exact X).
  (* the input address and load *)
  tg_step E0 Run Run1 Hlocal.
  tg_step E1 Run1 Run2 Haddr.
  apply tc_erase_load_inv in E2;subst i2.
  destruct (subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ Run2) as [f3 [e3 [m3 [_ [I Run3]]]]];clear Run2.
  destruct (tc_load_instruction _ _ _ _ _ _ _ _ _ _ _ Context I) as [d [vs [v [Lv [Li [Ld [B ->]]]]]]];clear I.
  unfold lookup_runtime_view in Lv;rewrite Hx in Lv;injection Lv as <-.
  cbn [lookup_scalars] in Li;rewrite Haddr in Li;cbn [bind_execution] in Li;injection Li as <-.
  destruct (tc_floating_load_word _ _ _ _ _ _ Ld) as [-> ValidX];clear Ld.
  pose proof (tc_fresh _ _ _ _ B) as Hxv;tg_transport B;clear B.
  (* the weight address *)
  destruct (tg_weight_exec cfg context Context syntax (tq_load_ids ids) t wbase woff wis _ _ _ memory types returned final Wis
    (tg_weight_ready_keep _ _ _ _ _ _ _ Weight Keep0) Run3) as [f4 [e4 [K4 [Hwidx Run4]]]];clear Run3.
  cbn [tgi_base tq_load_ids] in Hwidx.
  destruct rest2 as [|j0 [|j1 [|j2 rest3]]];cbn [map] in Rest2;try discriminate.
  injection Rest2 as F0 F1 F2 Nil;apply map_eq_nil in Nil;subst rest3.
  cbn [fold_right] in Run4.
  (* the weight load *)
  apply tc_erase_load_inv in F0;subst j0.
  destruct (subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ Run4) as [f5 [e5 [m5 [_ [I Run5]]]]];clear Run4.
  destruct (tc_load_instruction _ _ _ _ _ _ _ _ _ _ _ Context I) as [d [vs [v [Lv [Li [Ld [B ->]]]]]]];clear I.
  unfold lookup_runtime_view in Lv;rewrite (K4 _ _ Hw) in Lv;injection Lv as <-.
  cbn [lookup_scalars] in Li;rewrite Hwidx in Li;cbn [bind_execution] in Li;injection Li as <-.
  destruct (tc_floating_load_word _ _ _ _ _ _ Ld) as [-> ValidW];clear Ld.
  pose proof (tc_fresh _ _ _ _ B) as Hwv;pose proof (tc_keeps_fresh _ _ _ _ B) as K5;clear B.
  (* the fused multiply-add *)
  apply tc_erase_floating_inv in F1;subst j1.
  destruct (subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ Run5) as [f6 [e6 [m6 [_ [I Run6]]]]];clear Run5.
  destruct (tc_floating_instruction _ _ _ _ _ _ _ _ _ _ _ Context I) as [vs [v [L [V [B ->]]]]];floating_in_reduce_in V;clear I.
  cbn [lookup_bindings] in L;rewrite Hwv,(K5 _ _ (K4 _ _ Hxv)),(K5 _ _ (K4 _ _ Hacc)) in L;cbn [bind_execution] in L;
    injection L as <-.
  destruct (floating_compute_fma_total Binary32 NearestEven _ _ _ ValidW ValidX Vacc) as [result Computed].
  rewrite (eval_floating_fma_bits Index64 Binary32 NearestEven _ _ _ result ValidW ValidX Vacc Computed) in V;injection V as <-.
  pose proof (tc_fresh _ _ _ _ B) as Hp;pose proof (tc_keeps_fresh _ _ _ _ B) as K6;clear B.
  (* the select *)
  apply tc_erase_floating_inv in F2;subst j2.
  destruct (subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ Run6) as [f7 [e7 [m7 [_ [I Run7]]]]];clear Run6.
  destruct (tc_floating_instruction _ _ _ _ _ _ _ _ _ _ _ Context I) as [vs [v [L [V [B ->]]]]];floating_in_reduce_in V;clear I.
  cbn [lookup_bindings] in L;rewrite (K6 _ _ (K5 _ _ (K4 _ _ Hflag))),Hp,(K6 _ _ (K5 _ _ (K4 _ _ Hacc))) in L.
  cbn [bind_execution] in L;injection L as <-.
  unfold eval_floating in V;cbn [floating_operation_check floating_operation_operands] in V.
  destruct (runtime_arguments_check _ _ _);[|discriminate].
  cbn [andb eval_floating_payload bind_execution] in V.
  destruct (runtime_binding_check _ _ _);[|discriminate].
  injection V as <-.
  assert (Hv:e7 (tid_next (tqi_base ids))=Some (FloatingBinding (FloatBits Binary32 (if flag then fp32_fma_word
    (tc_load_word cfg context memory wview (wbase+woff)) (tc_load_word cfg context memory xview (base+(row+col))) acc else acc)))).
  { rewrite (tc_fresh _ _ _ _ B);unfold tg_flag,fp32_fma_word;rewrite Computed;destruct flag;reflexivity. }
  destruct f7 as [|f8];cbn [eval_region_in_context] in Run7;rewrite Context in Run7;cbn [bind_execution exit_eqb] in Run7;
    [discriminate|].
  cbn [lookup_bindings] in Run7;rewrite Hv in Run7;cbn [bind_execution] in Run7.
  unfold check_runtime_region_result,check_typed_region_result in Run7;cbn [bind_execution] in Run7.
  destruct (runtime_arguments_check _ _ _);[|discriminate].
  injection Run7 as <- <-;split;reflexivity.
Qed.

(** ** One iteration of the fold body *)
Theorem xq_iteration : forall syntax ids s fuel env memory types returned final t acc base wbase j xview wview,
  xq_body_facts syntax ids s -> tq_axes_small s ->
  Z.of_nat (tq_out_channels s*tq_terms s)*Z.of_nat (tq_terms s)<9223372036854775808 ->
  (forall id v,tc_constant_is (wf_root syntax) id Index v=true -> 0<=v<9223372036854775808 -> env id=Some (ScalarBinding (Bits Index v))) ->
  env (wf_induction syntax)=Some (ScalarBinding (Bits Index t)) ->
  env (nth 0 (wf_arguments syntax) 0%nat)=Some (FloatingBinding (FloatBits Binary32 acc)) -> floating_raw_valid Binary32 acc ->
  env (tid_base (tqi_base ids))=Some (ScalarBinding (Bits Index base)) ->
  env (tid_wbase (tqi_base ids))=Some (ScalarBinding (Bits Index wbase)) ->
  env (wf_column syntax)=Some (ScalarBinding (Bits Index j)) ->
  env (tid_input (tqi_base ids))=Some (FloatingMemrefBinding Binary32 xview) ->
  env (tid_weight (tqi_base ids))=Some (FloatingMemrefBinding Binary32 wview) ->
  0<=t<Z.of_nat (tq_terms s) -> 0<=j<Z.of_nat (tq_out_plane s) -> 0<=base -> 0<=wbase ->
  base+Z.of_nat (tq_in_channels s*tq_plane s)<9223372036854775808 ->
  wbase+Z.of_nat (tq_out_channels s*tq_terms s)<9223372036854775808 ->
  4*Z.of_nat (tq_plane s)<9223372036854775808 -> Z.of_nat (tq_out_plane s)<9223372036854775808 ->
  eval_region_in_context fuel Index64 cfg context YieldExit types (wf_fold_region syntax) env memory=Returned (returned,final) ->
  returned=[FloatingBinding (FloatBits Binary32 (if tq_zinside syntax ids s j t then fp32_fma_word
    (tc_load_word cfg context memory wview (wbase+tq_zweight s t))
    (tc_load_word cfg context memory xview (base+tq_zlocal syntax ids s j t)) acc else acc))] /\ final=memory.
Proof.
  intros syntax ids s fuel env memory types returned final t acc base wbase j xview wview Facts Small Square Constant Ht Hacc Vacc
    Hbase Hwbase Hj Hx Hw T J B0 W0 BaseBound WeightBound PlaneBound OutBound Run.
  pose proof (xbf_taps_positive _ _ _ Facts) as T0.
  destruct (xbf_d _ _ _ Facts) as [Exd Kd0 Sd0 Dd0 Od0];destruct (xbf_h _ _ _ Facts) as [Exh Kh0 Sh0 Dh0 Oh0];
    destruct (xbf_w _ _ _ Facts) as [Exw Kw0 Sw0 Dw0 Ow0].
  pose proof (xbf_plane_positive _ _ _ Facts) as P0;pose proof (xbf_ic _ _ _ Facts) as Ic0.
  pose proof (xbf_d _ _ _ Facts) as Ad;pose proof (xbf_h _ _ _ Facts) as Ah;pose proof (xbf_w _ _ _ Facts) as Aw.
  assert (TapsT:(tq_taps s<=tq_terms s)%nat) by (unfold tq_terms;nia).
  assert (HWle:(tq_height s*tq_width s<=tq_plane s)%nat) by (unfold tq_plane;nia).
  assert (Wle:(tq_width s<=tq_height s*tq_width s)%nat) by nia.
  assert (Dle:(tq_depth s<=tq_plane s)%nat) by (unfold tq_plane;nia).
  assert (TermsSmall:Z.of_nat (tq_terms s)<9223372036854775808).
  { pose proof (xbf_oc _ _ _ Facts);rewrite Nat2Z.inj_mul in Square.
    assert (Z.of_nat (tq_terms s)<=Z.of_nat (tq_out_channels s)*Z.of_nat (tq_terms s)*Z.of_nat (tq_terms s));[|lia].
    assert (1<=Z.of_nat (tq_terms s)) by (unfold tq_terms;nia).
    assert (1<=Z.of_nat (tq_out_channels s)) by lia.
    nia. }
  assert (Htaps:env (tid_kw (tqi_base ids))=Some (ScalarBinding (Bits Index (Z.of_nat (tq_taps s))))).
  { apply Constant;[exact (xbf_taps _ _ _ Facts)|lia]. }
  assert (Hplane:env (tid_len (tqi_base ids))=Some (ScalarBinding (Bits Index (Z.of_nat (tq_plane s))))).
  { apply Constant;[exact (xbf_plane _ _ _ Facts)|lia]. }
  assert (Hzero:env (wf_zero syntax)=Some (ScalarBinding (Bits Index 0))) by (apply Constant;[exact (xbf_zero _ _ _ Facts)|lia]).
  unfold wf_fold_region in Run;rewrite (xbf_yields _ _ _ Facts) in Run.
  pose proof (xbf_body _ _ _ Facts) as Body;unfold xq_phase_body_template,tq_window_template in Body.
  destruct (map_eq_app _ _ _ _ Body) as [pre [rest1 [Eb [Pre Rest1]]]].
  destruct (map_eq_app _ _ _ _ Rest1) as [window [loads [E1 [Window Loads]]]].
  rewrite Eb,E1,!fold_right_app in Run.
  set (taps:=Z.of_nat (tq_taps s)) in *;set (plane:=Z.of_nat (tq_plane s)) in *.
  assert (TapsZ:taps=Z.of_nat (tq_taps s)) by reflexivity;assert (PlaneZ:plane=Z.of_nat (tq_plane s)) by reflexivity.
  assert (Q:0<=t/taps<=t) by (split;[apply Z.div_pos;lia|apply Z.div_le_upper_bound;nia]).
  assert (Qic:t/taps+1<=Z.of_nat (tq_in_channels s)).
  { assert (t/taps<Z.of_nat (tq_in_channels s));[apply Z.div_lt_upper_bound;[lia|unfold tq_terms in T;rewrite Nat2Z.inj_mul in T;unfold taps;lia]|lia]. }
  assert (Mt:0<=t mod taps<taps) by (apply Z.mod_pos_bound;lia).
  assert (Row:0<=t/taps*plane<=Z.of_nat (tq_in_channels s*tq_plane s)-plane) by (rewrite Nat2Z.inj_mul;split;nia).
  unfold tq_prefix_template,tg_prefix_template in Pre;cbn [tgi_base tq_load_ids] in Pre.
  destruct pre as [|p0 [|p1 [|p2 [|p3 pre']]]];cbn [map] in Pre;try discriminate.
  injection Pre as Ep0 Ep1 Ep2;cbn [fold_right] in Run.
  assert (Keep0:tc_keeps env env) by (intros ? ? X;exact X).
  tq_steps.
  rename Hv into Hic,Hv0 into Htap,Hv1 into Hrow.
  assert (ConstantK:forall id v,tc_constant_is (wf_root syntax) id Index v=true -> 0<=v<9223372036854775808 ->
    e1 id=Some (ScalarBinding (Bits Index v))) by (intros;apply Keep0,Constant;assumption).
  clear Constant Keep0 O Rs O0 Rs0 O1 Rs1.
  destruct (map_eq_app _ _ _ _ Window) as [dec [w1 [Sw [Dec W1]]]].
  destruct (map_eq_app _ _ _ _ W1) as [axs [w2 [Sw1 [Axs W2]]]].
  destruct (map_eq_app _ _ _ _ W2) as [ands [offs [Sw2 [Ands Offs]]]].
  rewrite Sw,Sw1,Sw2,!fold_right_app in Run0.
  clear Body Rest1 Window W1 W2 Eb E1 Sw Sw1 Sw2.
  assert (Keep1:tc_keeps e1 e1) by (intros ? ? X;exact X).
  (* After the decomposition: the axes, the flag conjunction, the offset and the loads. *)
  assert (Tail:forall e2 f2 zs col,tc_keeps e1 e2 ->
    eval_region_in_context f2 Index64 cfg context YieldExit types
      (fold_right RegionDo (fold_right RegionDo (fold_right RegionDo
        (fold_right RegionDo (RegionEnd YieldExit [tid_next (tqi_base ids)]) loads) offs) ands) axs) e2 memory=Returned (returned,final) ->
    Forall2 (fun '(a,o,k) z=>tq_axis_ready e2 a (wf_zero syntax) o k z) (tq_axes syntax ids) zs ->
    (zs<>[]) -> List.length (tqi_ands ids)=(2*List.length zs-1)%nat ->
    (forall e3 f3,tc_keeps e2 e3 -> Forall2 (fun '(a,_,_) z=>tq_axis_done e3 a z) (tq_axes syntax ids) zs ->
      eval_region_in_context f3 Index64 cfg context YieldExit types
        (fold_right RegionDo (fold_right RegionDo (RegionEnd YieldExit [tid_next (tqi_base ids)]) loads) offs) e3 memory=
        Returned (returned,final) ->
      exists f4 e4,tc_keeps e3 e4 /\ e4 (tid_col (tqi_base ids))=Some (ScalarBinding (Bits Index col)) /\
        eval_region_in_context f4 Index64 cfg context YieldExit types
          (fold_right RegionDo (RegionEnd YieldExit [tid_next (tqi_base ids)]) loads) e4 memory=Returned (returned,final)) ->
    0<=col -> base+(t/taps*plane+col)<9223372036854775808 ->
    returned=[FloatingBinding (FloatBits Binary32 (if (match flat_map (fun z=>[qz_inside z;qz_aligned z]) zs with
      b0::rest=>fold_left andb rest b0 | []=>true end) then fp32_fma_word
      (tc_load_word cfg context memory wview (wbase+tq_zweight s t))
      (tc_load_word cfg context memory xview (base+(t/taps*plane+col))) acc else acc))] /\ final=memory).
  { intros e2 f2 zs col K2 Run2 Ready NonEmpty LenAnds Offsets C0 CB.
    destruct (tq_axes_exec cfg context Context _ _ zs axs _ f2 e2 memory types returned final Axs Ready Run2) as [f3 [e3 [K3 [Done Run3]]]].
    pose proof (tq_flags_values _ _ _ Done) as Flags.
    unfold tq_and_template,tq_flags in Ands.
    destruct (tq_axes syntax ids) as [|[[a0 oo0] kk0] axes'] eqn:Axes;[inversion Ready;subst;congruence|].
    inversion Ready as [|? z0 ? zs' Ready0 ReadyRest];subst.
    cbn [flat_map app] in Ands,Flags.
    inversion Flags as [|? b0 ? values F0 FlagsRest];subst.
    assert (LenFlags:List.length (tqi_ands ids)=List.length (tqa_aligned a0::flat_map (fun '(a,_,_)=>[tqa_inside a;tqa_aligned a]) axes')).
    { rewrite LenAnds;cbn [List.length].
      rewrite tq_flat_flags_length;pose proof (Forall2_length ReadyRest);lia. }
    destruct (tq_and_exec cfg context Context _ _ (tqa_inside a0) (qz_inside z0) (tqi_ands ids) ands _ f3 e3 memory types returned final
      Ands LenFlags F0 FlagsRest Run3) as [f4 [e4 [K4 [Flag Run4]]]].
    destruct (Offsets e4 f4 (tc_keeps_trans _ _ _ K3 K4)
      ltac:(eapply Forall2_impl;[|exact Done];intros [[a9 o9] k9] z9 D9;exact (tq_axis_done_keep _ _ _ _ D9 K4)) Run4)
      as [f5 [e5 [K5 [Hcol Run5]]]].
    pose proof (tc_keeps_trans _ _ _ K2 (tc_keeps_trans _ _ _ K3 (tc_keeps_trans _ _ _ K4 K5))) as K.
    pose proof (xq_weight_ready_of syntax ids s e5 t wbase Facts (fun id v C V=>K _ _ (ConstantK id v C V))
      (K _ _ Ht) (K _ _ Hwbase) (K _ _ Hic) (K _ _ Htap) (K _ _ Htaps) T W0 WeightBound Square) as Weight.
    cbn [flat_map app].
    refine (xq_load_exec syntax ids
      (fold_left andb (flat_map (fun z=>[qz_inside z;qz_aligned z]) zs') (qz_inside z0 && qz_aligned z0))
      f5 e5 memory types returned final loads col t (tq_zweight s t) acc base wbase xview wview (t/taps*plane) Loads
      Weight (K _ _ Hacc) Vacc (K _ _ Hrow) Hcol (K _ _ Hbase) (K _ _ Hx) (K _ _ Hw) _ ltac:(lia) C0 B0 CB Run5).
    apply K5.
    unfold tq_inside_id.
    destruct (tqi_ands ids) as [|an ans] eqn:AndsIs;[cbn in LenFlags;discriminate|].
    rewrite (tq_last_default ans an 0%nat (tqa_inside a0)).
    cbn [fold_left] in Flag;exact Flag. }
  assert (ConstantKeep:forall e2,tc_keeps e1 e2 -> forall id v,tc_constant_is (wf_root syntax) id Index v=true ->
    0<=v<9223372036854775808 -> e2 id=Some (ScalarBinding (Bits Index v))) by (intros e2 K2 id v C V;apply K2,ConstantK;assumption).
  assert (Hzero1:e1 (wf_zero syntax)=Some (ScalarBinding (Bits Index 0))) by (apply ConstantK;[exact (xbf_zero _ _ _ Facts)|lia]).
  destruct (xbf_dims _ _ _ Facts) as [One|[Two|Three]].
  2:{
    destruct (tq_window_flat2 _ _ _ Two (xbf_window _ _ _ Facts)) as (LenA&CKw&COw&CSh&D1&KD1&SD1&DD1&PD0&OD1&CAh&CAw).
    assert (TapsHW:tq_taps s=(tq_kernel_h s*tq_kernel_w s)%nat) by (unfold tq_taps;rewrite KD1;lia).
    assert (PlaneHW:tq_plane s=(tq_height s*tq_width s)%nat) by (unfold tq_plane;rewrite D1;lia).
    assert (KWle:(tq_kernel_w s<=tq_taps s)%nat)
      by (unfold tq_taps;pose proof (tg_le_mul (tq_kernel_w s) (tq_kernel_d s*tq_kernel_h s) ltac:(apply Nat.mul_pos_pos;lia));lia).
    assert (OWle:(tq_out_w s<=tq_out_plane s)%nat)
      by (unfold tq_out_plane;pose proof (tg_le_mul (tq_out_w s) (tq_out_d s*tq_out_h s) ltac:(apply Nat.mul_pos_pos;lia));lia).
    assert (HKW:e1 (tqi_kernel_w ids)=Some (ScalarBinding (Bits Index (Z.of_nat (tq_kernel_w s))))) by (apply ConstantK;[exact CKw|lia]).
    assert (HOW:e1 (tqi_out_w ids)=Some (ScalarBinding (Bits Index (Z.of_nat (tq_out_w s))))) by (apply ConstantK;[exact COw|lia]).
    assert (HSh:e1 (tqi_stride_h ids)=Some (ScalarBinding (Bits Index (Z.of_nat (tq_width s))))) by (apply ConstantK;[exact CSh|lia]).
    set (KW:=Z.of_nat (tq_kernel_w s)) in *;set (OW:=Z.of_nat (tq_out_w s)) in *.
    assert (KWZ:KW=Z.of_nat (tq_kernel_w s)) by reflexivity;assert (OWZ:OW=Z.of_nat (tq_out_w s)) by reflexivity.
    assert (Jl:j<OW*Z.of_nat (tq_out_h s)) by (unfold tq_out_plane in J;rewrite OD1 in J;unfold OW;lia).
    assert (TapsKH:taps=KW*Z.of_nat (tq_kernel_h s)) by (rewrite TapsZ,TapsHW,Nat2Z.inj_mul;unfold KW;lia).
    assert (Tl:t mod taps<KW*Z.of_nat (tq_kernel_h s)) by lia.
    assert (Kr:0<=(t mod taps) mod KW<KW) by (apply Z.mod_pos_bound;lia).
    assert (Kq:0<=(t mod taps)/KW<=t mod taps) by (apply tg_div_bounds;lia).
    assert (Kq':(t mod taps)/KW<Z.of_nat (tq_kernel_h s)) by (apply Z.div_lt_upper_bound;lia).
    assert (Jm:0<=j mod OW<OW) by (apply Z.mod_pos_bound;lia).
    assert (Jq:0<=j/OW<=j) by (apply tg_div_bounds;lia).
    assert (Jq':j/OW<Z.of_nat (tq_out_h s)) by (apply Z.div_lt_upper_bound;lia).
    unfold tq_decompose_template in Dec;rewrite Two in Dec.
    destruct dec as [|d0 [|d1 [|d2 [|d3 [|d4 dec']]]]];cbn [map] in Dec;try discriminate.
    injection Dec as Ed0 Ed1 Ed2 Ed3;cbn [fold_right] in Run0.
    tq_steps.
    set (zh:=tq_zaxis_of syntax ids s 1 (j/OW) ((t mod taps)/KW));set (zw:=tq_zaxis_of syntax ids s 2 (j mod OW) ((t mod taps) mod KW)).
    assert (Axes:tq_axes syntax ids=[(tqi_axis_h ids,tqi_oh ids,tqi_kh ids);(tqi_axis_w ids,tqi_ow ids,tqi_kw ids)])
      by (unfold tq_axes;rewrite Two;reflexivity).
    assert (Rh:0<=qz_column zh<Z.of_nat (tq_height s)) by (unfold zh;cbn [tq_zaxis_of];
      destruct (tq_axis_shift_facts _ _ _ _ _ _ CAh) as [ShH WrH];
      destruct (tq_axis_link (tq_height s) (tq_step_h s) (tq_dilation_h s) (tq_pad_h s) _ (Z.to_nat (j/OW)) (Z.to_nat ((t mod taps)/KW)) Sh0 Exh ShH WrH) as [_ [R _]];
      rewrite !Z2Nat.id in R by lia;exact R).
    assert (Rw:0<=qz_column zw<Z.of_nat (tq_width s)) by (unfold zw;cbn [tq_zaxis_of];
      destruct (tq_axis_shift_facts _ _ _ _ _ _ CAw) as [ShW WrW];
      destruct (tq_axis_link (tq_width s) (tq_step_w s) (tq_dilation_w s) (tq_pad_w s) _ (Z.to_nat (j mod OW)) (Z.to_nat ((t mod taps) mod KW)) Sw0 Exw ShW WrW) as [_ [R _]];
      rewrite !Z2Nat.id in R by lia;exact R).
    set (col:=qz_column zh*Z.of_nat (tq_width s)+qz_column zw).
    assert (Col:0<=col<Z.of_nat (tq_plane s)) by (unfold col;rewrite PlaneHW,Nat2Z.inj_mul;apply tg_offset2_bound;lia).
    replace (tq_zinside syntax ids s j t) with (match flat_map (fun z=>[qz_inside z;qz_aligned z]) [zh;zw] with
      b0::rest=>fold_left andb rest b0 | []=>true end)
      by (unfold tq_zinside,tq_zflags,tq_zwindow;rewrite Two;reflexivity).
    replace (tq_zlocal syntax ids s j t) with (t/taps*plane+col) by (unfold tq_zlocal,tq_zcolumn,tq_zwindow;rewrite Two;reflexivity).
    match goal with K2:tc_keeps e1 ?e2,R:eval_region_in_context ?f2 _ _ _ _ _ (fold_right RegionDo _ axs) ?e2 _=_ |- _=>
      apply (Tail e2 f2 [zh;zw] col K2 R) end.
    + rewrite Axes;constructor;[|constructor;[|constructor]].
      * apply (tq_ready_of (wf_root syntax) _ _ _ _ _ _ _ _ (tq_kernel_h s) _ _ _ (tq_out_h s));
          [apply ConstantKeep;assumption|exact CAh|exact Ah|apply ConstantKeep;[assumption|exact (xbf_zero _ _ _ Facts)|lia]|assumption|assumption|lia|lia|destruct Small as [SmD [SmH SmW]];clear -SmD SmH SmW;lia].
      * apply (tq_ready_of (wf_root syntax) _ _ _ _ _ _ _ _ (tq_kernel_w s) _ _ _ (tq_out_w s));
          [apply ConstantKeep;assumption|exact CAw|exact Aw|apply ConstantKeep;[assumption|exact (xbf_zero _ _ _ Facts)|lia]|assumption|assumption|lia|lia|destruct Small as [SmD [SmH SmW]];clear -SmD SmH SmW;lia].
    + discriminate.
    + rewrite LenA;reflexivity.
    + intros e9 f9 K9 Done Run9.
      rewrite Axes in Done;inversion Done as [|? ? ? ? Dh Rest];inversion Rest as [|? ? ? ? Dw _];subst.
      destruct Dh as [Chh _];destruct Dw as [Cww _].
      unfold tq_offset_template in Offs;rewrite Two in Offs.
      destruct offs as [|o0' [|o1' [|o2' offs']]];cbn [map] in Offs;try discriminate.
      injection Offs as Eo0 Eo1;cbn [fold_right] in Run9.
      pose proof (K9 _ _ HSh) as HSh9.
      assert (Keep9:tc_keeps e9 e9) by (intros ? ? X;exact X).
      assert (Mh:0<=qz_column zh*Z.of_nat (tq_width s)<=col) by (unfold col;pose proof (Z.mul_nonneg_nonneg (qz_column zh) (Z.of_nat (tq_width s)) ltac:(lia) ltac:(lia));lia).
      tq_steps.
      do 2 eexists;split;[eassumption|split;[eassumption|eassumption]].
    + lia.
    + lia. }
  - (* 1D *)
    destruct (tq_window_flat1 _ _ _ One (xbf_window _ _ _ Facts)) as (LenA&D1&KD1&SD1&DD1&PD0&OD1&H1&KH1&SH1&DH1&PH0&OH1&CAw&ColW).
    assert (TapsW:tq_taps s=tq_kernel_w s) by (unfold tq_taps;rewrite KD1,KH1;lia).
    assert (PlaneW:tq_plane s=tq_width s) by (unfold tq_plane;rewrite D1,H1;lia).
    assert (Jw:j<Z.of_nat (tq_out_w s)) by (unfold tq_out_plane in J;rewrite OD1,OH1 in J;lia).
    unfold tq_decompose_template in Dec;rewrite One in Dec;destruct dec;[|discriminate];cbn [fold_right] in Run0.
    set (zw:=tq_zaxis_of syntax ids s 2 j (t mod taps)).
    assert (Axes:tq_axes syntax ids=[(tqi_axis_w ids,wf_column syntax,tid_tap (tqi_base ids))]) by (unfold tq_axes;rewrite One;reflexivity).
    assert (Rw:0<=qz_column zw<Z.of_nat (tq_width s)) by (unfold zw;cbn [tq_zaxis_of];
      destruct (tq_axis_shift_facts _ _ _ _ _ _ CAw) as [ShW WrW];
      destruct (tq_axis_link (tq_width s) (tq_step_w s) (tq_dilation_w s) (tq_pad_w s) _ (Z.to_nat j) (Z.to_nat (t mod taps)) Sw0 Exw ShW WrW) as [_ [R _]];
      rewrite !Z2Nat.id in R by lia;exact R).
    set (col:=qz_column zw).
    replace (tq_zinside syntax ids s j t) with (match flat_map (fun z=>[qz_inside z;qz_aligned z]) [zw] with
      b0::rest=>fold_left andb rest b0 | []=>true end)
      by (unfold tq_zinside,tq_zflags,tq_zwindow;rewrite One;reflexivity).
    replace (tq_zlocal syntax ids s j t) with (t/taps*plane+col) by (unfold tq_zlocal,tq_zcolumn,tq_zwindow;rewrite One;reflexivity).
    apply (Tail e1 f1 [zw] col Keep1 Run0).
    + rewrite Axes;constructor;[|constructor].
      apply (tq_ready_of (wf_root syntax) _ _ _ _ _ _ _ _ (tq_kernel_w s) _ _ _ (tq_out_w s));
        [apply ConstantKeep,Keep1|exact CAw|exact Aw|exact Hzero1|assumption|assumption|lia|
         rewrite TapsZ,TapsW in Mt;rewrite TapsZ,TapsW;lia|destruct Small as [SmD [SmH SmW]];clear -SmD SmH SmW;lia].
    + discriminate.
    + rewrite LenA;reflexivity.
    + intros e9 f9 K9 Done Run9.
      rewrite Axes in Done;inversion Done as [|? ? ? ? Dw _];subst.
      destruct Dw as [Cww _].
      unfold tq_offset_template in Offs;rewrite One in Offs;destruct offs;[|discriminate];cbn [fold_right] in Run9.
      exists f9,e9;split;[intros ? ? X;exact X|split;[rewrite ColW;exact Cww|exact Run9]].
    + lia.
    + rewrite PlaneZ,PlaneW in *;lia.
  - (* 3D *)
    destruct (tq_window_flat3 _ _ _ Three (xbf_window _ _ _ Facts)) as (LenA&CKw&CKh&COw&COh&CSh&CSd&CAd&CAh&CAw).
    assert (KWle:(tq_kernel_w s<=tq_taps s)%nat)
      by (unfold tq_taps;pose proof (tg_le_mul (tq_kernel_w s) (tq_kernel_d s*tq_kernel_h s) ltac:(apply Nat.mul_pos_pos;lia));lia).
    assert (KHle:(tq_kernel_h s<=tq_taps s)%nat)
      by (unfold tq_taps;pose proof (tg_le_mul (tq_kernel_h s) (tq_kernel_d s) Kd0);
          pose proof (tg_le_mul (tq_kernel_d s*tq_kernel_h s) (tq_kernel_w s) Kw0);lia).
    assert (OWle:(tq_out_w s<=tq_out_plane s)%nat)
      by (unfold tq_out_plane;pose proof (tg_le_mul (tq_out_w s) (tq_out_d s*tq_out_h s) ltac:(apply Nat.mul_pos_pos;lia));lia).
    assert (OHle:(tq_out_h s<=tq_out_plane s)%nat)
      by (unfold tq_out_plane;pose proof (tg_le_mul (tq_out_h s) (tq_out_d s) Od0);
          pose proof (tg_le_mul (tq_out_d s*tq_out_h s) (tq_out_w s) Ow0);lia).
    assert (HKW:e1 (tqi_kernel_w ids)=Some (ScalarBinding (Bits Index (Z.of_nat (tq_kernel_w s))))) by (apply ConstantK;[exact CKw|lia]).
    assert (HKH:e1 (tqi_kernel_h ids)=Some (ScalarBinding (Bits Index (Z.of_nat (tq_kernel_h s))))) by (apply ConstantK;[exact CKh|lia]).
    assert (HOW:e1 (tqi_out_w ids)=Some (ScalarBinding (Bits Index (Z.of_nat (tq_out_w s))))) by (apply ConstantK;[exact COw|lia]).
    assert (HOH:e1 (tqi_out_h ids)=Some (ScalarBinding (Bits Index (Z.of_nat (tq_out_h s))))) by (apply ConstantK;[exact COh|lia]).
    assert (HSh:e1 (tqi_stride_h ids)=Some (ScalarBinding (Bits Index (Z.of_nat (tq_width s))))) by (apply ConstantK;[exact CSh|lia]).
    assert (HSd:e1 (tqi_stride_d ids)=Some (ScalarBinding (Bits Index (Z.of_nat (tq_height s*tq_width s))))) by (apply ConstantK;[exact CSd|lia]).
    set (KW:=Z.of_nat (tq_kernel_w s)) in *;set (KH:=Z.of_nat (tq_kernel_h s)) in *.
    set (OW:=Z.of_nat (tq_out_w s)) in *;set (OH:=Z.of_nat (tq_out_h s)) in *.
    assert (KWZ:KW=Z.of_nat (tq_kernel_w s)) by reflexivity;assert (KHZ:KH=Z.of_nat (tq_kernel_h s)) by reflexivity.
    assert (OWZ:OW=Z.of_nat (tq_out_w s)) by reflexivity;assert (OHZ:OH=Z.of_nat (tq_out_h s)) by reflexivity.
    assert (TapsK:taps=Z.of_nat (tq_kernel_d s)*KH*KW) by (rewrite TapsZ,KHZ,KWZ;unfold tq_taps;rewrite !Nat2Z.inj_mul;lia).
    assert (Jl:j<Z.of_nat (tq_out_d s)*OH*OW) by (unfold tq_out_plane in J;rewrite !Nat2Z.inj_mul in J;lia).
    set (tap:=t mod taps) in *.
    assert (Kr:0<=tap mod KW<KW) by (apply Z.mod_pos_bound;lia).
    assert (Kq:0<=tap/KW<=tap) by (apply tg_div_bounds;lia).
    assert (Kq1:tap/KW<Z.of_nat (tq_kernel_d s)*KH) by (apply tg_div_below;[rewrite TapsK in Mt;lia|lia]).
    assert (Kr2:0<=(tap/KW) mod KH<KH) by (apply Z.mod_pos_bound;lia).
    assert (Kq2:0<=(tap/KW)/KH<=tap/KW) by (apply tg_div_bounds;lia).
    assert (Kq3:(tap/KW)/KH<Z.of_nat (tq_kernel_d s)) by (apply tg_div_below;[lia|lia]).
    assert (Jr:0<=j mod OW<OW) by (apply Z.mod_pos_bound;lia).
    assert (Jq:0<=j/OW<=j) by (apply tg_div_bounds;lia).
    assert (Jq1:j/OW<Z.of_nat (tq_out_d s)*OH) by (apply tg_div_below;lia).
    assert (Jr2:0<=(j/OW) mod OH<OH) by (apply Z.mod_pos_bound;lia).
    assert (Jq2:0<=(j/OW)/OH<=j/OW) by (apply tg_div_bounds;lia).
    assert (Jq3:(j/OW)/OH<Z.of_nat (tq_out_d s)) by (apply tg_div_below;lia).
    unfold tq_decompose_template in Dec;rewrite Three in Dec.
    destruct dec as [|d0 [|d1 [|d2 [|d3 [|d4 [|d5 [|d6 [|d7 [|d8 dec']]]]]]]]];cbn [map] in Dec;try discriminate.
    injection Dec as Ed0 Ed1 Ed2 Ed3 Ed4 Ed5 Ed6 Ed7;cbn [fold_right] in Run0.
    tq_steps.
    set (zd:=tq_zaxis_of syntax ids s 0 ((j/OW)/OH) ((tap/KW)/KH));set (zh:=tq_zaxis_of syntax ids s 1 ((j/OW) mod OH) ((tap/KW) mod KH)).
    set (zw:=tq_zaxis_of syntax ids s 2 (j mod OW) (tap mod KW)).
    assert (Axes:tq_axes syntax ids=[(tqi_axis_d ids,tqi_od ids,tqi_kd ids);(tqi_axis_h ids,tqi_oh ids,tqi_kh ids);
      (tqi_axis_w ids,tqi_ow ids,tqi_kw ids)]) by (unfold tq_axes;rewrite Three;reflexivity).
    assert (Rd:0<=qz_column zd<Z.of_nat (tq_depth s)) by (unfold zd;cbn [tq_zaxis_of];
      destruct (tq_axis_shift_facts _ _ _ _ _ _ CAd) as [ShD WrD];
      destruct (tq_axis_link (tq_depth s) (tq_step_d s) (tq_dilation_d s) (tq_pad_d s) _ (Z.to_nat ((j/OW)/OH)) (Z.to_nat ((tap/KW)/KH)) Sd0 Exd ShD WrD) as [_ [R _]];
      rewrite !Z2Nat.id in R by lia;exact R).
    assert (Rh:0<=qz_column zh<Z.of_nat (tq_height s)) by (unfold zh;cbn [tq_zaxis_of];
      destruct (tq_axis_shift_facts _ _ _ _ _ _ CAh) as [ShH WrH];
      destruct (tq_axis_link (tq_height s) (tq_step_h s) (tq_dilation_h s) (tq_pad_h s) _ (Z.to_nat ((j/OW) mod OH)) (Z.to_nat ((tap/KW) mod KH)) Sh0 Exh ShH WrH) as [_ [R _]];
      rewrite !Z2Nat.id in R by lia;exact R).
    assert (Rw:0<=qz_column zw<Z.of_nat (tq_width s)) by (unfold zw;cbn [tq_zaxis_of];
      destruct (tq_axis_shift_facts _ _ _ _ _ _ CAw) as [ShW WrW];
      destruct (tq_axis_link (tq_width s) (tq_step_w s) (tq_dilation_w s) (tq_pad_w s) _ (Z.to_nat (j mod OW)) (Z.to_nat (tap mod KW)) Sw0 Exw ShW WrW) as [_ [R _]];
      rewrite !Z2Nat.id in R by lia;exact R).
    set (col:=(qz_column zd*Z.of_nat (tq_height s*tq_width s)+qz_column zh*Z.of_nat (tq_width s))+qz_column zw).
    assert (Col:0<=col<Z.of_nat (tq_plane s)).
    { pose proof (tg_offset3_bound 0 _ _ _ 1 (Z.of_nat (tq_depth s)) (Z.of_nat (tq_height s)) (Z.of_nat (tq_width s))
        ltac:(lia) ltac:(lia) Rd Rh Rw) as X.
      unfold col;unfold tq_plane;rewrite !Nat2Z.inj_mul in *;lia. }
    replace (tq_zinside syntax ids s j t) with (match flat_map (fun z=>[qz_inside z;qz_aligned z]) [zd;zh;zw] with
      b0::rest=>fold_left andb rest b0 | []=>true end)
      by (unfold tq_zinside,tq_zflags,tq_zwindow;rewrite Three;reflexivity).
    replace (tq_zlocal syntax ids s j t) with (t/taps*plane+col) by (unfold tq_zlocal,tq_zcolumn,tq_zwindow;rewrite Three;reflexivity).
    match goal with K2:tc_keeps e1 ?e2,R:eval_region_in_context ?f2 _ _ _ _ _ (fold_right RegionDo _ axs) ?e2 _=_ |- _=>
      apply (Tail e2 f2 [zd;zh;zw] col K2 R) end.
    + rewrite Axes;constructor;[|constructor;[|constructor;[|constructor]]].
      * apply (tq_ready_of (wf_root syntax) _ _ _ _ _ _ _ _ (tq_kernel_d s) _ _ _ (tq_out_d s));
          [apply ConstantKeep;assumption|exact CAd|exact Ad|apply ConstantKeep;[assumption|exact (xbf_zero _ _ _ Facts)|lia]|assumption|assumption|lia|lia|destruct Small as [SmD [SmH SmW]];clear -SmD SmH SmW;lia].
      * apply (tq_ready_of (wf_root syntax) _ _ _ _ _ _ _ _ (tq_kernel_h s) _ _ _ (tq_out_h s));
          [apply ConstantKeep;assumption|exact CAh|exact Ah|apply ConstantKeep;[assumption|exact (xbf_zero _ _ _ Facts)|lia]|assumption|assumption|lia|lia|destruct Small as [SmD [SmH SmW]];clear -SmD SmH SmW;lia].
      * apply (tq_ready_of (wf_root syntax) _ _ _ _ _ _ _ _ (tq_kernel_w s) _ _ _ (tq_out_w s));
          [apply ConstantKeep;assumption|exact CAw|exact Aw|apply ConstantKeep;[assumption|exact (xbf_zero _ _ _ Facts)|lia]|assumption|assumption|lia|lia|destruct Small as [SmD [SmH SmW]];clear -SmD SmH SmW;lia].
    + discriminate.
    + rewrite LenA;reflexivity.
    + intros eA fA KA Done RunA.
      rewrite Axes in Done;inversion Done as [|? ? ? ? Dd' Rest];inversion Rest as [|? ? ? ? Dh' Rest'];
        inversion Rest' as [|? ? ? ? Dw' _];subst.
      destruct Dd' as [Cdd _];destruct Dh' as [Chh _];destruct Dw' as [Cww _].
      unfold tq_offset_template in Offs;rewrite Three in Offs.
      destruct offs as [|o0' [|o1' [|o2' [|o3' [|o4' offs']]]]];cbn [map] in Offs;try discriminate.
      injection Offs as Eo0 Eo1 Eo2 Eo3;cbn [fold_right] in RunA.
      pose proof (KA _ _ HSh) as HShA;pose proof (KA _ _ HSd) as HSdA.
      assert (KeepA:tc_keeps eA eA) by (intros ? ? X;exact X).
      assert (Md:0<=qz_column zd*Z.of_nat (tq_height s*tq_width s)) by (apply Z.mul_nonneg_nonneg;lia).
      assert (Mh:0<=qz_column zh*Z.of_nat (tq_width s)) by (apply Z.mul_nonneg_nonneg;lia).
      assert (Mp:qz_column zd*Z.of_nat (tq_height s*tq_width s)+qz_column zh*Z.of_nat (tq_width s)<=col) by (unfold col;lia).
      tq_steps.
      do 2 eexists;split;[eassumption|split;[eassumption|eassumption]].
    + lia.
    + lia.
Qed.
End Iteration.
