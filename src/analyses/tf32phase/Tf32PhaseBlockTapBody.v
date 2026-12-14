(** One iteration of the block-tap [packed_conv] fold body: the prefix, the window decomposition,
    the phased axes, the flag conjunction and the offset of the phase body (Tf32PhaseBody.v), then
    the input load, the packed weight address, the weight load, the two roundings and the selected
    FMA. A successful iteration returns
    [fma(rna(w[tb_zweight s c t]), rna(x[base + tq_zlocal j t]), acc)] for a present term and [acc]
    for an absent one ([c] is the row's output channel), and leaves memory unchanged. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeTypes RuntimeStructured
 StructuredIR FloatingBits FloatingCompute FloatingValue FloatingOps RuntimeMemory.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding LaunchContext Memref TypedMemory TypedStorage TypedMemref.
From Kcert.Spec.target Require Import Tf32Numerics.
From Kcert.Spec.machine Require Import Tf32MmaContraction Tf32ConvContraction Tf32PhaseConvContraction Tf32PhaseBlockTapContraction.
From Kcert.Analyses.correspondence Require Import SourceLoadedBits.
From Kcert.Analyses.integer Require Import SubgroupSourceExecution.
From Kcert.Analyses.software Require Import SoftwareApproxSteps.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate Tf32SourceSteps Tf32SourceFold Tf32SourceIteration.
From Kcert.Analyses.tf32conv Require Import Tf32ConvTemplate Tf32ConvIteration Tf32ConvWindow Tf32ConvBody.
From Kcert.Analyses.tf32phase Require Import Tf32PhaseTemplate Tf32PhaseFacts Tf32PhaseIteration Tf32PhaseShape Tf32PhaseWindow
 Tf32PhaseBody Tf32PhaseBlockTapTemplate Tf32PhaseBlockTapFacts.
Import ListNotations.
Open Scope Z_scope.

(** ** The packed weight address
    For [taps] taps, [kc] channel blocks, [nt] channel octets, input channel [ic], output channel [c]
    and tap [tap]: the flipped tap [u = ((tap+1)*(taps-1)) mod taps] and the word
    [((((u*kc + ic/8)*nt + c/8)*32 + (c mod 8)*4 + (ic mod 8) mod 4)*2 + (ic mod 8)/4]. *)
Definition tb_zpack (taps kc nt ic c tap:Z) : Z :=
  let u:=((tap+1)*(taps-1)) mod taps in
  (((u*kc+ic/8)*nt+c/8)*32+(c mod 8)*4+(ic mod 8) mod 4)*2+(ic mod 8)/4.

Record tb_weight_ready syntax ids (env:runtime_environment) (woff:Z) : Prop := {
  tbw_values:exists tap ic c taps kc nt,
    env (tid_tap (tbi_base ids))=Some (ScalarBinding (Bits Index tap)) /\
    env (tid_ic (tbi_base ids))=Some (ScalarBinding (Bits Index ic)) /\
    env (tid_channel (tbi_base ids))=Some (ScalarBinding (Bits Index c)) /\
    env (tid_kw (tbi_base ids))=Some (ScalarBinding (Bits Index taps)) /\
    env (tqi_last_tap (tbi_tq ids))=Some (ScalarBinding (Bits Index (taps-1))) /\
    env (wf_one syntax)=Some (ScalarBinding (Bits Index 1)) /\
    env (tbi_eight ids)=Some (ScalarBinding (Bits Index 8)) /\
    env (tbi_four ids)=Some (ScalarBinding (Bits Index 4)) /\
    env (tbi_two ids)=Some (ScalarBinding (Bits Index 2)) /\
    env (tbi_lanes ids)=Some (ScalarBinding (Bits Index 32)) /\
    env (tbi_blocks ids)=Some (ScalarBinding (Bits Index kc)) /\
    env (tbi_octets ids)=Some (ScalarBinding (Bits Index nt)) /\
    0<=tap<taps /\ taps<=4096 /\ 0<=ic<4096 /\ 0<=c<4096 /\ 0<=kc<=4096 /\ 0<=nt<=4096 /\
    woff=tb_zpack taps kc nt ic c tap}.
Lemma tb_weight_ready_keep : forall syntax ids env env' woff,
  tb_weight_ready syntax ids env woff -> tc_keeps env env' -> tb_weight_ready syntax ids env' woff.
Proof.
  intros syntax ids env env' woff [[tap [ic [c [taps [kc [nt H]]]]]]] Keep;constructor.
  exists tap,ic,c,taps,kc,nt;repeat match goal with H:_ /\ _ |- _=>destruct H end;
    repeat split;try (apply Keep;assumption);try assumption;lia.
Qed.

Section Graph.
Variable cfg:byte_memory_config.
Variable context:thread_execution_context.
Hypothesis Context:check_execution_context Index64 context=Returned tt.
Local Ltac tg_step E Run Run' H := tg_step_in Context E Run Run' H.

Theorem tb_weight_exec : forall syntax ids woff instructions rest fuel env memory types returned final,
  map tc_erase instructions=tb_weight_template syntax ids -> tb_weight_ready syntax ids env woff ->
  eval_region_in_context fuel Index64 cfg context YieldExit types (fold_right RegionDo rest instructions) env memory=
    Returned (returned,final) ->
  exists fuel' env',tc_keeps env env' /\ env' (tid_widx (tbi_base ids))=Some (ScalarBinding (Bits Index woff)) /\
  0<=woff<9223372036854775808 /\
  eval_region_in_context fuel' Index64 cfg context YieldExit types rest env' memory=Returned (returned,final).
Proof.
  intros syntax ids woff instructions rest fuel env memory types returned final Template [Values] Run.
  destruct Values as [tap [ic [c [taps [kc [nt [Htap [Hic [Hc [Htaps [Hlast [Hone [H8 [H4 [H2 [H32 [Hkc [Hnt
    [Tap [Taps [Ic [C [Kc [Nt Woff]]]]]]]]]]]]]]]]]]]]]]]].
  assert (Keep0:tc_keeps env env) by (intros ? ? X;exact X).
  unfold tb_weight_template in Template;cbv zeta in Template.
  destruct instructions as [|i0 [|i1 [|i2 [|i3 [|i4 [|i5 [|i6 [|i7 [|i8 [|i9 [|i10 [|i11 [|i12 [|i13 [|i14 [|i15 [|i16
    [|i17 [|i18 rest']]]]]]]]]]]]]]]]]]];cbn [map] in Template;try discriminate.
  injection Template as E0 E1 E2 E3 E4 E5 E6 E7 E8 E9 E10 E11 E12 E13 E14 E15 E16 E17 E18 Nil;apply map_eq_nil in Nil;subst rest'.
  cbn [fold_right] in Run.
  assert (P:0<=(tap+1)*(taps-1)<=taps*taps) by nia.
  set (u:=((tap+1)*(taps-1)) mod taps) in *.
  assert (U:0<=u<taps) by (apply Z.mod_pos_bound;lia).
  assert (B8:0<=ic/8<512) by (split;[apply Z.div_pos;lia|apply Z.div_lt_upper_bound;lia]).
  assert (O8:0<=c/8<512) by (split;[apply Z.div_pos;lia|apply Z.div_lt_upper_bound;lia]).
  assert (H8r:0<=c mod 8<8) by (apply Z.mod_pos_bound;lia).
  assert (I8r:0<=ic mod 8<8) by (apply Z.mod_pos_bound;lia).
  assert (L4:0<=(ic mod 8) mod 4<4) by (apply Z.mod_pos_bound;lia).
  assert (Hf:0<=(ic mod 8)/4<2) by (split;[apply Z.div_pos;lia|apply Z.div_lt_upper_bound;lia]).
  assert (TT:0<=taps*taps<=4096*4096) by nia.
  assert (P0:0<=u*kc<=4096*4096) by nia.
  assert (P2:0<=(u*kc+ic/8)*nt<=(4096*4096+512)*4096) by nia.
  assert (P4:0<=((u*kc+ic/8)*nt+c/8)*32<=((4096*4096+512)*4096+512)*32) by nia.
  tg_step E0 Run Run1 Hnext.
  tg_step E1 Run1 Run2 Hprod.
  tg_step E2 Run2 Run3 Hflip.
  fold u in Hflip.
  tg_step E3 Run3 Run4 Hblock.
  tg_step E4 Run4 Run5 Hoctet.
  tg_step E5 Run5 Run6 Hhi.
  tg_step E6 Run6 Run7 Hic8.
  tg_step E7 Run7 Run8 Hlo.
  tg_step E8 Run8 Run9 Hhalf.
  tg_step E9 Run9 Run10 Hp0.
  tg_step E10 Run10 Run11 Hp1.
  tg_step E11 Run11 Run12 Hp2.
  tg_step E12 Run12 Run13 Hp3.
  tg_step E13 Run13 Run14 Hp4.
  tg_step E14 Run14 Run15 Hp5.
  tg_step E15 Run15 Run16 Hp6.
  tg_step E16 Run16 Run17 Hp7.
  tg_step E17 Run17 Run18 Hp8.
  tg_step E18 Run18 Run19 Hidx.
  rewrite Woff;unfold tb_zpack;fold u.
  do 2 eexists;split;[eassumption|split;[exact Hidx|split;[lia|exact Run19]]].
Qed.

(** ** The loads, roundings and selected fused multiply-add around the packed address *)
Theorem tb_load_exec : forall syntax ids flag fuel env memory types returned final instructions
  col woff acc base xview wview row,
  map tc_erase instructions=tb_load_template syntax ids ->
  tc_word_constants (tbi_base ids) env ->
  tb_weight_ready syntax ids env woff ->
  env (nth 0 (wf_arguments syntax) 0%nat)=Some (FloatingBinding (FloatBits Binary32 acc)) -> floating_raw_valid Binary32 acc ->
  env (tid_rowv (tbi_base ids))=Some (ScalarBinding (Bits Index row)) ->
  env (tid_col (tbi_base ids))=Some (ScalarBinding (Bits Index col)) ->
  env (tid_base (tbi_base ids))=Some (ScalarBinding (Bits Index base)) ->
  env (tid_input (tbi_base ids))=Some (FloatingMemrefBinding Binary32 xview) ->
  env (tid_weight (tbi_base ids))=Some (FloatingMemrefBinding Binary32 wview) ->
  env (tq_inside_id (tbi_tq ids))=Some (ScalarBinding (Bits (Integer W1) (tg_flag flag))) ->
  0<=row -> 0<=col -> 0<=base ->
  base+(row+col)<scalar_half Index64 Index ->
  eval_region_in_context fuel Index64 cfg context YieldExit types
    (fold_right RegionDo (RegionEnd YieldExit [tid_next (tbi_base ids)]) instructions) env memory=Returned (returned,final) ->
  returned=[FloatingBinding (FloatBits Binary32 (if flag then fp32_fma_word
    (tf32_rna_word (tc_load_word cfg context memory wview woff))
    (tf32_rna_word (tc_load_word cfg context memory xview (base+(row+col)))) acc else acc))] /\ final=memory.
Proof.
  intros syntax ids flag fuel env memory types returned final instructions col woff acc base xview wview row
    Body Constants Weight Hacc Vacc Hrow Hcol Hbase Hx Hw Hflag R0 C0 B0 AddressBound Run.
  unfold tb_load_template in Body;cbv zeta in Body;remember (tb_weight_template syntax ids) as wt eqn:WT in Body.
  destruct instructions as [|i0 [|i1 [|i2 rest]]];cbn [map app] in Body;try discriminate.
  injection Body as E0 E1 E2 Rest.
  destruct (map_eq_app _ _ _ _ Rest) as [wis [rest2 [-> [Wis Rest2]]]];clear Rest;rewrite WT in Wis.
  cbn [fold_right] in Run;rewrite fold_right_app in Run.
  change (scalar_half Index64 Index) with 9223372036854775808 in *.
  (* the input address and load *)
  assert (Keep0:tc_keeps env env) by (intros ? ? X;exact X).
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
  destruct (tb_weight_exec syntax ids woff wis _ _ _ memory types returned final Wis
    (tb_weight_ready_keep _ _ _ _ _ Weight Keep0) Run3) as [f4 [e4 [K4 [Hwidx [WoffRange Run4]]]]];clear Run3.
  (* the weight load and the two roundings *)
  assert (Common:forall rest' fuel' returned' final' j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14,
    map tc_erase [j0;j1;j2;j3;j4;j5;j6;j7;j8;j9;j10;j11;j12;j13;j14]=
      [LoadInstruction (tid_w (tbi_base ids)) (tid_weight (tbi_base ids)) [tid_widx (tbi_base ids)]]++
      tc_rna_template (tbi_base ids) (tid_w (tbi_base ids)) (tid_wb (tbi_base ids)) (tid_wm (tbi_base ids)) (tid_wn (tbi_base ids))
        (tid_wa (tbi_base ids)) (tid_wk (tbi_base ids)) (tid_ws (tbi_base ids)) (tid_wr (tbi_base ids))++
      tc_rna_template (tbi_base ids) (tid_x (tbi_base ids)) (tid_xb (tbi_base ids)) (tid_xm (tbi_base ids)) (tid_xn (tbi_base ids))
        (tid_xa (tbi_base ids)) (tid_xk (tbi_base ids)) (tid_xs (tbi_base ids)) (tid_xr (tbi_base ids)) ->
    eval_region_in_context fuel' Index64 cfg context YieldExit types
      (fold_right RegionDo rest' [j0;j1;j2;j3;j4;j5;j6;j7;j8;j9;j10;j11;j12;j13;j14]) e4 memory=Returned (returned',final') ->
    exists fuel'' env'',tc_keeps e4 env'' /\
      env'' (tid_wr (tbi_base ids))=Some (FloatingBinding (FloatBits Binary32 (tf32_rna_word (tc_load_word cfg context memory wview (woff))))) /\
      env'' (tid_xr (tbi_base ids))=Some (FloatingBinding (FloatBits Binary32 (tf32_rna_word (tc_load_word cfg context memory xview (base+(row+col)))))) /\
      floating_raw_valid Binary32 (tc_load_word cfg context memory wview (woff)) /\
      floating_raw_valid Binary32 (tc_load_word cfg context memory xview (base+(row+col))) /\
      eval_region_in_context fuel'' Index64 cfg context YieldExit types rest' env'' memory=Returned (returned',final')).
  { intros rest' fuel' returned' final' j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 E Run'.
    unfold tc_rna_template in E;cbn [map app] in E.
    injection E as F0 F1 F2 F3 F4 F5 F6 F7 F8 F9 F10 F11 F12 F13 F14.
    cbn [fold_right] in Run'.
    apply tc_erase_load_inv in F0;subst j0.
    destruct (subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ Run') as [f5 [e5 [m5 [_ [I Run5]]]]];clear Run'.
    destruct (tc_load_instruction _ _ _ _ _ _ _ _ _ _ _ Context I) as [d [vs [v [Lv [Li [Ld [B ->]]]]]]];clear I.
    unfold lookup_runtime_view in Lv;rewrite (K4 _ _ Hw) in Lv;injection Lv as <-.
    cbn [lookup_scalars] in Li;rewrite Hwidx in Li;cbn [bind_execution] in Li;injection Li as <-.
    destruct (tc_floating_load_word _ _ _ _ _ _ Ld) as [-> ValidW];clear Ld.
    pose proof (tc_fresh _ _ _ _ B) as Hwv;pose proof (tc_keeps_fresh _ _ _ _ B) as K5;clear B.
    pose proof (tc_word_constants_keep _ _ _ Constants (tc_keeps_trans _ _ _ K4 K5)) as C5.
    destruct (tc_rna_steps _ _ _ Context _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F1 F2 F3 F4 F5 F6 F7 C5 Hwv ValidW Run5)
      as [f12 [e12 [K12 [Hwr Run12]]]];clear Run5.
    destruct (tc_rna_steps _ _ _ Context _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F8 F9 F10 F11 F12 F13 F14
      (tc_word_constants_keep _ _ _ C5 K12) (K12 _ _ (K5 _ _ (K4 _ _ Hxv))) ValidX Run12) as [f19 [e19 [K19 [Hxr Run19]]]];clear Run12.
    exists f19,e19;split;[exact (tc_keeps_trans _ _ _ K5 (tc_keeps_trans _ _ _ K12 K19))|].
    split;[exact (K19 _ _ Hwr)|split;[exact Hxr|split;[exact ValidW|split;[exact ValidX|exact Run19]]]]. }
  assert (Fma:forall wr xr,floating_raw_valid Binary32 (tf32_rna_word wr) -> floating_raw_valid Binary32 (tf32_rna_word xr) ->
    forall i env' fuel' returned' final' rest' result,
    tc_erase i=FloatingInstruction result (FloatFMA Binary32 NearestEven) [tid_wr (tbi_base ids);tid_xr (tbi_base ids);nth 0 (wf_arguments syntax) 0%nat] ->
    env' (tid_wr (tbi_base ids))=Some (FloatingBinding (FloatBits Binary32 (tf32_rna_word wr))) ->
    env' (tid_xr (tbi_base ids))=Some (FloatingBinding (FloatBits Binary32 (tf32_rna_word xr))) ->
    env' (nth 0 (wf_arguments syntax) 0%nat)=Some (FloatingBinding (FloatBits Binary32 acc)) ->
    eval_region_in_context fuel' Index64 cfg context YieldExit types (RegionDo i rest') env' memory=Returned (returned',final') ->
    exists fuel'' env'',tc_keeps env' env'' /\
      env'' result=Some (FloatingBinding (FloatBits Binary32 (fp32_fma_word (tf32_rna_word wr) (tf32_rna_word xr) acc))) /\
      eval_region_in_context fuel'' Index64 cfg context YieldExit types rest' env'' memory=Returned (returned',final')).
  { intros wr xr VW VX i env' fuel' returned' final' rest' result E Hwr Hxr Ha Run'.
    apply tc_erase_floating_inv in E;subst i.
    destruct (subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ Run') as [f20 [e20 [m20 [_ [I Run20]]]]];clear Run'.
    destruct (tc_floating_instruction _ _ _ _ _ _ _ _ _ _ _ Context I) as [vs [v [L [V [B ->]]]]];floating_in_reduce_in V;clear I.
    cbn [lookup_bindings] in L;rewrite Hwr,Hxr,Ha in L;cbn [bind_execution] in L;injection L as <-.
    destruct (floating_compute_fma_total Binary32 NearestEven _ _ _ VW VX Vacc) as [r Computed].
    rewrite (eval_floating_fma_bits Index64 Binary32 NearestEven _ _ _ r VW VX Vacc Computed) in V;injection V as <-.
    exists f20,e20;split;[exact (tc_keeps_fresh _ _ _ _ B)|split;[|exact Run20]].
    rewrite (tc_fresh _ _ _ _ B);unfold fp32_fma_word;rewrite Computed;reflexivity. }
  assert (Finish:forall fuel' env' v,env' (tid_next (tbi_base ids))=Some (FloatingBinding (FloatBits Binary32 v)) ->
    eval_region_in_context fuel' Index64 cfg context YieldExit types (RegionEnd YieldExit [tid_next (tbi_base ids)]) env' memory=
      Returned (returned,final) -> returned=[FloatingBinding (FloatBits Binary32 v)] /\ final=memory).
  { intros fuel' env' v Hv Run'.
    destruct fuel' as [|f21];cbn [eval_region_in_context] in Run';rewrite Context in Run';cbn [bind_execution exit_eqb] in Run';
      [discriminate|].
    cbn [lookup_bindings] in Run';rewrite Hv in Run';cbn [bind_execution] in Run'.
    unfold check_runtime_region_result,check_typed_region_result in Run';cbn [bind_execution] in Run'.
    destruct (runtime_arguments_check _ _ _);[|discriminate].
    injection Run' as <- <-;split;reflexivity. }
  pose proof (K4 _ _ Hacc) as Hacc4.
  destruct rest2 as [|j0 [|j1 [|j2 [|j3 [|j4 [|j5 [|j6 [|j7 [|j8 [|j9 [|j10 [|j11 [|j12 [|j13 [|j14 [|j15
    [|j16 rest3]]]]]]]]]]]]]]]]];unfold tc_rna_template in Rest2;cbn [map app] in Rest2;try discriminate.
  injection Rest2 as E3 E4 E5 E6 E7 E8 E9 E10 E11 E12 E13 E14 E15 E16 E17 E18 E19 Nil.
  apply map_eq_nil in Nil;subst rest3.
  cbn [fold_right] in Run4.
  destruct (Common _ _ _ _ j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14
    ltac:(unfold tc_rna_template;cbn [map app];rewrite E3,E4,E5,E6,E7,E8,E9,E10,E11,E12,E13,E14,E15,E16,E17;reflexivity) Run4)
    as [f19 [e19 [K19 [Hwr [Hxr [VW [VX Run19]]]]]]].
  destruct (Fma _ _ (tf32_rna_word_valid _ VW) (tf32_rna_word_valid _ VX) j15 e19 f19 _ _ _ _ E18 Hwr Hxr (K19 _ _ Hacc4) Run19)
    as [f20 [e20 [K20 [Hp Run20]]]].
  apply tc_erase_floating_inv in E19;subst j16.
  destruct (subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ Run20) as [f21 [e21 [m21 [_ [I Run21]]]]];clear Run20.
  destruct (tc_floating_instruction _ _ _ _ _ _ _ _ _ _ _ Context I) as [vs [v [L [V [B ->]]]]];floating_in_reduce_in V;clear I.
  cbn [lookup_bindings] in L;rewrite (K20 _ _ (K19 _ _ (K4 _ _ Hflag))),Hp,(K20 _ _ (K19 _ _ Hacc4)) in L.
  cbn [bind_execution] in L;injection L as <-.
  unfold eval_floating in V;cbn [floating_operation_check floating_operation_operands] in V.
  destruct (runtime_arguments_check _ _ _);[|discriminate].
  cbn [andb eval_floating_payload bind_execution] in V.
  destruct (runtime_binding_check _ _ _);[|discriminate].
  injection V as <-.
  assert (Hv:e21 (tid_next (tbi_base ids))=Some (FloatingBinding (FloatBits Binary32 (if flag then fp32_fma_word
    (tf32_rna_word (tc_load_word cfg context memory wview (woff)))
    (tf32_rna_word (tc_load_word cfg context memory xview (base+(row+col)))) acc else acc)))).
  { rewrite (tc_fresh _ _ _ _ B);unfold tg_flag;destruct flag;reflexivity. }
  destruct (Finish _ _ _ Hv Run21) as [Returned Same];split;[|exact Same].
  rewrite Returned;reflexivity.
Qed.
End Graph.


(** The weight word of the row's output channel [c] and term [t]. *)
Definition tb_zweight s (c t:Z) : Z :=
  let taps:=Z.of_nat (tq_taps s) in
  tb_zpack taps (Z.of_nat (tb_kc s)) (Z.of_nat (tb_nt s)) (t/taps) c (t mod taps).

Lemma tb_facts_shape : forall syntax ids s,tb_source_facts syntax ids s -> tq_shape_facts s.
Proof. intros syntax ids s Facts;exact (tq_shape_validb_facts _ (tbts_phase _ (tbt_shape_validb_facts _ (tbf_shape _ _ _ Facts)))). Qed.

(** The packed address is ready once the prefix bound [ic] and [tap]. *)
Lemma tb_weight_ready_of : forall syntax ids s env t c,
  tb_source_facts syntax ids s ->
  (forall id v,tc_constant_is (wf_root syntax) id Index v=true -> 0<=v<9223372036854775808 -> env id=Some (ScalarBinding (Bits Index v))) ->
  env (tid_ic (tbi_base ids))=Some (ScalarBinding (Bits Index (t/Z.of_nat (tq_taps s)))) ->
  env (tid_tap (tbi_base ids))=Some (ScalarBinding (Bits Index (t mod Z.of_nat (tq_taps s)))) ->
  env (tid_channel (tbi_base ids))=Some (ScalarBinding (Bits Index c)) ->
  env (tid_kw (tbi_base ids))=Some (ScalarBinding (Bits Index (Z.of_nat (tq_taps s)))) ->
  0<=t<Z.of_nat (tq_terms s) -> 0<=c<Z.of_nat (tq_out_channels s) ->
  tb_weight_ready syntax ids env (tb_zweight s c t).
Proof.
  intros syntax ids s env t c Facts Constant Hic Htap Hc Htaps T C.
  pose proof (tb_facts_shape _ _ _ Facts) as Shape.
  pose proof (tq_taps_positive s Shape) as T0;pose proof (tqs_oc _ Shape) as Oc;pose proof (tqs_terms _ Shape) as Tm;
    pose proof (tqs_ic _ Shape) as Ic.
  assert (TapsT:(tq_taps s<=tq_terms s)%nat) by (unfold tq_terms;nia).
  assert (IcT:(tq_in_channels s<=tq_terms s)%nat) by (unfold tq_terms;nia).
  assert (Kc:(tb_kc s<=tq_in_channels s)%nat) by (unfold tb_kc;apply Nat.Div0.div_le_upper_bound;lia).
  assert (Nt:(tb_nt s<=tq_out_channels s)%nat) by (unfold tb_nt;apply Nat.Div0.div_le_upper_bound;lia).
  assert (Q:0<=t/Z.of_nat (tq_taps s)<Z.of_nat (tq_in_channels s)).
  { split;[apply Z.div_pos;lia|apply Z.div_lt_upper_bound;[lia|unfold tq_terms in T;rewrite Nat2Z.inj_mul in T;lia]]. }
  constructor.
  exists (t mod Z.of_nat (tq_taps s)),(t/Z.of_nat (tq_taps s)),c,(Z.of_nat (tq_taps s)),(Z.of_nat (tb_kc s)),(Z.of_nat (tb_nt s)).
  split;[exact Htap|];split;[exact Hic|];split;[exact Hc|];split;[exact Htaps|].
  split;[replace (Z.of_nat (tq_taps s)-1) with (Z.of_nat (tq_taps s-1)) by lia;apply Constant;[exact (tbf_last_tap _ _ _ Facts)|lia]|].
  split;[apply Constant;[exact (tbf_one _ _ _ Facts)|lia]|].
  split;[apply Constant;[exact (tbf_eight _ _ _ Facts)|lia]|].
  split;[apply Constant;[exact (tbf_four _ _ _ Facts)|lia]|].
  split;[apply Constant;[exact (tbf_two _ _ _ Facts)|lia]|].
  split;[apply Constant;[exact (tbf_lanes _ _ _ Facts)|lia]|].
  split;[apply Constant;[exact (tbf_blocks _ _ _ Facts)|lia]|].
  split;[apply Constant;[exact (tbf_octets _ _ _ Facts)|lia]|].
  split;[split;[apply Z.mod_pos_bound;lia|apply Z.mod_pos_bound;lia]|].
  repeat split;try lia.
Qed.

(** ** One iteration of the fold body *)
Section Iteration.
Variable cfg:byte_memory_config.
Variable context:thread_execution_context.
Hypothesis Context:check_execution_context Index64 context=Returned tt.
Local Ltac tq_steps := tg_steps_in Context.

Theorem tb_iteration : forall syntax pk s fuel env memory types returned final t acc base c j xview wview,
  tb_source_facts syntax pk s -> tq_axes_small s ->
  (forall id v,tc_constant_is (wf_root syntax) id Index v=true -> 0<=v<9223372036854775808 -> env id=Some (ScalarBinding (Bits Index v))) ->
  tc_word_constants (tbi_base pk) env ->
  env (wf_induction syntax)=Some (ScalarBinding (Bits Index t)) ->
  env (nth 0 (wf_arguments syntax) 0%nat)=Some (FloatingBinding (FloatBits Binary32 acc)) -> floating_raw_valid Binary32 acc ->
  env (tid_base (tbi_base pk))=Some (ScalarBinding (Bits Index base)) ->
  env (tid_channel (tbi_base pk))=Some (ScalarBinding (Bits Index c)) ->
  env (wf_column syntax)=Some (ScalarBinding (Bits Index j)) ->
  env (tid_input (tbi_base pk))=Some (FloatingMemrefBinding Binary32 xview) ->
  env (tid_weight (tbi_base pk))=Some (FloatingMemrefBinding Binary32 wview) ->
  0<=t<Z.of_nat (tq_terms s) -> 0<=j<Z.of_nat (tq_out_plane s) -> 0<=base -> 0<=c<Z.of_nat (tq_out_channels s) ->
  base+Z.of_nat (tq_in_channels s*tq_plane s)<9223372036854775808 ->
  4*Z.of_nat (tq_plane s)<9223372036854775808 -> Z.of_nat (tq_out_plane s)<9223372036854775808 ->
  eval_region_in_context fuel Index64 cfg context YieldExit types (wf_fold_region syntax) env memory=Returned (returned,final) ->
  returned=[FloatingBinding (FloatBits Binary32 (if tq_zinside syntax (tbi_tq pk) s j t then fp32_fma_word
    (tf32_rna_word (tc_load_word cfg context memory wview (tb_zweight s c t)))
    (tf32_rna_word (tc_load_word cfg context memory xview (base+tq_zlocal syntax (tbi_tq pk) s j t))) acc else acc))] /\ final=memory.
Proof.
  intros syntax pk s fuel env memory types returned final t acc base c j xview wview Facts Small Constant Words Ht Hacc Vacc
    Hbase Hc Hj Hx Hw T J B0 C0' BaseBound PlaneBound OutBound Run.
  set (ids:=tbi_tq pk) in *.
  pose proof (tb_facts_shape _ _ _ Facts) as Shape.
  pose proof (tq_taps_positive s Shape) as T0.
  destruct (tqs_d _ Shape) as [Exd Kd0 Sd0 Dd0 Od0];destruct (tqs_h _ Shape) as [Exh Kh0 Sh0 Dh0 Oh0];
    destruct (tqs_w _ Shape) as [Exw Kw0 Sw0 Dw0 Ow0].
  pose proof (tq_plane_positive s Shape) as P0;pose proof (tqs_terms _ Shape) as Tmax;pose proof (tqs_ic _ Shape) as Ic0.
  pose proof (tqs_d _ Shape) as Ad;pose proof (tqs_h _ Shape) as Ah;pose proof (tqs_w _ Shape) as Aw.
  assert (TapsT:(tq_taps s<=tq_terms s)%nat) by (unfold tq_terms;nia).
  assert (HWle:(tq_height s*tq_width s<=tq_plane s)%nat) by (unfold tq_plane;nia).
  assert (Wle:(tq_width s<=tq_height s*tq_width s)%nat) by nia.
  assert (Dle:(tq_depth s<=tq_plane s)%nat) by (unfold tq_plane;nia).
  assert (Htaps:env (tid_kw (tqi_base ids))=Some (ScalarBinding (Bits Index (Z.of_nat (tq_taps s))))).
  { apply Constant;[exact (tbf_taps _ _ _ Facts)|lia]. }
  assert (Hplane:env (tid_len (tqi_base ids))=Some (ScalarBinding (Bits Index (Z.of_nat (tq_plane s))))).
  { apply Constant;[exact (tbf_plane _ _ _ Facts)|lia]. }
  assert (Hzero:env (wf_zero syntax)=Some (ScalarBinding (Bits Index 0))) by (apply Constant;[exact (tbf_zero _ _ _ Facts)|lia]).
  unfold wf_fold_region in Run;rewrite (tbf_yields _ _ _ Facts) in Run.
  pose proof (tbf_body _ _ _ Facts) as Body;unfold tb_body_template,tq_window_template in Body;change (tbi_tq pk) with ids in Body.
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
      (tf32_rna_word (tc_load_word cfg context memory wview (tb_zweight s c t)))
      (tf32_rna_word (tc_load_word cfg context memory xview (base+(t/taps*plane+col)))) acc else acc))] /\ final=memory).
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
    pose proof (tb_weight_ready_of syntax pk s e5 t c Facts (fun id v C V=>K _ _ (ConstantK id v C V))
      (K _ _ Hic) (K _ _ Htap) (K _ _ Hc) (K _ _ Htaps) T C0') as Weight.
    cbn [flat_map app].
    refine (tb_load_exec cfg context Context syntax pk
      (fold_left andb (flat_map (fun z=>[qz_inside z;qz_aligned z]) zs') (qz_inside z0 && qz_aligned z0))
      f5 e5 memory types returned final loads col (tb_zweight s c t) acc base xview wview (t/taps*plane) Loads
      (tc_word_constants_keep _ _ _ Words K) Weight (K _ _ Hacc) Vacc (K _ _ Hrow) Hcol (K _ _ Hbase)
      (K _ _ Hx) (K _ _ Hw) _ ltac:(lia) C0 B0 CB Run5).
    apply K5.
    unfold tq_inside_id;change (tbi_tq pk) with ids.
    destruct (tqi_ands ids) as [|an ans] eqn:AndsIs;[cbn in LenFlags;discriminate|].
    rewrite (tq_last_default ans an 0%nat (tqa_inside a0)).
    cbn [fold_left] in Flag;exact Flag. }
  assert (ConstantKeep:forall e2,tc_keeps e1 e2 -> forall id v,tc_constant_is (wf_root syntax) id Index v=true ->
    0<=v<9223372036854775808 -> e2 id=Some (ScalarBinding (Bits Index v))) by (intros e2 K2 id v C V;apply K2,ConstantK;assumption).
  assert (Hzero1:e1 (wf_zero syntax)=Some (ScalarBinding (Bits Index 0))) by (apply ConstantK;[exact (tbf_zero _ _ _ Facts)|lia]).
  pose proof (tbf_dims _ _ _ Facts) as DimsF;change (tbi_tq pk) with ids in DimsF.
  destruct DimsF as [One|[Two|Three]].
  2:{
    destruct (tq_window_flat2 _ _ _ Two (tbf_window _ _ _ Facts)) as (LenA&CKw&COw&CSh&D1&KD1&SD1&DD1&PD0&OD1&CAh&CAw).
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
          [apply ConstantKeep;assumption|exact CAh|exact Ah|apply ConstantKeep;[assumption|exact (tbf_zero _ _ _ Facts)|lia]|assumption|assumption|lia|lia|destruct Small as [SmD [SmH SmW]];clear -SmD SmH SmW;lia].
      * apply (tq_ready_of (wf_root syntax) _ _ _ _ _ _ _ _ (tq_kernel_w s) _ _ _ (tq_out_w s));
          [apply ConstantKeep;assumption|exact CAw|exact Aw|apply ConstantKeep;[assumption|exact (tbf_zero _ _ _ Facts)|lia]|assumption|assumption|lia|lia|destruct Small as [SmD [SmH SmW]];clear -SmD SmH SmW;lia].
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
    destruct (tq_window_flat1 _ _ _ One (tbf_window _ _ _ Facts)) as (LenA&D1&KD1&SD1&DD1&PD0&OD1&H1&KH1&SH1&DH1&PH0&OH1&CAw&ColW).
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
    destruct (tq_window_flat3 _ _ _ Three (tbf_window _ _ _ Facts)) as (LenA&CKw&CKh&COw&COh&CSh&CSd&CAd&CAh&CAw).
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
          [apply ConstantKeep;assumption|exact CAd|exact Ad|apply ConstantKeep;[assumption|exact (tbf_zero _ _ _ Facts)|lia]|assumption|assumption|lia|lia|destruct Small as [SmD [SmH SmW]];clear -SmD SmH SmW;lia].
      * apply (tq_ready_of (wf_root syntax) _ _ _ _ _ _ _ _ (tq_kernel_h s) _ _ _ (tq_out_h s));
          [apply ConstantKeep;assumption|exact CAh|exact Ah|apply ConstantKeep;[assumption|exact (tbf_zero _ _ _ Facts)|lia]|assumption|assumption|lia|lia|destruct Small as [SmD [SmH SmW]];clear -SmD SmH SmW;lia].
      * apply (tq_ready_of (wf_root syntax) _ _ _ _ _ _ _ _ (tq_kernel_w s) _ _ _ (tq_out_w s));
          [apply ConstantKeep;assumption|exact CAw|exact Aw|apply ConstantKeep;[assumption|exact (tbf_zero _ _ _ Facts)|lia]|assumption|assumption|lia|lia|destruct Small as [SmD [SmH SmW]];clear -SmD SmH SmW;lia].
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
