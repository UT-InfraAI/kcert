(** One iteration of the TF32 convolution fold body: the prefix, the window decomposition, the
    axes, the inside flag and the offset, then the loads and the (selected) FMA. A successful
    iteration returns [fma(rna(w[wbase + tg_zweight t]), rna(x[base + tg_zlocal j t]), acc)] for an inside
    term and [acc] for an outside one, and leaves memory unchanged. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeTypes RuntimeStructured
 StructuredIR FloatingBits FloatingCompute FloatingValue FloatingOps RuntimeMemory.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding LaunchContext Memref.
From Kcert.Spec.target Require Import Tf32Numerics.
From Kcert.Spec.machine Require Import Tf32MmaContraction Tf32ConvContraction.
From Kcert.Analyses.integer Require Import SubgroupSourceExecution.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate Tf32SourceSteps Tf32SourceFold Tf32SourceIteration.
From Kcert.Analyses.tf32conv Require Import Tf32ConvTemplate Tf32ConvFacts Tf32ConvIteration Tf32ConvShape Tf32ConvWindow.
Import ListNotations.
Open Scope Z_scope.

(** ** The inside flags of the padded axes *)
Definition tg_flag_values (axes:list (tg_axis_ids*nat*nat)) (zs:list tg_zaxis) : list bool :=
  map (fun p=>tz_inside (fst (fst (fst p))) (snd p)) (filter (fun p=>tax_padded (fst (fst (fst p)))) (combine axes zs)).
Definition tg_all_inside (axes:list (tg_axis_ids*nat*nat)) (zs:list tg_zaxis) :=
  forallb (fun p=>tz_inside (fst (fst (fst p))) (snd p)) (combine axes zs).
Lemma tg_flags_ready : forall env axes zs,Forall2 (fun '(a,_,_) z=>tg_axis_done env a z) axes zs ->
  Forall2 (fun id b=>env id=Some (ScalarBinding (Bits (Integer W1) (tg_flag b))))
    (map (fun '(a,_,_)=>tax_inside a) (filter (fun '(a,_,_)=>tax_padded a) axes)) (tg_flag_values axes zs).
Proof.
  intros env axes zs Done;induction Done as [|[[a o] k] z axes zs Here Later IH];[constructor|].
  unfold tg_flag_values in *;cbn [combine filter map fst snd].
  destruct (tax_padded a) eqn:Padded;cbn [map];[|exact IH].
  constructor;[|exact IH].
  destruct Here as [_ Inside];exact (Inside Padded).
Qed.
Lemma tg_flag_values_all : forall axes zs,List.length axes=List.length zs ->
  forallb (fun b=>b) (tg_flag_values axes zs)=tg_all_inside axes zs.
Proof.
  induction axes as [|[[a o] k] axes IH];intros [|z zs] Length;cbn in Length;try discriminate;[reflexivity|].
  unfold tg_flag_values,tg_all_inside in *;cbn [combine filter map fst snd forallb].
  destruct (tax_padded a) eqn:Padded;cbn [map forallb];rewrite IH by lia;[reflexivity|].
  unfold tz_inside;rewrite Padded;reflexivity.
Qed.
Lemma tg_unpadded_all_inside : forall axes zs,
  filter (fun '(a,_,_)=>tax_padded a) axes=[] -> tg_all_inside axes zs=true.
Proof.
  induction axes as [|[[a o] k] axes IH];intros [|z zs] None;try reflexivity.
  cbn [filter] in None;destruct (tax_padded a) eqn:Padded;[discriminate|].
  unfold tg_all_inside in *;cbn [combine forallb fst snd];unfold tz_inside;rewrite Padded;cbn;apply IH,None.
Qed.

(** ** The weight offset of term [t]: [t], or with the flipped layout
    [ic*(OC*TAPS) + ((tap+1)*(TAPS-1)) mod TAPS] for [ic = t / TAPS] and [tap = t mod TAPS]. *)
Definition tg_zweight s (t:Z) : Z :=
  let taps:=Z.of_nat (tg_taps s) in
  if tg_weight_flipped s then t/taps*Z.of_nat (tg_out_channels s*tg_taps s)+((t mod taps+1)*(taps-1)) mod taps else t.
(** [(tap+1)*(TAPS-1) = tap*TAPS + (TAPS-1-tap)]: the source's reversed tap. *)
Lemma tg_flip_mod : forall taps r,0<=r<taps -> ((r+1)*(taps-1)) mod taps=taps-1-r.
Proof. intros taps r R;symmetry;apply Z.mod_unique with (q:=r);[lia|ring]. Qed.
Lemma tg_zweight_range : forall s t,(0<tg_out_channels s)%nat -> (0<tg_taps s)%nat -> 0<=t<Z.of_nat (tg_terms s) ->
  0<=tg_zweight s t<Z.of_nat (tg_out_channels s*tg_terms s).
Proof.
  intros s t O T R;unfold tg_zweight;cbv zeta.
  unfold tg_terms in *;rewrite !Nat2Z.inj_mul in *.
  set (taps:=Z.of_nat (tg_taps s)) in *;set (oc:=Z.of_nat (tg_out_channels s)) in *;set (ic:=Z.of_nat (tg_in_channels s)) in *.
  assert (OT:taps<=oc*taps) by nia.
  destruct (tg_weight_flipped s);[|nia].
  assert (Q:0<=t/taps<ic) by (split;[apply Z.div_pos;lia|apply Z.div_lt_upper_bound;lia]).
  assert (M:0<=t mod taps<taps) by (apply Z.mod_pos_bound;lia).
  rewrite tg_flip_mod by lia.
  assert (QB:t/taps*(oc*taps)<=(ic-1)*(oc*taps)) by (apply Z.mul_le_mono_nonneg_r;lia).
  assert (Q0:0<=t/taps*(oc*taps)) by (apply Z.mul_nonneg_nonneg;lia).
  lia.
Qed.

(** The weight address is ready once the prefix bound [ic] and [tap]. *)
Lemma tg_weight_ready_of : forall syntax ids s env t wbase,
  tg_source_facts syntax ids s ->
  (forall id v,tc_constant_is (wf_root syntax) id Index v=true -> 0<=v<9223372036854775808 -> env id=Some (ScalarBinding (Bits Index v))) ->
  env (wf_induction syntax)=Some (ScalarBinding (Bits Index t)) ->
  env (tid_wbase (tgi_base ids))=Some (ScalarBinding (Bits Index wbase)) ->
  env (tid_ic (tgi_base ids))=Some (ScalarBinding (Bits Index (t/Z.of_nat (tg_taps s)))) ->
  env (tid_tap (tgi_base ids))=Some (ScalarBinding (Bits Index (t mod Z.of_nat (tg_taps s)))) ->
  env (tid_kw (tgi_base ids))=Some (ScalarBinding (Bits Index (Z.of_nat (tg_taps s)))) ->
  0<=t<Z.of_nat (tg_terms s) -> 0<=wbase -> wbase+Z.of_nat (tg_out_channels s*tg_terms s)<9223372036854775808 ->
  tg_weight_ready syntax ids env t wbase (tg_zweight s t).
Proof.
  intros syntax ids s env t wbase Facts Constant Ht Hw Hic Htap Htaps T W0 WB.
  pose proof (tg_shape_validb_facts _ (tgf_shape _ _ _ Facts)) as Shape.
  pose proof (tg_taps_positive s Shape) as T0;pose proof (tgs_oc _ Shape) as Oc;unfold tg_channel_limit in Oc;pose proof (tgs_terms _ Shape) as Tm;unfold tg_term_limit in Tm.
  assert (TapsT:(tg_taps s<=tg_terms s)%nat) by (unfold tg_terms;pose proof (tgs_ic _ Shape);nia).
  pose proof (tg_zweight_range s t ltac:(lia) T0 T) as ZR.
  constructor;[exact Ht|exact Hw|lia|].
  unfold tg_zweight;cbv zeta;rewrite <-(tgf_flipped _ _ _ Facts).
  destruct (tgi_flipped ids) eqn:Flipped;[|reflexivity].
  destruct (tgf_layout _ _ _ Facts Flipped) as [CW CL].
  assert (OT:(tg_out_channels s*tg_taps s<=4096*(9*2048))%nat) by (apply Nat.mul_le_mono;lia).
  assert (TT:Z.of_nat (tg_taps s)*Z.of_nat (tg_taps s)<=18432*18432) by (apply Z.mul_le_mono_nonneg;lia).
  exists (t/Z.of_nat (tg_taps s)),(t mod Z.of_nat (tg_taps s)),(Z.of_nat (tg_taps s)),(Z.of_nat (tg_out_channels s*tg_taps s)).
  split;[exact Hic|];split;[exact Htap|];split;[exact Htaps|].
  split;[apply Constant;[exact CW|lia]|].
  split;[replace (Z.of_nat (tg_taps s)-1) with (Z.of_nat (tg_taps s-1)) by lia;apply Constant;[exact CL|lia]|].
  split;[apply Constant;[exact (tgf_one _ _ _ Facts)|lia]|].
  split;[apply Z.div_pos;lia|].
  split;[apply Z.mod_pos_bound;lia|].
  split;[lia|split;[lia|reflexivity]].
Qed.

(** ** One iteration of the fold body *)
Section Iteration.
Variable cfg:byte_memory_config.
Variable context:thread_execution_context.
Hypothesis Context:check_execution_context Index64 context=Returned tt.
Local Ltac tg_steps := tg_steps_in Context.

Theorem tg_iteration : forall syntax ids s fuel env memory types returned final t acc base wbase j xview wview,
  tg_source_facts syntax ids s ->
  (forall id v,tc_constant_is (wf_root syntax) id Index v=true -> 0<=v<9223372036854775808 -> env id=Some (ScalarBinding (Bits Index v))) ->
  tc_word_constants (tgi_base ids) env ->
  env (wf_induction syntax)=Some (ScalarBinding (Bits Index t)) ->
  env (nth 0 (wf_arguments syntax) 0%nat)=Some (FloatingBinding (FloatBits Binary32 acc)) -> floating_raw_valid Binary32 acc ->
  env (tid_base (tgi_base ids))=Some (ScalarBinding (Bits Index base)) ->
  env (tid_wbase (tgi_base ids))=Some (ScalarBinding (Bits Index wbase)) ->
  env (wf_column syntax)=Some (ScalarBinding (Bits Index j)) ->
  env (tid_input (tgi_base ids))=Some (FloatingMemrefBinding Binary32 xview) ->
  env (tid_weight (tgi_base ids))=Some (FloatingMemrefBinding Binary32 wview) ->
  0<=t<Z.of_nat (tg_terms s) -> 0<=j<Z.of_nat (tg_out_plane s) -> 0<=base -> 0<=wbase ->
  base+Z.of_nat (tg_in_channels s*tg_plane s)<9223372036854775808 ->
  wbase+Z.of_nat (tg_out_channels s*tg_terms s)<9223372036854775808 ->
  4*Z.of_nat (tg_plane s)<9223372036854775808 -> Z.of_nat (tg_out_plane s)<9223372036854775808 ->
  eval_region_in_context fuel Index64 cfg context YieldExit types (wf_fold_region syntax) env memory=Returned (returned,final) ->
  returned=[FloatingBinding (FloatBits Binary32 (if tg_zinside ids s j t then fp32_fma_word
    (tf32_rna_word (tc_load_word cfg context memory wview (wbase+tg_zweight s t)))
    (tf32_rna_word (tc_load_word cfg context memory xview (base+tg_zlocal ids s j t))) acc else acc))] /\ final=memory.
Proof.
  intros syntax ids s fuel env memory types returned final t acc base wbase j xview wview Facts Constant Words Ht Hacc Vacc
    Hbase Hwbase Hj Hx Hw T J B0 W0 BaseBound WeightBound PlaneBound OutBound Run.
  pose proof (tg_shape_validb_facts _ (tgf_shape _ _ _ Facts)) as Shape.
  pose proof (tg_taps_positive s Shape) as T0;destruct (tg_out_positive s Shape) as [D0 [H0 W0']].
  destruct (tg_kernels_positive s Shape) as [Kd0 [Kh0 Kw0]];destruct (tg_extents_positive s Shape) as [Ed [Eh Ew]].
  pose proof (tg_plane_positive s Shape) as P0;pose proof (tgs_terms _ Shape) as Tmax;unfold tg_term_limit in Tmax;pose proof (tgs_ic _ Shape) as Ic0.
  pose proof (tgs_d _ Shape) as Ad;pose proof (tgs_h _ Shape) as Ah;pose proof (tgs_w _ Shape) as Aw.
  assert (TapsT:(tg_taps s<=tg_terms s)%nat) by (unfold tg_terms;nia).
  assert (Plane3:(tg_depth s*tg_height s*tg_width s=tg_plane s)%nat) by reflexivity.
  assert (HWle:(tg_height s*tg_width s<=tg_plane s)%nat) by (unfold tg_plane;nia).
  assert (Wle:(tg_width s<=tg_height s*tg_width s)%nat) by nia.
  assert (Hle:(tg_height s<=tg_height s*tg_width s)%nat) by nia.
  assert (Dle:(tg_depth s<=tg_plane s)%nat) by (unfold tg_plane;nia).
  assert (Htaps:env (tid_kw (tgi_base ids))=Some (ScalarBinding (Bits Index (Z.of_nat (tg_taps s))))).
  { apply Constant;[exact (tgf_taps _ _ _ Facts)|lia]. }
  assert (Hplane:env (tid_len (tgi_base ids))=Some (ScalarBinding (Bits Index (Z.of_nat (tg_plane s))))).
  { apply Constant;[exact (tgf_plane _ _ _ Facts)|lia]. }
  unfold wf_fold_region in Run;rewrite (tgf_yields _ _ _ Facts) in Run.
  pose proof (tgf_body _ _ _ Facts) as Body;unfold tg_body_template,tg_window_template in Body.
  destruct (map_eq_app _ _ _ _ Body) as [pre [rest1 [Eb [Pre Rest1]]]].
  destruct (map_eq_app _ _ _ _ Rest1) as [window [loads [E1 [Window Loads]]]].
  rewrite Eb,E1,!fold_right_app in Run.
  (* the prefix: ic, tap, row *)
  set (taps:=Z.of_nat (tg_taps s)) in *;set (plane:=Z.of_nat (tg_plane s)) in *.
  assert (TapsZ:taps=Z.of_nat (tg_taps s)) by reflexivity;assert (PlaneZ:plane=Z.of_nat (tg_plane s)) by reflexivity.
  assert (Q:0<=t/taps<=t) by (split;[apply Z.div_pos;lia|apply Z.div_le_upper_bound;nia]).
  assert (Qic:t/taps+1<=Z.of_nat (tg_in_channels s)).
  { assert (t/taps<Z.of_nat (tg_in_channels s));[apply Z.div_lt_upper_bound;[lia|unfold tg_terms in T;rewrite Nat2Z.inj_mul in T;unfold taps;lia]|lia]. }
  assert (Mt:0<=t mod taps<taps) by (apply Z.mod_pos_bound;lia).
  assert (Row:0<=t/taps*plane<=Z.of_nat (tg_in_channels s*tg_plane s)-plane) by (rewrite Nat2Z.inj_mul;split;nia).
  unfold tg_prefix_template in Pre.
  destruct pre as [|p0 [|p1 [|p2 [|p3 pre']]]];cbn [map] in Pre;try discriminate.
  injection Pre as Ep0 Ep1 Ep2;cbn [fold_right] in Run.
  assert (Keep0:tc_keeps env env) by (intros ? ? X;exact X).
  tg_steps.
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
  (* After the decomposition: the axes, the inside flags, the offset and the loads. *)
  assert (Tail:forall e2 f2 zs col,tc_keeps e1 e2 ->
    eval_region_in_context f2 Index64 cfg context YieldExit types
      (fold_right RegionDo (fold_right RegionDo (fold_right RegionDo
        (fold_right RegionDo (RegionEnd YieldExit [tid_next (tgi_base ids)]) loads) offs) ands) axs) e2 memory=Returned (returned,final) ->
    Forall2 (fun '(a,o,k) z=>tg_axis_ready e2 a o k z) (tg_axes syntax ids) zs ->
    (List.length (tg_axes syntax ids)<=3)%nat ->
    (forall e3 f3,tc_keeps e2 e3 -> Forall2 (fun '(a,_,_) z=>tg_axis_done e3 a z) (tg_axes syntax ids) zs ->
      eval_region_in_context f3 Index64 cfg context YieldExit types
        (fold_right RegionDo (fold_right RegionDo (RegionEnd YieldExit [tid_next (tgi_base ids)]) loads) offs) e3 memory=
        Returned (returned,final) ->
      exists f4 e4,tc_keeps e3 e4 /\ e4 (tid_col (tgi_base ids))=Some (ScalarBinding (Bits Index col)) /\
        eval_region_in_context f4 Index64 cfg context YieldExit types
          (fold_right RegionDo (RegionEnd YieldExit [tid_next (tgi_base ids)]) loads) e4 memory=Returned (returned,final)) ->
    0<=col -> base+(t/taps*plane+col)<9223372036854775808 ->
    returned=[FloatingBinding (FloatBits Binary32 (if tg_all_inside (tg_axes syntax ids) zs then fp32_fma_word
      (tf32_rna_word (tc_load_word cfg context memory wview (wbase+tg_zweight s t)))
      (tf32_rna_word (tc_load_word cfg context memory xview (base+(t/taps*plane+col)))) acc else acc))] /\ final=memory).
  { intros e2 f2 zs col K2 Run2 Ready Few Offsets C0 CB.
    destruct (tg_axes_exec cfg context Context _ zs axs _ f2 e2 memory types returned final Axs Ready Run2) as [f3 [e3 [K3 [Done Run3]]]].
    pose proof (Forall2_length Ready) as Length.
    assert (FlagsLen:(List.length (tg_inside_flags syntax ids)<=3)%nat).
    { unfold tg_inside_flags;rewrite length_map;pose proof (filter_length_le (fun '(a,_,_)=>tax_padded a) (tg_axes syntax ids));lia. }
    destruct (tg_and_exec cfg context Context (tg_inside_flags syntax ids) (tg_flag_values (tg_axes syntax ids) zs)
      (tgi_and1 ids) (tgi_and2 ids) ands _ f3 e3 memory types returned final Ands FlagsLen
      (tg_flags_ready _ _ _ Done) Run3) as [f4 [e4 [K4 [Flag Run4]]]].
    destruct (Offsets e4 f4 (tc_keeps_trans _ _ _ K3 K4)
      ltac:(eapply Forall2_impl;[|exact Done];intros [[a9 o9] k9] z9 D9;exact (tg_axis_done_keep _ _ _ _ D9 K4)) Run4)
      as [f5 [e5 [K5 [Hcol Run5]]]].
    pose proof (tc_keeps_trans _ _ _ K2 (tc_keeps_trans _ _ _ K3 (tc_keeps_trans _ _ _ K4 K5))) as K.
    pose proof (tg_weight_ready_of syntax ids s e5 t wbase Facts (fun id v C V=>K _ _ (ConstantK id v C V))
      (K _ _ Ht) (K _ _ Hwbase) (K _ _ Hic) (K _ _ Htap) (K _ _ Htaps) T W0 WeightBound) as Weight.
    rewrite <-(tg_flag_values_all _ _ Length).
    destruct (tg_paddedb syntax ids) eqn:Padded.
    - refine (tg_load_exec cfg context Context syntax ids true (forallb (fun b=>b) (tg_flag_values (tg_axes syntax ids) zs)) _
        f5 e5 memory types returned final loads col t (tg_zweight s t) acc base wbase xview wview (t/taps*plane) Loads Padded
        (tc_word_constants_keep _ _ _ Words K) Weight (K _ _ Hacc) Vacc (K _ _ Hrow) Hcol (K _ _ Hbase)
        (K _ _ Hx) (K _ _ Hw) _ eq_refl ltac:(lia) C0 B0 CB Run5).
      intros _;apply K5;unfold tg_inside_id;apply Flag.
      unfold tg_paddedb in Padded;destruct (tg_inside_flags syntax ids);[discriminate|intros X;discriminate X].
    - assert (None:filter (fun '(a,_,_)=>tax_padded a) (tg_axes syntax ids)=[]).
      { unfold tg_paddedb,tg_inside_flags in Padded;destruct (filter _ _);[reflexivity|discriminate]. }
      rewrite (tg_flag_values_all _ _ Length),(tg_unpadded_all_inside _ _ None).
      refine (tg_load_exec cfg context Context syntax ids false true true
        f5 e5 memory types returned final loads col t (tg_zweight s t) acc base wbase xview wview (t/taps*plane) Loads Padded
        (tc_word_constants_keep _ _ _ Words K) Weight (K _ _ Hacc) Vacc (K _ _ Hrow) Hcol (K _ _ Hbase)
        (K _ _ Hx) (K _ _ Hw) (fun X=>ltac:(discriminate X)) eq_refl ltac:(lia) C0 B0 CB Run5). }
  assert (ConstantKeep:forall e2,tc_keeps e1 e2 -> forall id v,tc_constant_is (wf_root syntax) id Index v=true ->
    0<=v<9223372036854775808 -> e2 id=Some (ScalarBinding (Bits Index v))) by (intros e2 K2 id v C V;apply K2,ConstantK;assumption).
  assert (Wle':(tg_width s<=tg_plane s)%nat) by lia.
  pose proof (tg_axis_out_le _ _ _ _ _ Aw) as OWle;pose proof (tg_axis_out_le _ _ _ _ _ Ah) as OHle.
  pose proof (tg_axis_out_le _ _ _ _ _ Ad) as ODle.
  fold (tg_out_w s) in OWle;fold (tg_out_h s) in OHle;fold (tg_out_d s) in ODle.
  pose proof (tgx_pad _ _ _ _ _ Aw) as PWlt;pose proof (tgx_pad _ _ _ _ _ Ah) as PHlt;pose proof (tgx_pad _ _ _ _ _ Ad) as PDlt.
  destruct (tgf_dims _ _ _ Facts) as [One|[Two|Three]].
  2:{
    destruct (tg_window_flat2 _ _ _ Two (tgf_window _ _ _ Facts)) as [CKw [COw [CSh [D1 [KD1 [Sd [Dd [Pd0 [CAh CAw]]]]]]]]].
    assert (Od:tg_out_d s=1%nat) by (unfold tg_out_d,tg_axis_out;rewrite D1,KD1,Sd,Dd,Pd0;reflexivity).
    assert (TapsHW:tg_taps s=(tg_kernel_h s*tg_kernel_w s)%nat) by (unfold tg_taps;rewrite KD1;lia).
    assert (PlaneHW:tg_plane s=(tg_height s*tg_width s)%nat) by (unfold tg_plane;rewrite D1;lia).
    assert (HKW:e1 (tgi_kernel_w ids)=Some (ScalarBinding (Bits Index (Z.of_nat (tg_kernel_w s))))) by (apply ConstantK;[exact CKw|pose proof (tg_le_mul (tg_kernel_w s) (tg_kernel_h s) Kh0);lia]).
    assert (HOW:e1 (tgi_out_w ids)=Some (ScalarBinding (Bits Index (Z.of_nat (tg_out_w s))))) by (apply ConstantK;[exact COw|lia]).
    assert (HSh:e1 (tgi_stride_h ids)=Some (ScalarBinding (Bits Index (Z.of_nat (tg_width s))))) by (apply ConstantK;[exact CSh|lia]).
    set (KW:=Z.of_nat (tg_kernel_w s)) in *;set (OW:=Z.of_nat (tg_out_w s)) in *.
    assert (KWZ:KW=Z.of_nat (tg_kernel_w s)) by reflexivity;assert (OWZ:OW=Z.of_nat (tg_out_w s)) by reflexivity.
    assert (KWle:KW<=taps) by (rewrite KWZ,TapsZ,TapsHW;pose proof (tg_le_mul (tg_kernel_w s) (tg_kernel_h s) Kh0);lia).
    assert (Jl:j<OW*Z.of_nat (tg_out_h s)) by (unfold tg_out_plane in J;rewrite Od in J;unfold OW;lia).
    assert (TapsKH:taps=KW*Z.of_nat (tg_kernel_h s)) by (rewrite TapsZ,TapsHW,Nat2Z.inj_mul;unfold KW;lia).
    assert (Tl:t mod taps<KW*Z.of_nat (tg_kernel_h s)) by lia.
    assert (Kr:0<=(t mod taps) mod KW<KW) by (apply Z.mod_pos_bound;lia).
    assert (Kq:0<=(t mod taps)/KW<=t mod taps) by (apply tg_div_bounds;lia).
    assert (Kq':(t mod taps)/KW<Z.of_nat (tg_kernel_h s)) by (apply Z.div_lt_upper_bound;lia).
    assert (Jm:0<=j mod OW<OW) by (apply Z.mod_pos_bound;lia).
    assert (Jq:0<=j/OW<=j) by (apply tg_div_bounds;lia).
    assert (Jq':j/OW<Z.of_nat (tg_out_h s)) by (apply Z.div_lt_upper_bound;lia).
    unfold tg_decompose_template in Dec;rewrite Two in Dec.
    destruct dec as [|d0 [|d1 [|d2 [|d3 [|d4 dec']]]]];cbn [map] in Dec;try discriminate.
    injection Dec as Ed0 Ed1 Ed2 Ed3;cbn [fold_right] in Run0.
    tg_steps.
    set (zh:=tg_zaxis_of s 1 (j/OW) ((t mod taps)/KW));set (zw:=tg_zaxis_of s 2 (j mod OW) ((t mod taps) mod KW)).
    assert (Axes:tg_axes syntax ids=[(tgi_axis_h ids,tgi_oh ids,tgi_kh ids);(tgi_axis_w ids,tgi_ow ids,tgi_kw ids)])
      by (unfold tg_axes;rewrite Two;reflexivity).
    assert (Rh:0<=tz_coord (tgi_axis_h ids) zh<Z.of_nat (tg_height s)) by exact (tg_coord_zrange _ _ _ _ _ _ _ (j/OW) ((t mod taps)/KW) CAh Ah ltac:(unfold tg_out_h in Jq';lia) ltac:(lia)).
    assert (Rw:0<=tz_coord (tgi_axis_w ids) zw<Z.of_nat (tg_width s)) by exact (tg_coord_zrange _ _ _ _ _ _ _ (j mod OW) ((t mod taps) mod KW) CAw Aw ltac:(unfold tg_out_w in OWZ;lia) ltac:(lia)).

    set (col:=tz_coord (tgi_axis_h ids) zh*Z.of_nat (tg_width s)+tz_coord (tgi_axis_w ids) zw).
    assert (Col:0<=col<Z.of_nat (tg_plane s)) by (unfold col;rewrite PlaneHW,Nat2Z.inj_mul;apply tg_offset2_bound;lia).
    replace (tg_zinside ids s j t) with (tg_all_inside (tg_axes syntax ids) [zh;zw])
      by (rewrite Axes;unfold tg_all_inside,tg_zinside,tg_zwindow;rewrite Two;cbn;rewrite Bool.andb_true_r;reflexivity).
    replace (tg_zlocal ids s j t) with (t/taps*plane+col) by (unfold tg_zlocal,tg_zcolumn,tg_zwindow;rewrite Two;reflexivity).
    match goal with K2:tc_keeps e1 ?e2,R:eval_region_in_context ?f2 _ _ _ _ _ (fold_right RegionDo _ axs) ?e2 _=_ |- _=>
      apply (Tail e2 f2 [zh;zw] col K2 R) end.
    + rewrite Axes;constructor;[|constructor;[|constructor]].
      * apply (tg_ready_of (wf_root syntax) _ _ _ _ _ _ _ (tg_kernel_h s));
          [apply ConstantKeep;assumption|exact CAh|exact Ah|assumption|assumption|unfold tg_out_h in Jq';lia|lia|lia].
      * apply (tg_ready_of (wf_root syntax) _ _ _ _ _ _ _ (tg_kernel_w s));
          [apply ConstantKeep;assumption|exact CAw|exact Aw|assumption|assumption|unfold tg_out_w in OWZ;lia|lia|lia].
    + rewrite Axes;cbn;lia.
    + intros e9 f9 K9 Done Run9.
      rewrite Axes in Done;inversion Done as [|? ? ? ? Dh Rest];inversion Rest as [|? ? ? ? Dw _];subst.
      destruct Dh as [Chh _];destruct Dw as [Cww _].
      unfold tg_offset_template in Offs;rewrite Two in Offs.
      destruct offs as [|o0' [|o1' [|o2' offs']]];cbn [map] in Offs;try discriminate.
      injection Offs as Eo0 Eo1;cbn [fold_right] in Run9.
      pose proof (K9 _ _ HSh) as HSh9.
      assert (Keep9:tc_keeps e9 e9) by (intros ? ? X;exact X).
      assert (Mh:0<=tz_coord (tgi_axis_h ids) zh*Z.of_nat (tg_width s)<=col) by (unfold col;pose proof (Z.mul_nonneg_nonneg (tz_coord (tgi_axis_h ids) zh) (Z.of_nat (tg_width s)) ltac:(lia) ltac:(lia));lia).
      tg_steps.
      do 2 eexists;split;[eassumption|split;[eassumption|eassumption]].
    + lia.
    + lia. }
  - (* 1D *)
    destruct (tg_window_flat1 _ _ _ One (tgf_window _ _ _ Facts)) as [D1 [H1 [KD1 [KH1 [Sd [Dd [Pd0 [Sh [Dh [Ph0 [CAw ColW]]]]]]]]]]].
    assert (Od:tg_out_d s=1%nat) by (unfold tg_out_d,tg_axis_out;rewrite D1,KD1,Sd,Dd,Pd0;reflexivity).
    assert (Oh:tg_out_h s=1%nat) by (unfold tg_out_h,tg_axis_out;rewrite H1,KH1,Sh,Dh,Ph0;reflexivity).
    assert (TapsW:tg_taps s=tg_kernel_w s) by (unfold tg_taps;rewrite KD1,KH1;lia).
    assert (PlaneW:tg_plane s=tg_width s) by (unfold tg_plane;rewrite D1,H1;lia).
    assert (Jw:j<Z.of_nat (tg_out_w s)) by (unfold tg_out_plane in J;rewrite Od,Oh in J;lia).
    unfold tg_decompose_template in Dec;rewrite One in Dec;destruct dec;[|discriminate];cbn [fold_right] in Run0.
    set (zw:=tg_zaxis_of s 2 j (t mod taps)).
    assert (Axes:tg_axes syntax ids=[(tgi_axis_w ids,wf_column syntax,tid_tap (tgi_base ids))]) by (unfold tg_axes;rewrite One;reflexivity).
    assert (Rw:0<=tz_coord (tgi_axis_w ids) zw<Z.of_nat (tg_width s)) by exact (tg_coord_zrange _ _ _ _ _ _ _ j (t mod taps) CAw Aw
      ltac:(unfold tg_out_w in Jw;lia) ltac:(rewrite TapsZ,TapsW in Mt;rewrite TapsZ,TapsW;lia)).
    set (col:=tz_coord (tgi_axis_w ids) zw).
    replace (tg_zinside ids s j t) with (tg_all_inside (tg_axes syntax ids) [zw])
      by (rewrite Axes;unfold tg_all_inside,tg_zinside,tg_zwindow;rewrite One;cbn;rewrite Bool.andb_true_r;reflexivity).
    replace (tg_zlocal ids s j t) with (t/taps*plane+col) by (unfold tg_zlocal,tg_zcolumn,tg_zwindow;rewrite One;reflexivity).
    apply (Tail e1 f1 [zw] col Keep1 Run0).
    + rewrite Axes;constructor;[|constructor].
      apply (tg_ready_of (wf_root syntax) _ _ _ _ _ _ _ (tg_kernel_w s));
        [apply ConstantKeep,Keep1|exact CAw|exact Aw|assumption|assumption|unfold tg_out_w in Jw;lia|
         rewrite TapsZ,TapsW in Mt;rewrite TapsZ,TapsW;lia|lia].
    + rewrite Axes;cbn;lia.
    + intros e9 f9 K9 Done Run9.
      rewrite Axes in Done;inversion Done as [|? ? ? ? Dw _];subst.
      destruct Dw as [Cww _].
      unfold tg_offset_template in Offs;rewrite One in Offs;destruct offs;[|discriminate];cbn [fold_right] in Run9.
      exists f9,e9;split;[intros ? ? X;exact X|split;[rewrite ColW;exact Cww|exact Run9]].
    + lia.
    + rewrite PlaneZ,PlaneW in *;lia.
  - (* 3D *)
    destruct (tg_window_flat3 _ _ _ Three (tgf_window _ _ _ Facts)) as [CKw [CKh [COw [COh [CSh [CSd [CAd [CAh CAw]]]]]]]].
    assert (HKW:e1 (tgi_kernel_w ids)=Some (ScalarBinding (Bits Index (Z.of_nat (tg_kernel_w s))))).
    { apply ConstantK;[exact CKw|unfold tg_taps in TapsT;pose proof (tg_le_mul (tg_kernel_w s) (tg_kernel_d s*tg_kernel_h s) ltac:(lia));lia]. }
    assert (HKH:e1 (tgi_kernel_h ids)=Some (ScalarBinding (Bits Index (Z.of_nat (tg_kernel_h s))))).
    { apply ConstantK;[exact CKh|unfold tg_taps in TapsT;pose proof (tg_le_mul (tg_kernel_h s) (tg_kernel_d s) Kd0);
        pose proof (tg_le_mul (tg_kernel_d s*tg_kernel_h s) (tg_kernel_w s) Kw0);lia]. }
    assert (HOW:e1 (tgi_out_w ids)=Some (ScalarBinding (Bits Index (Z.of_nat (tg_out_w s))))) by (apply ConstantK;[exact COw|lia]).
    assert (HOH:e1 (tgi_out_h ids)=Some (ScalarBinding (Bits Index (Z.of_nat (tg_out_h s))))) by (apply ConstantK;[exact COh|lia]).
    assert (HSh:e1 (tgi_stride_h ids)=Some (ScalarBinding (Bits Index (Z.of_nat (tg_width s))))) by (apply ConstantK;[exact CSh|lia]).
    assert (HSd:e1 (tgi_stride_d ids)=Some (ScalarBinding (Bits Index (Z.of_nat (tg_height s*tg_width s))))) by (apply ConstantK;[exact CSd|lia]).
    set (KW:=Z.of_nat (tg_kernel_w s)) in *;set (KH:=Z.of_nat (tg_kernel_h s)) in *.
    set (OW:=Z.of_nat (tg_out_w s)) in *;set (OH:=Z.of_nat (tg_out_h s)) in *.
    assert (KWZ:KW=Z.of_nat (tg_kernel_w s)) by reflexivity;assert (KHZ:KH=Z.of_nat (tg_kernel_h s)) by reflexivity.
    assert (OWZ:OW=Z.of_nat (tg_out_w s)) by reflexivity;assert (OHZ:OH=Z.of_nat (tg_out_h s)) by reflexivity.
    assert (KWle:KW<=taps).
    { rewrite KWZ,TapsZ;unfold tg_taps;pose proof (tg_le_mul (tg_kernel_w s) (tg_kernel_d s*tg_kernel_h s) ltac:(lia));lia. }
    assert (TapsK:taps=Z.of_nat (tg_kernel_d s)*KH*KW) by (rewrite TapsZ,KHZ,KWZ;unfold tg_taps;rewrite !Nat2Z.inj_mul;lia).
    assert (KHle:KH<=taps).
    { rewrite KHZ,TapsZ;unfold tg_taps;pose proof (tg_le_mul (tg_kernel_h s) (tg_kernel_d s) Kd0);
      pose proof (tg_le_mul (tg_kernel_d s*tg_kernel_h s) (tg_kernel_w s) Kw0);lia. }
    assert (Jl:j<Z.of_nat (tg_out_d s)*OH*OW) by (unfold tg_out_plane in J;rewrite !Nat2Z.inj_mul in J;lia).
    set (tap:=t mod taps) in *.
    assert (Kr:0<=tap mod KW<KW) by (apply Z.mod_pos_bound;lia).
    assert (Kq:0<=tap/KW<=tap) by (apply tg_div_bounds;lia).
    assert (Kq1:tap/KW<Z.of_nat (tg_kernel_d s)*KH) by (apply tg_div_below;[rewrite TapsK in Mt;lia|lia]).
    assert (Kr2:0<=(tap/KW) mod KH<KH) by (apply Z.mod_pos_bound;lia).
    assert (Kq2:0<=(tap/KW)/KH<=tap/KW) by (apply tg_div_bounds;lia).
    assert (Kq3:(tap/KW)/KH<Z.of_nat (tg_kernel_d s)) by (apply tg_div_below;[lia|lia]).
    assert (Jr:0<=j mod OW<OW) by (apply Z.mod_pos_bound;lia).
    assert (Jq:0<=j/OW<=j) by (apply tg_div_bounds;lia).
    assert (Jq1:j/OW<Z.of_nat (tg_out_d s)*OH) by (apply tg_div_below;lia).
    assert (Jr2:0<=(j/OW) mod OH<OH) by (apply Z.mod_pos_bound;lia).
    assert (Jq2:0<=(j/OW)/OH<=j/OW) by (apply tg_div_bounds;lia).
    assert (Jq3:(j/OW)/OH<Z.of_nat (tg_out_d s)) by (apply tg_div_below;lia).
    unfold tg_decompose_template in Dec;rewrite Three in Dec.
    destruct dec as [|d0 [|d1 [|d2 [|d3 [|d4 [|d5 [|d6 [|d7 [|d8 dec']]]]]]]]];cbn [map] in Dec;try discriminate.
    injection Dec as Ed0 Ed1 Ed2 Ed3 Ed4 Ed5 Ed6 Ed7;cbn [fold_right] in Run0.
    tg_steps.
    set (zd:=tg_zaxis_of s 0 ((j/OW)/OH) ((tap/KW)/KH));set (zh:=tg_zaxis_of s 1 ((j/OW) mod OH) ((tap/KW) mod KH)).
    set (zw:=tg_zaxis_of s 2 (j mod OW) (tap mod KW)).
    assert (Axes:tg_axes syntax ids=[(tgi_axis_d ids,tgi_od ids,tgi_kd ids);(tgi_axis_h ids,tgi_oh ids,tgi_kh ids);
      (tgi_axis_w ids,tgi_ow ids,tgi_kw ids)]) by (unfold tg_axes;rewrite Three;reflexivity).
    assert (Rd:0<=tz_coord (tgi_axis_d ids) zd<Z.of_nat (tg_depth s)) by exact (tg_coord_zrange _ _ _ _ _ _ _ ((j/OW)/OH) ((tap/KW)/KH)
      CAd Ad ltac:(unfold tg_out_d in Jq3;lia) ltac:(lia)).
    assert (Rh:0<=tz_coord (tgi_axis_h ids) zh<Z.of_nat (tg_height s)) by exact (tg_coord_zrange _ _ _ _ _ _ _ ((j/OW) mod OH) ((tap/KW) mod KH)
      CAh Ah ltac:(unfold tg_out_h in OHZ;lia) ltac:(lia)).
    assert (Rw:0<=tz_coord (tgi_axis_w ids) zw<Z.of_nat (tg_width s)) by exact (tg_coord_zrange _ _ _ _ _ _ _ (j mod OW) (tap mod KW)
      CAw Aw ltac:(unfold tg_out_w in OWZ;lia) ltac:(lia)).
    set (col:=(tz_coord (tgi_axis_d ids) zd*Z.of_nat (tg_height s*tg_width s)+tz_coord (tgi_axis_h ids) zh*Z.of_nat (tg_width s))+
      tz_coord (tgi_axis_w ids) zw).
    assert (Col:0<=col<Z.of_nat (tg_plane s)).
    { pose proof (tg_offset3_bound 0 _ _ _ 1 (Z.of_nat (tg_depth s)) (Z.of_nat (tg_height s)) (Z.of_nat (tg_width s))
        ltac:(lia) ltac:(lia) Rd Rh Rw) as X.
      unfold col;unfold tg_plane;rewrite !Nat2Z.inj_mul in *;lia. }
    replace (tg_zinside ids s j t) with (tg_all_inside (tg_axes syntax ids) [zd;zh;zw])
      by (rewrite Axes;unfold tg_all_inside,tg_zinside,tg_zwindow;rewrite Three;cbn;rewrite Bool.andb_true_r,Bool.andb_assoc;reflexivity).
    replace (tg_zlocal ids s j t) with (t/taps*plane+col) by (unfold tg_zlocal,tg_zcolumn,tg_zwindow;rewrite Three;reflexivity).
    match goal with K2:tc_keeps e1 ?e2,R:eval_region_in_context ?f2 _ _ _ _ _ (fold_right RegionDo _ axs) ?e2 _=_ |- _=>
      apply (Tail e2 f2 [zd;zh;zw] col K2 R) end.
    + rewrite Axes;constructor;[|constructor;[|constructor;[|constructor]]].
      * apply (tg_ready_of (wf_root syntax) _ _ _ _ _ _ _ (tg_kernel_d s));
          [apply ConstantKeep;assumption|exact CAd|exact Ad|assumption|assumption|unfold tg_out_d in Jq3;lia|lia|lia].
      * apply (tg_ready_of (wf_root syntax) _ _ _ _ _ _ _ (tg_kernel_h s));
          [apply ConstantKeep;assumption|exact CAh|exact Ah|assumption|assumption|unfold tg_out_h in OHZ;lia|lia|lia].
      * apply (tg_ready_of (wf_root syntax) _ _ _ _ _ _ _ (tg_kernel_w s));
          [apply ConstantKeep;assumption|exact CAw|exact Aw|assumption|assumption|unfold tg_out_w in OWZ;lia|lia|lia].
    + rewrite Axes;cbn;lia.
    + intros eA fA KA Done RunA.
      rewrite Axes in Done;inversion Done as [|? ? ? ? Dd' Rest];inversion Rest as [|? ? ? ? Dh' Rest'];
        inversion Rest' as [|? ? ? ? Dw' _];subst.
      destruct Dd' as [Cdd _];destruct Dh' as [Chh _];destruct Dw' as [Cww _].
      unfold tg_offset_template in Offs;rewrite Three in Offs.
      destruct offs as [|o0' [|o1' [|o2' [|o3' [|o4' offs']]]]];cbn [map] in Offs;try discriminate.
      injection Offs as Eo0 Eo1 Eo2 Eo3;cbn [fold_right] in RunA.
      pose proof (KA _ _ HSh) as HShA;pose proof (KA _ _ HSd) as HSdA.
      assert (KeepA:tc_keeps eA eA) by (intros ? ? X;exact X).
      assert (Md:0<=tz_coord (tgi_axis_d ids) zd*Z.of_nat (tg_height s*tg_width s)).
      { apply Z.mul_nonneg_nonneg;lia. }
      assert (Mh:0<=tz_coord (tgi_axis_h ids) zh*Z.of_nat (tg_width s)) by (apply Z.mul_nonneg_nonneg;lia).
      assert (Mp:tz_coord (tgi_axis_d ids) zd*Z.of_nat (tg_height s*tg_width s)+tz_coord (tgi_axis_h ids) zh*Z.of_nat (tg_width s)<=col)
        by (unfold col;lia).
      tg_steps.
      do 2 eexists;split;[eassumption|split;[eassumption|eassumption]].
    + lia.
    + lia.
Qed.
End Iteration.
