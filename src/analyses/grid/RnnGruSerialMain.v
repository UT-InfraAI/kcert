(** Serial hidden-state recurrence and byte frame for a checked GRU source. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Arith.Arith Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeTypes RuntimeMemory
 Structured RuntimeStructured StructuredIR FloatingBits FloatingCompute FloatingValue FloatingOps.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref AddressBinding LaunchContext AccessEvents OrderedTileGemm.
From Kcert.Analyses.software Require Import FloatingSoftwareExecution.
From Kcert.Analyses.integer Require Import SubgroupSourceExecution.
From Kcert.Analyses.execution Require Import StructuredEquality.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate Tf32SourceSteps Tf32SourceFold Tf32SourceIteration.
From Kcert.Analyses.phases Require Import PhaseRun ViewAccess WordMemory.
From Kcert.Analyses.grid Require Import RnnStep RnnSourceRun RnnSourceTemplate RnnSourcePhases RnnSourceCell RnnSourceLstm
  RnnSourceMain RnnSerialTemplate RnnSerialSteps RnnSerialChain RnnSerialCell RnnSerialMain RnnGruSerialTemplate RnnGruSerialCell.
Import ListNotations.
Open Scope Z_scope.

Section Main.
Variable cfg:byte_memory_config.
Variable context:thread_execution_context.
Hypothesis Context:check_execution_context Index64 context=Returned tt.
Variable ids:serial_ids.
Variable dims:rnn_dims.
Variable cell:rnn_cell.
Hypothesis Dims:rt_dims_okb dims=true.
Variable pos:gru_hidden_indices.
Hypothesis Three:rn_gates dims=3%nat.
Hypothesis Checked:gru_serial_cell_check ids cell=true.
Local Notation H:=(rn_hidden dims).
Local Notation B:=(rn_batch dims).
Local Notation S:=(rn_slices dims).
Local Notation N:=(rn_rows dims).
Local Notation D:=(rn_dirs dims).
Local Notation T:=(rn_steps dims).
Local Notation NG:=(rn_gates dims).
Variables Vw Vbias Vgx Vh0 Vc0 Vout Vcn Vhn:memref_descriptor.
Variables w bias gx h0w c0w:nat->Z.
Variable m0:byte_memory.
Local Notation aw:=(view_allocation Vw).
Local Notation abias:=(view_allocation Vbias).
Local Notation agx:=(view_allocation Vgx).
Local Notation ah0:=(view_allocation Vh0).
Local Notation ac0:=(view_allocation Vc0).
Local Notation aout:=(view_allocation Vout).
Local Notation acn:=(view_allocation Vcn).
Local Notation ahn:=(view_allocation Vhn).
Definition sm_written := [aout;acn;ahn].
Definition sm_inputs := [aw;abias;agx;ah0;ac0].
Hypothesis Distinct:NoDup sm_written.
Hypothesis Inputs:forall a,In a sm_inputs -> ~In a sm_written.
Hypothesis Rw:rs_view cfg context ReadAccess m0 Vw (Z.of_nat (D*N*H)).
Hypothesis Rbias:rs_view cfg context ReadAccess m0 Vbias (Z.of_nat (D*N)).
Hypothesis Rgx:rs_view cfg context ReadAccess m0 Vgx (Z.of_nat (T*B*D*N)).
Hypothesis Rh0:rs_view cfg context ReadAccess m0 Vh0 (Z.of_nat (D*B*H)).
Hypothesis Rc0:rs_view cfg context ReadAccess m0 Vc0 (Z.of_nat (D*B*H)).
Hypothesis Rout:rs_view cfg context ReadAccess m0 Vout (Z.of_nat (T*B*D*H)).
Hypothesis Rcn:rs_view cfg context ReadAccess m0 Vcn (Z.of_nat (D*B*H)).
Hypothesis Wout:rs_view cfg context WriteAccess m0 Vout (Z.of_nat (T*B*D*H)).
Hypothesis Wcn:rs_view cfg context WriteAccess m0 Vcn (Z.of_nat (D*B*H)).
Hypothesis Whn:rs_view cfg context WriteAccess m0 Vhn (Z.of_nat (D*B*H)).
Hypothesis Ww:rk_words cfg m0 Vw (D*N*H) w.
Hypothesis Wbias:rk_words cfg m0 Vbias (D*N) bias.
Hypothesis Wgx:rk_words cfg m0 Vgx (T*B*D*N) gx.
Hypothesis Wh0:rk_words cfg m0 Vh0 (D*B*H) h0w.
Hypothesis Wc0:rk_words cfg m0 Vc0 (D*B*H) c0w.

Definition sm_run g := rn_run (config_hardware cfg) dims cell w bias gx g (rn_initial dims h0w) (rn_initial dims c0w).
Definition sm_hs g := fst (sm_run g).
Definition sm_cs g := snd (sm_run g).

Definition sm_outside target off :=
  (forall i,(i<T*B*D*H)%nat -> sc_outside_word aout target (Z.of_nat i) off) /\
  (forall i,(i<D*B*H)%nat -> sc_outside_word ahn target (Z.of_nat i) off).
Definition sm_frame (m:byte_memory) :=
  forall target off, sm_outside target off -> phase_cell m target off=phase_cell m0 target off.

Definition sm_inv (g:nat) (m:byte_memory) :=
  memory_headers_equal m0 m /\ sm_frame m /\ (forall a,a<>aout -> m a=m0 a) /\
  (forall g' d b j,(g'<g)%nat -> (d<D)%nat -> (b<B)%nat -> (j<H)%nat ->
    word_at m aout (Z.of_nat (rn_out_index dims (rn_time dims d g') b d j)) (flat_store_bytes cfg (sm_hs (Datatypes.S g') d b j)) /\
    rs_valid (sm_hs (Datatypes.S g') d b j)).

Definition sm_env (env:runtime_environment) :=
  sc_consts ids dims env /\ env (si_fzero ids)=Some (rs_word_binding 0) /\
  env (si_w ids)=Some (FloatingMemrefBinding Binary32 Vw) /\ env (si_bias ids)=Some (FloatingMemrefBinding Binary32 Vbias) /\
  env (si_gx ids)=Some (FloatingMemrefBinding Binary32 Vgx) /\ env (si_h0 ids)=Some (FloatingMemrefBinding Binary32 Vh0) /\
  env (si_c0 ids)=Some (FloatingMemrefBinding Binary32 Vc0) /\ env (si_out ids)=Some (FloatingMemrefBinding Binary32 Vout) /\
  env (si_cn ids)=Some (FloatingMemrefBinding Binary32 Vcn) /\ env (si_hn ids)=Some (FloatingMemrefBinding Binary32 Vhn).
Lemma sm_env_keep : forall env env',sm_env env -> tc_keeps env env' -> sm_env env'.
Proof.
  intros env env' [C [F [A1 [A2 [A3 [A4 [A5 [A6 [A7 A8]]]]]]]]] K.
  split;[exact (sc_consts_keep ids dims _ _ C K)|repeat split;apply K;assumption].
Qed.

Lemma sm_apart : aout<>acn /\ aout<>ahn /\ acn<>ahn.
Proof.
  pose proof Distinct as Nd;unfold sm_written in Nd.
  inversion Nd as [|x l Out Nd1];subst;inversion Nd1 as [|y l' Out' _];subst.
  split;[intros E;apply Out;rewrite E;left;reflexivity|split;[intros E;apply Out;rewrite E;right;left;reflexivity|]].
  intros E;apply Out';rewrite E;left;reflexivity.
Qed.
Lemma sm_input_apart : forall a,In a sm_inputs -> a<>aout /\ a<>acn /\ a<>ahn.
Proof. intros a M;pose proof (Inputs a M) as Out;repeat split;intros E;apply Out;rewrite E;unfold sm_written;rk_in. Qed.

Lemma sm_next : forall g d b j,
  sm_hs (Datatypes.S g) d b j=rn_cell_h (config_hardware cfg) cell
    (map (fun i=>rn_gate_word (config_hardware cfg) (rk_gate cell i) (rn_gh dims w bias (sm_hs g) d (i*H+j) b) (rn_gx dims gx g d b j i)) (seq 0 NG))
    (rn_gx dims gx g d b j) 0 (sm_hs g d b j).
Proof.
  intros g d b j;destruct (gru_checked_cell_fields _ _ Checked) as (ri & zi & ni & r & z & n & hid & _ & _ & _ & C & _).
  unfold sm_hs,sm_run;cbn [rn_run];destruct (rn_run _ _ _ _ _ _ g _ _) as [h c];cbn [fst rn_step].
  unfold rn_cell_h,rn_cell_inputs;rewrite C;reflexivity.
Qed.
Lemma sm_gh : forall (h:rn_state) d b j i,sc_gh dims w bias d j (h d b) i=rn_gh dims w bias h d (i*H+j) b.
Proof. intros h d b j i;unfold sc_gh,rn_gh,rn_bias_index;rewrite st_total_gh;reflexivity. Qed.

Lemma sm_frame_input : forall m a,In a sm_inputs -> (forall a',a'<>aout -> m a'=m0 a') -> m a=m0 a.
Proof. intros m a M Fr;destruct (sm_input_apart a M) as [N1 [N2 _]];exact (Fr a N1). Qed.

Lemma sm_cell_loop : forall fuel env m2 out m3 g,sm_env env -> env (si_g ids)=rk_index g -> (g<T)%nat -> sm_inv g m2 ->
  run_runtime_for fuel Index64 [] (rs_unit_body (eval_region_in_context fuel Index64 cfg context) env (si_ce ids) (gru_serial_cell ids pos cell))
    0 (Z.of_nat (D*B*H)) 1 [] m2=Returned (out,m3) ->
  sm_inv (Datatypes.S g) m3.
Proof.
  intros fuel env m2 out m3 g E Hg Lg [Hd2 [Frame2 [Fr2 Prev2]]] Loop.
  pose proof (rk_caps dims) as [C1 [C2 [C3 [C4 [C5 C6]]]]].
  destruct sm_apart as [A1 [A2 A3]].
  pose (Inv:=fun (z:Z) (m:byte_memory)=>
    memory_headers_equal m2 m /\ sm_frame m /\ (forall a,a<>aout -> m a=m2 a) /\
    (forall d b j,(d<D)%nat -> (b<B)%nat -> (j<H)%nat -> Z.of_nat ((d*B+b)*H+j)<z ->
       word_at m aout (Z.of_nat (rn_out_index dims (rn_time dims d g) b d j)) (flat_store_bytes cfg (sm_hs (Datatypes.S g) d b j)) /\
       rs_valid (sm_hs (Datatypes.S g) d b j)) /\
    (forall g' d b j,(g'<g)%nat -> (d<D)%nat -> (b<B)%nat -> (j<H)%nat ->
       word_at m aout (Z.of_nat (rn_out_index dims (rn_time dims d g') b d j)) (flat_store_bytes cfg (sm_hs (Datatypes.S g') d b j)) /\
       rs_valid (sm_hs (Datatypes.S g') d b j))).
  assert (Final:Inv (Z.of_nat (D*B*H)) m3).
  { refine (rs_unit_loop Inv fuel _ 0 (Z.of_nat (D*B*H)) m2 out m3 ltac:(lia) _ _ Loop);[|intros z m vals m' Range [Hd [ByteFrame [Fr [New Prev]]]] Body].
    - split;[intros id;reflexivity|split;[exact Frame2|split;[reflexivity|split;[intros;lia|exact Prev2]]]].
    - remember (Z.to_nat z) as e eqn:Ee;assert (Ez:z=Z.of_nat e) by lia;subst z;clear Ee.
      assert (Le:(e<D*B*H)%nat) by lia.
      destruct (rk_decode3 dims Dims e Le) as [Ld [Lb [Lj Ed]]].
      remember (e/H/B)%nat as d;remember ((e/H) mod B)%nat as b;remember (e mod H)%nat as j;subst e;clear Heqd Heqb Heqj.
      destruct (rk_enter _ _ _ _ _ m vals m' Body ltac:(apply (rk_small dims Dims);lia)) as [loc [Hi [Kl Run]]].
      destruct (sm_env_keep _ _ E Kl) as [C [Hf [Hw [Hbias [Hgx [Hh0 [Hc0 [Hout [Hcn _]]]]]]]]].
      assert (Hdm:memory_headers_equal m0 m) by exact (memory_headers_equal_trans' _ _ _ Hd2 Hd).
      assert (Frm:forall a,a<>aout -> m a=m0 a) by (intros a N1;rewrite (Fr a N1);exact (Fr2 a N1)).
      pose proof (rk_time_lt dims d g Lg) as Lt.
      destruct (rk_cell_facts dims Dims d b j (rn_time dims d g) 0 Ld Lb Lj Lt
        ltac:(destruct (rk_dims dims Dims);lia)) as [_ [_ [_ [_ [F5 [F6 _]]]]]].
      assert (HW:st_hwords cfg context dims m (Nat.eqb g 0) Vh0 Vout ((d*B+b)*H) (((sc_prev dims d g*B+b)*D+d)*H) H (sm_hs g d b)).
      { split;intros Fl.
        - apply Nat.eqb_eq in Fl;subst g.
          split;[exact (rs_view_headers _ _ _ _ _ _ _ Rh0 Hdm)|intros k Lk].
          assert (Lk':((d*B+b)*H+k<D*B*H)%nat).
          { assert ((d*B+b+1)*H<=D*B*H)%nat by (apply Nat.mul_le_mono_r;assert ((d+1)*B<=D*B)%nat by (apply Nat.mul_le_mono_r;lia);lia);lia. }
          destruct (Wh0 _ Lk') as [W V];split;[|exact V].
          apply (rk_word_frame m0);[exact W|apply (sm_frame_input m ah0);[unfold sm_inputs;rk_in|exact Frm]].
        - apply Nat.eqb_neq in Fl.
          split;[exact (rs_view_headers _ _ _ _ _ _ _ Rout Hdm)|intros k Lk].
          rewrite (sc_prev_time dims d g ltac:(lia)).
          destruct (Prev (g-1)%nat d b k ltac:(lia) Ld Lb Lk) as [W V].
          replace (Datatypes.S (g-1)) with g in W,V by lia.
          unfold rn_out_index in W;split;[exact W|exact V]. }
      pose proof (gru_serial_cell_run cfg context Context ids dims cell Dims Three Checked pos fuel loc m vals m' d b j g Vw Vbias Vgx Vh0 Vout
        w bias gx (sm_hs g d b) C Hf Hi Ld Lb Lj (Kl _ _ Hg) Lg Hw Hbias Hgx Hh0 Hout
        (rs_view_headers _ _ _ _ _ _ _ Rw Hdm) (rk_words_frame cfg m0 m _ _ _ Ww (sm_frame_input m aw ltac:(unfold sm_inputs;rk_in) Frm))
        (rs_view_headers _ _ _ _ _ _ _ Rbias Hdm) (rk_words_frame cfg m0 m _ _ _ Wbias (sm_frame_input m abias ltac:(unfold sm_inputs;rk_in) Frm))
        (rs_view_headers _ _ _ _ _ _ _ Rgx Hdm) (rk_words_frame cfg m0 m _ _ _ Wgx (sm_frame_input m agx ltac:(unfold sm_inputs;rk_in) Frm))
        HW (rs_view_headers _ _ _ _ _ _ _ Wout Hdm) Run) as [Vh [m1 [Hd1 [Fr1 [Byte1 [Pres1 Em]]]]]].
      cbv beta zeta in Vh,Em.
      assert (Acts:map (fun i=>rn_gate_word (config_hardware cfg) (rk_gate cell i) (sc_gh dims w bias d j (sm_hs g d b) i)
          (gx (rn_gx_index dims (rn_time dims d g) b d (i*H+j)))) (seq 0 NG)=
        map (fun i=>rn_gate_word (config_hardware cfg) (rk_gate cell i) (rn_gh dims w bias (sm_hs g) d (i*H+j) b) (rn_gx dims gx g d b j i)) (seq 0 NG)).
      { apply map_ext;intros i;rewrite sm_gh;reflexivity. }
      rewrite Acts in Vh,Em.
      change (fun i=>gx (rn_gx_index dims (rn_time dims d g) b d (i*H+j))) with (rn_gx dims gx g d b j) in Vh,Em.
      rewrite <-(sm_next g d b j) in Vh,Em;subst m'.
      assert (HdA:memory_headers_equal m0 m1) by exact (memory_headers_equal_trans' _ _ _ Hdm Hd1).
      split;[|split;[|split;[|split]]].
      * exact (memory_headers_equal_trans' _ _ _ Hd (memory_headers_equal_trans' _ _ _ Hd1 (store_word_headers _ _ _ _))).
      * intros target off [O Hnoff];pose proof (O _ F5) as OutFrame.
        rewrite sc_store_word_frame by exact OutFrame;rewrite Byte1 by exact OutFrame;apply ByteFrame;split;assumption.
      * intros a N1;rewrite store_word_other_allocation by exact N1;rewrite Fr1 by exact N1;apply Fr,N1.
      * intros d' b' j' Ld' Lb' Lj' Lz.
        destruct (Nat.eq_dec ((d'*B+b')*H+j') ((d*B+b)*H+j)) as [Eq|Ne].
        -- destruct (rk_cell_inj dims d' b' j' d b j Lb' Lj' Lb Lj Eq) as [-> [-> ->]].
           split;[apply word_at_store_same;[exact (rk_present _ _ _ HdA (rk_view_present _ _ _ _ _ _ Wout))|apply store_bytes_shape|apply store_bytes_shape]|exact Vh].
        -- destruct (New d' b' j' Ld' Lb' Lj' ltac:(lia)) as [Wo Vo];split;[|exact Vo].
           assert (Diff:Z.of_nat (rn_out_index dims (rn_time dims d' g) b' d' j')<>Z.of_nat (rn_out_index dims (rn_time dims d g) b d j)).
           { intros Eq;apply Nat2Z.inj in Eq;destruct (rk_out_inj dims _ _ _ _ _ _ _ _ Lb' Ld' Lj' Lb Ld Lj Eq) as [_ [-> [-> ->]]];apply Ne;reflexivity. }
           apply word_at_store_other;[apply store_bytes_shape|right;exact Diff|apply Pres1;assumption].
      * intros g' d' b' j' Lg' Ld' Lb' Lj'.
        destruct (Prev g' d' b' j' Lg' Ld' Lb' Lj') as [Wo Vo];split;[|exact Vo].
        assert (Diff:Z.of_nat (rn_out_index dims (rn_time dims d' g') b' d' j')<>Z.of_nat (rn_out_index dims (rn_time dims d g) b d j)).
        { intros Eq;apply Nat2Z.inj in Eq.
          destruct (rk_out_inj dims _ _ _ _ _ _ _ _ Lb' Ld' Lj' Lb Ld Lj Eq) as [Et [_ [-> _]]].
          apply (rk_time_inj dims d) in Et;lia. }
        apply word_at_store_other;[apply store_bytes_shape|right;exact Diff|apply Pres1;assumption]. }
  destruct Final as [Hd [ByteFrame [Fr [New Prev]]]].
  split;[exact (memory_headers_equal_trans' _ _ _ Hd2 Hd)|split;[exact ByteFrame|split]].
  - intros a N1;rewrite (Fr a N1);exact (Fr2 a N1).
  - intros g' d b j Lg' Ld Lb Lj;destruct (Nat.eq_dec g' g) as [->|Ne];[|apply Prev;try assumption;lia].
    destruct (rk_cell_facts dims Dims d b j 0 0 Ld Lb Lj ltac:(destruct (rk_dims dims Dims) as [_ [_ [_ [_ [T0 _]]]]];lia)
      ltac:(destruct (rk_dims dims Dims);lia)) as [_ [_ [_ [_ [_ [F6 _]]]]]].
    exact (New d b j Ld Lb Lj ltac:(lia)).
Qed.

Lemma sm_step : forall fuel env m vals m' g,sm_env env -> env (si_g ids)=rk_index g -> (g<T)%nat -> sm_inv g m ->
  eval_region_in_context fuel Index64 cfg context YieldExit [] ((RegionDo (st_unit_for ids (si_cells ids) (si_ce ids) (gru_serial_cell ids pos cell)) (RegionEnd YieldExit []))) env m=Returned (vals,m') ->
  sm_inv (Datatypes.S g) m'.
Proof.
  intros fuel env m vals m' g E Hg Lg Inv Run.
  pose proof (rk_caps dims) as [C1 [C2 [C3 [C4 [C5 C6]]]]].
  pose proof E as [C _].
  assert (Hz:env (si_zero ids)=Some (ScalarBinding (Bits Index 0))) by exact (sc_c ids dims _ (si_zero ids) 0%nat C ltac:(rk_in)).
  assert (Ho:env (si_one ids)=Some (ScalarBinding (Bits Index 1))) by exact (sc_c ids dims _ (si_one ids) 1%nat C ltac:(rk_in)).
  unfold st_unit_for in Run.
  rs_head Run.
  destruct (rs_for_unit cfg context Context _ _ _ _ _ _ _ _ _ _ _ 0 (Z.of_nat (D*B*H)) I Hz
    (sc_c ids dims _ (si_cells ids) (D*B*H)%nat C ltac:(rk_in)) Ho ltac:(change (scalar_half Index64 Index) with (2^63);lia)
    ltac:(pose proof (rk_small dims Dims _ C3);change (scalar_half Index64 Index) with (2^63);lia)) as [-> [o3 L3]];clear I.
  rewrite (rs_yield_unit _ _ _ _ _ _ _ Context Run).
  exact (sm_cell_loop _ _ _ o3 _ g E Hg Lg Inv L3).
Qed.

Theorem gru_serial_run : forall env fuel expected types kernel vals final,
  gru_serial_check ids dims pos cell kernel=true -> env (si_w ids)=Some (FloatingMemrefBinding Binary32 Vw) -> env (si_bias ids)=Some (FloatingMemrefBinding Binary32 Vbias) ->
  env (si_gx ids)=Some (FloatingMemrefBinding Binary32 Vgx) -> env (si_h0 ids)=Some (FloatingMemrefBinding Binary32 Vh0) ->
  env (si_c0 ids)=Some (FloatingMemrefBinding Binary32 Vc0) -> env (si_out ids)=Some (FloatingMemrefBinding Binary32 Vout) ->
  env (si_cn ids)=Some (FloatingMemrefBinding Binary32 Vcn) -> env (si_hn ids)=Some (FloatingMemrefBinding Binary32 Vhn) ->
  eval_region_in_context fuel Index64 cfg context expected types kernel env m0=Returned (vals,final) ->
  memory_headers_equal m0 final /\ sm_frame final /\ (forall a,a<>ahn -> a<>aout -> final a=m0 a) /\
  (forall g' d b j,(g'<T)%nat -> (d<D)%nat -> (b<B)%nat -> (j<H)%nat ->
    word_at final aout (Z.of_nat (rn_out_index dims (rn_time dims d g') b d j)) (flat_store_bytes cfg (sm_hs (Datatypes.S g') d b j)) /\
    rs_valid (sm_hs (Datatypes.S g') d b j)) /\
  forall d b j,(d<D)%nat -> (b<B)%nat -> (j<H)%nat ->
    word_at final ahn (Z.of_nat (rn_state_index dims d b j)) (flat_store_bytes cfg (sm_hs T d b j)).
Proof.
  intros env fuel expected types kernel vals final Check Hw Hbias Hgx Hh0 Hc0 Hout Hcn Hhn Run.
  pose proof (rk_caps dims) as [C1 [C2 [C3 [C4 [C5 C6]]]]].
  destruct sm_apart as [A1 [A2 A3]].
  destruct (gru_checked_cell_fields _ _ Checked) as (ri & zi & ni & r & zg & n & h & Ids & _).
  assert (Lg:length (si_gates ids)=NG) by (rewrite Ids,Three;reflexivity).
  destruct (rk_dims dims Dims) as [G0 [H0 [B0 [S0 [T0 [D0 _]]]]]].
  apply rs_erase_run in Run.
  unfold gru_serial_check in Check;apply Bool.andb_true_iff in Check as [_ Eq].
  apply structured_region_equalb_spec in Eq;rewrite Eq in Run;clear Eq.
  unfold gru_serial_kernel,st_root in Run;rewrite rs_prepend_app in Run.
  destruct (rk_root_constants cfg context (st_constants ids dims) _ _ _ _ env m0 _ Context
    (fun x v M=>sm_constants_small dims Dims ids x v Lg M) Run) as [f1 [e1 [Run1 [K1 Consts1]]]];clear Run.
  cbn [rs_prepend] in Run1.
  destruct (subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ Run1) as [f2 [e2 [mz [_ [I Run]]]]];clear Run1.
  destruct (tc_floating_instruction _ _ _ _ _ _ _ _ _ _ _ Context I) as [vs [v [L [V [B ->]]]]];clear I.
  cbn [lookup_bindings] in L;injection L as <-.
  cbn [eval_floating_in] in V;rewrite eval_floating_constant_bits in V by (apply rs_valid_raw,rs_zero_valid);injection V as <-.
  pose proof (tc_keeps_trans _ _ _ K1 (tc_keeps_fresh _ _ _ _ B)) as K12.
  assert (E2:sm_env e2).
  { pose proof K12 as K.
    split;[intros x u M;apply (tc_keeps_fresh _ _ _ _ B),Consts1,M|split;[exact (tc_fresh _ _ _ _ B)|]].
    repeat split;apply K;assumption. }
  clear B.
  pose proof E2 as [C _].
  assert (Hz:e2 (si_zero ids)=Some (ScalarBinding (Bits Index 0))) by exact (sc_c ids dims _ (si_zero ids) 0%nat C ltac:(rk_in)).
  assert (Ho:e2 (si_one ids)=Some (ScalarBinding (Bits Index 1))) by exact (sc_c ids dims _ (si_one ids) 1%nat C ltac:(rk_in)).
  assert (ST:Z.of_nat T<2^62).
  { assert (N0:(0<N)%nat) by (unfold rn_rows;apply Nat.mul_pos;lia).
    assert (TT:(T*1*1*1<=T*B*D*N)%nat) by (repeat apply Nat.mul_le_mono;lia).
    apply (rk_small dims Dims);lia. }
  (* the step loop *)
  rs_head Run;unfold st_unit_for in I.
  destruct (rs_for_unit cfg context Context _ _ _ _ _ _ _ _ _ _ _ 0 (Z.of_nat T) I Hz
    (sc_c ids dims _ (si_steps ids) T C ltac:(rk_in)) Ho
    ltac:(change (scalar_half Index64 Index) with (2^63);lia) ltac:(change (scalar_half Index64 Index) with (2^63);lia))
    as [-> [og Lgp]];clear I.
  assert (Inv0:sm_inv 0 m0).
  { split;[intros id;reflexivity|split;[unfold sm_frame;intros;reflexivity|split;[reflexivity|intros;lia]]]. }
  match type of Lgp with run_runtime_for ?fu _ _ ?bd _ _ _ _ _=Returned (_,?mm)=>
    pose proof (rs_unit_loop (fun z m=>sm_inv (Z.to_nat z) m) fu bd 0 (Z.of_nat T) m0 og mm ltac:(lia) Inv0) as Loop;
    rename mm into ms end.
  cbv beta in Loop;rewrite Nat2Z.id in Loop.
  assert (InvT:sm_inv T ms).
  { apply Loop;[|exact Lgp].
    intros z mi vals' mi' Range Inv Body.
    replace z with (Z.of_nat (Z.to_nat z)) in Body by lia.
    destruct (rk_enter _ _ _ _ (Z.to_nat z) mi vals' mi' Body ltac:(lia)) as [loc [Hi [Kl Rung]]].
    replace (Z.to_nat (z+1)) with (Datatypes.S (Z.to_nat z)) by lia.
    exact (sm_step _ _ _ _ _ _ (sm_env_keep _ _ E2 Kl) Hi ltac:(lia) Inv Rung). }
  clear Loop Lgp.
  (* the h_n loop *)
  rs_head Run;unfold st_unit_for in I.
  destruct (rs_for_unit cfg context Context _ _ _ _ _ _ _ _ _ _ _ 0 (Z.of_nat (D*B*H)) I Hz
    (sc_c ids dims _ (si_cells ids) (D*B*H)%nat C ltac:(rk_in)) Ho ltac:(change (scalar_half Index64 Index) with (2^63);lia)
    ltac:(pose proof (rk_small dims Dims _ C3);change (scalar_half Index64 Index) with (2^63);lia)) as [-> [oh Lh]];clear I.
  pose proof (rk_end _ _ _ _ _ _ _ _ _ _ Context Run) as ->.
  destruct InvT as [HdT [FrameT [FrT OutT]]].
  match type of Lh with _=Returned (_,?mm)=>rename mm into mh end.
  match type of Lh with run_runtime_for _ _ _ ?bd _ _ _ _ _=_=>
    assert (StepH:forall (i:nat) mc vals' mc',(i<D*B*H)%nat -> memory_headers_equal ms mc -> (forall a,a<>ahn -> mc a=ms a) ->
      bd (Z.of_nat i) [] mc=Returned (vals',mc') ->
      mc'=store_word mc ahn (Z.of_nat i) (flat_store_bytes cfg (rk_flat dims (sm_hs T) i))) end.
  { intros i mc vals' mc' Li Hdc Frc Body.
    destruct (rk_enter _ _ _ _ i mc vals' mc' Body ltac:(apply (rk_small dims Dims);lia)) as [loc [Hi [Kl Runh]]].
    destruct (rk_decode3 dims Dims i Li) as [Ld [Lb [Lj Ei]]].
    remember (i/H/B)%nat as d;remember ((i/H) mod B)%nat as b;remember (i mod H)%nat as j;rewrite Ei in Hi|-*;clear Heqd Heqb Heqj Ei.
    rewrite (rk_flat_state dims) by assumption.
    assert (Hdm:memory_headers_equal m0 mc) by exact (memory_headers_equal_trans' _ _ _ HdT Hdc).
    destruct (OutT (T-1)%nat d b j ltac:(lia) Ld Lb Lj) as [Wo Vo].
    replace (Datatypes.S (T-1)) with T in Wo,Vo by lia.
    apply (RnnSerialMain.sm_hn_body cfg context Context ids dims Dims Vw Vbias Vgx Vh0 Vc0 Vout Vcn Vhn _ loc mc vals' mc' d b j (sm_hs T d b j) (sm_env_keep _ _ E2 Kl) Hi Ld Lb Lj
      (rs_view_headers _ _ _ _ _ _ _ Rout Hdm) (rs_view_headers _ _ _ _ _ _ _ Whn Hdm)
      ltac:(apply (rk_word_frame ms);[exact Wo|apply Frc,A2]) Vo Runh). }
  assert (FrameH:sm_frame mh).
  { let P:=constr:(fun (_:Z) m=> memory_headers_equal ms m /\ (forall a,a<>ahn -> m a=ms a) /\ sm_frame m) in
    match type of Lh with run_runtime_for ?fu _ _ ?bd _ _ _ _ _=_ =>
      pose proof (rs_unit_loop P fu bd 0 (Z.of_nat (D*B*H)) ms oh mh ltac:(lia)
        (conj (fun _=>eq_refl) (conj (fun _ _=>eq_refl) FrameT))) as LoopH end.
    assert (EndH:memory_headers_equal ms mh /\ (forall a,a<>ahn -> mh a=ms a) /\ sm_frame mh).
    { apply LoopH;[|exact Lh]. intros z mc vs next Range [Headers[Other Frame]] Body.
      replace z with (Z.of_nat (Z.to_nat z)) in Body by lia.
      rewrite (StepH (Z.to_nat z) mc vs next ltac:(lia) Headers Other Body).
      split;[eapply memory_headers_equal_trans';[exact Headers|apply store_word_headers]|]. split.
      - intros a Ne;rewrite store_word_other_allocation by exact Ne;apply Other,Ne.
      - intros a off Outside. rewrite sc_store_word_frame by (apply (proj2 Outside);lia).
        apply Frame,Outside. }
    exact (proj2 (proj2 EndH)). }
  destruct (rk_fill cfg ahn _ _ _ (D*B*H) ms oh mh (rk_present _ _ _ HdT (rk_view_present _ _ _ _ _ _ Whn)) StepH Lh) as [HdH [FrH WH]].
  split;[exact (memory_headers_equal_trans' _ _ _ HdT HdH)|split;[exact FrameH|split;[|split]]].
  - intros a N1 N2;rewrite (FrH a N1);exact (FrT a N2).
  - intros g' d b j Lg' Ld Lb Lj;destruct (OutT g' d b j Lg' Ld Lb Lj) as [W V];split;[|exact V].
    apply (rk_word_frame ms);[exact W|apply FrH,A2].
  - intros d b j Ld Lb Lj.
    destruct (rk_cell_facts dims Dims d b j 0 0 Ld Lb Lj T0 G0) as [_ [_ [_ [_ [_ [F6 _]]]]]].
    pose proof (WH _ F6) as W;rewrite (rk_flat_state dims) in W by assumption;exact W.
Qed.
End Main.
