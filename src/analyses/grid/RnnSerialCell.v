(** * The cell iteration of the scratch-free RNN source (M11, B3), LSTM form.

    One iteration of the cell loop for the cell (d, b, j) at step g: the index prologue
    ([t = rn_time d g], the previous row [tp], [first = (g == 0)]), per gate the two folds
    over the h words of the step (h0 or the out row of step g-1, [st_q_run]), the bias and
    gx loads, then the c word (c0 or cn, [st_choose_run]), the gate bodies (each storing its
    activation into out[coi]), the cell body, and the out and cn stores. Model: M10's
    [rk_cell_body] (RnnSourceLstm.v). *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Arith.Arith Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeTypes RuntimeMemory
 Structured RuntimeStructured StructuredIR FloatingBits FloatingCompute FloatingValue FloatingOps.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref AddressBinding LaunchContext AccessEvents OrderedTileGemm.
From Kcert.Analyses.integer Require Import SubgroupSourceExecution.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate Tf32SourceSteps Tf32SourceFold Tf32SourceIteration.
From Kcert.Analyses.phases Require Import PhaseRun ViewAccess WordMemory.
From Kcert.Analyses.grid Require Import RnnStep RnnSourceRun RnnSourceTemplate RnnSourcePhases RnnSourceCell RnnSourceLstm
  RnnSerialTemplate RnnSerialSteps RnnSerialChain.
Import ListNotations.
Open Scope Z_scope.

(** ** Compare and select on index words *)
From Kcert.Analyses.phases Require Import PhaseRun.
Definition sc_outside_word (stored target:nat) (position off:Z) :=
  target<>stored \/ off<4*position \/ 4*position+4<=off.

Lemma sc_store_word_frame : forall cfg memory stored position raw target off,
 sc_outside_word stored target position off ->
 phase_cell (store_word memory stored position (flat_store_bytes cfg raw)) target off=phase_cell memory target off.
Proof.
 intros cfg memory stored position raw target off Outside.
 unfold phase_cell,store_word;destruct (memory stored) as [alloc|] eqn:At;[|reflexivity].
 destruct (Nat.eq_dec target stored) as [->|Different].
 - rewrite replace_allocation_same,At;cbn[allocation_cells with_cells]. apply write_bytes_frame.
   rewrite (proj1 (store_bytes_shape cfg raw));unfold sc_outside_word in Outside;lia.
 - rewrite replace_allocation_other by exact Different;reflexivity.
Qed.

Section Flags.
Variable cfg:byte_memory_config.
Variable context:thread_execution_context.
Hypothesis Context:check_execution_context Index64 context=Returned tt.

Lemma st_eq_step : forall fuel run r a b env memory local next (x y:nat),
  eval_instruction_in_context Index64 cfg context fuel run (ScalarInstruction r rt_eq [a;b]) env memory=Returned (local,next) ->
  env a=rk_index x -> env b=rk_index y ->
  bind_fresh env r (ScalarBinding (Bits (Integer W1) (if Nat.eqb x y then 1 else 0)))=Returned local /\ next=memory.
Proof.
  intros fuel run r a b env memory local next x y I Ha Hb.
  destruct (tc_scalar_instruction _ _ _ _ _ _ _ _ _ _ _ Context I) as [vs [v [L [E [B ->]]]]];clear I.
  cbn [lookup_scalars] in L;unfold rk_index in Ha,Hb;rewrite Ha,Hb in L;cbn [bind_execution] in L;injection L as <-.
  rewrite (tc_eval_compare _ rt_eq Eq _ _ _ _ eq_refl E) in B;cbn [compare_bits scalar_result rt_eq tc_op] in B.
  split;[|reflexivity].
  destruct (Nat.eqb x y) eqn:Exy.
  - apply Nat.eqb_eq in Exy;subst y;rewrite Z.eqb_refl in B;exact B.
  - apply Nat.eqb_neq in Exy;replace (Z.of_nat x=?Z.of_nat y) with false in B by (symmetry;apply Z.eqb_neq;lia);exact B.
Qed.

Lemma st_select_step : forall fuel run r c a b env memory local next (f:bool) (x y:nat),
  eval_instruction_in_context Index64 cfg context fuel run (ScalarInstruction r rt_select [c;a;b]) env memory=Returned (local,next) ->
  env c=st_flag f -> env a=rk_index x -> env b=rk_index y -> Z.of_nat x<2^62 -> Z.of_nat y<2^62 ->
  bind_fresh env r (ScalarBinding (Bits Index (Z.of_nat (if f then x else y))))=Returned local /\ next=memory.
Proof.
  intros fuel run r c a b env memory local next f x y I Hc Ha Hb Sx Sy.
  destruct (tc_scalar_instruction _ _ _ _ _ _ _ _ _ _ _ Context I) as [vs [v [L [E [B ->]]]]];clear I.
  cbn [lookup_scalars] in L;unfold rk_index in Ha,Hb;unfold st_flag in Hc;rewrite Hc,Ha,Hb in L;cbn [bind_execution] in L;injection L as <-.
  rewrite (tc_eval_select _ rt_select _ _ _ _ _ _ eq_refl E) in B;cbn [scalar_result rt_select tc_op] in B.
  split;[|reflexivity].
  destruct f;cbn [Z.eqb] in B;rewrite rk_make_small in B by lia;exact B.
Qed.
End Flags.

Section Cell.
Variable cfg:byte_memory_config.
Variable context:thread_execution_context.
Hypothesis Context:check_execution_context Index64 context=Returned tt.
Variable ids:serial_ids.
Variable dims:rnn_dims.
Variable cell:rnn_cell.
Local Notation H:=(rn_hidden dims).
Local Notation B:=(rn_batch dims).
Local Notation S:=(rn_slices dims).
Local Notation N:=(rn_rows dims).
Local Notation D:=(rn_dirs dims).
Local Notation T:=(rn_steps dims).
Local Notation NG:=(rn_gates dims).
Local Notation KS:=(rn_ks dims).
Hypothesis Dims:rt_dims_okb dims=true.
Hypothesis Cellb:st_cellb ids dims cell=true.

Definition sc_consts (env:runtime_environment) := forall id v,In (id,v) (st_constants ids dims) -> env id=rk_index v.
Lemma sc_consts_keep : forall env env',sc_consts env -> tc_keeps env env' -> sc_consts env'.
Proof. intros env env' C K id v M;apply K,C,M. Qed.
Definition sc_const_list := [(si_zero ids,0%nat);(si_one ids,1%nat);(si_ks ids,KS);(si_slices ids,S);(si_batch ids,B);
  (si_hidden ids,H);(si_rows ids,N);(si_dirs ids,D);(si_last ids,(T-1)%nat);(si_steps ids,T);(si_cells ids,(D*B*H)%nat)].
Lemma sc_const_in : forall x v,In (x,v) sc_const_list -> In (x,v) (st_constants ids dims).
Proof. intros x v M;unfold st_constants;apply in_or_app;left;exact M. Qed.
Lemma sc_c : forall env x v,sc_consts env -> In (x,v) sc_const_list -> env x=rk_index v.
Proof. intros env x v C M;apply C,sc_const_in,M. Qed.

Definition sc_gate_default := Build_serial_gate_ids 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0.
Definition sc_gi i := nth i (si_gates ids) sc_gate_default.
Definition sc_gates := combine (si_gates ids) (rc_gates cell).

Lemma sc_cell_check : length (si_gates ids)=NG /\ length (rc_gates cell)=NG /\
  (forall i,(i<NG)%nat -> st_gate_okb (sc_gi i) (rk_gate cell i)=true) /\
  rc_acts cell=map rg_out (rc_gates cell) /\ rc_gx cell=[] /\
  (exists c,rc_c cell=Some c) /\ rc_h cell=None /\
  rs_closed (rt_cell_scope cell) (rc_body cell)=true /\
  In (rc_hout cell) (map rs_result (rc_body cell)) /\
  (exists c,rc_cout cell=Some c /\ In c (map rs_result (rc_body cell))).
Proof.
  pose proof Cellb as Ok;unfold st_cellb in Ok;repeat rewrite Bool.andb_true_iff in Ok.
  destruct Ok as [[[[[[[[[[L1 L2] Gates] Acts] Gx] Cb] Hb] Ls] Closed] Hout] Cout].
  apply Nat.eqb_eq in L1,L2.
  split;[exact L1|split;[exact L2|split;[|split;[|split;[|split;[|split;[|split;[exact Closed|split]]]]]]]].
  - intros i Lt;rewrite forallb_forall in Gates;apply (Gates (sc_gi i,rk_gate cell i)).
    unfold sc_gi,rk_gate;rewrite <-combine_nth by congruence;apply nth_In;rewrite length_combine;lia.
  - unfold tc_nat_listb in Acts;destruct (list_eq_dec Nat.eq_dec (rc_acts cell) (map rg_out (rc_gates cell)));[assumption|discriminate].
  - destruct (rc_gx cell);[reflexivity|discriminate].
  - destruct (rc_c cell) as [c|];[exists c;reflexivity|discriminate].
  - destruct (rc_h cell);[discriminate|reflexivity].
  - exact (rk_wf_in _ _ Hout).
  - destruct (rc_cout cell) as [c|];[|discriminate].
    exists c;split;[reflexivity|exact (rk_wf_in _ _ Cout)].
Qed.

Definition sc_gate_compatible (gi:serial_gate_ids) (gate:rnn_gate) :=
 let scope:=rg_gh gate::match rg_gx gate with Some x=>[x]|None=>[] end in
 rs_closed scope (rg_body gate)=true /\
 (forall x,rg_gx gate=Some x -> x=sgi_gx gi) /\ In (rg_out gate) (map rs_result (rg_body gate)++scope).

Lemma sc_lstm_gate_compatible : forall gi gate,st_gate_okb gi gate=true -> sc_gate_compatible gi gate.
Proof.
 intros gi gate Ok;unfold st_gate_okb in Ok;repeat rewrite andb_true_iff in Ok;destruct Ok as [[Closed Gx] Out].
 unfold sc_gate_compatible;split;[exact Closed|split].
 - intros x E;rewrite E in Gx;apply Nat.eqb_eq;exact Gx.
 - apply in_or_app;left;apply rk_wf_in;exact Out.
Qed.

Section GateCounts.
Hypothesis IdCount:length (si_gates ids)=NG.
Hypothesis GateCount:length (rc_gates cell)=NG.
Lemma sc_offset_in_general : forall k,(k<NG)%nat -> In (sgi_offset (sc_gi k),(k*H)%nat) (st_constants ids dims).
Proof.
  intros k Lt;pose proof IdCount as L1;unfold st_constants;apply in_or_app;right.
  apply (rk_combine_in _ _ k);[apply map_nth_error;unfold sc_gi;apply nth_error_nth';lia|].
  rewrite nth_error_map;rewrite (nth_error_nth' _ 0%nat) by (rewrite length_seq;exact Lt);rewrite seq_nth by exact Lt;reflexivity.
Qed.
Lemma sc_gates_nth_general : forall k,(k<NG)%nat -> skipn k sc_gates=(sc_gi k,rk_gate cell k)::skipn (Datatypes.S k) sc_gates.
Proof.
  intros k Lt;pose proof IdCount as L1;pose proof GateCount as L2.
  rewrite (rk_skipn_nth _ _ (sc_gate_default,rn_default_gate)) by (unfold sc_gates;rewrite length_combine;lia).
  unfold sc_gates at 1;rewrite combine_nth by congruence;reflexivity.
Qed.
Lemma sc_gates_end_general : skipn NG sc_gates=[].
Proof. pose proof IdCount as L1;pose proof GateCount as L2;apply rk_skipn_all;unfold sc_gates;rewrite length_combine;lia. Qed.

(** The gh word of gate [i] of the cell (d, b, j) over the h words [hword]. *)
Definition sc_gh w bias d j hword (i:nat) :=
  gt_binary_word ComputeAdd (st_total dims w ((d*N+(i*H+j))*H) hword) (bias (d*N+(i*H+j))%nat).

Lemma sc_gate_loads_general : forall n k fuel env memory result rest (d b j t sb pb:nat) (f:bool) Vw Vbias Vgx Vh0 Vout
    (w bias gx hword:nat->Z),
  (n+k=NG)%nat -> sc_consts env -> env (si_fzero ids)=Some (rs_word_binding 0) ->
  env (si_cj ids)=rk_index j -> env (si_cdn ids)=rk_index (d*N) ->
  env (si_cgxb ids)=rk_index (((t*B+b)*D+d)*N) ->
  env (si_sbase ids)=rk_index sb -> env (si_pbase ids)=rk_index pb -> env (si_first ids)=st_flag f ->
  env (si_w ids)=Some (FloatingMemrefBinding Binary32 Vw) -> env (si_bias ids)=Some (FloatingMemrefBinding Binary32 Vbias) ->
  env (si_gx ids)=Some (FloatingMemrefBinding Binary32 Vgx) -> env (si_h0 ids)=Some (FloatingMemrefBinding Binary32 Vh0) ->
  env (si_out ids)=Some (FloatingMemrefBinding Binary32 Vout) ->
  rs_view cfg context ReadAccess memory Vw (Z.of_nat (D*N*H)) -> rk_words cfg memory Vw (D*N*H) w ->
  rs_view cfg context ReadAccess memory Vbias (Z.of_nat (D*N)) -> rk_words cfg memory Vbias (D*N) bias ->
  rs_view cfg context ReadAccess memory Vgx (Z.of_nat (T*B*D*N)) -> rk_words cfg memory Vgx (T*B*D*N) gx ->
  st_hwords cfg context dims memory f Vh0 Vout sb pb H hword ->
  (d<D)%nat -> (b<B)%nat -> (j<H)%nat -> (t<T)%nat -> (sb+H<=D*B*H)%nat -> (pb+H<=T*B*D*H)%nat ->
  eval_region_in_context fuel Index64 cfg context YieldExit []
    (rs_prepend (concat (map (fun entry=>st_gate_loads ids (fst entry) (snd entry)) (skipn k sc_gates))) rest) env memory=Returned result ->
  exists fuel' env',eval_region_in_context fuel' Index64 cfg context YieldExit [] rest env' memory=Returned result /\ tc_keeps env env' /\
    forall i,(k<=i<NG)%nat -> env' (rg_gh (rk_gate cell i))=Some (rs_word_binding (sc_gh w bias d j hword i)) /\
      env' (sgi_gx (sc_gi i))=Some (rs_word_binding (gx (rn_gx_index dims t b d (i*H+j)))).
Proof.
  induction n as [|n IH];intros k fuel env memory result rest d b j t sb pb f Vw Vbias Vgx Vh0 Vout w bias gx hword Nk Consts Hf
    Hj Hdn Hgxb Hsb Hpb Hfirst Hw Hbias Hgx Hh0 Hout Rw Ww Rb Wb Rgx Wgx Hh Ld Lb Lj Lt Lsb Lpb Run.
  - replace k with NG in Run by lia;rewrite sc_gates_end_general in Run;cbn [map concat rs_prepend] in Run.
    exists fuel,env;split;[exact Run|split;[intros x v K;exact K|intros i Li;lia]].
  - assert (Lk:(k<NG)%nat) by lia;destruct result as [rv rm].
    rewrite (sc_gates_nth_general k Lk) in Run;cbn [map concat fst snd] in Run;rewrite rs_prepend_app in Run.
    unfold st_gate_loads in Run;cbn [rs_prepend] in Run;unfold rt_add,rt_mul in Run.
    destruct (rk_cell_facts dims Dims d b j t k Ld Lb Lj Lt Lk) as [F1 [F2 [F3 [F4 [F5 [F6 [F7 [F8 [F9 [F10 [F11 [F12 [F13 [F14 F15]]]]]]]]]]]]]].
    pose proof (rk_caps dims) as [C1 [C2 [C3 [C4 [C5 C6]]]]].
    assert (WR:((d*N+(k*H+j))*H+H<=D*N*H)%nat).
    { replace ((d*N+(k*H+j))*H+H)%nat with ((d*N+(k*H+j)+1)*H)%nat by ring;apply Nat.mul_le_mono_r;lia. }
    assert (DNH:(D*N*1<=D*N*H)%nat) by (apply Nat.mul_le_mono_l;destruct (rk_dims dims Dims) as [_ [H0 _]];lia).
    pose proof (Consts _ _ (sc_offset_in_general k Lk)) as Hoff.
    pose proof (sc_c _ (si_hidden ids) H Consts ltac:(cbn;tauto)) as Khid.
    pose proof (sc_c _ (si_zero ids) 0%nat Consts ltac:(cbn;tauto)) as Kzero.
    pose proof (sc_c _ (si_one ids) 1%nat Consts ltac:(cbn;tauto)) as Kone.
    pose proof (sc_c _ (si_ks ids) KS Consts ltac:(cbn;tauto)) as Kks.
    pose proof (sc_c _ (si_slices ids) S Consts ltac:(cbn;tauto)) as Ksl.
    assert (Kp:tc_keeps env env) by (intros x v K;exact K).
    unfold rk_index in *;unfold st_flag in Hfirst.
    rk_istep Context dims Dims Run.
    rk_istep Context dims Dims Run.
    rk_istep Context dims Dims Run.
    rs_head Run.
    destruct (st_q_run cfg context Context ids dims Dims _ _ _ _ _ (sc_gi k) ((d*N+(k*H+j))*H) sb pb f w hword Vw Vh0 Vout
      ltac:(eassumption) ltac:(eassumption) ltac:(eassumption) ltac:(eassumption) ltac:(eassumption) ltac:(eassumption)
      ltac:(eassumption) ltac:(eassumption) ltac:(eassumption) ltac:(eassumption) ltac:(eassumption) ltac:(eassumption)
      Rw Ww Hh WR Lsb Lpb I) as [-> [Htot Keep]];clear I.
    match type of Keep with forall x v,?e x=Some v -> ?e' x=Some v=>change (tc_keeps e e') in Keep end.
    rk_transport Keep.
    rs_head Run;destruct (rs_load _ _ Context _ _ _ _ _ _ _ _ _ _ _ (Z.of_nat (d*N+(k*H+j))) (bias (d*N+(k*H+j))%nat) I Rb
      ltac:(lia) ltac:(eassumption) ltac:(eassumption) (proj1 (Wb _ F2)) (proj2 (Wb _ F2))) as [Bl ->];clear I.
    rk_track Bl;rs_keep Bl.
    rs_head Run;destruct (tc_floating_instruction _ _ _ _ _ _ _ _ _ _ _ Context I) as [vs [v [L [V [Bg ->]]]]];clear I.
    cbn [lookup_bindings] in L;repeat match type of L with context[?g ?x] =>
      match goal with Hx:g x=Some _ |- _=>rewrite Hx in L end end.
    cbn [bind_execution] in L;injection L as <-.
    apply rs_add_eval in V;[subst v|unfold st_total;apply rk_fold_valid;[intros;apply rs_add_valid|exact rs_zero_valid]|exact (proj2 (Wb _ F2))].
    rk_track Bg;rs_keep Bg.
    rk_istep Context dims Dims Run.
    assert (GXI:(rn_gx_index dims t b d (k*H+j)<T*B*D*N)%nat) by (unfold rn_gx_index;lia).
    rs_head Run;destruct (rs_load _ _ Context _ _ _ _ _ _ _ _ _ _ _ (Z.of_nat (rn_gx_index dims t b d (k*H+j))) (gx (rn_gx_index dims t b d (k*H+j)))
      I Rgx ltac:(lia) ltac:(eassumption) ltac:(unfold rn_gx_index;eassumption)
      (proj1 (Wgx _ GXI)) (proj2 (Wgx _ GXI))) as [Bl ->];clear I.
    rk_track Bl;rs_keep Bl.
    match goal with Kp:tc_keeps env ?cur |- _=>
      destruct (IH (Datatypes.S k) _ cur memory (rv,rm) rest d b j t sb pb f Vw Vbias Vgx Vh0 Vout w bias gx hword ltac:(lia)
        (sc_consts_keep _ _ Consts Kp) ltac:(eassumption)
        ltac:(eassumption) ltac:(eassumption) ltac:(eassumption) ltac:(eassumption) ltac:(eassumption) ltac:(eassumption)
        ltac:(eassumption) ltac:(eassumption) ltac:(eassumption) ltac:(eassumption) ltac:(eassumption)
        Rw Ww Rb Wb Rgx Wgx Hh Ld Lb Lj Lt Lsb Lpb Run) as [f' [env' [Run' [Keep' Facts]]]];
      exists f',env';split;[exact Run'|split;[exact (tc_keeps_trans _ _ _ Kp Keep')|]] end.
    intros i Li;destruct (Nat.eq_dec i k) as [->|Ne];[|apply Facts;lia].
    split;apply Keep';[unfold sc_gh|];eassumption.
Qed.

Lemma sc_gates_skip_general : forall k,(k<NG)%nat -> skipn k (rc_gates cell)=rk_gate cell k::skipn (Datatypes.S k) (rc_gates cell).
Proof. intros k Lt;pose proof GateCount as L2;apply rk_skipn_nth;lia. Qed.
Lemma sc_gates_skip_end_general : skipn NG (rc_gates cell)=[].
Proof. pose proof GateCount as L2;apply rk_skipn_all;lia. Qed.

Hypothesis GateSource:forall k,(k<NG)%nat -> sc_gate_compatible (sc_gi k) (rk_gate cell k).
(** The gate bodies; each stores its activation into out[coi]. *)
Lemma sc_gate_bodies_general : forall n k fuel env memory result rest (coi:nat) Vout m0 (ghw gxw:nat->Z),
  (n+k=NG)%nat ->
  env (si_out ids)=Some (FloatingMemrefBinding Binary32 Vout) -> env (si_coi ids)=rk_index coi ->
  rs_view cfg context WriteAccess m0 Vout (Z.of_nat (T*B*D*H)) -> memory_headers_equal m0 memory -> (coi<T*B*D*H)%nat ->
  (forall i,(k<=i<NG)%nat -> env (rg_gh (rk_gate cell i))=Some (rs_word_binding (ghw i)) /\
     env (sgi_gx (sc_gi i))=Some (rs_word_binding (gxw i))) ->
  eval_region_in_context fuel Index64 cfg context YieldExit [] (rs_prepend (concat (map (fun gate=>rg_body gate++
    [StoreInstruction (si_out ids) (rg_out gate) [si_coi ids]]) (skipn k (rc_gates cell)))) rest) env memory=Returned result ->
  exists fuel' env' m',eval_region_in_context fuel' Index64 cfg context YieldExit [] rest env' m'=Returned result /\ tc_keeps env env' /\
    memory_headers_equal memory m' /\ (forall a,a<>view_allocation Vout -> m' a=memory a) /\
    (forall target off,sc_outside_word (view_allocation Vout) target (Z.of_nat coi) off -> phase_cell m' target off=phase_cell memory target off) /\
    (forall p bytes,p<>Z.of_nat coi -> word_at memory (view_allocation Vout) p bytes -> word_at m' (view_allocation Vout) p bytes) /\
    forall i,(k<=i<NG)%nat -> env' (rg_out (rk_gate cell i))=Some (rs_word_binding (rn_gate_word (config_hardware cfg) (rk_gate cell i) (ghw i) (gxw i))).
Proof.
  induction n as [|n IH];intros k fuel env memory result rest coi Vout m0 ghw gxw Nk Hout Hcoi Wout Hdr Lcoi Facts Run.
  - replace k with NG in Run by lia;rewrite sc_gates_skip_end_general in Run;cbn [map concat rs_prepend] in Run.
    exists fuel,env,memory;split;[exact Run|split;[intros x v K;exact K|split;[intros a;reflexivity|split;[reflexivity|split;
      [intros;reflexivity|split;[intros p bytes _ W;exact W|intros i Li;lia]]]]]].
  - assert (Lk:(k<NG)%nat) by lia;destruct result as [rv rm].
    destruct (GateSource k Lk) as [Closed [Gx Out]].
    rewrite (sc_gates_skip_general k Lk) in Run;cbn [map concat] in Run;rewrite !rs_prepend_app in Run.
    destruct (Facts k (conj (Nat.le_refl k) Lk)) as [Fgh Fgx].
    set (inputs:=rn_gate_inputs (rk_gate cell k) (ghw k) (gxw k)).
    assert (Bound:forall x w,In (x,w) inputs -> env x=Some (rs_word_binding w)).
    { intros x w M;unfold inputs,rn_gate_inputs in M.
      destruct (rg_gx (rk_gate cell k)) as [y|] eqn:Gy.
      - specialize (Gx y eq_refl);subst y;cbn in M;destruct M as [E|[E|[]]];injection E as <- <-;assumption.
      - cbn in M;destruct M as [E|[]];injection E as <- <-;exact Fgh. }
    assert (Scope:map fst inputs=rg_gh (rk_gate cell k)::match rg_gx (rk_gate cell k) with Some x=>[x]|None=>[] end).
    { unfold inputs,rn_gate_inputs;destruct (rg_gx (rk_gate cell k));reflexivity. }
    destruct (rs_body_run_keep _ _ _ _ _ _ _ _ _ _ _ (rs_bind inputs) Context Run Closed
      ltac:(intros id M;apply (rs_bind_agree' _ _ Bound);rewrite Scope;exact M)) as [f1 [e1 [pe1 [Eval [Agree [K1 Run1]]]]]].
    cbn [rs_prepend] in Run1;rs_head Run1.
    destruct (rs_store_bound _ _ _ _ _ _ _ _ _ _ _ _ Context I (K1 _ _ Hout)) as [wv [Hv Vv]].
    destruct (rs_store _ _ Context _ _ _ _ _ _ _ _ _ _ _ (Z.of_nat coi) wv I (rs_view_headers _ _ _ _ _ _ _ Wout Hdr)
      ltac:(lia) (K1 _ _ Hout) (K1 _ _ Hcoi) Hv Vv) as [-> ->];clear I.
    assert (Word:rn_gate_word (config_hardware cfg) (rk_gate cell k) (ghw k) (gxw k)=wv).
    { unfold rn_gate_word,rs_body_word;fold inputs;rewrite Eval;unfold rs_word.
      rewrite <-(Agree (rg_out (rk_gate cell k))),Hv;[reflexivity|].
      exact Out. }
    destruct (IH (Datatypes.S k) _ e1 _ (rv,rm) rest coi Vout m0 ghw gxw ltac:(lia) (K1 _ _ Hout) (K1 _ _ Hcoi) Wout
      (memory_headers_equal_trans' _ _ _ Hdr (store_word_headers _ _ _ _)) Lcoi
      ltac:(intros i Li;destruct (Facts i ltac:(lia)) as [A1 A2];split;apply K1;assumption) Run1)
      as [f' [env' [m' [Run' [Keep [Hdr' [Frame [ByteFrame [Pres Outs]]]]]]]]].
    exists f',env',m';split;[exact Run'|split;[exact (tc_keeps_trans _ _ _ K1 Keep)|split;[|split;[|split;[|split]]]]].
    + exact (memory_headers_equal_trans' _ _ _ (store_word_headers _ _ _ _) Hdr').
    + intros a Ne;rewrite (Frame a Ne);apply store_word_other_allocation,Ne.
    + intros target off Outside;rewrite (ByteFrame target off Outside);apply sc_store_word_frame,Outside.
    + intros p bytes Ne W;apply Pres;[exact Ne|].
      apply word_at_store_other;[exact (proj1 (store_bytes_shape cfg _))|right;exact Ne|exact W].
    + intros i Li;destruct (Nat.eq_dec i k) as [->|Ne];[|apply Outs;lia].
      rewrite Word;apply Keep,Hv.
Qed.

(** The row read at step g: [tp = rn_time d (g-1)] for g >= 1 (any row below T at g = 0). *)
End GateCounts.

Definition sc_offset_in := sc_offset_in_general (proj1 sc_cell_check).
Definition sc_gates_nth := sc_gates_nth_general (proj1 sc_cell_check) (proj1 (proj2 sc_cell_check)).
Definition sc_gates_end := sc_gates_end_general (proj1 sc_cell_check) (proj1 (proj2 sc_cell_check)).
Definition sc_gate_loads := sc_gate_loads_general (proj1 sc_cell_check) (proj1 (proj2 sc_cell_check)).
Definition sc_gates_skip := sc_gates_skip_general (proj1 sc_cell_check) (proj1 (proj2 sc_cell_check)).
Definition sc_gates_skip_end := sc_gates_skip_end_general (proj1 sc_cell_check) (proj1 (proj2 sc_cell_check)).
Definition sc_gate_bodies := sc_gate_bodies_general (proj1 sc_cell_check) (proj1 (proj2 sc_cell_check))
 (fun k L=>sc_lstm_gate_compatible _ _ (proj1 (proj2 (proj2 sc_cell_check)) k L)).

Definition sc_prev (d g:nat) := let gm:=((g+(T-1)) mod T)%nat in if Nat.eqb d 0 then gm else (T-1-gm)%nat.
Lemma sc_prev_lt : forall d g,(sc_prev d g<T)%nat.
Proof.
  intros d g;destruct (rk_dims dims Dims) as [_ [_ [_ [_ [T0 _]]]]].
  pose proof (Nat.mod_upper_bound (g+(T-1)) T ltac:(lia));unfold sc_prev;destruct (Nat.eqb d 0);lia.
Qed.
Lemma sc_prev_time : forall d g,(1<=g<T)%nat -> sc_prev d g=rn_time dims d (g-1).
Proof.
  intros d g L;unfold sc_prev,rn_time.
  replace ((g+(T-1)) mod T)%nat with (g-1)%nat;[reflexivity|].
  replace (g+(T-1))%nat with ((g-1)+1*T)%nat by lia;rewrite Nat.Div0.mod_add;symmetry;apply Nat.mod_small;lia.
Qed.
Lemma sc_small2 : (2*T<=rk_max dims)%nat.
Proof.
  destruct (rk_dims dims Dims) as [_ [_ [B0 _]]];unfold rk_max.
  apply (Nat.le_trans _ ((T+1)*(1+1)*1*1*1*1));[lia|repeat apply Nat.mul_le_mono;lia].
Qed.

Ltac sc_istep Context dims Dims Run :=
  rs_head Run;
  match goal with I:eval_instruction_in_context _ _ _ _ _ (ScalarInstruction _ (tc_index_op _) [?a;?b]) ?env _=Returned _ |- _=>
   match goal with Ha:env a=Some (ScalarBinding (Bits Index (Z.of_nat ?x))),Hb:env b=Some (ScalarBinding (Bits Index (Z.of_nat ?y))) |- _=>
    let B:=fresh "B" in let E:=fresh "E" in
    destruct (rs_nat_scalar _ _ _ _ _ _ _ _ _ _ _ _ x y Context I Ha Hb ltac:(cbn;tauto) ltac:(intros;first [discriminate|lia])
      ltac:(apply (rk_small dims Dims);cbn [rs_nat_value];lia)) as [B E];clear I;subst;cbn [rs_nat_value] in B;rk_track B;rs_keep B end end.

(** One cell iteration (d, b, j) at step [g]. *)
Lemma sc_cell_prefix : length (si_gates ids)=NG -> length (rc_gates cell)=NG ->
 forall fuel env memory result rest (d b j g:nat) Vw Vbias Vgx Vh0 Vout (w bias gx hword:nat->Z),
  sc_consts env -> env (si_fzero ids)=Some (rs_word_binding 0) ->
  env (si_ce ids)=rk_index ((d*B+b)*H+j) -> (d<D)%nat -> (b<B)%nat -> (j<H)%nat ->
  env (si_g ids)=rk_index g -> (g<T)%nat ->
  env (si_w ids)=Some (FloatingMemrefBinding Binary32 Vw) -> env (si_bias ids)=Some (FloatingMemrefBinding Binary32 Vbias) ->
  env (si_gx ids)=Some (FloatingMemrefBinding Binary32 Vgx) -> env (si_h0 ids)=Some (FloatingMemrefBinding Binary32 Vh0) ->
  env (si_out ids)=Some (FloatingMemrefBinding Binary32 Vout) ->
  rs_view cfg context ReadAccess memory Vw (Z.of_nat (D*N*H)) -> rk_words cfg memory Vw (D*N*H) w ->
  rs_view cfg context ReadAccess memory Vbias (Z.of_nat (D*N)) -> rk_words cfg memory Vbias (D*N) bias ->
  rs_view cfg context ReadAccess memory Vgx (Z.of_nat (T*B*D*N)) -> rk_words cfg memory Vgx (T*B*D*N) gx ->
  st_hwords cfg context dims memory (Nat.eqb g 0) Vh0 Vout ((d*B+b)*H) (((sc_prev d g*B+b)*D+d)*H) H hword ->
  eval_region_in_context fuel Index64 cfg context YieldExit []
   (rs_prepend (st_cell_index ids) (rs_prepend (concat (map (fun entry=>st_gate_loads ids (fst entry) (snd entry)) sc_gates)) rest)) env memory=Returned result ->
  exists fuel' local,eval_region_in_context fuel' Index64 cfg context YieldExit [] rest local memory=Returned result /\
   tc_keeps env local /\ local (si_cj ids)=rk_index j /\ local (si_coi ids)=rk_index (rn_out_index dims (rn_time dims d g) b d j) /\
   local (si_sbase ids)=rk_index ((d*B+b)*H) /\ local (si_pbase ids)=rk_index (((sc_prev d g*B+b)*D+d)*H) /\
   local (si_first ids)=st_flag (Nat.eqb g 0) /\
   forall i,(i<NG)%nat -> local (rg_gh (rk_gate cell i))=Some (rs_word_binding (sc_gh w bias d j hword i)) /\
     local (sgi_gx (sc_gi i))=Some (rs_word_binding (gx (rn_gx_index dims (rn_time dims d g) b d (i*H+j)))).
Proof.
 intros IdCount GateCount fuel env memory [vals final] rest d b j g Vw Vbias Vgx Vh0 Vout w bias gx hword
   Consts Hf He Ld Lb Lj Hg Lg Hw Hbias Hgx Hh0 Hout Rw Ww Rb Wb Rgx Wgx Hh Run.
  destruct (rk_dims dims Dims) as [G0 [H0 [B0 [S0 [T0 [D0 [D2 [SK _]]]]]]]].
  assert (Lt:(rn_time dims d g<T)%nat) by (unfold rn_time;destruct (Nat.eqb d 0);lia).
  pose proof (sc_prev_lt d g) as Lp.
  destruct (rk_cell_facts dims Dims d b j (rn_time dims d g) 0 Ld Lb Lj Lt G0) as [F1 [F2 [F3 [F4 [F5 [F6 [F7 [F8 [F9 [F10 [F11 [F12 [F13 [F14 F15]]]]]]]]]]]]]].
  destruct (rk_cell_facts dims Dims d b j (sc_prev d g) 0 Ld Lb Lj Lp G0) as [_ [_ [_ [P4 [P5 [_ [P7 [P8 _]]]]]]]].
  pose proof (rk_caps dims) as [C1 [C2 [C3 [C4 [C5 C6]]]]].
  pose proof sc_small2 as C7.
  match type of Run with context[rs_prepend (st_cell_index ids) ?r]=>set (REST:=r) in Run end.
  unfold st_cell_index in Run;cbn [rs_prepend] in Run;unfold rt_rem,rt_div,rt_mul,rt_add,rt_sub in Run.
  pose proof (sc_c _ (si_hidden ids) H Consts ltac:(cbn;tauto)) as Khid.
  pose proof (sc_c _ (si_batch ids) B Consts ltac:(cbn;tauto)) as Kbat.
  pose proof (sc_c _ (si_last ids) (T-1) Consts ltac:(cbn;tauto)) as Klast.
  pose proof (sc_c _ (si_steps ids) T Consts ltac:(cbn;tauto)) as Ksteps.
  pose proof (sc_c _ (si_zero ids) 0 Consts ltac:(cbn;tauto)) as Kzero.
  pose proof (sc_c _ (si_dirs ids) D Consts ltac:(cbn;tauto)) as Kdirs.
  pose proof (sc_c _ (si_rows ids) N Consts ltac:(cbn;tauto)) as Krows.
  assert (Kp:tc_keeps env env) by (intros x v K;exact K).
  unfold rk_index in *.
  assert (X1:((d+1)*B<=D*B)%nat) by (apply Nat.mul_le_mono_r;lia).
  assert (X2:(D*B*1<=D*B*H)%nat) by (apply Nat.mul_le_mono_l;lia).
  pose proof (rk_mod_rad (d*B+b) H j Lj) as M1;pose proof (rk_div_rad (d*B+b) H j Lj) as M2.
  pose proof (rk_mod_rad d B b Lb) as M3;pose proof (rk_div_rad d B b Lb) as M4.
  sc_istep Context dims Dims Run;rewrite M1 in *.
  sc_istep Context dims Dims Run;rewrite M2 in *.
  sc_istep Context dims Dims Run;rewrite M3 in *.
  sc_istep Context dims Dims Run;rewrite M4 in *.
  sc_istep Context dims Dims Run.
  rs_head Run;destruct (st_eq_step cfg context Context _ _ _ _ _ _ _ _ _ d 0 I ltac:(eassumption) ltac:(eassumption)) as [Bz ->];clear I.
  rk_track Bz;rs_keep Bz.
  rs_head Run;destruct (st_select_step cfg context Context _ _ _ _ _ _ _ _ _ _ (Nat.eqb d 0) g (T-1-g) I ltac:(eassumption)
    ltac:(eassumption) ltac:(eassumption) ltac:(apply (rk_small dims Dims);lia) ltac:(apply (rk_small dims Dims);lia)) as [Bt ->];clear I.
  change (if Nat.eqb d 0 then g else T-1-g)%nat with (rn_time dims d g) in Bt.
  rk_track Bt;rs_keep Bt.
  sc_istep Context dims Dims Run.
  pose proof (Nat.mod_upper_bound (g+(T-1)) T ltac:(lia)) as GM.
  sc_istep Context dims Dims Run.
  sc_istep Context dims Dims Run.
  rs_head Run;destruct (st_select_step cfg context Context _ _ _ _ _ _ _ _ _ _ (Nat.eqb d 0) ((g+(T-1)) mod T) (T-1-(g+(T-1)) mod T) I
    ltac:(eassumption) ltac:(eassumption) ltac:(eassumption) ltac:(apply (rk_small dims Dims);lia) ltac:(apply (rk_small dims Dims);lia))
    as [Bp ->];clear I.
  change (if Nat.eqb d 0 then (g+(T-1)) mod T else T-1-(g+(T-1)) mod T)%nat with (sc_prev d g) in Bp.
  rk_track Bp;rs_keep Bp.
  rs_head Run;destruct (st_eq_step cfg context Context _ _ _ _ _ _ _ _ _ g 0 I ltac:(eassumption) ltac:(eassumption)) as [Bf ->];clear I.
  rk_track Bf;rs_keep Bf.
  do 16 sc_istep Context dims Dims Run.
  subst REST.
  assert (Lsb:((d*B+b)*H+H<=D*B*H)%nat) by (replace ((d*B+b)*H+H)%nat with ((d*B+b+1)*H)%nat by ring;apply Nat.mul_le_mono_r;lia).
  assert (Lpb:(((sc_prev d g*B+b)*D+d)*H+H<=T*B*D*H)%nat)
    by (replace (((sc_prev d g*B+b)*D+d)*H+H)%nat with (((sc_prev d g*B+b)*D+d+1)*H)%nat by ring;apply Nat.mul_le_mono_r;lia).
  change sc_gates with (skipn 0 sc_gates) in Run.
  match goal with Kp:tc_keeps env ?cur |- _=>
    destruct (sc_gate_loads_general IdCount GateCount NG 0%nat _ cur memory _ _ d b j (rn_time dims d g) ((d*B+b)*H) (((sc_prev d g*B+b)*D+d)*H) (Nat.eqb g 0)
      Vw Vbias Vgx Vh0 Vout w bias gx hword ltac:(lia) (sc_consts_keep _ _ Consts Kp)
      ltac:(eassumption) ltac:(eassumption) ltac:(eassumption) ltac:(eassumption) ltac:(eassumption) ltac:(eassumption)
      ltac:(unfold st_flag;eassumption) ltac:(eassumption) ltac:(eassumption) ltac:(eassumption) ltac:(eassumption) ltac:(eassumption)
      Rw Ww Rb Wb Rgx Wgx Hh Ld Lb Lj Lt Lsb Lpb Run) as [fL [eL [Run2 [KLd LF]]]] end.
  clear Run;rename Run2 into Run;rk_transport KLd.
  exists fL,eL;split;[exact Run|split;[eassumption|]].
  unfold rn_out_index,st_flag;repeat split;try eassumption;intros;apply LF;lia.
Qed.

Lemma sc_cell_body : forall fuel env memory vals final (d b j g:nat) Vw Vbias Vgx Vh0 Vc0 Vout Vcn (w bias gx hword:nat->Z) cw,
  sc_consts env -> env (si_fzero ids)=Some (rs_word_binding 0) ->
  env (si_ce ids)=rk_index ((d*B+b)*H+j) -> (d<D)%nat -> (b<B)%nat -> (j<H)%nat ->
  env (si_g ids)=rk_index g -> (g<T)%nat ->
  env (si_w ids)=Some (FloatingMemrefBinding Binary32 Vw) -> env (si_bias ids)=Some (FloatingMemrefBinding Binary32 Vbias) ->
  env (si_gx ids)=Some (FloatingMemrefBinding Binary32 Vgx) -> env (si_h0 ids)=Some (FloatingMemrefBinding Binary32 Vh0) ->
  env (si_c0 ids)=Some (FloatingMemrefBinding Binary32 Vc0) -> env (si_out ids)=Some (FloatingMemrefBinding Binary32 Vout) ->
  env (si_cn ids)=Some (FloatingMemrefBinding Binary32 Vcn) ->
  rs_view cfg context ReadAccess memory Vw (Z.of_nat (D*N*H)) -> rk_words cfg memory Vw (D*N*H) w ->
  rs_view cfg context ReadAccess memory Vbias (Z.of_nat (D*N)) -> rk_words cfg memory Vbias (D*N) bias ->
  rs_view cfg context ReadAccess memory Vgx (Z.of_nat (T*B*D*N)) -> rk_words cfg memory Vgx (T*B*D*N) gx ->
  st_hwords cfg context dims memory (Nat.eqb g 0) Vh0 Vout ((d*B+b)*H) (((sc_prev d g*B+b)*D+d)*H) H hword ->
  (g=0%nat -> rs_view cfg context ReadAccess memory Vc0 (Z.of_nat (D*B*H)) /\
     word_at memory (view_allocation Vc0) (Z.of_nat ((d*B+b)*H+j)) (flat_store_bytes cfg cw)) ->
  (g<>0%nat -> rs_view cfg context ReadAccess memory Vcn (Z.of_nat (D*B*H)) /\
     word_at memory (view_allocation Vcn) (Z.of_nat ((d*B+b)*H+j)) (flat_store_bytes cfg cw)) -> rs_valid cw ->
  rs_view cfg context WriteAccess memory Vout (Z.of_nat (T*B*D*H)) -> rs_view cfg context WriteAccess memory Vcn (Z.of_nat (D*B*H)) ->
  eval_region_in_context fuel Index64 cfg context YieldExit [] (st_cell_body ids cell) env memory=Returned (vals,final) ->
  let gxw:=fun i=>gx (rn_gx_index dims (rn_time dims d g) b d (i*H+j)) in
  let acts:=map (fun i=>rn_gate_word (config_hardware cfg) (rk_gate cell i) (sc_gh w bias d j hword i) (gxw i)) (seq 0 NG) in
  let h':=rn_cell_h (config_hardware cfg) cell acts gxw cw 0 in
  let c':=rn_cell_c (config_hardware cfg) cell acts gxw cw 0 in
  rs_valid h' /\ rs_valid c' /\ exists m1,memory_headers_equal memory m1 /\ (forall a,a<>view_allocation Vout -> m1 a=memory a) /\
    (forall target off,sc_outside_word (view_allocation Vout) target (Z.of_nat (rn_out_index dims (rn_time dims d g) b d j)) off -> phase_cell m1 target off=phase_cell memory target off) /\
    (forall p bytes,p<>Z.of_nat (rn_out_index dims (rn_time dims d g) b d j) ->
      word_at memory (view_allocation Vout) p bytes -> word_at m1 (view_allocation Vout) p bytes) /\
    final=store_word (store_word m1 (view_allocation Vout) (Z.of_nat (rn_out_index dims (rn_time dims d g) b d j)) (flat_store_bytes cfg h'))
      (view_allocation Vcn) (Z.of_nat ((d*B+b)*H+j)) (flat_store_bytes cfg c').
Proof.
  intros fuel env memory vals final d b j g Vw Vbias Vgx Vh0 Vc0 Vout Vcn w bias gx hword cw Consts Hf He Ld Lb Lj Hg Lg
    Hw Hbias Hgx Hh0 Hc0 Hout Hcn Rw Ww Rb Wb Rgx Wgx Hh Yc0 Ycn Vc Wout Wcn Run gxw acts h' c'.
  destruct sc_cell_check as [L1 [L2 [Gates [Acts [GxNil [[cid Hc] [Hhn [Closed [Hout_in [cout [Hcout Cout_in]]]]]]]]]]].
  destruct (rk_dims dims Dims) as [G0 [H0 [B0 [S0 [T0 [D0 [D2 [SK _]]]]]]]].
  assert (Lt:(rn_time dims d g<T)%nat) by (unfold rn_time;destruct (Nat.eqb d 0);lia).
  pose proof (sc_prev_lt d g) as Lp.
  destruct (rk_cell_facts dims Dims d b j (rn_time dims d g) 0 Ld Lb Lj Lt G0) as [F1 [F2 [F3 [F4 [F5 [F6 [F7 [F8 [F9 [F10 [F11 [F12 [F13 [F14 F15]]]]]]]]]]]]]].
  destruct (rk_cell_facts dims Dims d b j (sc_prev d g) 0 Ld Lb Lj Lp G0) as [_ [_ [_ [P4 [P5 [_ [P7 [P8 _]]]]]]]].
  pose proof (rk_caps dims) as [C1 [C2 [C3 [C4 [C5 C6]]]]].
  pose proof sc_small2 as C7.
  unfold st_cell_body,st_cell_straight in Run;rewrite !rs_prepend_app in Run.
  match type of Run with context[rs_prepend (st_cell_index ids) ?r]=>set (REST:=r) in Run end.
  unfold st_cell_index in Run;cbn [rs_prepend] in Run;unfold rt_rem,rt_div,rt_mul,rt_add,rt_sub in Run.
  pose proof (sc_c _ (si_hidden ids) H Consts ltac:(cbn;tauto)) as Khid.
  pose proof (sc_c _ (si_batch ids) B Consts ltac:(cbn;tauto)) as Kbat.
  pose proof (sc_c _ (si_last ids) (T-1) Consts ltac:(cbn;tauto)) as Klast.
  pose proof (sc_c _ (si_steps ids) T Consts ltac:(cbn;tauto)) as Ksteps.
  pose proof (sc_c _ (si_zero ids) 0 Consts ltac:(cbn;tauto)) as Kzero.
  pose proof (sc_c _ (si_dirs ids) D Consts ltac:(cbn;tauto)) as Kdirs.
  pose proof (sc_c _ (si_rows ids) N Consts ltac:(cbn;tauto)) as Krows.
  assert (Kp:tc_keeps env env) by (intros x v K;exact K).
  unfold rk_index in *.
  assert (X1:((d+1)*B<=D*B)%nat) by (apply Nat.mul_le_mono_r;lia).
  assert (X2:(D*B*1<=D*B*H)%nat) by (apply Nat.mul_le_mono_l;lia).
  pose proof (rk_mod_rad (d*B+b) H j Lj) as M1;pose proof (rk_div_rad (d*B+b) H j Lj) as M2.
  pose proof (rk_mod_rad d B b Lb) as M3;pose proof (rk_div_rad d B b Lb) as M4.
  sc_istep Context dims Dims Run;rewrite M1 in *.
  sc_istep Context dims Dims Run;rewrite M2 in *.
  sc_istep Context dims Dims Run;rewrite M3 in *.
  sc_istep Context dims Dims Run;rewrite M4 in *.
  sc_istep Context dims Dims Run.
  rs_head Run;destruct (st_eq_step cfg context Context _ _ _ _ _ _ _ _ _ d 0 I ltac:(eassumption) ltac:(eassumption)) as [Bz ->];clear I.
  rk_track Bz;rs_keep Bz.
  rs_head Run;destruct (st_select_step cfg context Context _ _ _ _ _ _ _ _ _ _ (Nat.eqb d 0) g (T-1-g) I ltac:(eassumption)
    ltac:(eassumption) ltac:(eassumption) ltac:(apply (rk_small dims Dims);lia) ltac:(apply (rk_small dims Dims);lia)) as [Bt ->];clear I.
  change (if Nat.eqb d 0 then g else T-1-g)%nat with (rn_time dims d g) in Bt.
  rk_track Bt;rs_keep Bt.
  sc_istep Context dims Dims Run.
  pose proof (Nat.mod_upper_bound (g+(T-1)) T ltac:(lia)) as GM.
  sc_istep Context dims Dims Run.
  sc_istep Context dims Dims Run.
  rs_head Run;destruct (st_select_step cfg context Context _ _ _ _ _ _ _ _ _ _ (Nat.eqb d 0) ((g+(T-1)) mod T) (T-1-(g+(T-1)) mod T) I
    ltac:(eassumption) ltac:(eassumption) ltac:(eassumption) ltac:(apply (rk_small dims Dims);lia) ltac:(apply (rk_small dims Dims);lia))
    as [Bp ->];clear I.
  change (if Nat.eqb d 0 then (g+(T-1)) mod T else T-1-(g+(T-1)) mod T)%nat with (sc_prev d g) in Bp.
  rk_track Bp;rs_keep Bp.
  rs_head Run;destruct (st_eq_step cfg context Context _ _ _ _ _ _ _ _ _ g 0 I ltac:(eassumption) ltac:(eassumption)) as [Bf ->];clear I.
  rk_track Bf;rs_keep Bf.
  do 16 sc_istep Context dims Dims Run.
  subst REST.
  assert (Lsb:((d*B+b)*H+H<=D*B*H)%nat) by (replace ((d*B+b)*H+H)%nat with ((d*B+b+1)*H)%nat by ring;apply Nat.mul_le_mono_r;lia).
  assert (Lpb:(((sc_prev d g*B+b)*D+d)*H+H<=T*B*D*H)%nat)
    by (replace (((sc_prev d g*B+b)*D+d)*H+H)%nat with (((sc_prev d g*B+b)*D+d+1)*H)%nat by ring;apply Nat.mul_le_mono_r;lia).
  change (combine (si_gates ids) (rc_gates cell)) with (skipn 0 sc_gates) in Run.
  match goal with Kp:tc_keeps env ?cur |- _=>
    destruct (sc_gate_loads NG 0%nat _ cur memory _ _ d b j (rn_time dims d g) ((d*B+b)*H) (((sc_prev d g*B+b)*D+d)*H) (Nat.eqb g 0)
      Vw Vbias Vgx Vh0 Vout w bias gx hword ltac:(lia) (sc_consts_keep _ _ Consts Kp)
      ltac:(eassumption) ltac:(eassumption) ltac:(eassumption) ltac:(eassumption) ltac:(eassumption) ltac:(eassumption)
      ltac:(unfold st_flag;eassumption) ltac:(eassumption) ltac:(eassumption) ltac:(eassumption) ltac:(eassumption) ltac:(eassumption)
      Rw Ww Rb Wb Rgx Wgx Hh Ld Lb Lj Lt Lsb Lpb Run) as [fL [eL [Run2 [KLd LF]]]] end.
  clear Run;rename Run2 into Run;rk_transport KLd.
  rewrite Hc,Hcout in Run;unfold st_c_load in Run;cbn [rs_prepend] in Run.
  rs_head Run.
  edestruct (st_choose_run cfg context Context _ _ _ _ _ cid (si_first ids) (if Nat.eqb g 0 then 1 else 0) _ _ _ _ _ _ Vc0 Vcn
      (Z.of_nat (D*B*H)) (Z.of_nat (D*B*H)) (Z.of_nat ((d*B+b)*H+j)) (Z.of_nat ((d*B+b)*H+j)) cw cw I) as [Bl ->];
    [eassumption|apply st_flag_check| | |].
  { intros NZ;destruct (Nat.eqb g 0) eqn:G;[|cbn in NZ;lia];apply Nat.eqb_eq in G;destruct (Yc0 G) as [R W].
    split;[exact R|split;[lia|split;[eassumption|split;[eassumption|split;[exact W|exact Vc]]]]]. }
  { intros Z0;destruct (Nat.eqb g 0) eqn:G;[cbn in Z0;lia|];apply Nat.eqb_neq in G;destruct (Ycn G) as [R W].
    split;[exact R|split;[lia|split;[eassumption|split;[eassumption|split;[exact W|exact Vc]]]]]. }
  clear I.
  replace (if (if Nat.eqb g 0 then 1 else 0)=?0 then cw else cw) with cw in Bl by (destruct (Nat.eqb g 0);reflexivity).
  pose proof (tc_keeps_fresh _ _ _ _ Bl) as KCl;pose proof (tc_fresh _ _ _ _ Bl) as Fc.
  rk_track Bl;rs_keep Bl.
  change (rc_gates cell) with (skipn 0 (rc_gates cell)) in Run.
  match goal with Kp:tc_keeps env ?cur |- _=>
    destruct (sc_gate_bodies NG 0%nat _ cur memory _ _ (rn_out_index dims (rn_time dims d g) b d j) Vout memory
      (sc_gh w bias d j hword) gxw ltac:(lia) ltac:(eassumption) ltac:(unfold rn_out_index;eassumption) Wout (fun _=>eq_refl)
      ltac:(unfold rn_out_index;lia)
      ltac:(intros i Li;destruct (LF i Li) as [A1 A2];split;apply KCl;assumption) Run)
      as [fG [eG [mG [Run4 [KGb [Hdr4 [Frame4 [ByteFrame4 [Pres4 Outs4]]]]]]]]] end.
  clear Run;rename Run4 into Run;pose proof (KGb _ _ Fc) as Fc4;rk_transport KGb.
  set (inputs:=rn_cell_inputs cell acts gxw cw 0).
  assert (Bound:forall x w,In (x,w) inputs -> eG x=Some (rs_word_binding w)).
  { intros x w' M;unfold inputs,rn_cell_inputs in M;rewrite Hc,Hhn,GxNil in M;cbn [rs_opt map app] in M.
    apply in_app_or in M as [M|M].
    - destruct (rk_in_combine _ _ _ _ M) as [i [Ei Ew]].
      rewrite Acts,nth_error_map in Ei.
      destruct (nth_error (rc_gates cell) i) as [gate|] eqn:Gi;cbn in Ei;[injection Ei as <-|discriminate].
      assert (Li:(i<NG)%nat) by (rewrite <-L2;apply nth_error_Some;congruence).
      unfold acts in Ew;rewrite rk_nth_seq_map in Ew by exact Li;injection Ew as <-.
      replace gate with (rk_gate cell i) by (unfold rk_gate;apply nth_error_nth,Gi).
      exact (Outs4 i ltac:(lia)).
    - cbn in M;destruct M as [E|[]];injection E as <- <-;exact Fc4. }
  assert (Scope:map fst inputs=rt_cell_scope cell).
  { unfold inputs,rn_cell_inputs,rt_cell_scope;rewrite Hc,Hhn,GxNil;cbn [rs_opt map app].
    rewrite !map_app,rk_map_fst_combine;[reflexivity|].
    unfold acts;rewrite Acts,!length_map,length_seq;lia. }
  destruct (rs_body_run_keep _ _ _ _ _ _ _ _ _ _ _ (rs_bind inputs) Context Run Closed
    ltac:(intros id M;apply (rs_bind_agree' _ _ Bound);rewrite Scope;exact M)) as [fC [eC [pC [Eval [Agree [KCb Run5]]]]]].
  clear Run;rename Run5 into Run;rk_transport KCb.
  assert (Hh':h'=match pC (rc_hout cell) with Some (FloatingBinding (FloatBits Binary32 w))=>w | _=>0 end).
  { unfold h',rn_cell_h,rs_body_word;fold inputs;rewrite Eval;reflexivity. }
  assert (Hc':c'=match pC cout with Some (FloatingBinding (FloatBits Binary32 w))=>w | _=>0 end).
  { unfold c',rn_cell_c;rewrite Hcout;unfold rs_body_word;fold inputs;rewrite Eval;reflexivity. }
  rewrite <-(Agree (rc_hout cell)) in Hh' by (apply in_or_app;left;exact Hout_in).
  rewrite <-(Agree cout) in Hc' by (apply in_or_app;left;exact Cout_in).
  rs_head Run.
  destruct (rs_store_bound _ _ _ _ _ _ _ _ _ _ _ _ Context I ltac:(eassumption)) as [wh [Hwh Vwh]].
  rewrite Hwh in Hh';cbn in Hh'.
  destruct (rs_store _ _ Context _ _ _ _ _ _ _ _ _ _ _ (Z.of_nat (rn_out_index dims (rn_time dims d g) b d j)) wh I
    (rs_view_headers _ _ _ _ _ _ _ Wout Hdr4) ltac:(unfold rn_out_index;lia) ltac:(eassumption) ltac:(unfold rn_out_index;eassumption)
    Hwh Vwh) as [-> ->];clear I.
  rs_head Run.
  destruct (rs_store_bound _ _ _ _ _ _ _ _ _ _ _ _ Context I ltac:(eassumption)) as [wc [Hwc Vwc]].
  rewrite Hwc in Hc';cbn in Hc'.
  destruct (rs_store _ _ Context _ _ _ _ _ _ _ _ _ _ _ (Z.of_nat ((d*B+b)*H+j)) wc I
    (rs_view_headers _ _ _ _ _ _ _ Wcn (memory_headers_equal_trans' _ _ _ Hdr4 (store_word_headers _ _ _ _))) ltac:(lia)
    ltac:(eassumption) ltac:(eassumption) Hwc Vwc) as [-> ->];clear I.
  rewrite (rs_yield_unit _ _ _ _ _ _ _ Context Run).
  rewrite Hh',Hc';split;[exact Vwh|split;[exact Vwc|]].
  exists mG;split;[exact Hdr4|split;[exact Frame4|split;[exact ByteFrame4|split;[exact Pres4|reflexivity]]]].
Qed.
End Cell.
