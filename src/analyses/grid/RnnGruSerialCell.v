(** GRU previous-hidden selection and publication of one hidden word. *)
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

From Kcert.Analyses.grid Require Import RnnGruSerialTemplate RnnSerialCell.

Section Cell.
Variable cfg:byte_memory_config.
Variable context:thread_execution_context.
Hypothesis Context:check_execution_context Index64 context=Returned tt.
Variable dims:rnn_dims.
Variable ids:serial_ids.
Hypothesis Dims:rt_dims_okb dims=true.
Local Notation H:=(rn_hidden dims).
Local Notation B:=(rn_batch dims).
Local Notation D:=(rn_dirs dims).
Local Notation T:=(rn_steps dims).

Lemma gru_hidden_load_run : forall positions h fuel env memory result rest sb pb j (f:bool) hword Vh0 Vout,
 env (si_sbase ids)=rk_index sb -> env (si_pbase ids)=rk_index pb -> env (si_cj ids)=rk_index j ->
 env (si_first ids)=st_flag f -> env (si_h0 ids)=Some (FloatingMemrefBinding Binary32 Vh0) ->
 env (si_out ids)=Some (FloatingMemrefBinding Binary32 Vout) ->
 (j<H)%nat -> (sb+H<=D*B*H)%nat -> (pb+H<=T*B*D*H)%nat ->
 st_hwords cfg context dims memory f Vh0 Vout sb pb H hword ->
 eval_region_in_context fuel Index64 cfg context YieldExit [] (rs_prepend (gru_hidden_load ids positions h) rest) env memory=Returned result ->
 exists fuel' local,eval_region_in_context fuel' Index64 cfg context YieldExit [] rest local memory=Returned result /\
 tc_keeps env local /\ local h=Some (rs_word_binding (hword j)).
Proof.
 intros positions h fuel env memory result rest sb pb j f hword Vh0 Vout Hb Hp Hj Hfirst Hh0 Hout Lj Lsb Lpb [Yes No] Run.
 pose proof (rk_caps dims) as [C1 [C2 [C3 [C4 [C5 C6]]]]].
 destruct result as [vals final].
 assert (Kp:tc_keeps env env) by (intros x v K;exact K).
 unfold gru_hidden_load in Run;cbn [rs_prepend] in Run;unfold rt_add in Run;unfold rk_index,st_flag in *.
 do 2 rk_istep Context dims Dims Run.
 rs_head Run.
 edestruct (st_choose_run _ _ Context _ _ _ _ _ _ _ (if f then 1 else 0) _ _ _ _ _ _ Vh0 Vout
   (Z.of_nat (D*B*H)) (Z.of_nat (T*B*D*H)) (Z.of_nat (sb+j)) (Z.of_nat (pb+j)) (hword j) (hword j) I)
   as [Fresh ->];[eassumption|apply st_flag_check| | |].
 { intros NZ;destruct f;[|cbn in NZ;lia];destruct (Yes eq_refl) as [R W].
   split;[exact R|split;[lia|split;[eassumption|split;[eassumption|apply W;exact Lj]]]]. }
 { intros Zero;destruct f;[cbn in Zero;lia|];destruct (No eq_refl) as [R W].
   split;[exact R|split;[lia|split;[eassumption|split;[eassumption|apply W;exact Lj]]]]. }
 replace (if (if f then 1 else 0)=?0 then hword j else hword j) with (hword j) in Fresh by (destruct f;reflexivity).
 rk_track Fresh;eexists; eexists;split;[exact Run|split;[eassumption|eapply tc_fresh;exact Fresh]].
Qed.

Lemma gru_cell_publish : forall cell acts gxs h fuel env memory vals final Vout coi extent,
 let inputs:=rn_cell_inputs cell acts gxs 0 h in
 rs_closed (map fst inputs) (rc_body cell)=true ->
 (forall id w,In (id,w) inputs -> env id=Some (rs_word_binding w)) ->
 In (rc_hout cell) (map rs_result (rc_body cell)) ->
 env (si_out ids)=Some (FloatingMemrefBinding Binary32 Vout) ->
 env (si_coi ids)=Some (ScalarBinding (Bits Index coi)) -> rs_view cfg context WriteAccess memory Vout extent ->
 0<=coi<extent ->
 eval_region_in_context fuel Index64 cfg context YieldExit []
   (rs_prepend (rc_body cell) (RegionDo (StoreInstruction (si_out ids) (rc_hout cell) [si_coi ids]) (RegionEnd YieldExit []))) env memory=Returned (vals,final) ->
 let value:=rn_cell_h (config_hardware cfg) cell acts gxs 0 h in
 rs_valid value /\ final=store_word memory (view_allocation Vout) coi (flat_store_bytes cfg value).
Proof.
 intros cell acts gxs h fuel env memory vals final Vout coi extent inputs Closed Bound Out View Index W Range Run value.
 destruct (rs_body_run_keep _ _ _ _ _ _ _ _ _ _ _ (rs_bind inputs) Context Run Closed
   (rs_bind_agree' _ _ Bound)) as [fuel' [local [word_env [Eval [Agree [Keep Tail]]]]]].
 rs_head Tail.
 destruct (rs_store_bound _ _ _ _ _ _ _ _ _ _ _ _ Context I (Keep _ _ View)) as [w [Word Valid]].
 assert (E:value=w).
 { unfold value,rn_cell_h,rs_body_word;fold inputs;rewrite Eval;unfold rs_word.
   rewrite <-(Agree (rc_hout cell)) by (apply in_or_app;left;exact Out).
   rewrite Word;reflexivity. }
 rewrite E;split;[exact Valid|].
 destruct (rs_store _ _ Context _ _ _ _ _ _ _ _ _ _ extent coi w I W Range (Keep _ _ View) (Keep _ _ Index) Word Valid) as [-> ->].
 exact (rs_yield_unit _ _ _ _ _ _ _ Context Tail).
Qed.
End Cell.

Lemma gru_pass_gate_compatible : forall gi gate,gru_passthroughb gate=true ->
 sc_gate_compatible gi gate.
Proof.
 intros gi [body id gx out] E;destruct body,gx;cbn in E;try discriminate.
 apply Nat.eqb_eq in E;subst out;unfold sc_gate_compatible;cbn;split;[reflexivity|split;[intros x E;discriminate|left;reflexivity]].
Qed.

Lemma gru_checked_cell_fields : forall ids cell,gru_serial_cell_check ids cell=true ->
 exists ri zi ni r z n h,si_gates ids=[ri;zi;ni] /\ rc_gates cell=[r;z;n] /\
 rc_h cell=Some h /\ rc_c cell=None /\ rc_cout cell=None /\ rc_gx cell=[(2%nat,sgi_gx ni)] /\
 rc_acts cell=map rg_out [r;z;n] /\ sc_gate_compatible ri r /\ sc_gate_compatible zi z /\
 sc_gate_compatible ni n /\ rs_closed (rt_cell_scope cell) (rc_body cell)=true /\
 In (rc_hout cell) (map rs_result (rc_body cell)).
Proof.
 intros ids cell E;unfold gru_serial_cell_check in E.
 destruct (si_gates ids) as [|ri [|zi [|ni [|? ?]]]];try discriminate.
 destruct (rc_gates cell) as [|r [|z [|n [|? ?]]]];try discriminate.
 destruct (rc_gx cell) as [|[[|[|[|?]]] gx] [|? ?]];try discriminate.
 destruct (rc_h cell) as [h|],(rc_c cell) as [c|],(rc_cout cell) as [cout|];try discriminate.
 repeat rewrite andb_true_iff in E;destruct E as [[[[[[R Z] N] GX] A] Closed] Out].
 apply Nat.eqb_eq in GX;subst gx;unfold tc_nat_listb in A.
 destruct (list_eq_dec Nat.eq_dec (rc_acts cell) (map rg_out [r;z;n])) as [Acts|];[|discriminate].
 pose proof (sc_lstm_gate_compatible _ _ R) as CR;pose proof (sc_lstm_gate_compatible _ _ Z) as CZ.
 pose proof (gru_pass_gate_compatible ni n N) as CN;apply rk_wf_in in Out.
 exists ri,zi,ni,r,z,n,h;repeat first [assumption|reflexivity|split].
Qed.

Section Iteration.
Variable cfg:byte_memory_config.
Variable context:thread_execution_context.
Hypothesis Context:check_execution_context Index64 context=Returned tt.
Variable ids:serial_ids.
Variable dims:rnn_dims.
Variable cell:rnn_cell.
Hypothesis Dims:rt_dims_okb dims=true.
Hypothesis Three:rn_gates dims=3%nat.
Hypothesis Checked:gru_serial_cell_check ids cell=true.
Local Notation H:=(rn_hidden dims).
Local Notation B:=(rn_batch dims).
Local Notation D:=(rn_dirs dims).
Local Notation T:=(rn_steps dims).
Local Notation N:=(rn_rows dims).
Local Notation NG:=(rn_gates dims).

Lemma gru_serial_cell_run : forall pos fuel env memory vals final (d b j g:nat) Vw Vbias Vgx Vh0 Vout (w bias gx hword:nat->Z),
 sc_consts ids dims env -> env (si_fzero ids)=Some (rs_word_binding 0) ->
 env (si_ce ids)=rk_index ((d*B+b)*H+j) -> (d<D)%nat -> (b<B)%nat -> (j<H)%nat ->
 env (si_g ids)=rk_index g -> (g<T)%nat ->
 env (si_w ids)=Some (FloatingMemrefBinding Binary32 Vw) -> env (si_bias ids)=Some (FloatingMemrefBinding Binary32 Vbias) ->
 env (si_gx ids)=Some (FloatingMemrefBinding Binary32 Vgx) -> env (si_h0 ids)=Some (FloatingMemrefBinding Binary32 Vh0) ->
 env (si_out ids)=Some (FloatingMemrefBinding Binary32 Vout) ->
 rs_view cfg context ReadAccess memory Vw (Z.of_nat (D*N*H)) -> rk_words cfg memory Vw (D*N*H) w ->
 rs_view cfg context ReadAccess memory Vbias (Z.of_nat (D*N)) -> rk_words cfg memory Vbias (D*N) bias ->
 rs_view cfg context ReadAccess memory Vgx (Z.of_nat (T*B*D*N)) -> rk_words cfg memory Vgx (T*B*D*N) gx ->
 st_hwords cfg context dims memory (Nat.eqb g 0) Vh0 Vout ((d*B+b)*H) (((sc_prev dims d g*B+b)*D+d)*H) H hword ->
 rs_view cfg context WriteAccess memory Vout (Z.of_nat (T*B*D*H)) ->
 eval_region_in_context fuel Index64 cfg context YieldExit [] (gru_serial_cell ids pos cell) env memory=Returned (vals,final) ->
 let coi:=rn_out_index dims (rn_time dims d g) b d j in
 let ghw:=sc_gh dims w bias d j hword in let gxw:=fun i=>gx (rn_gx_index dims (rn_time dims d g) b d (i*H+j)) in
 let acts:=map (fun i=>rn_gate_word (config_hardware cfg) (rk_gate cell i) (ghw i) (gxw i)) (seq 0 NG) in
 let value:=rn_cell_h (config_hardware cfg) cell acts gxw 0 (hword j) in
 rs_valid value /\ exists middle,memory_headers_equal memory middle /\
 (forall a,a<>view_allocation Vout -> middle a=memory a) /\
 (forall target off,sc_outside_word (view_allocation Vout) target (Z.of_nat coi) off -> phase_cell middle target off=phase_cell memory target off) /\
 (forall q bytes,q<>Z.of_nat coi -> word_at memory (view_allocation Vout) q bytes -> word_at middle (view_allocation Vout) q bytes) /\
 final=store_word middle (view_allocation Vout) (Z.of_nat coi) (flat_store_bytes cfg value).
Proof.
 intros pos fuel env memory vals final d b j g Vw Vbias Vgx Vh0 Vout w bias gx hword
  Consts Fzero E Ld Lb Lj G Lg W Bv X H0 O Rw Ww Rb Wb Rx Wx Hwords Wo Run coi ghw gxw acts value.
 destruct (gru_checked_cell_fields _ _ Checked) as (ri & zi & ni & r & u & n & hid &
  Ids & Gates & Hid & C & Cout & Gx & Acts & R & U & Nth & Closed & Out).
 assert (LC:length (rc_gates cell)=NG) by (rewrite Gates,Three;reflexivity).
 assert (LI:length (si_gates ids)=NG) by (rewrite Ids,Three;reflexivity).
 assert (Compatible:forall i,(i<NG)%nat -> sc_gate_compatible (sc_gi ids i) (rk_gate cell i)).
 { intros [|[|[|i]]] I;try (rewrite Three in I;lia);unfold sc_gi,rk_gate;rewrite Ids,Gates;assumption. }
 unfold gru_serial_cell in Run;rewrite !rs_prepend_app in Run.
 destruct (sc_cell_prefix cfg context Context ids dims cell Dims LI LC _ _ _ _ _ d b j g Vw Vbias Vgx Vh0 Vout w bias gx hword
   Consts Fzero E Ld Lb Lj G Lg W Bv X H0 O Rw Ww Rb Wb Rx Wx Hwords Run)
   as (f1 & e1 & Rest & K1 & J & Idx & Sb & Pb & First & Words).
 clear Run;rewrite Hid in Rest.
 assert (SBound:((d*B+b)*H+H<=D*B*H)%nat).
 { replace ((d*B+b)*H+H)%nat with ((d*B+b+1)*H)%nat by ring;apply Nat.mul_le_mono_r;nia. }
 assert (PTime:(sc_prev dims d g<T)%nat) by (apply sc_prev_lt;exact Dims).
 pose proof (rk_cell_facts dims Dims d b j (sc_prev dims d g) 0 Ld Lb Lj PTime ltac:(lia)) as PFact.
 destruct PFact as [_ [_ [_ [_ [_ [_ [_ [PIdx _]]]]]]]].
 assert (PBound:(((sc_prev dims d g*B+b)*D+d)*H+H<=T*B*D*H)%nat).
 { replace (((sc_prev dims d g*B+b)*D+d)*H+H)%nat with (((sc_prev dims d g*B+b)*D+d+1)*H)%nat by ring.
   apply Nat.mul_le_mono_r;lia. }
 destruct (gru_hidden_load_run cfg context Context dims ids Dims pos hid _ _ _ _ _ _ _ j _ hword Vh0 Vout
   Sb Pb J First (K1 _ _ H0) (K1 _ _ O) Lj SBound PBound Hwords Rest)
   as (f2 & e2 & GatesRun & K2 & Hidden).
 assert (Time:(rn_time dims d g<T)%nat) by (unfold rn_time;destruct (d=?0)%nat;lia).
 pose proof (rk_cell_facts dims Dims d b j (rn_time dims d g) 0 Ld Lb Lj Time ltac:(lia)) as TFact.
 destruct TFact as [_ [_ [_ [_ [Bound _]]]]];fold coi in Bound.
 change (rc_gates cell) with (skipn 0 (rc_gates cell)) in GatesRun.
 destruct (sc_gate_bodies_general cfg context Context ids dims cell LI LC Compatible NG 0%nat _ _ _ _ _ coi Vout memory ghw gxw
  ltac:(lia) (K2 _ _ (K1 _ _ O)) (K2 _ _ Idx) Wo ltac:(intro;reflexivity) Bound
  ltac:(intros i I;destruct (Words i ltac:(lia));split;apply K2;assumption) GatesRun)
  as (f3 & e3 & middle & Publish & K3 & Headers & Frame & Bytes & Other & Values).
 set (inputs:=rn_cell_inputs cell acts gxw 0 (hword j)).
 assert (InputBound:forall id word,In (id,word) inputs -> e3 id=Some (rs_word_binding word)).
 { intros id word M;unfold inputs,rn_cell_inputs in M;rewrite Acts,Gx,C,Hid in M.
   unfold acts in M;rewrite Three in M;cbn [seq map combine app rs_opt] in M.
   destruct M as [M|[M|[M|[M|[M|[]]]]]];injection M as <- <-.
   - pose proof (Values 0%nat ltac:(lia)) as A;unfold rk_gate in *;rewrite Gates in *;exact A.
   - pose proof (Values 1%nat ltac:(lia)) as A;unfold rk_gate in *;rewrite Gates in *;exact A.
   - pose proof (Values 2%nat ltac:(lia)) as A;unfold rk_gate in *;rewrite Gates in *;exact A.
   - apply K3,K2;pose proof (proj2 (Words 2%nat ltac:(lia))) as A;unfold sc_gi in A;rewrite Ids in A;exact A.
   - apply K3;exact Hidden. }
 assert (Scope:map fst inputs=rt_cell_scope cell).
 { unfold inputs,rn_cell_inputs,rt_cell_scope;rewrite Acts,Gx,C,Hid;unfold acts;rewrite Three;
   cbn [rs_opt seq combine map app];reflexivity. }
 destruct (gru_cell_publish cfg context Context ids cell acts gxw (hword j) _ _ _ _ _ Vout (Z.of_nat coi) (Z.of_nat (T*B*D*H))
   ltac:(fold inputs;rewrite Scope;exact Closed) InputBound Out (K3 _ _ (K2 _ _ (K1 _ _ O))) (K3 _ _ (K2 _ _ Idx))
   (rs_view_headers _ _ _ _ _ _ _ Wo Headers) ltac:(split;[apply Nat2Z.is_nonneg|apply Nat2Z.inj_lt;exact Bound]) Publish) as [Valid Final].
 split;[exact Valid|];exists middle;repeat first [assumption|split].
Qed.
End Iteration.
