(** * The prologue and cell iterations of the RNN layer source, LSTM form (M10). *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Arith.Arith Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeTypes RuntimeMemory
 Structured RuntimeStructured StructuredIR FloatingBits FloatingCompute FloatingValue FloatingOps.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref AddressBinding LaunchContext AccessEvents OrderedTileGemm.
From Kcert.Analyses.integer Require Import SubgroupSourceExecution.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate Tf32SourceSteps Tf32SourceFold Tf32SourceIteration.
From Kcert.Analyses.phases Require Import ViewAccess WordMemory.
From Kcert.Analyses.grid Require Import RnnStep RnnSourceRun RnnSourceTemplate RnnSourcePhases.
Import ListNotations.
Open Scope Z_scope.

(** A successful FP32 store stores a valid word binding. *)
Lemma rs_store_word : forall cfg context fuel run view value index env memory local next binding descriptor,
  check_execution_context Index64 context=Returned tt ->
  eval_instruction_in_context Index64 cfg context fuel run (StoreInstruction view value [index]) env memory=Returned (local,next) ->
  env view=Some (FloatingMemrefBinding Binary32 descriptor) -> env value=Some binding ->
  exists w,binding=rs_word_binding w /\ rs_valid w.
Proof.
  intros cfg context fuel run view value index env memory local next binding descriptor Context I View Value.
  unfold eval_instruction_in_context in I;rewrite Context in I;cbn [bind_execution] in I.
  unfold lookup_runtime_view in I;rewrite View in I;cbn [bind_execution] in I.
  unfold lookup_binding in I;rewrite Value in I.
  destruct binding as [s|m|[f raw|f]|f m];cbn [bind_execution] in I;try discriminate;
    (destruct (lookup_scalars env [index]);cbn [bind_execution] in I;try discriminate);
    unfold eval_runtime_memref_store,traced_runtime_memref_store in I;cbn [runtime_store_value] in I;
    destruct (runtime_view_check _);cbn in I;try discriminate.
  destruct (floating_format_eqb f Binary32 && floating_raw_validb f raw) eqn:Ok;[|cbn in I;discriminate].
  apply Bool.andb_true_iff in Ok as [F R].
  destruct f;try discriminate.
  exists raw;split;[reflexivity|apply rs_valid_raw,floating_raw_validb_spec,R].
Qed.

Section Cell.
Variable cfg:byte_memory_config.
Variable context:thread_execution_context.
Hypothesis Context:check_execution_context Index64 context=Returned tt.
Variable ids:rnn_ids.
Variable dims:rnn_dims.
Variable cell:rnn_cell.
Local Notation H:=(rn_hidden dims).
Local Notation B:=(rn_batch dims).
Local Notation D:=(rn_dirs dims).
Hypothesis Lstm:rt_lstm cell=true.
Hypothesis Dims:rt_dims_okb dims=true.

(** One prologue iteration: hs[e] := h0[e]; cn[e] := c0[e]. *)
Lemma rk_prologue_body : forall fuel env memory vals final (e:nat) Vh0 Vc0 Vhs Vcn h0 c0,
  env (ri_pe ids)=Some (ScalarBinding (Bits Index (Z.of_nat e))) -> (e<D*B*H)%nat ->
  env (ri_h0 ids)=Some (FloatingMemrefBinding Binary32 Vh0) -> env (ri_c0 ids)=Some (FloatingMemrefBinding Binary32 Vc0) ->
  env (ri_hs ids)=Some (FloatingMemrefBinding Binary32 Vhs) -> env (ri_cn ids)=Some (FloatingMemrefBinding Binary32 Vcn) ->
  rs_view cfg context ReadAccess memory Vh0 (Z.of_nat (D*B*H)) -> rs_view cfg context ReadAccess memory Vc0 (Z.of_nat (D*B*H)) ->
  rs_view cfg context WriteAccess memory Vhs (Z.of_nat (D*B*H)) -> rs_view cfg context WriteAccess memory Vcn (Z.of_nat (D*B*H)) ->
  view_allocation Vhs<>view_allocation Vc0 ->
  rk_words cfg memory Vh0 (D*B*H) h0 -> rk_words cfg memory Vc0 (D*B*H) c0 ->
  eval_region_in_context fuel Index64 cfg context YieldExit [] (rt_prologue_body ids cell) env memory=Returned (vals,final) ->
  final=store_word (store_word memory (view_allocation Vhs) (Z.of_nat e) (flat_store_bytes cfg (h0 e)))
    (view_allocation Vcn) (Z.of_nat e) (flat_store_bytes cfg (c0 e)).
Proof.
  intros fuel env memory vals final e Vh0 Vc0 Vhs Vcn h0 c0 He Le Hh0 Hc0 Hhs Hcn Rh0 Rc0 Rhs Rcn Apart Wh0 Wc0 Run.
  unfold rt_prologue_body in Run;rewrite Lstm in Run;cbn [app rs_prepend] in Run.
  destruct (Wh0 e Le) as [Ah Vh];destruct (Wc0 e Le) as [Ac Vc].
  rs_head Run;destruct (rs_load _ _ Context _ _ _ _ _ _ _ _ _ _ _ (Z.of_nat e) (h0 e) I Rh0 ltac:(lia) Hh0 He Ah Vh) as [B1 ->].
  clear I;rs_keep B1.
  rs_head Run;destruct (rs_store _ _ Context _ _ _ _ _ _ _ _ _ _ _ (Z.of_nat e) (h0 e) I Rhs ltac:(lia)
    ltac:(eassumption) ltac:(eassumption) ltac:(eassumption) Vh) as [-> ->];clear I.
  rs_head Run;destruct (rs_load _ _ Context _ _ _ _ _ _ _ _ _ _ _ (Z.of_nat e) (c0 e) I
    (rs_view_headers _ _ _ _ _ _ _ Rc0 (store_word_headers _ _ _ _)) ltac:(lia) ltac:(eassumption) ltac:(eassumption)
    (word_at_store_other _ _ _ _ _ _ _ (proj1 (store_bytes_shape cfg _)) (or_introl (not_eq_sym Apart)) Ac) Vc) as [B2 ->].
  clear I;rs_keep B2.
  rs_head Run;destruct (rs_store _ _ Context _ _ _ _ _ _ _ _ _ _ _ (Z.of_nat e) (c0 e) I
    (rs_view_headers _ _ _ _ _ _ _ Rcn (store_word_headers _ _ _ _)) ltac:(lia)
    ltac:(eassumption) ltac:(eassumption) ltac:(eassumption) Vc) as [-> ->];clear I.
  exact (rs_yield_unit _ _ _ _ _ _ _ Context Run).
Qed.

(** The time index: [rv = (T-1) - g; z = (d == 0); t = select(z, g, rv)]. *)
Lemma rk_time : forall fuel types rest env memory result (g d:nat),
  env (ri_last ids)=Some (ScalarBinding (Bits Index (Z.of_nat (rn_steps dims-1)))) ->
  env (ri_g ids)=Some (ScalarBinding (Bits Index (Z.of_nat g))) -> (g<rn_steps dims)%nat ->
  env (ri_cd ids)=Some (ScalarBinding (Bits Index (Z.of_nat d))) ->
  env (ri_zero ids)=Some (ScalarBinding (Bits Index (Z.of_nat 0))) ->
  Z.of_nat (rn_steps dims)<2^62 ->
  eval_region_in_context fuel Index64 cfg context YieldExit types
    (RegionDo (rt_sub (ri_crv ids) (ri_last ids) (ri_g ids)) (RegionDo (ScalarInstruction (ri_cz ids) rt_eq [ri_cd ids;ri_zero ids])
      (RegionDo (ScalarInstruction (ri_ct ids) rt_select [ri_cz ids;ri_g ids;ri_crv ids]) rest))) env memory=Returned result ->
  exists fuel' env',eval_region_in_context fuel' Index64 cfg context YieldExit types rest env' memory=Returned result /\
    (forall x b,env x=Some b -> env' x=Some b) /\
    env' (ri_ct ids)=Some (ScalarBinding (Bits Index (Z.of_nat (rn_time dims d g)))).
Proof.
  intros fuel types rest env memory [rv rm] g d Hl Hg Lg Hd Hz Small Run.
  rs_head Run.
  destruct (rs_nat_scalar _ _ _ _ _ _ _ _ _ _ _ _ _ _ Context I Hl Hg ltac:(cbn;tauto) ltac:(intros;lia)
    ltac:(cbn [rs_nat_value];lia)) as [B1 ->];clear I.
  rs_head Run.
  destruct (tc_scalar_instruction _ _ _ _ _ _ _ _ _ _ _ Context I) as [vs [v [L [E [B2 ->]]]]];clear I.
  cbn [lookup_scalars] in L;rewrite (tc_fresh_keep _ _ _ _ _ _ B1 Hd),(tc_fresh_keep _ _ _ _ _ _ B1 Hz) in L.
  cbn [bind_execution] in L;injection L as <-.
  rewrite (tc_eval_compare _ rt_eq Eq _ _ _ _ eq_refl E) in B2;cbn [compare_bits scalar_result rt_eq tc_op] in B2.
  rs_head Run.
  destruct (tc_scalar_instruction _ _ _ _ _ _ _ _ _ _ _ Context I) as [vs [v' [L [E' [B3 ->]]]]];clear I.
  cbn [lookup_scalars] in L;rewrite (tc_fresh _ _ _ _ B2),(tc_fresh_keep _ _ _ _ _ _ B2 (tc_fresh_keep _ _ _ _ _ _ B1 Hg)),
    (tc_fresh_keep _ _ _ _ _ _ B2 (tc_fresh _ _ _ _ B1)) in L.
  cbn [bind_execution] in L;injection L as <-.
  unfold make_bits,normalize_bits in E';cbn [scalar_modulus] in E'.
  rewrite (tc_eval_select _ rt_select _ _ _ _ _ _ eq_refl E') in B3;cbn [scalar_result rt_select tc_op] in B3.
  eexists;eexists;split;[exact Run|split].
  - intros x b K;apply (tc_fresh_keep _ _ _ _ _ _ B3),(tc_fresh_keep _ _ _ _ _ _ B2),(tc_fresh_keep _ _ _ _ _ _ B1),K.
  - rewrite (tc_fresh _ _ _ _ B3);unfold rn_time.
    destruct d as [|d'].
    + change (Z.of_nat 0) with 0;cbn -[Z.of_nat].
      change (1 mod scalar_modulus Index64 (Integer W1)=?0) with false;cbv iota.
      rewrite rk_make_small by lia;reflexivity.
    + replace (Z.of_nat (S d')=?0) with false by (symmetry;apply Z.eqb_neq;lia).
      cbn [Nat.eqb].
      change (0 mod scalar_modulus Index64 (Integer W1)=?0) with true;cbv iota;rewrite rk_make_small by lia;reflexivity.
Qed.

Lemma rs_prepend_app : forall a b rest,rs_prepend (a++b) rest=rs_prepend a (rs_prepend b rest).
Proof. induction a as [|i a IH];intros b rest;[reflexivity|cbn;rewrite IH;reflexivity]. Qed.

End Cell.
