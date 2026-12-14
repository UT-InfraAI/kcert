(** One iteration of the pre-split GEMM source fold body (#798, part B2). A
    successful iteration returns [gps_step] of the four loaded words
    [A[abase+k]], [A[LOA+abase+k]], [B[bb+c*Kp+k]] and [B[LOB+bb+c*Kp+k]] and
    the carry, and leaves memory unchanged; [bb] is the row's batch offset
    [bbat] of a batched source (L1 #3) and [0] otherwise. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeTypes RuntimeStructured
 StructuredIR FloatingBits FloatingCompute FloatingValue FloatingOps RuntimeMemory.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext Memref TypedMemory TypedStorage TypedMemref.
From Kcert.Spec.target Require Import Tf32Numerics.
From Kcert.Spec.machine Require Import OrderedTileGemm PresplitTf32Gemm.
From Kcert.Analyses.correspondence Require Import SourceLoadedBits.
From Kcert.Analyses.integer Require Import SubgroupSourceExecution.
From Kcert.Analyses.software Require Import SoftwareApproxSteps FloatingSoftwareExecution.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate Tf32SourceSteps Tf32SourceFold Tf32SourceIteration.
From Kcert.Analyses.ordered_gemm Require Import GemmSourceTemplate GemmSourceIteration GemmPresplitTemplate.
Import ListNotations.
Open Scope Z_scope.

Lemma gps_step_valid : forall ah al bh bl acc,floating_raw_valid Binary32 (gps_step ah al bh bl acc).
Proof. intros;unfold gps_step;apply gm_fma_word_valid. Qed.

(** Carry every known binding of [env] through [K : tc_keeps env next]. *)
Ltac gps_keep K :=
  match type of K with tc_keeps ?env ?next=>
    repeat match goal with H:env ?x=Some ?b |- _=>apply K in H end
  end.

Section Graph.
Variable cfg:byte_memory_config.
Variable context:thread_execution_context.
Variable ids:gps_ids.
Hypothesis Context:check_execution_context Index64 context=Returned tt.


(** One index instruction. *)
Ltac gps_scalar_head E Run Run' V B :=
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
  apply (tc_eval_binary _ _ Add) in V;[|exact O|cbn;tauto];
  rewrite Rs in V;cbn [tc_binary_value] in V.

Ltac gps_index_value V :=
  rewrite tc_index_value in V by (change (scalar_half Index64 Index) with 9223372036854775808;nia).

(** One FP32 FMA of three known words. *)
Ltac gps_fma E Run Run' Hx Hy Hz Vx Vy Vz t C Ht :=
  apply tc_erase_floating_inv in E;subst;
  let f:=fresh "f" in let e:=fresh "e" in let m:=fresh "m" in let I:=fresh "I" in
  destruct (subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ Run) as [f [e [m [_ [I Run']]]]];clear Run;
  let vs:=fresh "vs" in let v:=fresh "v" in let L:=fresh "L" in let V:=fresh "V" in let B:=fresh "B" in
  destruct (tc_floating_instruction _ _ _ _ _ _ _ _ _ _ _ Context I) as [vs [v [L [V [B ->]]]]];clear I;floating_in_reduce_in V;
  cbn [lookup_bindings] in L;rewrite Hx,Hy,Hz in L;cbn [bind_execution] in L;injection L as <-;
  destruct (floating_compute_fma_total Binary32 NearestEven _ _ _ Vx Vy Vz) as [t C];
  rewrite (eval_floating_fma_bits Index64 Binary32 NearestEven _ _ _ t Vx Vy Vz C) in V;injection V as <-;
  pose proof (tc_fresh _ _ _ _ B) as Ht;gm_transport B;clear B.

(** One load of a known view at a known index. *)
Ltac gps_load E Run Run' Hview Hindex Hw Vw :=
  apply tc_erase_load_inv in E;subst;
  let f:=fresh "f" in let e:=fresh "e" in let m:=fresh "m" in let I:=fresh "I" in
  destruct (subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ Run) as [f [e [m [_ [I Run']]]]];clear Run;
  let d:=fresh "d" in let vs:=fresh "vs" in let v:=fresh "v" in let Lv:=fresh "Lv" in let Li:=fresh "Li" in
  let Ld:=fresh "Ld" in let B:=fresh "B" in
  destruct (tc_load_instruction _ _ _ _ _ _ _ _ _ _ _ Context I) as [d [vs [v [Lv [Li [Ld [B ->]]]]]]];clear I;
  unfold lookup_runtime_view in Lv;rewrite Hview in Lv;injection Lv as <-;
  cbn [lookup_scalars] in Li;rewrite Hindex in Li;cbn [bind_execution] in Li;injection Li as <-;
  destruct (tc_floating_load_word _ _ _ _ _ _ Ld) as [-> Vw];clear Ld;
  pose proof (tc_fresh _ _ _ _ B) as Hw;
  let K:=fresh "K" in pose proof (tc_keeps_fresh _ _ _ _ B) as K;
  gm_transport B;clear B;
  repeat match goal with W:tc_word_constants _ ?env |- _=>
    match type of K with tc_keeps env _=>apply (fun X=>tc_word_constants_keep _ _ _ X K) in W end end;
  clear K.

(** One [tf32-rna/v1] graph. *)
Ltac gps_rna E0 E1 E2 E3 E4 E5 E6 Words Hw Vw Run Run' Hr :=
  let g:=fresh "g" in let n:=fresh "n" in let K:=fresh "K" in
  destruct (tc_rna_steps cfg context (gm_word_ids (gid_split (gpi_core ids))) Context _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E0 E1 E2 E3 E4 E5 E6
    Words Hw Vw Run) as [g [n [K [Hr Run']]]];clear Run;
  apply (fun X=>tc_word_constants_keep _ _ _ X K) in Words;gps_keep K;clear K.

Theorem gps_iteration : forall syntax fuel env memory types returned final k acc abase pitch n alo blo bb c aview bview,
  map tc_erase (wf_body syntax)=gps_body_template syntax ids -> wf_yields syntax=[gid_next (gpi_core ids)] ->
  gid_bpitch (gpi_core ids)=gid_pitch (gpi_core ids) ->
  tc_word_constants (gm_word_ids (gid_split (gpi_core ids))) env ->
  env (wf_induction syntax)=Some (ScalarBinding (Bits Index k)) ->
  env (nth 0 (wf_arguments syntax) 0%nat)=Some (FloatingBinding (FloatBits Binary32 acc)) -> floating_raw_valid Binary32 acc ->
  env (gid_abase (gpi_core ids))=Some (ScalarBinding (Bits Index abase)) ->
  env (gid_pitch (gpi_core ids))=Some (ScalarBinding (Bits Index pitch)) ->
  env (gid_columns (gpi_core ids))=Some (ScalarBinding (Bits Index n)) ->
  env (gpi_alo ids)=Some (ScalarBinding (Bits Index alo)) ->
  env (gpi_blo ids)=Some (ScalarBinding (Bits Index blo)) ->
  env (wf_column syntax)=Some (ScalarBinding (Bits Index c)) ->
  (gpi_batched ids=true -> env (gid_bbat (gpi_core ids))=Some (ScalarBinding (Bits Index bb))) ->
  (gpi_batched ids=false -> bb=0) ->
  env (gid_a (gpi_core ids))=Some (FloatingMemrefBinding Binary32 aview) -> env (gid_b (gpi_core ids))=Some (FloatingMemrefBinding Binary32 bview) ->
  0<=k -> 0<=abase -> 0<=pitch -> 0<=n -> 0<=alo -> 0<=blo -> 0<=bb -> 0<=c ->
  abase+k+alo<scalar_half Index64 Index -> bb+c*pitch+k+blo<scalar_half Index64 Index ->
  eval_region_in_context fuel Index64 cfg context YieldExit types (wf_fold_region syntax) env memory=Returned (returned,final) ->
  returned=[FloatingBinding (FloatBits Binary32 (gps_step
    (tc_load_word cfg context memory aview (abase+k)) (tc_load_word cfg context memory aview (abase+k+alo))
    (tc_load_word cfg context memory bview (bb+c*pitch+k)) (tc_load_word cfg context memory bview (bb+c*pitch+k+blo)) acc))] /\
  final=memory.
Proof.
  intros syntax fuel env memory types returned final k acc abase pitch n alo blo bb c aview bview Body Yields BPitch
    Words Hk Hacc Vacc Habase Hpitch Hn Halo Hblo Hc Hbb Bb0 Ha Hb K0 A0 P0 N0 AL0 BL0 BB0 C0 ABound BBound Run.
  change (scalar_half Index64 Index) with 9223372036854775808 in ABound,BBound.
  unfold wf_fold_region in Run.
  unfold gps_body_template in Body.
  apply map_eq_app in Body as [la [rest1 [Split1 [Ea Rest1]]]].
  apply map_eq_app in Rest1 as [lb [rest2 [Split2 [Eb Rest2]]]].
  rewrite Split1,Split2,!fold_right_app in Run.
  (* the hi indices: [aidx = abase + k], [bidx = c*Kp + k] *)
  destruct (gm_a_part cfg context (gpi_core ids) Context (gps_bform (gpi_batched ids)) syntax la _ env memory _ _ _ _ k abase 0 pitch Ea Hk
    (fun _=>Habase) (fun E=>ltac:(discriminate E)) (fun E=>ltac:(discriminate E)) K0 A0 ltac:(lia) P0
    ltac:(unfold gm_a_word;cbn [gps_bform gf_at];change (scalar_half Index64 Index) with 9223372036854775808;lia) Run)
    as [fuel1 [env1 [Keep1 [Haidx Run1]]]];clear Run.
  assert (Hbb1:gpi_batched ids=true -> env1 (gid_bbat (gpi_core ids))=Some (ScalarBinding (Bits Index bb)))
    by (intros E;exact (Keep1 _ _ (Hbb E))).
  gps_keep Keep1;apply (fun X=>tc_word_constants_keep _ _ _ X Keep1) in Words;clear Keep1.
  destruct (gm_b_part cfg context (gpi_core ids) Context (gps_bform (gpi_batched ids)) syntax lb _ env1 memory _ _ _ _ k bb n pitch c
    Eb Hk Hc Hn (fun _=>ltac:(rewrite BPitch;exact Hpitch)) Hbb1 K0 BB0 N0 P0 C0
    ltac:(unfold gm_b_word,gm_b_inner;cbn [gps_bform gf_bt gf_batched];change (scalar_half Index64 Index) with 9223372036854775808;
      destruct (gpi_batched ids);nia)
    Run1) as [fuel2 [env2 [Keep2 [Hbidx Run2]]]];clear Run1.
  gps_keep Keep2;apply (fun X=>tc_word_constants_keep _ _ _ X Keep2) in Words;clear Keep2.
  unfold gm_a_word,gm_b_word,gm_b_inner in Haidx,Hbidx;cbn [gps_bform gf_at gf_bt gf_batched] in Haidx,Hbidx.
  replace (if gpi_batched ids then bb+(c*pitch+k) else c*pitch+k) with (bb+c*pitch+k) in Hbidx
    by (destruct (gpi_batched ids);[lia|rewrite (Bb0 eq_refl);lia]).
  unfold gps_index_template,gps_loads_template,gps_arith_template,gm_rna_template in Rest2.
  destruct rest2 as [|i0 [|i1 [|i2 [|i3 [|i4 [|i5 [|i6 [|i7 [|i8 [|i9 [|i10 [|i11 [|i12 [|i13 [|i14 [|i15
    [|i16 [|i17 [|i18 [|i19 [|i20 [|i21 [|i22 [|i23 [|i24 [|i25 [|i26 [|i27 [|i28 [|i29 [|i30 [|i31 [|i32 [|i33 [|i34
    [|i35 [|i36 rest]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]];
    cbn [map tc_rna_template app] in Rest2;try discriminate.
  destruct rest;[|discriminate].
  injection Rest2 as E0 E1 E2 E3 E4 E5 E6 E7 E8 E9 E10 E11 E12 E13 E14 E15 E16 E17 E18 E19 E20 E21 E22 E23 E24 E25 E26 E27
    E28 E29 E30 E31 E32 E33 E34 E35 E36.
  cbn [fold_right] in Run2;rewrite Yields in Run2.
  (* the lo indices: [alidx = aidx + LOA], [blidx = bidx + LOB] *)
  gps_scalar_head E0 Run2 Run3 V B;gps_index_value V;subst;pose proof (tc_fresh _ _ _ _ B) as Halidx;
    pose proof (tc_keeps_fresh _ _ _ _ B) as K;gm_transport B;clear B;
    apply (fun X=>tc_word_constants_keep _ _ _ X K) in Words;clear K.
  gps_scalar_head E1 Run3 Run4 V B;gps_index_value V;subst;pose proof (tc_fresh _ _ _ _ B) as Hblidx;
    pose proof (tc_keeps_fresh _ _ _ _ B) as K;gm_transport B;clear B;
    apply (fun X=>tc_word_constants_keep _ _ _ X K) in Words;clear K.
  (* the four loads *)
  gps_load E2 Run4 Run5 Ha Haidx Hahv Vah.
  gps_load E3 Run5 Run6 Ha Halidx Halv Val.
  gps_load E4 Run6 Run7 Hb Hbidx Hbhv Vbh.
  gps_load E5 Run7 Run8 Hb Hblidx Hblv Vbl.
  (* the four roundings *)
  gps_rna E6 E7 E8 E9 E10 E11 E12 Words Hahv Vah Run8 Run9 Hah.
  gps_rna E13 E14 E15 E16 E17 E18 E19 Words Halv Val Run9 Run10 Hal.
  gps_rna E20 E21 E22 E23 E24 E25 E26 Words Hbhv Vbh Run10 Run11 Hbh.
  gps_rna E27 E28 E29 E30 E31 E32 E33 Words Hblv Vbl Run11 Run12 Hbl.
  pose proof (tf32_rna_word_valid _ Vah) as Rah;pose proof (tf32_rna_word_valid _ Val) as Ral;
  pose proof (tf32_rna_word_valid _ Vbh) as Rbh;pose proof (tf32_rna_word_valid _ Vbl) as Rbl.
  (* [t1 = fma(al, bh, acc)], [t2 = fma(ah, bl, t1)], [next = fma(ah, bh, t2)] *)
  gps_fma E34 Run12 Run13 Hal Hbh Hacc Ral Rbh Vacc t1 C1 Ht1.
  pose proof (floating_compute_fma_valid _ _ _ _ _ _ C1) as Vt1.
  gps_fma E35 Run13 Run14 Hah Hbl Ht1 Rah Rbl Vt1 t2 C2 Ht2.
  pose proof (floating_compute_fma_valid _ _ _ _ _ _ C2) as Vt2.
  gps_fma E36 Run14 Run15 Hah Hbh Ht2 Rah Rbh Vt2 t3 C3 Hnext.
  (* the yield *)
  match type of Run15 with eval_region_in_context ?g _ _ _ _ _ _ _ _=_=>destruct g as [|g] end;
    cbn [eval_region_in_context] in Run15;rewrite Context in Run15;cbn [bind_execution exit_eqb] in Run15;[discriminate|].
  cbn [lookup_bindings] in Run15;rewrite Hnext in Run15;cbn [bind_execution] in Run15.
  unfold check_runtime_region_result,check_typed_region_result in Run15;cbn [bind_execution] in Run15.
  destruct (runtime_arguments_check _ _ _);[|discriminate].
  injection Run15 as <- <-;split;[|reflexivity].
  unfold gps_step,gt_fma_word;rewrite C1,C2,C3;reflexivity.
Qed.
End Graph.
