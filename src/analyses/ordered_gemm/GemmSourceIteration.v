(** One iteration of the ordered GEMM source fold body. A successful
    iteration returns [step(A[ia], B[ib], acc)], where [ia] and [ib] are the
    form's word indices ([abase+k] and [k*N+c] for the row-major form), for the source's own
    arithmetic (one FMA, or a multiply then an add), where the words are the
    source's own loads, and leaves memory unchanged. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeTypes RuntimeStructured
 StructuredIR FloatingBits FloatingCompute FloatingValue FloatingOps RuntimeMemory.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext Memref TypedMemory TypedStorage TypedMemref.
From Kcert.Spec.target Require Import Tf32Numerics.
From Kcert.Spec.machine Require Import OrderedTileGemm.
From Kcert.Analyses.correspondence Require Import SourceLoadedBits.
From Kcert.Analyses.integer Require Import SubgroupSourceExecution.
From Kcert.Analyses.software Require Import SoftwareApproxSteps FloatingSoftwareExecution.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate Tf32SourceSteps Tf32SourceFold Tf32SourceIteration.
From Kcert.Analyses.ordered_gemm Require Import GemmSourceTemplate.
Import ListNotations.
Open Scope Z_scope.

(** The source step of an arithmetic body, on raw FP32 words. *)
Definition gm_word_step arith (a b acc:Z) : Z := match arith with
  | GtFma=>gt_fma_word a b acc
  | GtMulAdd=>gt_binary_word ComputeAdd acc (gt_binary_word ComputeMultiply a b)
  | GtSplitTf32=>gt_split_step a b acc
  | GtTf32=>gt_tf32_step a b acc end.
Lemma gm_word_step_shape : forall s a b acc,gt_step s a b acc=gm_word_step (gt_arith s) a b acc.
Proof. intros s a b acc;unfold gt_step,gm_word_step;destruct (gt_arith s);reflexivity. Qed.
Lemma gm_binary_word_valid : forall op a b,floating_raw_valid Binary32 (gt_binary_word op a b).
Proof.
  intros op a b;unfold gt_binary_word.
  destruct (floating_compute_binary Binary32 NearestEven op a b) eqn:E;[eapply floating_compute_binary_valid;exact E|].
  unfold floating_raw_valid;cbn;lia.
Qed.
Lemma gm_fma_word_valid : forall a b c,floating_raw_valid Binary32 (gt_fma_word a b c).
Proof.
  intros a b c;unfold gt_fma_word.
  destruct (floating_compute_fma Binary32 NearestEven a b c) eqn:E;[eapply floating_compute_fma_valid;exact E|].
  unfold floating_raw_valid;cbn;lia.
Qed.
Lemma gm_word_step_valid : forall arith a b acc,floating_raw_valid Binary32 (gm_word_step arith a b acc).
Proof.
  intros [| | |] a b acc;cbn [gm_word_step];[apply gm_fma_word_valid|apply gm_binary_word_valid| |].
  - unfold gt_split_step;apply gm_fma_word_valid.
  - unfold gt_tf32_step;apply gm_fma_word_valid.
Qed.

(** The A and B word indices of a form (#411): [abase + k] or [k*P + r] for
    A ([k*P + abase] for a batched transposed A, #457); [k*N + c] or [c*Q + k]
    for B, after the batch offset [bbat] when batched. *)
Definition gm_a_word f (abase r pitch k:Z) := if gf_at f then k*pitch+(if gf_ab f then abase else r) else abase+k.
Definition gm_b_inner f (n q c k:Z) := if gf_bt f then c*q+k else k*n+c.
Definition gm_b_word f (bbat n q c k:Z) := if gf_batched f then bbat+gm_b_inner f n q c k else gm_b_inner f n q c k.

(** Peel one instruction and keep every known binding of the environment. *)
Ltac gm_transport B :=
  match type of B with bind_fresh ?env _ _=Returned ?next=>
    repeat match goal with H:env ?x=Some ?b |- _=>apply (tc_fresh_keep _ _ _ _ _ _ B) in H end
  end.

Section Graph.
Variable cfg:byte_memory_config.
Variable context:thread_execution_context.
Variable ids:gm_ids.
Hypothesis Context:check_execution_context Index64 context=Returned tt.

Ltac gm_scalar_head E Run Run' V B :=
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
Ltac gm_finish_scalar V B H :=
  subst;pose proof (tc_fresh _ _ _ _ B) as H;gm_transport B;clear B.

(** Like [gm_finish_scalar], and extend a [tc_keeps] chain from the entry environment. *)
Ltac gm_finish_kept V B H Keep :=
  subst;pose proof (tc_fresh _ _ _ _ B) as H;
  apply (fun K=>tc_keeps_trans _ _ _ K (tc_keeps_fresh _ _ _ _ B)) in Keep;
  gm_transport B;clear B.
Ltac gm_index_value V :=
  rewrite tc_index_value in V by (change (scalar_half Index64 Index) with 9223372036854775808;nia).

(** The A index part: [aidx] is [gm_a_word]. *)
Lemma gm_a_part : forall f syntax instructions fuel env memory types tail returned final k abase r pitch,
  map tc_erase instructions=gm_a_template f syntax ids ->
  env (wf_induction syntax)=Some (ScalarBinding (Bits Index k)) ->
  (gm_at_row f=false -> env (gid_abase ids)=Some (ScalarBinding (Bits Index abase))) ->
  (gf_at f=true -> env (gid_pitch ids)=Some (ScalarBinding (Bits Index pitch))) ->
  (gm_at_row f=true -> env (wf_row syntax)=Some (ScalarBinding (Bits Index r))) ->
  0<=k -> 0<=abase -> 0<=r -> 0<=pitch -> gm_a_word f abase r pitch k<scalar_half Index64 Index ->
  eval_region_in_context fuel Index64 cfg context YieldExit types (fold_right RegionDo tail instructions) env memory=
    Returned (returned,final) ->
  exists fuel' env',tc_keeps env env' /\ env' (gid_aidx ids)=Some (ScalarBinding (Bits Index (gm_a_word f abase r pitch k))) /\
    eval_region_in_context fuel' Index64 cfg context YieldExit types tail env' memory=Returned (returned,final).
Proof.
  intros f syntax instructions fuel env memory types tail returned final k abase r pitch E Hk Habase Hpitch Hr K0 A0 R0 P0 Bound Run.
  assert (Keep:tc_keeps env env) by (intros id binding Known;exact Known).
  unfold gm_a_template,gm_akp,gm_arow in E;unfold gm_a_word in Bound|-*;unfold gm_at_row in Habase,Hr.
  change (scalar_half Index64 Index) with 9223372036854775808 in Bound.
  destruct (gf_at f) eqn:At;cbn [andb negb] in Habase,Hr.
  - specialize (Hpitch eq_refl).
    destruct (gf_ab f) eqn:Ab;cbn [negb] in Habase,Hr.
    + (* a batched transposed A (#457): [arp = k*P; aidx = arp + abase] *)
      specialize (Habase eq_refl);clear Hr.
      destruct instructions as [|i0 [|i1 [|]]];cbn [map] in E;try discriminate;injection E as E0 E1.
      cbn [fold_right] in Run.
      gm_scalar_head E0 Run Run1 V B;gm_index_value V;gm_finish_kept V B Hab Keep.
      gm_scalar_head E1 Run1 Run2 V B;gm_index_value V;gm_finish_kept V B Haidx Keep.
      eexists _,_;split;[exact Keep|split;[exact Haidx|exact Run2]].
    + specialize (Hr eq_refl);clear Habase.
      destruct instructions as [|i0 [|i1 [|]]];cbn [map] in E;try discriminate;injection E as E0 E1.
      cbn [fold_right] in Run.
      gm_scalar_head E0 Run Run1 V B;gm_index_value V;gm_finish_kept V B Hab Keep.
      gm_scalar_head E1 Run1 Run2 V B;gm_index_value V;gm_finish_kept V B Haidx Keep.
      eexists _,_;split;[exact Keep|split;[exact Haidx|exact Run2]].
  - specialize (Habase eq_refl);clear Hpitch Hr.
    destruct instructions as [|i0 [|]];cbn [map] in E;try discriminate;injection E as E0.
    cbn [fold_right] in Run.
    gm_scalar_head E0 Run Run1 V B;gm_index_value V;gm_finish_kept V B Haidx Keep.
    eexists _,_;split;[exact Keep|split;[exact Haidx|exact Run1]].
Qed.

(** The B index part: [bidx] is [gm_b_word]. *)
Lemma gm_b_part : forall f syntax instructions fuel env memory types tail returned final k bbat n q c,
  map tc_erase instructions=gm_b_template f syntax ids ->
  env (wf_induction syntax)=Some (ScalarBinding (Bits Index k)) ->
  env (wf_column syntax)=Some (ScalarBinding (Bits Index c)) ->
  env (gid_columns ids)=Some (ScalarBinding (Bits Index n)) ->
  (gf_bt f=true -> env (gid_bpitch ids)=Some (ScalarBinding (Bits Index q))) ->
  (gf_batched f=true -> env (gid_bbat ids)=Some (ScalarBinding (Bits Index bbat))) ->
  0<=k -> 0<=bbat -> 0<=n -> 0<=q -> 0<=c -> gm_b_word f bbat n q c k<scalar_half Index64 Index ->
  eval_region_in_context fuel Index64 cfg context YieldExit types (fold_right RegionDo tail instructions) env memory=
    Returned (returned,final) ->
  exists fuel' env',tc_keeps env env' /\ env' (gid_bidx ids)=Some (ScalarBinding (Bits Index (gm_b_word f bbat n q c k))) /\
    eval_region_in_context fuel' Index64 cfg context YieldExit types tail env' memory=Returned (returned,final).
Proof.
  intros f syntax instructions fuel env memory types tail returned final k bbat n q c E Hk Hc Hn Hq Hbbat K0 B0 N0 Q0 C0 Bound Run.
  assert (Keep:tc_keeps env env) by (intros id binding Known;exact Known).
  unfold gm_b_template,gm_b_core_template,gm_b_batch_template,gm_binner in E;unfold gm_b_word,gm_b_inner in Bound|-*.
  change (scalar_half Index64 Index) with 9223372036854775808 in Bound.
  destruct (gf_bt f) eqn:Bt;destruct (gf_batched f) eqn:Batched;cbn [app] in E.
  - specialize (Hq eq_refl);specialize (Hbbat eq_refl).
    destruct instructions as [|i0 [|i1 [|i2 [|]]]];cbn [map] in E;try discriminate;injection E as E0 E1 E2.
    cbn [fold_right] in Run.
    gm_scalar_head E0 Run Run1 V B;gm_index_value V;gm_finish_kept V B Hbb Keep.
    gm_scalar_head E1 Run1 Run2 V B;gm_index_value V;gm_finish_kept V B Hin Keep.
    gm_scalar_head E2 Run2 Run3 V B;gm_index_value V;gm_finish_kept V B Hbidx Keep.
    eexists _,_;split;[exact Keep|split;[exact Hbidx|exact Run3]].
  - specialize (Hq eq_refl);clear Hbbat.
    destruct instructions as [|i0 [|i1 [|]]];cbn [map] in E;try discriminate;injection E as E0 E1.
    cbn [fold_right] in Run.
    gm_scalar_head E0 Run Run1 V B;gm_index_value V;gm_finish_kept V B Hbb Keep.
    gm_scalar_head E1 Run1 Run2 V B;gm_index_value V;gm_finish_kept V B Hbidx Keep.
    eexists _,_;split;[exact Keep|split;[exact Hbidx|exact Run2]].
  - specialize (Hbbat eq_refl);clear Hq.
    destruct instructions as [|i0 [|i1 [|i2 [|]]]];cbn [map] in E;try discriminate;injection E as E0 E1 E2.
    cbn [fold_right] in Run.
    gm_scalar_head E0 Run Run1 V B;gm_index_value V;gm_finish_kept V B Hbb Keep.
    gm_scalar_head E1 Run1 Run2 V B;gm_index_value V;gm_finish_kept V B Hin Keep.
    gm_scalar_head E2 Run2 Run3 V B;gm_index_value V;gm_finish_kept V B Hbidx Keep.
    eexists _,_;split;[exact Keep|split;[exact Hbidx|exact Run3]].
  - clear Hq Hbbat.
    destruct instructions as [|i0 [|i1 [|]]];cbn [map] in E;try discriminate;injection E as E0 E1.
    cbn [fold_right] in Run.
    gm_scalar_head E0 Run Run1 V B;gm_index_value V;gm_finish_kept V B Hbb Keep.
    gm_scalar_head E1 Run1 Run2 V B;gm_index_value V;gm_finish_kept V B Hbidx Keep.
    eexists _,_;split;[exact Keep|split;[exact Hbidx|exact Run2]].
Qed.

(** The split-TF32 body after its loads (#433): four roundings, two strict
    subtractions and three FMAs return [gt_split_step] of the loaded words. *)
Lemma gm_split_steps : forall syntax instructions fuel env memory types returned final aw bw acc,
  map tc_erase instructions=gm_split_template syntax ids -> wf_yields syntax=[gid_next ids] ->
  tc_word_constants (gm_word_ids (gid_split ids)) env ->
  env (gid_av ids)=Some (FloatingBinding (FloatBits Binary32 aw)) -> floating_raw_valid Binary32 aw ->
  env (gid_bv ids)=Some (FloatingBinding (FloatBits Binary32 bw)) -> floating_raw_valid Binary32 bw ->
  env (nth 0 (wf_arguments syntax) 0%nat)=Some (FloatingBinding (FloatBits Binary32 acc)) -> floating_raw_valid Binary32 acc ->
  eval_region_in_context fuel Index64 cfg context YieldExit types
    (fold_right RegionDo (RegionEnd YieldExit (wf_yields syntax)) instructions) env memory=Returned (returned,final) ->
  returned=[FloatingBinding (FloatBits Binary32 (gt_split_step aw bw acc))] /\ final=memory.
Proof.
  intros syntax instructions fuel env memory types returned final aw bw acc Body Yields Words Hav Va Hbv Vb Hacc Vacc Run.
  set (sp:=gid_split ids) in *;set (wids:=gm_word_ids sp) in *.
  unfold gm_split_template,gm_rna_template in Body;fold sp in Body.
  destruct instructions as [|i0 [|i1 [|i2 [|i3 [|i4 [|i5 [|i6 [|i7 [|i8 [|i9 [|i10 [|i11 [|i12 [|i13 [|i14 [|i15
    [|i16 [|i17 [|i18 [|i19 [|i20 [|i21 [|i22 [|i23 [|i24 [|i25 [|i26 [|i27 [|i28 [|i29 [|i30 [|i31 [|i32 rest]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]];
    cbn [map tc_rna_template app] in Body;try discriminate.
  destruct rest;[|discriminate].
  injection Body as E0 E1 E2 E3 E4 E5 E6 E7 E8 E9 E10 E11 E12 E13 E14 E15 E16 E17 E18 E19 E20 E21 E22 E23 E24 E25 E26 E27
    E28 E29 E30 E31 E32.
  cbn [fold_right] in Run;rewrite Yields in Run.
  (* the high word of A *)
  destruct (tc_rna_steps cfg context wids Context _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E0 E1 E2 E3 E4 E5 E6
    Words Hav Va Run) as [g0 [n0 [K0 [Hah Run0]]]];clear Run.
  pose proof (tf32_rna_word_valid _ Va) as Vah.
  (* the strict difference [a - hi a] *)
  apply tc_erase_floating_inv in E7;subst i7.
  destruct (subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ Run0) as [g1 [n1 [m1 [_ [I Run1]]]]];clear Run0.
  destruct (tc_floating_instruction _ _ _ _ _ _ _ _ _ _ _ Context I) as [vs [v [L [V [B ->]]]]];clear I;floating_in_reduce_in V.
  cbn [lookup_bindings] in L;rewrite (K0 _ _ Hav),Hah in L;cbn [bind_execution] in L;injection L as <-.
  destruct (floating_compute_binary_total Binary32 NearestEven ComputeSubtract _ _ Va Vah) as [ad Subtracted].
  rewrite (eval_floating_binary_bits Index64 Binary32 NearestEven ComputeSubtract _ _ ad Va Vah Subtracted) in V.
  injection V as <-.
  pose proof (tc_fresh _ _ _ _ B) as Had;pose proof (tc_keeps_fresh _ _ _ _ B) as K1;clear B.
  pose proof (floating_compute_binary_valid _ _ _ _ _ _ Subtracted) as Vad.
  (* the low word of A *)
  destruct (tc_rna_steps cfg context wids Context _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E8 E9 E10 E11 E12 E13 E14
    (tc_word_constants_keep _ _ _ (tc_word_constants_keep _ _ _ Words K0) K1) Had Vad Run1) as [g2 [n2 [K2 [Hal Run2]]]];clear Run1.
  pose proof (tf32_rna_word_valid _ Vad) as Val.
  (* the high word of B *)
  assert (W2:tc_word_constants wids n2)
    by exact (tc_word_constants_keep _ _ _ (tc_word_constants_keep _ _ _ (tc_word_constants_keep _ _ _ Words K0) K1) K2).
  destruct (tc_rna_steps cfg context wids Context _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E15 E16 E17 E18 E19 E20 E21
    W2 (K2 _ _ (K1 _ _ (K0 _ _ Hbv))) Vb Run2) as [g3 [n3 [K3 [Hbh Run3]]]];clear Run2.
  pose proof (tf32_rna_word_valid _ Vb) as Vbh.
  (* the strict difference [b - hi b] *)
  apply tc_erase_floating_inv in E22;subst i22.
  destruct (subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ Run3) as [g4 [n4 [m4 [_ [I Run4]]]]];clear Run3.
  destruct (tc_floating_instruction _ _ _ _ _ _ _ _ _ _ _ Context I) as [vs [v [L [V [B ->]]]]];clear I;floating_in_reduce_in V.
  cbn [lookup_bindings] in L;rewrite (K3 _ _ (K2 _ _ (K1 _ _ (K0 _ _ Hbv)))),Hbh in L;cbn [bind_execution] in L;injection L as <-.
  destruct (floating_compute_binary_total Binary32 NearestEven ComputeSubtract _ _ Vb Vbh) as [bd Subtracted'].
  rewrite (eval_floating_binary_bits Index64 Binary32 NearestEven ComputeSubtract _ _ bd Vb Vbh Subtracted') in V.
  injection V as <-.
  pose proof (tc_fresh _ _ _ _ B) as Hbd;pose proof (tc_keeps_fresh _ _ _ _ B) as K4;clear B.
  pose proof (floating_compute_binary_valid _ _ _ _ _ _ Subtracted') as Vbd.
  (* the low word of B *)
  destruct (tc_rna_steps cfg context wids Context _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E23 E24 E25 E26 E27 E28 E29
    (tc_word_constants_keep _ _ _ (tc_word_constants_keep _ _ _ W2 K3) K4) Hbd Vbd Run4) as [g5 [n5 [K5 [Hbl Run5]]]];clear Run4.
  pose proof (tf32_rna_word_valid _ Vbd) as Vbl.
  set (ah:=tf32_rna_word aw) in *;set (al:=tf32_rna_word ad) in *;set (bh:=tf32_rna_word bw) in *;set (bl:=tf32_rna_word bd) in *.
  (* [t1 = fma(lo a, hi b, acc)] *)
  apply tc_erase_floating_inv in E30;subst i30.
  destruct (subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ Run5) as [g6 [n6 [m6 [_ [I Run6]]]]];clear Run5.
  destruct (tc_floating_instruction _ _ _ _ _ _ _ _ _ _ _ Context I) as [vs [v [L [V [B ->]]]]];clear I;floating_in_reduce_in V.
  cbn [lookup_bindings] in L.
  rewrite (K5 _ _ (K4 _ _ (K3 _ _ Hal))),(K5 _ _ (K4 _ _ Hbh)),(K5 _ _ (K4 _ _ (K3 _ _ (K2 _ _ (K1 _ _ (K0 _ _ Hacc))))))
    in L;cbn [bind_execution] in L;injection L as <-.
  destruct (floating_compute_fma_total Binary32 NearestEven _ _ _ Val Vbh Vacc) as [t1 C1].
  rewrite (eval_floating_fma_bits Index64 Binary32 NearestEven _ _ _ t1 Val Vbh Vacc C1) in V;injection V as <-.
  pose proof (tc_fresh _ _ _ _ B) as Ht1;pose proof (tc_keeps_fresh _ _ _ _ B) as K6;clear B.
  pose proof (floating_compute_fma_valid _ _ _ _ _ _ C1) as Vt1.
  (* [t2 = fma(hi a, lo b, t1)] *)
  apply tc_erase_floating_inv in E31;subst i31.
  destruct (subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ Run6) as [g7 [n7 [m7 [_ [I Run7]]]]];clear Run6.
  destruct (tc_floating_instruction _ _ _ _ _ _ _ _ _ _ _ Context I) as [vs [v [L [V [B ->]]]]];clear I;floating_in_reduce_in V.
  cbn [lookup_bindings] in L.
  rewrite (K6 _ _ (K5 _ _ (K4 _ _ (K3 _ _ (K2 _ _ (K1 _ _ Hah)))))),(K6 _ _ Hbl),Ht1 in L;cbn [bind_execution] in L;injection L as <-.
  destruct (floating_compute_fma_total Binary32 NearestEven _ _ _ Vah Vbl Vt1) as [t2 C2].
  rewrite (eval_floating_fma_bits Index64 Binary32 NearestEven _ _ _ t2 Vah Vbl Vt1 C2) in V;injection V as <-.
  pose proof (tc_fresh _ _ _ _ B) as Ht2;pose proof (tc_keeps_fresh _ _ _ _ B) as K7;clear B.
  pose proof (floating_compute_fma_valid _ _ _ _ _ _ C2) as Vt2.
  (* [next = fma(hi a, hi b, t2)] *)
  apply tc_erase_floating_inv in E32;subst i32.
  destruct (subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ Run7) as [g8 [n8 [m8 [_ [I Run8]]]]];clear Run7.
  destruct (tc_floating_instruction _ _ _ _ _ _ _ _ _ _ _ Context I) as [vs [v [L [V [B ->]]]]];clear I;floating_in_reduce_in V.
  cbn [lookup_bindings] in L.
  rewrite (K7 _ _ (K6 _ _ (K5 _ _ (K4 _ _ (K3 _ _ (K2 _ _ (K1 _ _ Hah))))))),(K7 _ _ (K6 _ _ (K5 _ _ (K4 _ _ Hbh)))),Ht2 in L;
    cbn [bind_execution] in L;injection L as <-.
  destruct (floating_compute_fma_total Binary32 NearestEven _ _ _ Vah Vbh Vt2) as [result C3].
  rewrite (eval_floating_fma_bits Index64 Binary32 NearestEven _ _ _ result Vah Vbh Vt2 C3) in V;injection V as <-.
  pose proof (tc_fresh _ _ _ _ B) as Hnext;clear B.
  (* the yield *)
  destruct g8 as [|g9];cbn [eval_region_in_context] in Run8;rewrite Context in Run8;cbn [bind_execution exit_eqb] in Run8;
    [discriminate|].
  cbn [lookup_bindings] in Run8;rewrite Hnext in Run8;cbn [bind_execution] in Run8.
  unfold check_runtime_region_result,check_typed_region_result in Run8;cbn [bind_execution] in Run8.
  destruct (runtime_arguments_check _ _ _);[|discriminate].
  injection Run8 as <- <-;split;[|reflexivity].
  unfold gt_split_step,gt_split_hi,gt_split_lo,gt_fma_word,gt_binary_word.
  fold ah bh;rewrite Subtracted,Subtracted';fold al bl;rewrite C1,C2,C3;reflexivity.
Qed.

(** The single-TF32 body after its loads (#581): two roundings and one FMA
    return [gt_tf32_step] of the loaded words. *)
Lemma gm_tf32_steps : forall syntax instructions fuel env memory types returned final aw bw acc,
  map tc_erase instructions=gm_tf32_template syntax ids -> wf_yields syntax=[gid_next ids] ->
  tc_word_constants (gm_word_ids (gid_split ids)) env ->
  env (gid_av ids)=Some (FloatingBinding (FloatBits Binary32 aw)) -> floating_raw_valid Binary32 aw ->
  env (gid_bv ids)=Some (FloatingBinding (FloatBits Binary32 bw)) -> floating_raw_valid Binary32 bw ->
  env (nth 0 (wf_arguments syntax) 0%nat)=Some (FloatingBinding (FloatBits Binary32 acc)) -> floating_raw_valid Binary32 acc ->
  eval_region_in_context fuel Index64 cfg context YieldExit types
    (fold_right RegionDo (RegionEnd YieldExit (wf_yields syntax)) instructions) env memory=Returned (returned,final) ->
  returned=[FloatingBinding (FloatBits Binary32 (gt_tf32_step aw bw acc))] /\ final=memory.
Proof.
  intros syntax instructions fuel env memory types returned final aw bw acc Body Yields Words Hav Va Hbv Vb Hacc Vacc Run.
  set (sp:=gid_split ids) in *;set (wids:=gm_word_ids sp) in *.
  unfold gm_tf32_template,gm_rna_template in Body;fold sp in Body.
  destruct instructions as [|i0 [|i1 [|i2 [|i3 [|i4 [|i5 [|i6 [|i7 [|i8 [|i9 [|i10 [|i11 [|i12 [|i13 [|i14 rest]]]]]]]]]]]]]]];
    cbn [map tc_rna_template app] in Body;try discriminate.
  destruct rest;[|discriminate].
  injection Body as E0 E1 E2 E3 E4 E5 E6 E7 E8 E9 E10 E11 E12 E13 E14.
  cbn [fold_right] in Run;rewrite Yields in Run.
  (* the rounded word of A *)
  destruct (tc_rna_steps cfg context wids Context _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E0 E1 E2 E3 E4 E5 E6
    Words Hav Va Run) as [g0 [n0 [K0 [Har Run0]]]];clear Run.
  pose proof (tf32_rna_word_valid _ Va) as Var.
  (* the rounded word of B *)
  destruct (tc_rna_steps cfg context wids Context _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E7 E8 E9 E10 E11 E12 E13
    (tc_word_constants_keep _ _ _ Words K0) (K0 _ _ Hbv) Vb Run0) as [g1 [n1 [K1 [Hbr Run1]]]];clear Run0.
  pose proof (tf32_rna_word_valid _ Vb) as Vbr.
  set (ar:=tf32_rna_word aw) in *;set (br:=tf32_rna_word bw) in *.
  (* [next = fma(rna a, rna b, acc)] *)
  apply tc_erase_floating_inv in E14;subst i14.
  destruct (subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ Run1) as [g2 [n2 [m2 [_ [I Run2]]]]];clear Run1.
  destruct (tc_floating_instruction _ _ _ _ _ _ _ _ _ _ _ Context I) as [vs [v [L [V [B ->]]]]];clear I;floating_in_reduce_in V.
  cbn [lookup_bindings] in L.
  rewrite (K1 _ _ Har),Hbr,(K1 _ _ (K0 _ _ Hacc)) in L;cbn [bind_execution] in L;injection L as <-.
  destruct (floating_compute_fma_total Binary32 NearestEven _ _ _ Var Vbr Vacc) as [result C].
  rewrite (eval_floating_fma_bits Index64 Binary32 NearestEven _ _ _ result Var Vbr Vacc C) in V;injection V as <-.
  pose proof (tc_fresh _ _ _ _ B) as Hnext;clear B.
  (* the yield *)
  destruct g2 as [|g3];cbn [eval_region_in_context] in Run2;rewrite Context in Run2;cbn [bind_execution exit_eqb] in Run2;
    [discriminate|].
  cbn [lookup_bindings] in Run2;rewrite Hnext in Run2;cbn [bind_execution] in Run2.
  unfold check_runtime_region_result,check_typed_region_result in Run2;cbn [bind_execution] in Run2.
  destruct (runtime_arguments_check _ _ _);[|discriminate].
  injection Run2 as <- <-;split;[|reflexivity].
  unfold gt_tf32_step,gt_fma_word;fold ar br;rewrite C;reflexivity.
Qed.

(** One complete iteration of the fold body. *)
Theorem gm_iteration : forall f arith syntax fuel env memory types returned final k acc abase r pitch bbat n q c aview bview,
  map tc_erase (wf_body syntax)=gm_body_template f arith syntax ids -> wf_yields syntax=[gid_next ids] ->
  (gm_roundedb arith=true -> tc_word_constants (gm_word_ids (gid_split ids)) env) ->
  env (wf_induction syntax)=Some (ScalarBinding (Bits Index k)) ->
  env (nth 0 (wf_arguments syntax) 0%nat)=Some (FloatingBinding (FloatBits Binary32 acc)) -> floating_raw_valid Binary32 acc ->
  env (gid_columns ids)=Some (ScalarBinding (Bits Index n)) ->
  (gm_at_row f=false -> env (gid_abase ids)=Some (ScalarBinding (Bits Index abase))) ->
  (gf_at f=true -> env (gid_pitch ids)=Some (ScalarBinding (Bits Index pitch))) ->
  (gm_at_row f=true -> env (wf_row syntax)=Some (ScalarBinding (Bits Index r))) ->
  (gf_bt f=true -> env (gid_bpitch ids)=Some (ScalarBinding (Bits Index q))) ->
  (gf_batched f=true -> env (gid_bbat ids)=Some (ScalarBinding (Bits Index bbat))) ->
  env (wf_column syntax)=Some (ScalarBinding (Bits Index c)) ->
  env (gid_a ids)=Some (FloatingMemrefBinding Binary32 aview) -> env (gid_b ids)=Some (FloatingMemrefBinding Binary32 bview) ->
  0<=k -> 0<=abase -> 0<=r -> 0<=pitch -> 0<=bbat -> 0<=n -> 0<=q -> 0<=c ->
  gm_a_word f abase r pitch k<scalar_half Index64 Index -> gm_b_word f bbat n q c k<scalar_half Index64 Index ->
  eval_region_in_context fuel Index64 cfg context YieldExit types (wf_fold_region syntax) env memory=Returned (returned,final) ->
  returned=[FloatingBinding (FloatBits Binary32 (gm_word_step arith
    (tc_load_word cfg context memory aview (gm_a_word f abase r pitch k))
    (tc_load_word cfg context memory bview (gm_b_word f bbat n q c k)) acc))] /\ final=memory.
Proof.
  intros f arith syntax fuel env memory types returned final k acc abase r pitch bbat n q c aview bview Body Yields
    Words Hk Hacc Vacc Hn Habase Hpitch Hr Hq Hbbat Hc Ha Hb K0 A0 R0 P0 BB0 N0 Q0 C0 ABound BBound Run.
  unfold wf_fold_region in Run.
  unfold gm_body_template,gm_load_template in Body;rewrite <-!app_assoc in Body.
  apply map_eq_app in Body as [la [rest1 [Split1 [Ea Rest1]]]].
  apply map_eq_app in Rest1 as [lb [rest2 [Split2 [Eb Rest2]]]].
  rewrite Split1,Split2,!fold_right_app in Run.
  destruct (gm_a_part f syntax la _ env memory _ _ _ _ k abase r pitch Ea Hk Habase Hpitch Hr K0 A0 R0 P0 ABound Run)
    as [fuel1 [env1 [Keep1 [Haidx Run1]]]];clear Run.
  destruct (gm_b_part f syntax lb _ env1 memory _ _ _ _ k bbat n q c Eb (Keep1 _ _ Hk) (Keep1 _ _ Hc) (Keep1 _ _ Hn)
    (fun E=>Keep1 _ _ (Hq E)) (fun E=>Keep1 _ _ (Hbbat E)) K0 BB0 N0 Q0 C0 BBound Run1)
    as [fuel2 [env2 [Keep2 [Hbidx Run3]]]];clear Run1.
  apply Keep1,Keep2 in Hacc,Ha,Hb;apply Keep2 in Haidx.
  assert (Words2:gm_roundedb arith=true -> tc_word_constants (gm_word_ids (gid_split ids)) env2)
    by (intros E;exact (tc_word_constants_keep _ _ _ (tc_word_constants_keep _ _ _ (Words E) Keep1) Keep2)).
  clear Habase Hpitch Hr Hq Hbbat Hk Hc Hn Keep1 Keep2 Words.
  unfold gm_loads_template in Rest2.
  destruct rest2 as [|i3 [|i4 rest]];cbn [map app] in Rest2;try discriminate;injection Rest2 as E3 E4 Arith.
  cbn [fold_right] in Run3.
  (* the A load *)
  apply tc_erase_load_inv in E3;subst i3.
  destruct (subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ Run3) as [f4 [e4 [m4 [_ [I Run4]]]]];clear Run3.
  destruct (tc_load_instruction _ _ _ _ _ _ _ _ _ _ _ Context I) as [d [vs [v [Lv [Li [Ld [B ->]]]]]]];clear I.
  unfold lookup_runtime_view in Lv;rewrite Ha in Lv;injection Lv as <-.
  cbn [lookup_scalars] in Li;rewrite Haidx in Li;cbn [bind_execution] in Li;injection Li as <-.
  destruct (tc_floating_load_word _ _ _ _ _ _ Ld) as [-> ValidA];clear Ld.
  pose proof (tc_fresh _ _ _ _ B) as Hav.
  assert (Words4:gm_roundedb arith=true -> tc_word_constants (gm_word_ids (gid_split ids)) e4)
    by (intros E;exact (tc_word_constants_keep _ _ _ (Words2 E) (tc_keeps_fresh _ _ _ _ B))).
  gm_transport B;clear B Words2.
  (* the B load *)
  apply tc_erase_load_inv in E4;subst i4.
  destruct (subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ Run4) as [f5 [e5 [m5 [_ [I Run5]]]]];clear Run4.
  destruct (tc_load_instruction _ _ _ _ _ _ _ _ _ _ _ Context I) as [d [vs [v [Lv [Li [Ld [B ->]]]]]]];clear I.
  unfold lookup_runtime_view in Lv;rewrite Hb in Lv;injection Lv as <-.
  cbn [lookup_scalars] in Li;rewrite Hbidx in Li;cbn [bind_execution] in Li;injection Li as <-.
  destruct (tc_floating_load_word _ _ _ _ _ _ Ld) as [-> ValidB];clear Ld.
  pose proof (tc_fresh _ _ _ _ B) as Hbv.
  assert (Words5:gm_roundedb arith=true -> tc_word_constants (gm_word_ids (gid_split ids)) e5)
    by (intros E;exact (tc_word_constants_keep _ _ _ (Words4 E) (tc_keeps_fresh _ _ _ _ B))).
  gm_transport B;clear B Words4.
  set (aw:=tc_load_word cfg context memory aview (gm_a_word f abase r pitch k)) in *.
  set (bw:=tc_load_word cfg context memory bview (gm_b_word f bbat n q c k)) in *.
  destruct arith;cbn [gm_arith_template] in Arith;[rewrite Yields in Run5|rewrite Yields in Run5| |].
  - (* one fused multiply-add *)
    destruct rest as [|i5 [|]];cbn [map] in Arith;try discriminate;injection Arith as E5.
    apply tc_erase_floating_inv in E5;subst i5.
    destruct (subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ Run5) as [f6 [e6 [m6 [_ [I Run6]]]]];clear Run5.
    destruct (tc_floating_instruction _ _ _ _ _ _ _ _ _ _ _ Context I) as [vs [v [L [V [B ->]]]]];clear I;floating_in_reduce_in V.
    cbn [lookup_bindings] in L;rewrite Hav,Hbv,Hacc in L;cbn [bind_execution] in L;injection L as <-.
    destruct (floating_compute_fma_total Binary32 NearestEven _ _ _ ValidA ValidB Vacc) as [result Computed].
    rewrite (eval_floating_fma_bits Index64 Binary32 NearestEven _ _ _ result ValidA ValidB Vacc Computed) in V;injection V as <-.
    pose proof (tc_fresh _ _ _ _ B) as Hnext;clear B.
    destruct f6 as [|f7];cbn [eval_region_in_context] in Run6;rewrite Context in Run6;cbn [bind_execution exit_eqb] in Run6;
      [discriminate|].
    cbn [lookup_bindings] in Run6;rewrite Hnext in Run6;cbn [bind_execution] in Run6.
    unfold check_runtime_region_result,check_typed_region_result in Run6;cbn [bind_execution] in Run6.
    destruct (runtime_arguments_check _ _ _);[|discriminate].
    injection Run6 as <- <-;split;[|reflexivity].
    cbn [gm_word_step];unfold gt_fma_word;rewrite Computed;reflexivity.
  - (* a multiply, then an add of the carry and the product *)
    destruct rest as [|i5 [|i6 [|]]];cbn [map] in Arith;try discriminate;injection Arith as E5 E6.
    apply tc_erase_floating_inv in E5,E6;subst i5 i6.
    destruct (subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ Run5) as [f6 [e6 [m6 [_ [I Run6]]]]];clear Run5.
    destruct (tc_floating_instruction _ _ _ _ _ _ _ _ _ _ _ Context I) as [vs [v [L [V [B ->]]]]];clear I;floating_in_reduce_in V.
    cbn [lookup_bindings] in L;rewrite Hav,Hbv in L;cbn [bind_execution] in L;injection L as <-.
    destruct (floating_compute_binary_total Binary32 NearestEven ComputeMultiply _ _ ValidA ValidB) as [product Multiplied].
    rewrite (eval_floating_binary_bits Index64 Binary32 NearestEven ComputeMultiply _ _ product ValidA ValidB Multiplied) in V.
    injection V as <-.
    pose proof (tc_fresh _ _ _ _ B) as Hprod;gm_transport B;clear B.
    pose proof (floating_compute_binary_valid _ _ _ _ _ _ Multiplied) as ValidP.
    destruct (subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ Run6) as [f7 [e7 [m7 [_ [I Run7]]]]];clear Run6.
    destruct (tc_floating_instruction _ _ _ _ _ _ _ _ _ _ _ Context I) as [vs [v [L [V [B ->]]]]];clear I;floating_in_reduce_in V.
    cbn [lookup_bindings] in L;rewrite Hacc,Hprod in L;cbn [bind_execution] in L;injection L as <-.
    destruct (floating_compute_binary_total Binary32 NearestEven ComputeAdd _ _ Vacc ValidP) as [sum Added].
    rewrite (eval_floating_binary_bits Index64 Binary32 NearestEven ComputeAdd _ _ sum Vacc ValidP Added) in V.
    injection V as <-.
    pose proof (tc_fresh _ _ _ _ B) as Hnext;clear B.
    destruct f7 as [|f8];cbn [eval_region_in_context] in Run7;rewrite Context in Run7;cbn [bind_execution exit_eqb] in Run7;
      [discriminate|].
    cbn [lookup_bindings] in Run7;rewrite Hnext in Run7;cbn [bind_execution] in Run7.
    unfold check_runtime_region_result,check_typed_region_result in Run7;cbn [bind_execution] in Run7.
    destruct (runtime_arguments_check _ _ _);[|discriminate].
    injection Run7 as <- <-;split;[|reflexivity].
    cbn [gm_word_step];unfold gt_binary_word;rewrite Multiplied,Added;reflexivity.
  - (* the split-TF32 body (#433) *)
    cbn [gm_word_step].
    exact (gm_split_steps syntax rest _ e5 memory types returned final aw bw acc Arith Yields (Words5 eq_refl)
      Hav ValidA Hbv ValidB Hacc Vacc Run5).
  - (* the single-TF32 body (#581) *)
    cbn [gm_word_step].
    exact (gm_tf32_steps syntax rest _ e5 memory types returned final aw bw acc Arith Yields (Words5 eq_refl)
      Hav ValidA Hbv ValidB Hacc Vacc Run5).
Qed.
End Graph.
