(** * The gate pre-activation folds of the scratch-free RNN source (M11, B3).

    [st_k_run]: the k-ascending FMA chain of one slice, with each h word read from h0 (first
    step) or from the out row of the previous step; [st_q_run]: the slice sum from +0 of those
    chains. Their words are [rn_partial] and the fold of [rn_gh] (RnnStep.v). *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Arith.Arith Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeTypes RuntimeMemory
 Structured RuntimeStructured StructuredIR FloatingBits FloatingCompute FloatingValue FloatingOps.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref AddressBinding LaunchContext AccessEvents OrderedTileGemm.
From Kcert.Analyses.integer Require Import SubgroupSourceExecution.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate Tf32SourceSteps Tf32SourceFold Tf32SourceIteration.
From Kcert.Analyses.phases Require Import ViewAccess WordMemory.
From Kcert.Analyses.grid Require Import RnnStep RnnSourceRun RnnSourceTemplate RnnSourcePhases RnnSerialTemplate RnnSerialSteps.
Import ListNotations.
Open Scope Z_scope.

Section Chain.
Variable cfg:byte_memory_config.
Variable context:thread_execution_context.
Hypothesis Context:check_execution_context Index64 context=Returned tt.
Variable ids:serial_ids.
Variable dims:rnn_dims.
Local Notation H:=(rn_hidden dims).
Local Notation B:=(rn_batch dims).
Local Notation S:=(rn_slices dims).
Local Notation N:=(rn_rows dims).
Local Notation D:=(rn_dirs dims).
Local Notation KS:=(rn_ks dims).
Local Notation T:=(rn_steps dims).
Hypothesis Dims:rt_dims_okb dims=true.

Definition st_flag (f:bool) := Some (ScalarBinding (Bits (Integer W1) (if f then 1 else 0))).
Lemma st_flag_check : forall f:bool,scalar_arguments_check Index64 [Integer W1] [Bits (Integer W1) (if f then 1 else 0)]=true.
Proof. intros [|];reflexivity. Qed.

(** Where the h words of a step are: h0 at [s0] (first step) or out at [s1]. *)
Definition st_hwords memory (f:bool) Vh0 Vout (s0 s1 len:nat) (hword:nat->Z) :=
  (f=true -> rs_view cfg context ReadAccess memory Vh0 (Z.of_nat (D*B*H)) /\
     forall k,(k<len)%nat -> word_at memory (view_allocation Vh0) (Z.of_nat (s0+k)) (flat_store_bytes cfg (hword k)) /\ rs_valid (hword k)) /\
  (f=false -> rs_view cfg context ReadAccess memory Vout (Z.of_nat (T*B*D*H)) /\
     forall k,(k<len)%nat -> word_at memory (view_allocation Vout) (Z.of_nat (s1+k)) (flat_store_bytes cfg (hword k)) /\ rs_valid (hword k)).

Ltac st_bound := apply (rk_small dims Dims);cbn [rs_nat_value];lia.
Ltac st_step Context Run :=
  rs_head Run;
  match goal with I:eval_instruction_in_context _ _ _ _ _ (ScalarInstruction _ (tc_index_op _) [?a;?b]) ?env _=Returned _ |- _=>
   match goal with Ha:env a=Some (ScalarBinding (Bits Index (Z.of_nat ?x))),Hb:env b=Some (ScalarBinding (Bits Index (Z.of_nat ?y))) |- _=>
    let B:=fresh "B" in let E:=fresh "E" in
    destruct (rs_nat_scalar _ _ _ _ _ _ _ _ _ _ _ _ x y Context I Ha Hb ltac:(cbn;tauto) ltac:(intros;discriminate) ltac:(st_bound))
      as [B E];clear I;subst;cbn [rs_nat_value] in B;rs_keep B end end.

Lemma st_k_run : forall fuel env memory local next gi (wb s0 s1:nat) (f:bool) w hword Vw Vh0 Vout,
  env (si_zero ids)=Some (ScalarBinding (Bits Index (Z.of_nat 0))) -> env (si_ks ids)=Some (ScalarBinding (Bits Index (Z.of_nat KS))) ->
  env (si_one ids)=Some (ScalarBinding (Bits Index 1)) -> env (si_fzero ids)=Some (rs_word_binding 0) ->
  env (sgi_wb gi)=Some (ScalarBinding (Bits Index (Z.of_nat wb))) ->
  env (sgi_s0 gi)=Some (ScalarBinding (Bits Index (Z.of_nat s0))) ->
  env (sgi_s1 gi)=Some (ScalarBinding (Bits Index (Z.of_nat s1))) -> env (si_first ids)=st_flag f ->
  env (si_w ids)=Some (FloatingMemrefBinding Binary32 Vw) -> env (si_h0 ids)=Some (FloatingMemrefBinding Binary32 Vh0) ->
  env (si_out ids)=Some (FloatingMemrefBinding Binary32 Vout) ->
  rs_view cfg context ReadAccess memory Vw (Z.of_nat (D*N*H)) -> rk_words cfg memory Vw (D*N*H) w ->
  st_hwords memory f Vh0 Vout s0 s1 KS hword ->
  (wb+KS<=D*N*H)%nat -> (s0+KS<=D*B*H)%nat -> (s1+KS<=T*B*D*H)%nat ->
  eval_instruction_in_context Index64 cfg context fuel (eval_region_in_context fuel Index64 cfg context)
    (ForInstruction (si_zero ids) (si_ks ids) (si_one ids) (sgi_k gi) [sgi_a gi] [si_fzero ids] [sgi_dot gi] [rt_float]
       (st_k_chain ids gi)) env memory=Returned (local,next) ->
  next=memory /\ local (sgi_dot gi)=Some (rs_word_binding
    (fold_left (fun acc k=>gt_fma_word (w (wb+k)%nat) (hword k) acc) (seq 0 KS) 0)) /\
  (forall x b,env x=Some b -> local x=Some b).
Proof.
  intros fuel env memory local next gi wb s0 s1 f w hword Vw Vh0 Vout Hz Hks Ho Hf Hwb Hs0 Hs1 Hfirst Hw Hh0 Hout Rw Ww [Yes No]
    Lw L0 L1 I.
  pose proof (rk_caps dims) as [C1 [C2 [C3 [C4 [C5 C6]]]]].
  destruct (rs_for_fold _ _ Context _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ 0 I Hz Hks Ho Hf rs_zero_valid
    ltac:(change (scalar_half Index64 Index) with (2^63);lia) ltac:(pose proof (rk_small dims Dims (D*N*H) C2);
      change (scalar_half Index64 Index) with (2^63);lia)) as [vals [Loop Bind]].
  set (step:=fun (index:Z) (acc:Z)=>gt_fma_word (w (wb+Z.to_nat index)%nat) (hword (Z.to_nat index)) acc).
  assert (Body:forall index acc returned next,Z.of_nat 0<=index<Z.of_nat KS -> rs_valid acc ->
    rs_fold_body (eval_region_in_context fuel Index64 cfg context) env (sgi_k gi) (sgi_a gi) (st_k_chain ids gi) index
      [tc_word_binding acc] memory=Returned (returned,next) -> returned=[tc_word_binding (step index acc)] /\ next=memory).
  - intros index acc returned m Range Valid Body.
    unfold rs_fold_body in Body;cbn [bind_runtime_values] in Body.
    destruct (bind_fresh env (sgi_k gi) _) as [e1| | | |] eqn:B1;cbn [bind_execution] in Body;try discriminate.
    destruct (bind_fresh e1 (sgi_a gi) _) as [e2| | | |] eqn:B2;cbn [bind_execution] in Body;try discriminate.
    cbn [bind_execution] in Body.
    assert (Hk:e2 (sgi_k gi)=Some (ScalarBinding (Bits Index (Z.of_nat (Z.to_nat index))))).
    { rewrite (tc_fresh_keep _ _ _ _ _ _ B2 (tc_fresh _ _ _ _ B1)),Z2Nat.id,rk_make_small by
        (pose proof (rk_small dims Dims (D*N*H) C2);lia);reflexivity. }
    pose proof (tc_fresh _ _ _ _ B2) as Hacc.
    unfold st_flag in Hfirst.
    repeat match goal with H:env ?x=Some ?b |- _=>pose proof (tc_fresh_keep _ _ _ _ _ _ B2 (tc_fresh_keep _ _ _ _ _ _ B1 H));clear H end.
    clear B1 B2.
    set (k:=Z.to_nat index) in *.
    assert (Lk:(k<KS)%nat) by lia.
    unfold st_k_chain in Body;cbn [rs_prepend] in Body;unfold rt_add in Body.
    rename Body into Run.
    do 3 st_step Context Run.
    rs_head Run;destruct (rs_load _ _ Context _ _ _ _ _ _ _ _ _ _ _ (Z.of_nat (wb+k)) (w (wb+k)%nat) I0 Rw
      ltac:(lia) ltac:(eassumption) ltac:(eassumption) ltac:(apply Ww;lia) ltac:(apply Ww;lia)) as [B ->];clear I0;rs_keep B.
    rs_head Run.
    edestruct (st_choose_run _ _ Context _ _ _ _ _ _ _ (if f then 1 else 0) _ _ _ _ _ _ Vh0 Vout (Z.of_nat (D*B*H)) (Z.of_nat (T*B*D*H))
        (Z.of_nat (s0+k)) (Z.of_nat (s1+k)) (hword k) (hword k) I0) as [B ->];
      [eassumption|apply st_flag_check| | |].
    { intros NZ;destruct f;[|cbn in NZ;lia];destruct (Yes eq_refl) as [R W].
      split;[exact R|split;[lia|split;[eassumption|split;[eassumption|apply W;lia]]]]. }
    { intros Z0;destruct f;[cbn in Z0;lia|];destruct (No eq_refl) as [R W].
      split;[exact R|split;[lia|split;[eassumption|split;[eassumption|apply W;lia]]]]. }
    clear I0.
    replace (if (if f then 1 else 0)=?0 then hword k else hword k) with (hword k) in B by (destruct f;reflexivity).
    rs_keep B.
    rs_head Run;destruct (tc_floating_instruction _ _ _ _ _ _ _ _ _ _ _ Context I0) as [vs [v [L [V [B ->]]]]];clear I0.
    cbn [lookup_bindings] in L;repeat match type of L with context[?f ?x] =>
      match goal with H:f x=Some _ |- _=>rewrite H in L end end.
    cbn [bind_execution] in L;injection L as <-.
    assert (Vh:rs_valid (hword k)) by (destruct f;[apply (proj2 (Yes eq_refl));lia|apply (proj2 (No eq_refl));lia]).
    apply rs_fma_eval in V;[subst v|apply Ww;lia|exact Vh|exact Valid].
    rs_keep B.
    destruct (rs_yield _ _ _ _ _ _ _ _ _ _ Context Run ltac:(eassumption)) as [-> ->];split;reflexivity.
  - destruct (tc_unit_fold rs_valid _ _ _ _ _ step _ _ _ _ _ (fun _ _ _=>rs_fma_valid _ _ _) Body rs_zero_valid Loop) as [Vals Same].
    subst vals;cbn [bind_runtime_values] in Bind.
    destruct (bind_fresh env (sgi_dot gi) _) as [l| | | |] eqn:B;cbn [bind_execution] in Bind;try discriminate.
    injection Bind as <-;split;[exact Same|split].
    + rewrite (tc_fresh _ _ _ _ B);unfold tc_word_binding,rs_word_binding;do 3 f_equal;unfold step.
      rewrite tc_zfold_seq;replace (Z.to_nat (Z.of_nat KS-Z.of_nat 0)) with KS by lia.
      apply rk_fold_ext;intros a t _;rewrite Nat2Z.id;reflexivity.
    + intros x b K;exact (tc_fresh_keep _ _ _ _ _ _ B K).
Qed.

(** The slice partial of [rn_partial], read through [hword]. *)
Definition st_partial w (wr:nat) (hword:nat->Z) (q:nat) :=
  fold_left (fun acc k=>gt_fma_word (w (wr+(q*KS+k))%nat) (hword (q*KS+k)%nat) acc) (seq 0 KS) 0.
Definition st_total w wr hword :=
  fold_left (fun acc q=>gt_binary_word ComputeAdd acc (st_partial w wr hword q)) (seq 0 S) 0.

Lemma st_q_run : forall fuel env memory local next gi (wr sb pb:nat) (f:bool) w hword Vw Vh0 Vout,
  env (si_zero ids)=Some (ScalarBinding (Bits Index (Z.of_nat 0))) -> env (si_ks ids)=Some (ScalarBinding (Bits Index (Z.of_nat KS))) ->
  env (si_slices ids)=Some (ScalarBinding (Bits Index (Z.of_nat S))) ->
  env (si_one ids)=Some (ScalarBinding (Bits Index 1)) -> env (si_fzero ids)=Some (rs_word_binding 0) ->
  env (sgi_wrow gi)=Some (ScalarBinding (Bits Index (Z.of_nat wr))) ->
  env (si_sbase ids)=Some (ScalarBinding (Bits Index (Z.of_nat sb))) ->
  env (si_pbase ids)=Some (ScalarBinding (Bits Index (Z.of_nat pb))) -> env (si_first ids)=st_flag f ->
  env (si_w ids)=Some (FloatingMemrefBinding Binary32 Vw) -> env (si_h0 ids)=Some (FloatingMemrefBinding Binary32 Vh0) ->
  env (si_out ids)=Some (FloatingMemrefBinding Binary32 Vout) ->
  rs_view cfg context ReadAccess memory Vw (Z.of_nat (D*N*H)) -> rk_words cfg memory Vw (D*N*H) w ->
  st_hwords memory f Vh0 Vout sb pb H hword ->
  (wr+H<=D*N*H)%nat -> (sb+H<=D*B*H)%nat -> (pb+H<=T*B*D*H)%nat ->
  eval_instruction_in_context Index64 cfg context fuel (eval_region_in_context fuel Index64 cfg context)
    (ForInstruction (si_zero ids) (si_slices ids) (si_one ids) (sgi_q gi) [sgi_acc gi] [si_fzero ids] [sgi_total gi] [rt_float]
       (st_q_chain ids gi)) env memory=Returned (local,next) ->
  next=memory /\ local (sgi_total gi)=Some (rs_word_binding (st_total w wr hword)) /\
  (forall x b,env x=Some b -> local x=Some b).
Proof.
  intros fuel env memory local next gi wr sb pb f w hword Vw Vh0 Vout Hz Hks Hs Ho Hf Hwr Hsb Hpb Hfirst Hw Hh0 Hout Rw Ww Hh
    Lw L0 L1 I.
  pose proof (rk_caps dims) as [C1 [C2 [C3 [C4 [C5 C6]]]]].
  destruct (rk_dims dims Dims) as [G0 [H0 [B0 [S0 [T0 [D0 [D2 [SK _]]]]]]]].
  assert (SH:(S<=D*N*H)%nat).
  { assert (K0:(KS<>0)%nat) by (intro E;rewrite E in SK;lia).
    assert (N1:(1<=N)%nat) by (unfold rn_rows;change 1%nat with (1*1)%nat;apply Nat.mul_le_mono;lia).
    apply (Nat.le_trans _ H);[rewrite <-SK;destruct KS;[contradiction|lia]|].
    apply (Nat.le_trans _ (1*1*H));[lia|repeat apply Nat.mul_le_mono;lia]. }
  destruct (rs_for_fold _ _ Context _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ 0 I Hz Hs Ho Hf rs_zero_valid
    ltac:(change (scalar_half Index64 Index) with (2^63);lia) ltac:(pose proof (rk_small dims Dims (D*N*H) C2);
      change (scalar_half Index64 Index) with (2^63);lia)) as [vals [Loop Bind]].
  set (step:=fun (index:Z) (acc:Z)=>gt_binary_word ComputeAdd acc (st_partial w wr hword (Z.to_nat index))).
  assert (Body:forall index acc returned next,Z.of_nat 0<=index<Z.of_nat S -> rs_valid acc ->
    rs_fold_body (eval_region_in_context fuel Index64 cfg context) env (sgi_q gi) (sgi_acc gi) (st_q_chain ids gi) index
      [tc_word_binding acc] memory=Returned (returned,next) -> returned=[tc_word_binding (step index acc)] /\ next=memory).
  - intros index acc returned m Range Valid Body.
    unfold rs_fold_body in Body;cbn [bind_runtime_values] in Body.
    destruct (bind_fresh env (sgi_q gi) _) as [e1| | | |] eqn:B1;cbn [bind_execution] in Body;try discriminate.
    destruct (bind_fresh e1 (sgi_acc gi) _) as [e2| | | |] eqn:B2;cbn [bind_execution] in Body;try discriminate.
    cbn [bind_execution] in Body.
    assert (Hq:e2 (sgi_q gi)=Some (ScalarBinding (Bits Index (Z.of_nat (Z.to_nat index))))).
    { rewrite (tc_fresh_keep _ _ _ _ _ _ B2 (tc_fresh _ _ _ _ B1)),Z2Nat.id,rk_make_small by
        (pose proof (rk_small dims Dims (D*N*H) C2);lia);reflexivity. }
    pose proof (tc_fresh _ _ _ _ B2) as Hacc.
    unfold st_flag in Hfirst.
    repeat match goal with H:env ?x=Some ?b |- _=>pose proof (tc_fresh_keep _ _ _ _ _ _ B2 (tc_fresh_keep _ _ _ _ _ _ B1 H));clear H end.
    clear B1 B2.
    set (q:=Z.to_nat index) in *.
    assert (Lq:(q<S)%nat) by lia.
    assert (QK:(q*KS+KS<=rn_hidden dims)%nat) by (rewrite <-SK;replace (q*KS+KS)%nat with ((q+1)*KS)%nat by ring;apply Nat.mul_le_mono_r;lia).
    unfold st_q_chain in Body;cbn [rs_prepend] in Body;unfold rt_add,rt_mul in Body.
    rename Body into Run.
    do 4 st_step Context Run.
    rs_head Run.
    destruct (st_k_run _ _ _ _ _ gi (wr+q*KS) (sb+q*KS) (pb+q*KS) f w (fun k=>hword (q*KS+k)%nat) Vw Vh0 Vout
      ltac:(eassumption) ltac:(eassumption) ltac:(eassumption) ltac:(eassumption) ltac:(eassumption) ltac:(eassumption)
      ltac:(eassumption) ltac:(unfold st_flag;eassumption) ltac:(eassumption) ltac:(eassumption) ltac:(eassumption) Rw Ww
      ltac:(destruct Hh as [Y N'];split;intros E;[destruct (Y E) as [R W]|destruct (N' E) as [R W]];split;try exact R;
        intros k Lk;replace (sb+q*KS+k)%nat with (sb+(q*KS+k))%nat by ring;replace (pb+q*KS+k)%nat with (pb+(q*KS+k))%nat by ring;
        apply W;lia)
      ltac:(lia) ltac:(lia) ltac:(lia) I0) as [-> [Hdot Keep]];clear I0.
    rs_head Run;destruct (tc_floating_instruction _ _ _ _ _ _ _ _ _ _ _ Context I0) as [vs [v [L [V [B ->]]]]];clear I0.
    cbn [lookup_bindings] in L;rewrite Hdot in L;
    match goal with Ha:_ (sgi_acc gi)=Some (tc_word_binding acc) |- _=>rewrite (Keep _ _ Ha) in L end.
    cbn [bind_execution] in L;injection L as <-.
    apply rs_add_eval in V;[subst v|exact Valid|apply rk_fold_valid;[intros;apply rs_fma_valid|exact rs_zero_valid]].
    rs_keep B.
    destruct (rs_yield _ _ _ _ _ _ _ _ _ _ Context Run ltac:(eassumption)) as [-> ->];split;[|reflexivity].
    unfold step,st_partial;fold q.
    rewrite (rk_fold_ext _ (fun acc k=>gt_fma_word (w (wr+(q*KS+k))%nat) (hword (q*KS+k)%nat) acc)) by (intros a k _;do 2 f_equal;lia);reflexivity.
  - destruct (tc_unit_fold rs_valid _ _ _ _ _ step _ _ _ _ _ (fun _ _ _=>rs_add_valid _ _) Body rs_zero_valid Loop) as [Vals Same].
    subst vals;cbn [bind_runtime_values] in Bind.
    destruct (bind_fresh env (sgi_total gi) _) as [l| | | |] eqn:B;cbn [bind_execution] in Bind;try discriminate.
    injection Bind as <-;split;[exact Same|split].
    + rewrite (tc_fresh _ _ _ _ B);unfold tc_word_binding,rs_word_binding;do 3 f_equal;unfold step,st_total.
      rewrite tc_zfold_seq;replace (Z.to_nat (Z.of_nat S-Z.of_nat 0)) with S by lia.
      apply rk_fold_ext;intros a t _;rewrite Nat2Z.id;reflexivity.
    + intros x b K;exact (tc_fresh_keep _ _ _ _ _ _ B K).
Qed.

(** The fold is [rn_gh]'s, for the state [h] of direction [d] and batch row [b]. *)
Lemma st_total_gh : forall w (h:rn_state) d n b,
  st_total w ((d*N+n)*H) (h d b) = fold_left (fun acc q=>gt_binary_word ComputeAdd acc (rn_partial dims w h d n b q)) (seq 0 S) 0.
Proof.
  intros w h d n b;unfold st_total,st_partial,rn_partial,rn_w_index;reflexivity.
Qed.
End Chain.
