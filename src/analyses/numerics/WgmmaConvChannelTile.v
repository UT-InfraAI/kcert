(** A WGMMA launch on a contiguous KRSC channel slice can also serve a
    strided output by sampling its unit-stride result.  The flattened
    source's column stride is in words, so [dx] denotes the dense column
    stride (the physical channel count) and [sx] denotes the pixel stride.
    The same KRSC terms, padding tests, FP32 FMA chain and numerical budget
    are used at each sampled output. *)
From Stdlib Require Import ZArith.ZArith Arith.PeanoNat Lists.List Lia.
From Kcert.Spec.machine Require Import Tf32MmaContraction Tf32ConvContraction WgmmaConvContraction WgmmaConvUnguarded WgmmaConvVolume.
From Kcert.Spec.target Require Import Tf32Numerics WgmmaTf32Numerics.
From Kcert.Analyses.tf32conv Require Import Tf32ConvOutput.
From Kcert.Analyses.tf32mma Require Import Tf32MmaTerms Tf32MmaChain Tf32MmaOutput.
From Kcert.Analyses.numerics Require Import Tf32MmaNumerics Tf32ConvNumerics WgmmaConvNumerics WgmmaConvPremised.
Open Scope nat_scope.

Definition wc_channel_tile s bn dy dx : tg_shape :=
  {| tg_out_channels := bn; tg_in_channels := tg_in_channels s;
     tg_depth := tg_depth s; tg_height := tg_height s; tg_width := tg_width s;
     tg_kernel_d := tg_kernel_d s; tg_kernel_h := tg_kernel_h s; tg_kernel_w := tg_kernel_w s;
     tg_stride_d := tg_stride_d s; tg_stride_h := dy; tg_stride_w := dx;
     tg_dilation_d := tg_dilation_d s; tg_dilation_h := tg_dilation_h s; tg_dilation_w := tg_dilation_w s;
     tg_pad_d := tg_pad_d s; tg_pad_h := tg_pad_h s; tg_pad_w := tg_pad_w s;
     tg_bias := tg_bias s; tg_weight_flipped := false |}.

Lemma wc_stride_axis : forall extent kernel base scale dilation pad o,
  0 < base -> 0 < scale -> o < tg_axis_out extent kernel (scale*base) dilation pad ->
  o*scale < tg_axis_out extent kernel base dilation pad.
Proof.
  intros extent kernel base scale dilation pad o B S.
  unfold tg_axis_out. rewrite (Nat.mul_comm scale base), <-Nat.Div0.div_div.
  set (n := (extent+2*pad-dilation*(kernel-1)-1)/base).
  intros O; assert (o<=n/scale) by lia.
  pose proof (Nat.mul_le_mono_r _ _ scale H). pose proof (Nat.div_mod_eq n scale). nia.
Qed.

Lemma wc_position_2d : forall s h w, h < tg_out_h s -> w < tg_out_w s ->
  let p := h*tg_out_w s+w in tg_pos_h s p=h /\ tg_pos_w s p=w /\ tg_pos_d s p=0.
Proof.
  intros s h w H W; cbv zeta; unfold tg_pos_h,tg_pos_w,tg_pos_d.
  rewrite Nat.div_add_l by lia.
  rewrite Nat.div_small by lia. rewrite Nat.add_0_r.
  rewrite (Nat.add_comm (h*tg_out_w s) w), Nat.Div0.mod_add.
  rewrite !Nat.mod_small by lia. rewrite Nat.div_small by lia. auto.
Qed.

(** In a direct convolution each KRSC channel row has [K] consecutive terms. *)
Definition wc_sliced_weights s base (w:nat->Z) i := w (base*tg_terms s+i).

Definition wc_sample_valid s sy sx dy dx h col :=
  tg_stride_h s=sy*dy /\ tg_stride_w s=sx*dx /\ 0<sy /\ 0<sx /\
  0<dy /\ 0<dx /\ h<tg_out_h s /\ col<tg_out_w s.

Lemma wc_sample_axes s bn sy sx dy dx h col
  (Site:wc_sample_valid s sy sx dy dx h col) :
  let t:=wc_channel_tile s bn dy dx in
  h*sy<tg_out_h t /\ col*sx<tg_out_w t.
Proof.
  intros t. destruct Site as [SH [SW [SY [SX [DY [DX [H W]]]]]]].
  split; [unfold tg_out_h in *; rewrite SH in H | unfold tg_out_w in *; rewrite SW in W];
  eapply wc_stride_axis; eassumption.
Qed.

Lemma wc_sample_spreads s bn sy sx dy dx h col
  (Site:wc_sample_valid s sy sx dy dx h col) :
  let t:=wc_channel_tile s bn dy dx in let p:=h*tg_out_w s+col in let q:=h*sy*tg_out_w t+col*sx in
  forall k,
  tg_spread_d t q k=tg_spread_d s p k /\ tg_spread_h t q k=tg_spread_h s p k /\ tg_spread_w t q k=tg_spread_w s p k.
Proof.
  intros t p q. pose proof Site as [SH [SW [_ [_ [_ [_ [H W]]]]]]].
  intros k; destruct (wc_sample_axes s bn sy sx dy dx h col Site) as [Y X].
  destruct (wc_position_2d _ _ _ H W) as [PH [PW PD]].
  destruct (wc_position_2d _ _ _ Y X) as [QH [QW QD]].
  fold p in PH,PW,PD; fold t in QH,QW,QD; fold q in QH,QW,QD.
  unfold tg_spread_d,tg_spread_h,tg_spread_w.
  rewrite PD,QD,PH,QH,PW,QW,SH,SW.
  cbn [t wc_channel_tile tg_stride_h tg_stride_w].
  rewrite !Nat.mul_assoc. repeat split; reflexivity.
Qed.

Lemma wc_sample_operands s bn sy sx dy dx base b oc h col w
  (Site:wc_sample_valid s sy sx dy dx h col) (Direct:tg_weight_flipped s=false) :
  let t:=wc_channel_tile s bn dy dx in let p:=h*tg_out_w s+col in let q:=h*sy*tg_out_w t+col*sx in
  forall k,
  tg_insideb t q k=tg_insideb s p k /\ tg_input_index t b q k=tg_input_index s b p k /\
  wc_sliced_weights s base w (tg_weight_index t oc k)=w (tg_weight_index s (base+oc) k).
Proof.
  intros t p q.
  intro k; destruct (wc_sample_spreads s bn sy sx dy dx h col Site k) as [D [Y X]].
  fold t in D,Y,X; fold p in D,Y,X; fold q in D,Y,X.
  unfold tg_insideb,tg_input_index; rewrite D,Y,X. repeat split; try reflexivity.
  unfold wc_sliced_weights,tg_weight_index. rewrite Direct.
  change (w (base*tg_terms s+(oc*tg_terms s+k))=w ((base+oc)*tg_terms s+k)).
  f_equal; nia.
Qed.

Lemma wc_sample_source s bn sy sx dy dx base b oc h col w x
  (Site:wc_sample_valid s sy sx dy dx h col) (Direct:tg_weight_flipped s=false) :
  let t:=wc_channel_tile s bn dy dx in let p:=h*tg_out_w s+col in let q:=h*sy*tg_out_w t+col*sx in
  tg_source_chain t (wc_sliced_weights s base w) x b oc q =
                         tg_source_chain s w x b (base+oc) p.
Proof.
  intros t p q.
  unfold tg_source_chain. change (tg_terms t) with (tg_terms s).
  remember (seq 0 (tg_terms s)) as terms. clear Heqterms.
  generalize 0%Z as seed. induction terms as [|k ks IH]; intros seed; cbn [fold_left]; [reflexivity|].
  destruct (wc_sample_operands s bn sy sx dy dx base b oc h col w Site Direct k) as [I [A B]]. fold t in I,A,B; fold p in I,A,B; fold q in I,A,B. unfold tg_source_step at 1 2.
  rewrite I,A,B. apply IH.
Qed.

Lemma wc_sample_budget s bn sy sx dy dx base b oc h col w x
  (Site:wc_sample_valid s sy sx dy dx h col) (Direct:tg_weight_flipped s=false) :
  let t:=wc_channel_tile s bn dy dx in let p:=h*tg_out_w s+col in let q:=h*sy*tg_out_w t+col*sx in
  forall params,
  tg_output_budget_at params t (wc_sliced_weights s base w) x b oc q =
  tg_output_budget_at params s w x b (base+oc) p.
Proof.
  intros t p q.
  intro params. assert (N:tg_norm t (wc_sliced_weights s base w) x b oc q=tg_norm s w x b (base+oc) p).
  { unfold tg_norm. apply zsum_ext. intros k K. destruct (wc_sample_operands s bn sy sx dy dx base b oc h col w Site Direct k) as [I [A B]].
    fold t in I,A,B; fold p in I,A,B; fold q in I,A,B.
    unfold tg_term_units,tg_input_word,tg_weight_word; rewrite I,A,B; reflexivity. }
  unfold tg_output_budget_at; rewrite N; reflexivity.
Qed.

Theorem wc_sample_related s bn sy sx dy dx base b oc h col w x
  (Site:wc_sample_valid s sy sx dy dx h col) (Direct:tg_weight_flipped s=false) :
  let t:=wc_channel_tile s bn dy dx in let p:=h*tg_out_w s+col in let q:=h*sy*tg_out_w t+col*sx in
  forall params word,
  tc_output_related (tg_output_budget_at params t (wc_sliced_weights s base w) x b oc q)
                    (tg_source_chain t (wc_sliced_weights s base w) x b oc q) word ->
  tc_output_related (tg_output_budget_at params s w x b (base+oc) p) (tg_source_chain s w x b (base+oc) p) word.
Proof.
  cbv zeta. intros params word; rewrite (wc_sample_budget s bn sy sx dy dx base b oc h col w x Site Direct),
    (wc_sample_source s bn sy sx dy dx base b oc h col w x Site Direct);trivial. Qed.
(** Both guarded and premised executions publish [wc_published_related]
    at the tile's NCHW address. Decode that address and transport the
    source chain and numerical budget to the complete convolution. *)
Lemma wc_sample_published s bn sy sx dy dx base b oc h col w x
  (Site:wc_sample_valid s sy sx dy dx h col) (Direct:tg_weight_flipped s=false) :
  let t:=wc_channel_tile s bn dy dx in let p:=h*tg_out_w s+col in let q:=h*sy*tg_out_w t+col*sx in
  forall rows params word, oc<bn ->
  wc_published_related params t (wc_sliced_weights s base w) x rows ((b*bn+oc)*tg_out_plane t+q) word ->
  tc_output_related (tg_output_budget_at params s w x b (base+oc) p) (tg_source_chain s w x b (base+oc) p) word.
Proof.
  intros t p q rows params word OC [_ Related].
  apply (wc_sample_related s bn sy sx dy dx base b oc h col w x Site Direct).
  assert (Q:q<tg_out_plane t).
  { destruct (wc_sample_axes s bn sy sx dy dx h col Site) as [Y X]. fold t in Y,X. unfold q,tg_out_plane.
    assert (0<tg_out_d t) by (unfold tg_out_d,tg_axis_out; lia).
    assert ((h*sy+1)*tg_out_w t <= tg_out_h t*tg_out_w t)
      by (apply Nat.mul_le_mono_r; lia).
    assert (R:tg_out_h t <= tg_out_d t*tg_out_h t) by nia.
    pose proof (Nat.mul_le_mono_r _ _ (tg_out_w t) R). nia. }
  change (tg_out_channels t) with bn in Related.
  cbv zeta in Related.
  assert (Pmod:((b*bn+oc)*tg_out_plane t+q) mod tg_out_plane t=q).
  { rewrite Nat.add_comm, Nat.Div0.mod_add; apply Nat.mod_small,Q. }
  assert (Rmod:(b*bn+oc) mod bn=oc).
  { rewrite Nat.add_comm, Nat.Div0.mod_add; apply Nat.mod_small,OC. }
  rewrite Pmod, Nat.div_add_l, (Nat.div_small q (tg_out_plane t)), Nat.add_0_r in Related by lia.
  rewrite Rmod, Nat.div_add_l, (Nat.div_small oc bn), Nat.add_0_r in Related by lia.
  exact Related.
Qed.

(** Apply the tile's guard-free machine theorem to the log entry read by the
    gather.  [rows] can be the capacity of several batches. *)
Theorem wc_sample_run s bn sy sx dy dx base b oc h col w x
  (Site:wc_sample_valid s sy sx dy dx h col) (Direct:tg_weight_flipped s=false) :
  let t:=wc_channel_tile s bn dy dx in let p:=h*tg_out_w s+col in let q:=h*sy*tg_out_w t+col*sx in
  forall params native g rows plan grid actions state word,
  tc_profile_admissible params -> wgmma_tf32_numerical_conformance params native ->
  tg_shape_validb t=true -> tc_words_valid w -> tc_words_valid x ->
  wcf_words_in_range w -> wcf_words_in_range x -> oc<bn ->
  wcf_run native t g rows plan grid (wc_sliced_weights s base w) x actions wc_initial state ->
  In ((b*bn+oc)*tg_out_plane t+q,word) (wc_log state) ->
  tc_output_related (tg_output_budget_at params s w x b (base+oc) p) (tg_source_chain s w x b (base+oc) p) word.
Proof.
  intros t p q.
  intros params native g rows plan grid actions state word Admissible Device Valid WV XV WR XR OC Run Logged.
  eapply (wc_sample_published s bn sy sx dy dx base b oc h col w x Site Direct rows);[exact OC|].
  eapply wcf_initial_run_outputs_related_at;try eassumption.
  - exact (fun i=>WV _).
  - exact (fun i=>WR _).
Qed.

(** The guarded TMA printer publishes a native result or the scalar FMA
    fallback after its input check. Neither path requires a range premise. *)
Theorem wc_sample_guarded_run s bn sy sx dy dx base b oc h col w x
  (Site:wc_sample_valid s sy sx dy dx h col) (Direct:tg_weight_flipped s=false) :
  let t:=wc_channel_tile s bn dy dx in let p:=h*tg_out_w s+col in let q:=h*sy*tg_out_w t+col*sx in
  forall params native g rows plan grid actions state word,
  tc_profile_admissible params -> wgmma_tf32_numerical_conformance params native ->
  tg_shape_validb t=true -> tc_words_valid w -> tc_words_valid x -> oc<bn ->
  wc_run native t g rows plan grid (wc_sliced_weights s base w) x actions wc_initial state ->
  In ((b*bn+oc)*tg_out_plane t+q,word) (wc_log state) ->
  tc_output_related (tg_output_budget_at params s w x b (base+oc) p) (tg_source_chain s w x b (base+oc) p) word.
Proof.
  intros t p q params native g rows plan grid actions state word Admissible Device Valid WV XV OC Run Logged.
  eapply (wc_sample_published s bn sy sx dy dx base b oc h col w x Site Direct rows);[exact OC|].
  eapply wc_initial_run_outputs_related_at;try eassumption. exact (fun i=>WV _).
Qed.

Lemma wc_channel_partition : forall channels bn oc, 0<bn -> channels mod bn=0 -> oc<channels ->
  oc/bn<channels/bn /\ oc mod bn<bn /\ (oc/bn)*bn+oc mod bn=oc.
Proof.
  intros channels bn oc B Div O.
  pose proof (Nat.div_mod_eq channels bn); pose proof (Nat.div_mod_eq oc bn).
  pose proof (Nat.mod_upper_bound oc bn ltac:(lia)); repeat split; nia.
Qed.

(** A physical CTA grid can partition its consumer warpgroups into contiguous
    ranges of [2*grid] per OC tile. Each tile retains its persistent spatial
    scheduler. A step changes exactly the schedule state of its own tile. *)
Definition wc_grid_set (state:nat->wc_state) tile (next:wc_state) :=
  fun i=>if Nat.eqb i tile then next else state i.

Inductive wc_grid_step grid count (step:nat->nat->wc_state->wc_state->Prop) (u:nat) (state:nat->wc_state) : (nat->wc_state)->Prop :=
| WcGridStep : forall next,
    u<2*grid*count -> step (u/(2*grid)) (u mod (2*grid)) (state (u/(2*grid))) next ->
    wc_grid_step grid count step u state (wc_grid_set state (u/(2*grid)) next).

Inductive wc_grid_run grid count (step:nat->nat->wc_state->wc_state->Prop) : list nat->(nat->wc_state)->(nat->wc_state)->Prop :=
| WcGridDone : forall state,wc_grid_run grid count step nil state state
| WcGridAdvance : forall u acts state middle final,
    wc_grid_step grid count step u state middle -> wc_grid_run grid count step acts middle final -> wc_grid_run grid count step (u::acts) state final.

Lemma wc_grid_project grid count step : forall acts state final tile,
  wc_grid_run grid count step acts state final ->
  exists local,wcv_run_with (step tile) local (state tile) (final tile).
Proof.
  intros acts state final tile Run. induction Run.
  - exists nil;constructor.
  - destruct IHRun as [local R];destruct H as [next Bound Step].
    unfold wc_grid_set in R;destruct (Nat.eqb_spec tile (u/(2*grid))) as [->|Ne].
    + exists ((u mod (2*grid))::local). econstructor;eassumption.
    + eauto.
Qed.


(** Read a word from the log published by an arbitrarily interleaved
    multi-OC grid. [sy=sx=1] reads the native strided tile directly. *)
Theorem wc_grid_run_word s bn dy dx sy sx b oc h col tile count w x
  params native g rows plan grid actions state word :
  let t:=wc_channel_tile s bn dy dx in
  tg_weight_flipped s=false -> tg_stride_h s=sy*dy -> tg_stride_w s=sx*dx ->
  0<sy -> 0<sx -> 0<dy -> 0<dx -> h<tg_out_h s -> col<tg_out_w s ->
  tc_profile_admissible params -> wgmma_tf32_numerical_conformance params native ->
  tg_shape_validb t=true -> tc_words_valid w -> tc_words_valid x ->
  wcf_words_in_range w -> wcf_words_in_range x -> oc<bn -> tile<count ->
  wc_grid_run grid count
    (fun ti=>wcf_step native t g rows plan grid (wc_sliced_weights s (ti*bn) w) x)
    actions (fun _=>wc_initial) state ->
  In ((b*bn+oc)*tg_out_plane t+(h*sy*tg_out_w t+col*sx),word) (wc_log (state tile)) ->
  tc_output_related (tg_output_budget_at params s w x b (tile*bn+oc) (h*tg_out_w s+col))
                    (tg_source_chain s w x b (tile*bn+oc) (h*tg_out_w s+col)) word.
Proof.
  intros t Direct SH SW SY SX DY DX H W Admissible Device Valid WV XV WR XR O T Run Logged.
  destruct (wc_grid_project _ _ _ _ _ _ tile Run) as [local Projected].
  eapply wc_sample_run;try eassumption. unfold wc_sample_valid;tauto.
Qed.

(** Two live stores to the same physical NCHW address have the same batch,
    OC tile, lane channel, and plane position. *)
Theorem wc_grid_store_unique count bn plane b tile oc p b' tile' oc' p' :
  tile<count -> tile'<count -> oc<bn -> oc'<bn -> p<plane -> p'<plane ->
  ((b*count+tile)*bn+oc)*plane+p=((b'*count+tile')*bn+oc')*plane+p' ->
  b=b' /\ tile=tile' /\ oc=oc' /\ p=p'.
Proof.
  intros T T' O O' P P' Eq.
  assert (Radix:forall n a a' i i',i<n -> i'<n -> a*n+i=a'*n+i' -> a=a' /\ i=i').
  { intros n a a' i i' I I' E.
    assert (D:(a*n+i)/n=(a'*n+i')/n) by (rewrite E;reflexivity).
    rewrite !Nat.div_add_l,(Nat.div_small i n),(Nat.div_small i' n) in D by lia.
    split;nia. }
  destruct (Radix _ _ _ _ _ P P' Eq) as [Row Pos].
  destruct (Radix _ _ _ _ _ O O' Row) as [Batch Channel].
  destruct (Radix _ _ _ _ _ T T' Batch). auto.
Qed.

(** [tf32_permute_kernel] reads an NCHW output index and unpacks it as
    [batch, channel tile, lane channel, pixel]. Its workspace is tile-major.
    [sample] is identity for native stride and the dense pixel selector for
    fallback. The same index works for either choice of physical plane. *)
Definition wc_gather_index batches channels bn plane physical sample i :=
  let p:=i mod plane in let r:=i/plane in
  let channel:=r mod channels in let b:=r/channels in
  (((channel/bn)*batches+b)*bn + channel mod bn)*physical+sample p.

Lemma wc_gather_reads_launch batches channels bn plane physical sample b tile oc p :
  0<channels -> tile*bn+oc<channels -> oc<bn -> p<plane ->
  wc_gather_index batches channels bn plane physical sample
    ((b*channels+(tile*bn+oc))*plane+p) =
    tile*(batches*bn*physical)+((b*bn+oc)*physical+sample p).
Proof.
  intros C O Lane P. unfold wc_gather_index.
  assert (QR:forall radix high low,low<radix ->
    (high*radix+low)/radix=high /\ (high*radix+low) mod radix=low).
  { intros radix high low L. split.
    - rewrite Nat.div_add_l,Nat.div_small by lia;lia.
    - rewrite Nat.add_comm,Nat.Div0.mod_add,Nat.mod_small by lia;reflexivity. }
  destruct (QR plane (b*channels+(tile*bn+oc)) p P) as [D0 M0];rewrite D0,M0.
  destruct (QR channels b (tile*bn+oc) O) as [D1 M1];rewrite D1,M1.
  destruct (QR bn tile oc Lane) as [D2 M2];rewrite D2,M2;nia.
Qed.
