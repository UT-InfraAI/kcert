(** * One iteration of each loop of the RNN layer source (M10).

    Each lemma runs one iteration of a template loop body from a successful
    run and states its memory effect: the words it stores, computed from the
    words it loads. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Arith.Arith Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeTypes RuntimeMemory
 Structured RuntimeStructured StructuredIR FloatingBits FloatingCompute FloatingValue FloatingOps.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref AddressBinding LaunchContext AccessEvents OrderedTileGemm.
From Kcert.Analyses.integer Require Import SubgroupSourceExecution.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate Tf32SourceSteps Tf32SourceFold Tf32SourceIteration.
From Kcert.Analyses.phases Require Import ViewAccess WordMemory.
From Kcert.Analyses.grid Require Import RnnStep RnnSourceRun RnnSourceTemplate.
Import ListNotations.
Open Scope Z_scope.

Section Phases.
Variable cfg:byte_memory_config.
Variable context:thread_execution_context.
Hypothesis Context:check_execution_context Index64 context=Returned tt.
Variable ids:rnn_ids.
Variable dims:rnn_dims.
Local Notation H:=(rn_hidden dims).
Local Notation B:=(rn_batch dims).
Local Notation S:=(rn_slices dims).
Local Notation N:=(rn_rows dims).
Local Notation D:=(rn_dirs dims).
Local Notation KS:=(rn_ks dims).
Local Notation T:=(rn_steps dims).
Hypothesis Dims:rt_dims_okb dims=true.

Definition rk_index (x:nat) := Some (ScalarBinding (Bits Index (Z.of_nat x))).
(** The words [x] of a view's first [extent] positions. *)
Definition rk_words memory (descriptor:memref_descriptor) (extent:nat) (x:nat->Z) :=
  forall i,(i<extent)%nat -> word_at memory (view_allocation descriptor) (Z.of_nat i) (flat_store_bytes cfg (x i)) /\ rs_valid (x i).
Definition rk_state (hw:nat->Z) : rn_state := fun d b j=>hw (rn_state_index dims d b j).

Lemma rk_dims : (0<rn_gates dims)%nat /\ (0<H)%nat /\ (0<B)%nat /\ (0<S)%nat /\ (0<T)%nat /\ (0<D)%nat /\ (D<=2)%nat /\
  (S*KS=H)%nat /\ Z.of_nat ((T+1)*(B+1)*(D+1)*(N+1)*(H+1)*(S+1))<4611686018427387904.
Proof.
  unfold rt_dims_okb in Dims;rewrite rt_size_bound_exact in Dims;repeat rewrite Bool.andb_true_iff in Dims.
  destruct Dims as [[[[[[[[G0 H0] B0] S0] T0] D0] D2] SK] Sz].
  apply Nat.ltb_lt in G0,H0,B0,S0,T0,D0;apply Nat.leb_le in D2;apply Nat.eqb_eq in SK;apply Z.ltb_lt in Sz;tauto.
Qed.

(** The product bound, as a bound on each factor product used by an index. *)
Lemma rk_bound : forall t b d n h s,(t<=T+1)%nat -> (b<=B+1)%nat -> (d<=D+1)%nat -> (n<=N+1)%nat -> (h<=H+1)%nat -> (s<=S+1)%nat ->
  Z.of_nat (t*b*d*n*h*s)<4611686018427387904.
Proof.
  intros t b d n h s Ht Hb Hd Hn Hh Hs;destruct rk_dims as [_ [_ [_ [_ [_ [_ [_ [_ Sz]]]]]]]].
  eapply Z.le_lt_trans;[|exact Sz];apply Nat2Z.inj_le.
  repeat apply Nat.mul_le_mono;assumption.
Qed.

(** ** Partials *)

Definition rk_partial_word w hw (e:nat) :=
  let b:=(e mod B)%nat in let r1:=(e/B)%nat in let n:=(r1 mod N)%nat in let r2:=(r1/N)%nat in
  rn_partial dims w (rk_state hw) (r2/S) n b (r2 mod S).

Definition rk_max := ((T+1)*(B+1)*(D+1)*(N+1)*(H+1)*(S+1))%nat.
Lemma rk_small : forall x,(x<=rk_max)%nat -> Z.of_nat x<2^62.
Proof.
  intros x Le;destruct rk_dims as [_ [_ [_ [_ [_ [_ [_ [_ Sz]]]]]]]];change (2^62) with 4611686018427387904;fold rk_max in Sz;lia.
Qed.
Lemma rk_fold_ext : forall (f g:Z->nat->Z) l a,(forall a k,In k l -> f a k=g a k) -> fold_left f l a=fold_left g l a.
Proof.
  intros f g l;induction l as [|k rest IH];intros a Same;[reflexivity|cbn].
  rewrite (Same a k (or_introl eq_refl));apply IH;intros;apply Same;right;assumption.
Qed.
Lemma rk_decode4 : forall e x y z,(e<x*y*z*B)%nat -> (0<B)%nat -> (0<z)%nat -> (0<y)%nat ->
  (e mod B<B /\ e/B<x*y*z /\ (e/B) mod z<z /\ e/B/z<x*y /\ (e/B/z) mod y<y /\ e/B/z/y<x)%nat.
Proof.
  intros e x y z Lt B0 Z0 Y0.
  assert (A:(e/B<x*y*z)%nat) by (apply Nat.Div0.div_lt_upper_bound;lia).
  assert (C:(e/B/z<x*y)%nat) by (apply Nat.Div0.div_lt_upper_bound;lia).
  assert (E:(e/B/z/y<x)%nat) by (apply Nat.Div0.div_lt_upper_bound;lia).
  repeat split;try assumption;apply Nat.mod_upper_bound;lia.
Qed.

Lemma rk_cap : forall t b d n h s,(t<=T+1)%nat -> (b<=B+1)%nat -> (d<=D+1)%nat -> (n<=N+1)%nat -> (h<=H+1)%nat -> (s<=S+1)%nat ->
  (t*b*d*n*h*s<=rk_max)%nat.
Proof. intros;unfold rk_max;repeat apply Nat.mul_le_mono;assumption. Qed.
Lemma rk_caps : (D*S*N*B<=rk_max /\ D*N*H<=rk_max /\ D*B*H<=rk_max /\ T*B*D*N<=rk_max /\ T*B*D*H<=rk_max /\ D*N*B<=rk_max)%nat.
Proof.
  repeat split.
  - replace (D*S*N*B)%nat with (1*B*D*N*1*S)%nat by ring;apply rk_cap;lia.
  - replace (D*N*H)%nat with (1*1*D*N*H*1)%nat by ring;apply rk_cap;lia.
  - replace (D*B*H)%nat with (1*B*D*1*H*1)%nat by ring;apply rk_cap;lia.
  - replace (T*B*D*N)%nat with (T*B*D*N*1*1)%nat by ring;apply rk_cap;lia.
  - replace (T*B*D*H)%nat with (T*B*D*1*H*1)%nat by ring;apply rk_cap;lia.
  - replace (D*N*B)%nat with (1*B*D*N*1*1)%nat by ring;apply rk_cap;lia.
Qed.
(** The index values of a partials iteration. *)
Lemma rk_partials_facts : forall e d q n b,(e<D*S*N*B)%nat -> (d<D)%nat -> (q<S)%nat -> (n<N)%nat -> (b<B)%nat ->
  (B<=D*S*N*B /\ N<=D*N*H /\ S<=D*S*N*B /\ H<=D*B*H /\ KS<=H /\
   d*N+n<D*N /\ D*N<=D*N*H /\ (d*N+n)*H+q*KS+KS<=D*N*H /\ q*KS+KS<=H /\ d*B+b<D*B /\ D*B<=D*B*H /\
   (d*B+b)*H+q*KS+KS<=D*B*H)%nat.
Proof.
  intros e d q n b Le Hd Hq Hn Hb;destruct rk_dims as [G0 [H0 [B0 [S0 [T0 [D0 [D2 [SK _]]]]]]]].
  assert (N0:(0<N)%nat) by (unfold rn_rows;apply Nat.mul_pos;lia).
  assert (QK:((q+1)*KS<=S*KS)%nat) by (apply Nat.mul_le_mono_r;lia).
  assert (DN:((d+1)*N<=D*N)%nat) by (apply Nat.mul_le_mono_r;lia).
  assert (DB:((d+1)*B<=D*B)%nat) by (apply Nat.mul_le_mono_r;lia).
  assert (W1:((d*N+n+1)*H<=D*N*H)%nat) by (apply Nat.mul_le_mono_r;lia).
  assert (W2:((d*B+b+1)*H<=D*B*H)%nat) by (apply Nat.mul_le_mono_r;lia).
  assert (E1:(1*N<=D*N)%nat) by (apply Nat.mul_le_mono_r;lia).
  assert (E2:(1*B<=D*B)%nat) by (apply Nat.mul_le_mono_r;lia).
  assert (E3:(D*N*1<=D*N*H)%nat) by (apply Nat.mul_le_mono_l;lia).
  assert (E4:(D*B*1<=D*B*H)%nat) by (apply Nat.mul_le_mono_l;lia).
  assert (E5:(1*H<=D*B*H)%nat) by (apply Nat.mul_le_mono_r;lia).
  assert (E6:(1*1*1*B<=D*S*N*B)%nat) by (repeat apply Nat.mul_le_mono;lia).
  assert (E7:(1*S*1*1<=D*S*N*B)%nat) by (repeat apply Nat.mul_le_mono;lia).
  assert (E8:(1*KS<=S*KS)%nat) by (apply Nat.mul_le_mono_r;lia).
  repeat split;lia.
Qed.

Ltac rk_bound := apply rk_small;cbn [rs_nat_value];lia.
Ltac rk_step Context Run :=
  rs_head Run;
  match goal with I:eval_instruction_in_context _ _ _ _ _ (ScalarInstruction _ (tc_index_op _) [?a;?b]) ?env _=Returned _ |- _=>
   match goal with Ha:env a=Some (ScalarBinding (Bits Index (Z.of_nat ?x))),Hb:env b=Some (ScalarBinding (Bits Index (Z.of_nat ?y))) |- _=>
    let B:=fresh "B" in let E:=fresh "E" in
    destruct (rs_nat_scalar _ _ _ _ _ _ _ _ _ _ _ _ x y Context I Ha Hb ltac:(cbn;tauto) ltac:(intros;discriminate) ltac:(rk_bound))
      as [B E];clear I;subst;cbn [rs_nat_value] in B;rs_keep B end end.

Lemma rk_fold_valid : forall (f:Z->nat->Z) l a,(forall a k,rs_valid (f a k)) -> rs_valid a -> rs_valid (fold_left f l a).
Proof. intros f l;induction l as [|k rest IH];intros a All Va;[exact Va|apply IH;[exact All|apply All]]. Qed.

Lemma rk_make_small : forall z,0<=z<2^62 -> make_bits Index64 Index z=Bits Index z.
Proof. intros z R;apply tc_make_index_small;change (scalar_half Index64 Index) with (2^63);lia. Qed.

Lemma rk_chain : forall fuel env memory local next wbase hbase w hw Vw Vhs,
  env (ri_zero ids)=Some (ScalarBinding (Bits Index (Z.of_nat 0))) -> env (ri_ks ids)=Some (ScalarBinding (Bits Index (Z.of_nat KS))) ->
  env (ri_one ids)=Some (ScalarBinding (Bits Index 1)) -> env (ri_fzero ids)=Some (rs_word_binding 0) ->
  env (ri_awbase ids)=Some (ScalarBinding (Bits Index (Z.of_nat wbase))) ->
  env (ri_ahbase ids)=Some (ScalarBinding (Bits Index (Z.of_nat hbase))) ->
  env (ri_w ids)=Some (FloatingMemrefBinding Binary32 Vw) -> env (ri_hs ids)=Some (FloatingMemrefBinding Binary32 Vhs) ->
  rs_view cfg context ReadAccess memory Vw (Z.of_nat (D*N*H)) -> rs_view cfg context ReadAccess memory Vhs (Z.of_nat (D*B*H)) ->
  rk_words memory Vw (D*N*H) w -> rk_words memory Vhs (D*B*H) hw ->
  (wbase+KS<=D*N*H)%nat -> (hbase+KS<=D*B*H)%nat ->
  eval_instruction_in_context Index64 cfg context fuel (eval_region_in_context fuel Index64 cfg context)
    (ForInstruction (ri_zero ids) (ri_ks ids) (ri_one ids) (ri_ak ids) [ri_aacc ids] [ri_fzero ids] [ri_adot ids] [rt_float]
       (rt_partials_chain ids)) env memory=Returned (local,next) ->
  next=memory /\ local (ri_adot ids)=Some (rs_word_binding
    (fold_left (fun acc k=>gt_fma_word (w (wbase+k)%nat) (hw (hbase+k)%nat) acc) (seq 0 KS) 0)) /\
  (forall x b,env x=Some b -> local x=Some b).
Proof.
  intros fuel env memory local next wbase hbase w hw Vw Vhs Hz Hks Ho Hf Hwb Hhb Hw Hhs Rw Rhs Ww Whs Lw Lh I.
  pose proof rk_caps as [C1 [C2 [C3 [C4 [C5 C6]]]]].
  destruct (rs_for_fold _ _ Context _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ 0 I Hz Hks Ho Hf rs_zero_valid
    ltac:(change (scalar_half Index64 Index) with (2^63);lia) ltac:(pose proof (rk_small (D*N*H) C2);
      change (scalar_half Index64 Index) with (2^63);lia)) as [vals [Loop Bind]].
  set (step:=fun (index:Z) (acc:Z)=>gt_fma_word (w (wbase+Z.to_nat index)%nat) (hw (hbase+Z.to_nat index)%nat) acc).
  assert (Body:forall index acc returned next,Z.of_nat 0<=index<Z.of_nat KS -> rs_valid acc ->
    rs_fold_body (eval_region_in_context fuel Index64 cfg context) env (ri_ak ids) (ri_aacc ids) (rt_partials_chain ids) index
      [tc_word_binding acc] memory=Returned (returned,next) -> returned=[tc_word_binding (step index acc)] /\ next=memory).
  - intros index acc returned m Range Valid Body.
    unfold rs_fold_body in Body;cbn [bind_runtime_values] in Body.
    destruct (bind_fresh env (ri_ak ids) _) as [e1| | | |] eqn:B1;cbn [bind_execution] in Body;try discriminate.
    destruct (bind_fresh e1 (ri_aacc ids) _) as [e2| | | |] eqn:B2;cbn [bind_execution] in Body;try discriminate.
    cbn [bind_execution] in Body.
    assert (Hk:e2 (ri_ak ids)=Some (ScalarBinding (Bits Index (Z.of_nat (Z.to_nat index))))).
    { rewrite (tc_fresh_keep _ _ _ _ _ _ B2 (tc_fresh _ _ _ _ B1)),Z2Nat.id,rk_make_small by
        (pose proof (rk_small (D*N*H) C2);lia);reflexivity. }
    pose proof (tc_fresh _ _ _ _ B2) as Hacc.
    repeat match goal with H:env ?x=Some ?b |- _=>pose proof (tc_fresh_keep _ _ _ _ _ _ B2 (tc_fresh_keep _ _ _ _ _ _ B1 H));clear H end.
    clear B1 B2.
    set (k:=Z.to_nat index) in *.
    assert (Lk:(k<KS)%nat) by lia.
    unfold rt_partials_chain in Body;cbn [rs_prepend] in Body;unfold rt_add in Body.
    rename Body into Run.
    do 2 rk_step Context Run.
    rs_head Run;destruct (rs_load _ _ Context _ _ _ _ _ _ _ _ _ _ _ (Z.of_nat (wbase+k)) (w (wbase+k)%nat) I0 Rw
      ltac:(lia) ltac:(eassumption) ltac:(eassumption) ltac:(apply Ww;lia) ltac:(apply Ww;lia)) as [B ->];clear I0;rs_keep B.
    rs_head Run;destruct (rs_load _ _ Context _ _ _ _ _ _ _ _ _ _ _ (Z.of_nat (hbase+k)) (hw (hbase+k)%nat) I0 Rhs
      ltac:(lia) ltac:(eassumption) ltac:(eassumption) ltac:(apply Whs;lia) ltac:(apply Whs;lia)) as [B ->];clear I0;rs_keep B.
    rs_head Run;destruct (tc_floating_instruction _ _ _ _ _ _ _ _ _ _ _ Context I0) as [vs [v [L [V [B ->]]]]];clear I0.
    cbn [lookup_bindings] in L;repeat match type of L with context[?f ?x] =>
      match goal with H:f x=Some _ |- _=>rewrite H in L end end.
    cbn [bind_execution] in L;injection L as <-.
    apply rs_fma_eval in V;[subst v|apply Ww;lia|apply Whs;lia|exact Valid].
    rs_keep B.
    destruct (rs_yield _ _ _ _ _ _ _ _ _ _ Context Run ltac:(eassumption)) as [-> ->];split;reflexivity.
  - destruct (tc_unit_fold rs_valid _ _ _ _ _ step _ _ _ _ _ (fun _ _ _=>rs_fma_valid _ _ _) Body rs_zero_valid Loop) as [Vals Same].
    subst vals;cbn [bind_runtime_values] in Bind.
    destruct (bind_fresh env (ri_adot ids) _) as [l| | | |] eqn:B;cbn [bind_execution] in Bind;try discriminate.
    injection Bind as <-;split;[exact Same|split].
    + rewrite (tc_fresh _ _ _ _ B);unfold tc_word_binding,rs_word_binding;do 3 f_equal;unfold step.
      rewrite tc_zfold_seq;replace (Z.to_nat (Z.of_nat KS-Z.of_nat 0)) with KS by lia.
      apply rk_fold_ext;intros a t _;rewrite Nat2Z.id;reflexivity.
    + intros x b K;exact (tc_fresh_keep _ _ _ _ _ _ B K).
Qed.

Lemma rk_partials_body : forall fuel env memory vals final (e:nat) Vw Vhs Vws w hw,
  env (ri_ae ids)=Some (ScalarBinding (Bits Index (Z.of_nat e))) -> (e<D*S*N*B)%nat ->
  env (ri_batch ids)=Some (ScalarBinding (Bits Index (Z.of_nat B))) -> env (ri_rows ids)=Some (ScalarBinding (Bits Index (Z.of_nat N))) ->
  env (ri_slices ids)=Some (ScalarBinding (Bits Index (Z.of_nat S))) -> env (ri_hidden ids)=Some (ScalarBinding (Bits Index (Z.of_nat H))) ->
  env (ri_ks ids)=Some (ScalarBinding (Bits Index (Z.of_nat KS))) -> env (ri_zero ids)=Some (ScalarBinding (Bits Index (Z.of_nat 0))) ->
  env (ri_one ids)=Some (ScalarBinding (Bits Index 1)) -> env (ri_fzero ids)=Some (rs_word_binding 0) ->
  env (ri_w ids)=Some (FloatingMemrefBinding Binary32 Vw) -> env (ri_hs ids)=Some (FloatingMemrefBinding Binary32 Vhs) ->
  env (ri_ws ids)=Some (FloatingMemrefBinding Binary32 Vws) ->
  rs_view cfg context ReadAccess memory Vw (Z.of_nat (D*N*H)) -> rs_view cfg context ReadAccess memory Vhs (Z.of_nat (D*B*H)) ->
  rs_view cfg context WriteAccess memory Vws (Z.of_nat (D*S*N*B)) ->
  rk_words memory Vw (D*N*H) w -> rk_words memory Vhs (D*B*H) hw ->
  eval_region_in_context fuel Index64 cfg context YieldExit [] (rt_partials_body ids) env memory=Returned (vals,final) ->
  final=store_word memory (view_allocation Vws) (Z.of_nat e) (flat_store_bytes cfg (rk_partial_word w hw e)).
Proof.
  intros fuel env memory vals final e Vw Vhs Vws w hw He Le Hb Hn Hs Hh Hks Hz Ho Hf Hw Hhs Hws Rw Rhs Rws Ww Whs Run.
  destruct rk_dims as [G0 [H0 [B0 [S0 [T0 [D0 [D2 [SK _]]]]]]]].
  assert (N0:(0<N)%nat) by (unfold rn_rows;apply Nat.mul_pos;lia).
  destruct (rk_decode4 e D S N Le B0 N0 S0) as [Db [D1 [Dn [D2' [Dq Dd]]]]].
  unfold rt_partials_body,rt_partials_index in Run;cbn [rs_prepend] in Run;unfold rt_rem,rt_div,rt_mul,rt_add in Run.
  pose proof rk_caps as [C1 [C2 [C3 [C4 [C5 C6]]]]].
  destruct (rk_partials_facts e _ _ _ _ Le Dd Dq Dn Db) as [P1 [P2 [P3 [P4 [P5 [P6 [P7 [P8 [P9 [P10 [P11 P12]]]]]]]]]]].
  assert (Q1:(e/B<=e)%nat) by (apply Nat.Div0.div_le_upper_bound;apply (Nat.le_trans _ (1*e));[lia|apply Nat.mul_le_mono_r;lia]).
  assert (Q2:(e/B/N<=e/B)%nat) by (apply Nat.Div0.div_le_upper_bound;apply (Nat.le_trans _ (1*(e/B)));[lia|apply Nat.mul_le_mono_r;lia]).
  do 15 rk_step Context Run.
  rs_head Run.
  match goal with Hwb:?env (ri_awbase ids)=Some (ScalarBinding (Bits Index (Z.of_nat ?wb))),
    Hhb:?env (ri_ahbase ids)=Some (ScalarBinding (Bits Index (Z.of_nat ?hb))) |- _=>
    assert (L1:(wb+KS<=D*N*H)%nat) by lia;
    assert (L2:(hb+KS<=D*B*H)%nat) by lia;
    destruct (rk_chain _ _ _ _ _ wb hb w hw Vw Vhs ltac:(eassumption) ltac:(eassumption) ltac:(eassumption) ltac:(eassumption)
      Hwb Hhb ltac:(eassumption) ltac:(eassumption) Rw Rhs Ww Whs L1 L2 I) as [-> [Hdot Keep]] end.
  clear I;rs_head Run.
  set (word:=fold_left _ (seq 0 KS) 0) in Hdot.
  assert (Vword:rs_valid word) by (apply rk_fold_valid;[intros;apply rs_fma_valid|exact rs_zero_valid]).
  match goal with He':?env (ri_ae ids)=_,Hws':?env (ri_ws ids)=_ |- _=>
    destruct (rs_store _ _ Context _ _ _ _ _ _ _ _ _ _ _ (Z.of_nat e) word I Rws ltac:(lia) (Keep _ _ Hws') (Keep _ _ He') Hdot Vword)
      as [-> ->] end.
  rewrite (rs_yield_unit _ _ _ _ _ _ _ Context Run).
  do 3 f_equal;unfold word,rk_partial_word,rn_partial;apply rk_fold_ext;intros a k _.
  unfold rn_w_index,rk_state,rn_state_index;f_equal;f_equal;lia.
Qed.
(** ** Reduce *)

Definition rk_reduce_word (x bias:nat->Z) (e:nat) :=
  let b:=(e mod B)%nat in let m:=(e/B)%nat in
  gt_binary_word ComputeAdd
    (fold_left (fun acc q=>gt_binary_word ComputeAdd acc (x (m/N*(S*N*B)+m mod N*B+b+q*(N*B))%nat)) (seq 0 S) 0) (bias m).

Lemma rk_reduce_chain : forall fuel env memory local next base x Vws,
  env (ri_zero ids)=Some (ScalarBinding (Bits Index (Z.of_nat 0))) -> env (ri_slices ids)=Some (ScalarBinding (Bits Index (Z.of_nat S))) ->
  env (ri_one ids)=Some (ScalarBinding (Bits Index 1)) -> env (ri_fzero ids)=Some (rs_word_binding 0) ->
  env (ri_nb ids)=Some (ScalarBinding (Bits Index (Z.of_nat (N*B)))) ->
  env (ri_rbase ids)=Some (ScalarBinding (Bits Index (Z.of_nat base))) ->
  env (ri_ws ids)=Some (FloatingMemrefBinding Binary32 Vws) ->
  rs_view cfg context ReadAccess memory Vws (Z.of_nat (D*S*N*B)) -> rk_words memory Vws (D*S*N*B) x ->
  (base+(S-1)*(N*B)<D*S*N*B)%nat ->
  eval_instruction_in_context Index64 cfg context fuel (eval_region_in_context fuel Index64 cfg context)
    (ForInstruction (ri_zero ids) (ri_slices ids) (ri_one ids) (ri_rq ids) [ri_racc ids] [ri_fzero ids] [ri_rtotal ids] [rt_float]
       (rt_reduce_chain ids)) env memory=Returned (local,next) ->
  next=memory /\ local (ri_rtotal ids)=Some (rs_word_binding
    (fold_left (fun acc q=>gt_binary_word ComputeAdd acc (x (base+q*(N*B))%nat)) (seq 0 S) 0)) /\
  (forall y b,env y=Some b -> local y=Some b).
Proof.
  intros fuel env memory local next base x Vws Hz Hs Ho Hf Hnb Hbase Hws Rws Wws Lb I.
  pose proof rk_caps as [C1 [C2 [C3 [C4 [C5 C6]]]]].
  destruct rk_dims as [G0 [H0 [B0 [S0 [T0 [D0 [D2 [SK _]]]]]]]].
  assert (NB:(1*(N*B)<=S*N*B)%nat) by (replace (S*N*B)%nat with (S*(N*B))%nat by ring;apply Nat.mul_le_mono_r;lia).
  assert (SB:(S<=D*S*N*B)%nat) by (apply (Nat.le_trans _ (1*S*1*1));[lia|repeat apply Nat.mul_le_mono;
    unfold rn_rows;try lia;apply Nat.mul_pos;lia]).
  destruct (rs_for_fold _ _ Context _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ 0 I Hz Hs Ho Hf rs_zero_valid
    ltac:(change (scalar_half Index64 Index) with (2^63);lia) ltac:(pose proof (rk_small (D*S*N*B) C1);
      change (scalar_half Index64 Index) with (2^63);lia)) as [vals [Loop Bind]].
  set (step:=fun (index:Z) (acc:Z)=>gt_binary_word ComputeAdd acc (x (base+Z.to_nat index*(N*B))%nat)).
  assert (Body:forall index acc returned next,Z.of_nat 0<=index<Z.of_nat S -> rs_valid acc ->
    rs_fold_body (eval_region_in_context fuel Index64 cfg context) env (ri_rq ids) (ri_racc ids) (rt_reduce_chain ids) index
      [tc_word_binding acc] memory=Returned (returned,next) -> returned=[tc_word_binding (step index acc)] /\ next=memory).
  - intros index acc returned m Range Valid Body.
    unfold rs_fold_body in Body;cbn [bind_runtime_values] in Body.
    destruct (bind_fresh env (ri_rq ids) _) as [e1| | | |] eqn:B1;cbn [bind_execution] in Body;try discriminate.
    destruct (bind_fresh e1 (ri_racc ids) _) as [e2| | | |] eqn:B2;cbn [bind_execution] in Body;try discriminate.
    cbn [bind_execution] in Body.
    assert (Hq:e2 (ri_rq ids)=Some (ScalarBinding (Bits Index (Z.of_nat (Z.to_nat index))))).
    { rewrite (tc_fresh_keep _ _ _ _ _ _ B2 (tc_fresh _ _ _ _ B1)),Z2Nat.id,rk_make_small by
        (pose proof (rk_small (D*S*N*B) C1);lia);reflexivity. }
    pose proof (tc_fresh _ _ _ _ B2) as Hacc.
    repeat match goal with H:env ?y=Some ?b |- _=>pose proof (tc_fresh_keep _ _ _ _ _ _ B2 (tc_fresh_keep _ _ _ _ _ _ B1 H));clear H end.
    clear B1 B2.
    set (q:=Z.to_nat index) in *.
    assert (Lq:(q<S)%nat) by lia.
    assert (Lqb:(base+q*(N*B)<D*S*N*B)%nat) by (assert (q*(N*B)<=(S-1)*(N*B))%nat by (apply Nat.mul_le_mono_r;lia);lia).
    unfold rt_reduce_chain in Body;cbn [rs_prepend] in Body;unfold rt_add,rt_mul in Body.
    rename Body into Run.
    rs_head Run.
    destruct (rs_nat_scalar _ _ _ _ _ _ _ _ _ _ _ _ q (N*B) Context I0 ltac:(eassumption) ltac:(eassumption) ltac:(cbn;tauto)
      ltac:(intros;discriminate) ltac:(rk_bound)) as [B E];clear I0;subst;cbn [rs_nat_value] in B;rs_keep B.
    do 1 rk_step Context Run.
    rs_head Run;destruct (rs_load _ _ Context _ _ _ _ _ _ _ _ _ _ _ (Z.of_nat (base+q*(N*B))) (x (base+q*(N*B))%nat) I0 Rws
      ltac:(lia) ltac:(eassumption) ltac:(eassumption) ltac:(apply Wws;lia) ltac:(apply Wws;lia)) as [B ->];clear I0;rs_keep B.
    rs_head Run;destruct (tc_floating_instruction _ _ _ _ _ _ _ _ _ _ _ Context I0) as [vs [v [L [V [B ->]]]]];clear I0.
    cbn [lookup_bindings] in L;repeat match type of L with context[?f ?y] =>
      match goal with H:f y=Some _ |- _=>rewrite H in L end end.
    cbn [bind_execution] in L;injection L as <-.
    apply rs_add_eval in V;[subst v|exact Valid|apply Wws;lia].
    rs_keep B.
    destruct (rs_yield _ _ _ _ _ _ _ _ _ _ Context Run ltac:(eassumption)) as [-> ->];split;reflexivity.
  - destruct (tc_unit_fold rs_valid _ _ _ _ _ step _ _ _ _ _ (fun _ _ _=>rs_add_valid _ _) Body rs_zero_valid Loop) as [Vals Same].
    subst vals;cbn [bind_runtime_values] in Bind.
    destruct (bind_fresh env (ri_rtotal ids) _) as [l| | | |] eqn:B;cbn [bind_execution] in Bind;try discriminate.
    injection Bind as <-;split;[exact Same|split].
    + rewrite (tc_fresh _ _ _ _ B);unfold tc_word_binding,rs_word_binding;do 3 f_equal;unfold step.
      rewrite tc_zfold_seq;replace (Z.to_nat (Z.of_nat S-Z.of_nat 0)) with S by lia.
      apply rk_fold_ext;intros a t _;rewrite Nat2Z.id;reflexivity.
    + intros y b K;exact (tc_fresh_keep _ _ _ _ _ _ B K).
Qed.

Lemma rk_reduce_facts : forall d n b,(d<D)%nat -> (n<N)%nat -> (b<B)%nat ->
  (B<=D*N*B /\ N<=D*N*B /\ d*(S*N*B)+n*B+b+(S-1)*(N*B)<D*S*N*B /\ d*(S*N*B)<=D*S*N*B /\ n*B<=D*S*N*B /\
   S*N*B<=D*S*N*B /\ N*B<=D*S*N*B /\ D*N<=D*N*B)%nat.
Proof.
  intros d n b Hd Hn Hb;destruct rk_dims as [G0 [H0 [B0 [S0 [T0 [D0 [D2 [SK _]]]]]]]].
  assert (N0:(0<N)%nat) by (unfold rn_rows;apply Nat.mul_pos;lia).
  assert (A1:((d+1)*(S*N*B)<=D*(S*N*B))%nat) by (apply Nat.mul_le_mono_r;lia).
  assert (A2:((n+1)*B<=N*B)%nat) by (apply Nat.mul_le_mono_r;lia).
  assert (A3:((S-1)*(N*B)+N*B=S*(N*B))%nat) by (destruct S;[lia|cbn;rewrite Nat.sub_0_r;ring]).
  assert (A4:(1*(N*B)<=D*(N*B))%nat) by (apply Nat.mul_le_mono_r;lia).
  assert (A5:(1*(S*N*B)<=D*(S*N*B))%nat) by (apply Nat.mul_le_mono_r;lia).
  assert (A6:(1*(N*B)<=S*(N*B))%nat) by (apply Nat.mul_le_mono_r;lia).
  assert (A7:(1*B<=N*B)%nat) by (apply Nat.mul_le_mono_r;lia).
  assert (A8:(D*N*1<=D*N*B)%nat) by (apply Nat.mul_le_mono_l;lia).
  repeat split;nia.
Qed.

Lemma rk_reduce_body : forall fuel env memory vals final (e:nat) Vws Vbias Vgh x bias,
  env (ri_re ids)=Some (ScalarBinding (Bits Index (Z.of_nat e))) -> (e<D*N*B)%nat ->
  env (ri_batch ids)=Some (ScalarBinding (Bits Index (Z.of_nat B))) -> env (ri_rows ids)=Some (ScalarBinding (Bits Index (Z.of_nat N))) ->
  env (ri_slices ids)=Some (ScalarBinding (Bits Index (Z.of_nat S))) -> env (ri_snb ids)=Some (ScalarBinding (Bits Index (Z.of_nat (S*N*B)))) ->
  env (ri_nb ids)=Some (ScalarBinding (Bits Index (Z.of_nat (N*B)))) -> env (ri_zero ids)=Some (ScalarBinding (Bits Index (Z.of_nat 0))) ->
  env (ri_one ids)=Some (ScalarBinding (Bits Index 1)) -> env (ri_fzero ids)=Some (rs_word_binding 0) ->
  env (ri_ws ids)=Some (FloatingMemrefBinding Binary32 Vws) -> env (ri_bias ids)=Some (FloatingMemrefBinding Binary32 Vbias) ->
  env (ri_gh ids)=Some (FloatingMemrefBinding Binary32 Vgh) ->
  rs_view cfg context ReadAccess memory Vws (Z.of_nat (D*S*N*B)) -> rs_view cfg context ReadAccess memory Vbias (Z.of_nat (D*N)) ->
  rs_view cfg context WriteAccess memory Vgh (Z.of_nat (D*N*B)) ->
  rk_words memory Vws (D*S*N*B) x -> rk_words memory Vbias (D*N) bias ->
  eval_region_in_context fuel Index64 cfg context YieldExit [] (rt_reduce_body ids) env memory=Returned (vals,final) ->
  final=store_word memory (view_allocation Vgh) (Z.of_nat e) (flat_store_bytes cfg (rk_reduce_word x bias e)).
Proof.
  intros fuel env memory vals final e Vws Vbias Vgh x bias He Le Hb Hn Hs Hsnb Hnb Hz Ho Hf Hws Hbias Hgh Rws Rbias Rgh Wws Wbias Run.
  destruct rk_dims as [G0 [H0 [B0 [S0 [T0 [D0 [D2 [SK _]]]]]]]].
  assert (N0:(0<N)%nat) by (unfold rn_rows;apply Nat.mul_pos;lia).
  pose proof rk_caps as [C1 [C2 [C3 [C4 [C5 C6]]]]].
  assert (Db:(e mod B<B)%nat) by (apply Nat.mod_upper_bound;lia).
  assert (Dm:(e/B<D*N)%nat) by (apply Nat.Div0.div_lt_upper_bound;lia).
  assert (Dd:(e/B/N<D)%nat) by (apply Nat.Div0.div_lt_upper_bound;lia).
  assert (Dn:((e/B) mod N<N)%nat) by (apply Nat.mod_upper_bound;lia).
  destruct (rk_reduce_facts _ _ _ Dd Dn Db) as [P1 [P2 [P3 [P4 [P5 [P6 [P7 P8]]]]]]].
  unfold rt_reduce_body,rt_reduce_index in Run;cbn [rs_prepend] in Run;unfold rt_rem,rt_div,rt_mul,rt_add in Run.
  do 8 rk_step Context Run.
  rs_head Run.
  match goal with Hbase:?env (ri_rbase ids)=Some (ScalarBinding (Bits Index (Z.of_nat ?bs))) |- _=>
    destruct (rk_reduce_chain _ _ _ _ _ bs x Vws ltac:(eassumption) ltac:(eassumption) ltac:(eassumption) ltac:(eassumption)
      ltac:(eassumption) Hbase ltac:(eassumption) Rws Wws ltac:(lia) I) as [-> [Htot Keep]] end.
  clear I.
  set (total:=fold_left _ (seq 0 S) 0) in Htot.
  assert (Vt:rs_valid total) by (apply rk_fold_valid;[intros;apply rs_add_valid|exact rs_zero_valid]).
  rs_head Run.
  match goal with Hm:?env (ri_rm ids)=Some (ScalarBinding (Bits Index (Z.of_nat ?mv))),Hbs:?env (ri_bias ids)=_,
    Hg:?env (ri_gh ids)=_,Hee:?env (ri_re ids)=_ |- _=>
    pose proof (Keep _ _ Hg) as Hgh';pose proof (Keep _ _ Hee) as He';
    destruct (rs_load _ _ Context _ _ _ _ _ _ _ _ _ _ _ (Z.of_nat mv) (bias mv) I Rbias ltac:(lia) (Keep _ _ Hbs) (Keep _ _ Hm)
      ltac:(apply Wbias;lia) ltac:(apply Wbias;lia)) as [B ->] end;clear I.
  pose proof (tc_fresh _ _ _ _ B) as Hbv.
  rs_head Run;destruct (tc_floating_instruction _ _ _ _ _ _ _ _ _ _ _ Context I) as [vs [v [L [V [B' ->]]]]];clear I.
  cbn [lookup_bindings] in L;rewrite (tc_fresh_keep _ _ _ _ _ _ B Htot),Hbv in L;cbn [bind_execution] in L;injection L as <-.
  apply rs_add_eval in V;[subst v|exact Vt|apply Wbias;lia].
  rs_head Run.
  destruct (rs_store _ _ Context _ _ _ _ _ _ _ _ _ _ _ (Z.of_nat e) _ I Rgh ltac:(lia)
    (tc_fresh_keep _ _ _ _ _ _ B' (tc_fresh_keep _ _ _ _ _ _ B Hgh'))
    (tc_fresh_keep _ _ _ _ _ _ B' (tc_fresh_keep _ _ _ _ _ _ B He')) (tc_fresh _ _ _ _ B') (rs_add_valid _ _))
    as [-> ->].
  rewrite (rs_yield_unit _ _ _ _ _ _ _ Context Run).
  do 3 f_equal;unfold total,rk_reduce_word;f_equal.
Qed.

End Phases.
