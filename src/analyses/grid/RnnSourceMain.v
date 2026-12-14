(** * The serial run of the RNN layer source, LSTM form (M10).

    A kernel accepted by [rnn_source_checkb] (LSTM cell), run serially
    from caller views holding the words [w bias gx h0w c0w], ends in a memory
    whose [out] words at time [rn_time dir g] are h_{g+1} of [rn_run] for every
    step [g < G], whose [cn] words are c_G, and which leaves every allocation
    other than [out], [cn] and the scratch [hs], [ws], [gh] unchanged: the
    [Ok G] words of the M10 interface (RnnStep.v).

    Loop invariants: prologue ([hs], [cn] = h0, c0 words), partials ([ws] =
    the partial chains of the h state), reduce ([gh] = gh words), cell (cells
    below [e] hold the next state and the out word; cells at or above [e]
    still hold their gh and c words), and the step loop ([hs], [cn] = h_g,
    c_g; out at every earlier step). *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Arith.Arith Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeTypes RuntimeMemory
 Structured RuntimeStructured StructuredIR FloatingBits FloatingCompute FloatingValue FloatingOps.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref AddressBinding LaunchContext AccessEvents OrderedTileGemm.
From Kcert.Analyses.software Require Import FloatingSoftwareExecution.
From Kcert.Analyses.integer Require Import SubgroupSourceExecution.
From Kcert.Analyses.execution Require Import StructuredEquality.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate Tf32SourceSteps Tf32SourceFold Tf32SourceIteration.
From Kcert.Analyses.phases Require Import PhaseRun ViewAccess WordMemory.
From Kcert.Analyses.grid Require Import GridCountedLoop RnnStep RnnSourceRun RnnSourceTemplate RnnSourcePhases RnnSourceCell RnnSourceLstm.
Import ListNotations.
Open Scope Z_scope.

(** ** Generic steps *)

Lemma rk_enter : forall (run:region_runner) env induction body (i:nat) m vals m',
  rs_unit_body run env induction body (Z.of_nat i) [] m=Returned (vals,m') -> Z.of_nat i<2^62 ->
  exists local,local induction=rk_index i /\ tc_keeps env local /\ run YieldExit [] body local m=Returned (vals,m').
Proof.
  intros run env induction body i m vals m' Body Small;unfold rs_unit_body in Body;cbn [bind_runtime_values] in Body.
  destruct (bind_fresh env induction _) as [local| | | |] eqn:B;cbn [bind_execution] in Body;try discriminate.
  exists local;split;[rewrite (tc_fresh _ _ _ _ B),rk_make_small by lia;reflexivity|split;[exact (tc_keeps_fresh _ _ _ _ B)|exact Body]].
Qed.

Lemma rk_end : forall fuel cfg context expected types kind env memory vals final,
  check_execution_context Index64 context=Returned tt ->
  eval_region_in_context fuel Index64 cfg context expected types (RegionEnd kind []) env memory=Returned (vals,final) -> final=memory.
Proof.
  intros fuel cfg context expected types kind env memory vals final Context Run.
  destruct fuel;cbn [eval_region_in_context] in Run;rewrite Context in Run;cbn [bind_execution] in Run;[discriminate|].
  destruct (exit_eqb kind expected);[|discriminate].
  cbn [lookup_bindings bind_execution] in Run;unfold check_runtime_region_result,check_typed_region_result in Run;cbn [bind_execution] in Run.
  destruct (runtime_arguments_check _ _ _);[injection Run as _ <-;reflexivity|discriminate].
Qed.

Lemma rk_words_frame : forall cfg m0 m V n x,rk_words cfg m0 V n x -> m (view_allocation V)=m0 (view_allocation V) -> rk_words cfg m V n x.
Proof. intros cfg m0 m V n x W Same i Lt;destruct (W i Lt) as [[a [F R]] Vx];split;[exists a;rewrite Same;split;assumption|exact Vx]. Qed.
Lemma rk_word_frame : forall m0 m a p bytes,word_at m0 a p bytes -> m a=m0 a -> word_at m a p bytes.
Proof. intros m0 m a p bytes [x [F R]] Same;exists x;rewrite Same;split;assumption. Qed.
Lemma rk_present : forall m0 m a,memory_headers_equal m0 m -> m0 a<>None -> m a<>None.
Proof. intros m0 m a Hd P E;pose proof (Hd a) as Ha;rewrite E in Ha;destruct (m0 a);[discriminate|contradiction]. Qed.

Section Fill.
Variable cfg:byte_memory_config.

(** A unit loop whose iteration [i] stores one word at position [i] of [A]. *)
Lemma rk_fill : forall (A:nat) (f:nat->Z) fuel body (hi:nat) ms out final,
  ms A<>None ->
  (forall (i:nat) m vals m',(i<hi)%nat -> memory_headers_equal ms m -> (forall a,a<>A -> m a=ms a) ->
     body (Z.of_nat i) [] m=Returned (vals,m') -> m'=store_word m A (Z.of_nat i) (flat_store_bytes cfg (f i))) ->
  run_runtime_for fuel Index64 [] body 0 (Z.of_nat hi) 1 [] ms=Returned (out,final) ->
  memory_headers_equal ms final /\ (forall a,a<>A -> final a=ms a) /\
  forall i,(i<hi)%nat -> word_at final A (Z.of_nat i) (flat_store_bytes cfg (f i)).
Proof.
  intros A f fuel body hi ms out final Present Step Run.
  pose (Inv:=fun (z:Z) (m:byte_memory)=>memory_headers_equal ms m /\ (forall a,a<>A -> m a=ms a) /\
    forall i,Z.of_nat i<z -> word_at m A (Z.of_nat i) (flat_store_bytes cfg (f i))).
  assert (Final:Inv (Z.of_nat hi) final).
  { apply (rs_unit_loop Inv fuel body 0 (Z.of_nat hi) ms out final);[lia| |intros z m vals m' Range [Hd [Fr Ws]] Body|exact Run].
    - split;[intros id;reflexivity|split;[reflexivity|intros i Lt;lia]].
    - replace z with (Z.of_nat (Z.to_nat z)) in Body by lia.
      pose proof (Step (Z.to_nat z) m vals m' ltac:(lia) Hd Fr Body) as ->.
      split;[exact (memory_headers_equal_trans' _ _ _ Hd (store_word_headers _ _ _ _))|split].
      + intros a Ne;rewrite store_word_other_allocation by exact Ne;exact (Fr a Ne).
      + intros i Lt;destruct (Nat.eq_dec i (Z.to_nat z)) as [->|Ne].
        * apply word_at_store_same;[exact (rk_present _ _ _ Hd Present)|apply store_bytes_shape|apply store_bytes_shape].
        * apply word_at_store_other;[apply store_bytes_shape|right;lia|apply Ws;lia]. }
  destruct Final as [Hd [Fr Ws]];split;[exact Hd|split;[exact Fr|intros i Lt;apply Ws;lia]].
Qed.

(** The same with two allocations stored at position [i]. *)
Lemma rk_fill2 : forall (A1 A2:nat) (f1 f2:nat->Z) fuel body (hi:nat) ms out final,
  ms A1<>None -> ms A2<>None -> A1<>A2 ->
  (forall (i:nat) m vals m',(i<hi)%nat -> memory_headers_equal ms m -> (forall a,a<>A1 -> a<>A2 -> m a=ms a) ->
     body (Z.of_nat i) [] m=Returned (vals,m') ->
     m'=store_word (store_word m A1 (Z.of_nat i) (flat_store_bytes cfg (f1 i))) A2 (Z.of_nat i) (flat_store_bytes cfg (f2 i))) ->
  run_runtime_for fuel Index64 [] body 0 (Z.of_nat hi) 1 [] ms=Returned (out,final) ->
  memory_headers_equal ms final /\ (forall a,a<>A1 -> a<>A2 -> final a=ms a) /\
  forall i,(i<hi)%nat -> word_at final A1 (Z.of_nat i) (flat_store_bytes cfg (f1 i)) /\ word_at final A2 (Z.of_nat i) (flat_store_bytes cfg (f2 i)).
Proof.
  intros A1 A2 f1 f2 fuel body hi ms out final P1 P2 Apart Step Run.
  pose (Inv:=fun (z:Z) (m:byte_memory)=>memory_headers_equal ms m /\ (forall a,a<>A1 -> a<>A2 -> m a=ms a) /\
    forall i,Z.of_nat i<z -> word_at m A1 (Z.of_nat i) (flat_store_bytes cfg (f1 i)) /\ word_at m A2 (Z.of_nat i) (flat_store_bytes cfg (f2 i))).
  assert (Final:Inv (Z.of_nat hi) final).
  { apply (rs_unit_loop Inv fuel body 0 (Z.of_nat hi) ms out final);[lia| |intros z m vals m' Range [Hd [Fr Ws]] Body|exact Run].
    - split;[intros id;reflexivity|split;[reflexivity|intros i Lt;lia]].
    - replace z with (Z.of_nat (Z.to_nat z)) in Body by lia.
      pose proof (Step (Z.to_nat z) m vals m' ltac:(lia) Hd Fr Body) as ->.
      assert (Hd1:memory_headers_equal ms (store_word m A1 (Z.of_nat (Z.to_nat z)) (flat_store_bytes cfg (f1 (Z.to_nat z)))))
        by exact (memory_headers_equal_trans' _ _ _ Hd (store_word_headers _ _ _ _)).
      split;[exact (memory_headers_equal_trans' _ _ _ Hd1 (store_word_headers _ _ _ _))|split].
      + intros a N1 N2;rewrite !store_word_other_allocation by assumption;exact (Fr a N1 N2).
      + intros i Lt;destruct (Nat.eq_dec i (Z.to_nat z)) as [->|Ne].
        * split;[apply word_at_store_other;[apply store_bytes_shape|left;exact Apart|]|].
          -- apply word_at_store_same;[exact (rk_present _ _ _ Hd P1)|apply store_bytes_shape|apply store_bytes_shape].
          -- apply word_at_store_same;[exact (rk_present _ _ _ Hd1 P2)|apply store_bytes_shape|apply store_bytes_shape].
        * destruct (Ws i ltac:(lia)) as [W1 W2].
          split;apply word_at_store_other;try apply store_bytes_shape;try (right;lia);
            apply word_at_store_other;try apply store_bytes_shape;try (right;lia);assumption. }
  destruct Final as [Hd [Fr Ws]];split;[exact Hd|split;[exact Fr|intros i Lt;apply Ws;lia]].
Qed.
End Fill.

(** ** The root constants *)
Lemma rk_const_eval : forall z,0<=z<2^62 -> eval_scalar Index64 (tc_op (Constant z) [] Index) []=Returned (Bits Index z).
Proof.
  intros z Range;change (tc_op (Constant z) [] Index) with (index_constant z).
  rewrite eval_index_constant by (change (scalar_modulus Index64 Index) with (2^64);lia).
  rewrite rk_make_small by lia;reflexivity.
Qed.

Lemma rk_root_constants : forall cfg context l fuel expected types rest env memory result,
  check_execution_context Index64 context=Returned tt ->
  (forall x v,In (x,v) l -> Z.of_nat v<2^62) ->
  eval_region_in_context fuel Index64 cfg context expected types
    (rs_prepend (map (fun entry=>rt_const (fst entry) (Z.of_nat (snd entry))) l) rest) env memory=Returned result ->
  exists fuel' env',eval_region_in_context fuel' Index64 cfg context expected types rest env' memory=Returned result /\
    tc_keeps env env' /\ forall x v,In (x,v) l -> env' x=rk_index v.
Proof.
  intros cfg context l;induction l as [|[x v] l IH];intros fuel expected types rest env memory result Context Small Run.
  - exists fuel,env;split;[exact Run|split;[intros y b K;exact K|intros y u []]].
  - destruct result as [rv rm];cbn [map rs_prepend fst snd] in Run;unfold rt_const in Run.
    destruct (subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ Run) as [f [e [m [_ [I Run']]]]].
    destruct (tc_scalar_instruction _ _ _ _ _ _ _ _ _ _ _ Context I) as [vs [value [L [E [B ->]]]]].
    cbn [lookup_scalars] in L;injection L as <-.
    rewrite rk_const_eval in E by (pose proof (Small x v (or_introl eq_refl));lia);injection E as <-.
    destruct (IH _ _ _ _ _ _ _ Context ltac:(intros;apply (Small _ _ (or_intror H));assumption) Run') as [f' [env' [R [K F]]]].
    exists f',env';split;[exact R|split;[exact (tc_keeps_trans _ _ _ (tc_keeps_fresh _ _ _ _ B) K)|]].
    intros y u [Eq|M];[injection Eq as <- <-;apply K,(tc_fresh _ _ _ _ B)|exact (F _ _ M)].
Qed.

(** ** Index arithmetic of the layout *)
Section Layout.
Variable dims:rnn_dims.
Hypothesis Dims:rt_dims_okb dims=true.
Local Notation H:=(rn_hidden dims).
Local Notation B:=(rn_batch dims).
Local Notation S:=(rn_slices dims).
Local Notation N:=(rn_rows dims).
Local Notation D:=(rn_dirs dims).
Local Notation T:=(rn_steps dims).
Local Notation NG:=(rn_gates dims).
Local Notation KS:=(rn_ks dims).

(** The flat words of a state. *)
Definition rk_flat (h:rn_state) (e:nat) := h (e/H/B)%nat ((e/H) mod B)%nat (e mod H)%nat.

Lemma rk_decode3 : forall e,(e<D*B*H)%nat ->
  (e/H/B<D /\ (e/H) mod B<B /\ e mod H<H /\ e=((e/H/B)*B+(e/H) mod B)*H+e mod H)%nat.
Proof.
  intros e Lt;destruct (rk_dims dims Dims) as [_ [H0 [B0 _]]].
  assert (A:(e/H<D*B)%nat) by (apply Nat.Div0.div_lt_upper_bound;lia).
  split;[apply Nat.Div0.div_lt_upper_bound;lia|split;[apply Nat.mod_upper_bound;lia|split;[apply Nat.mod_upper_bound;lia|]]].
  rewrite (Nat.mul_comm (e/H/B) B),<-(Nat.div_mod_eq (e/H) B),(Nat.mul_comm (e/H) H),<-(Nat.div_mod_eq e H);reflexivity.
Qed.
Lemma rk_flat_state : forall h d b j,(b<B)%nat -> (j<H)%nat -> rk_flat h ((d*B+b)*H+j)=h d b j.
Proof. intros h d b j Lb Lj;unfold rk_flat;rewrite (rk_div_rad _ _ _ Lj),(rk_mod_rad _ _ _ Lj),(rk_div_rad _ _ _ Lb),(rk_mod_rad _ _ _ Lb);reflexivity. Qed.

Lemma rk_partial_ext : forall w h1 h2 d n b q,(q<S)%nat -> (forall k,(k<H)%nat -> h1 d b k=h2 d b k) ->
  rn_partial dims w h1 d n b q=rn_partial dims w h2 d n b q.
Proof.
  intros w h1 h2 d n b q Lq Same;destruct (rk_dims dims Dims) as [_ [_ [_ [_ [_ [_ [_ [SK _]]]]]]]].
  unfold rn_partial;apply rk_fold_ext;intros a k Mk;apply in_seq in Mk.
  assert (QK:((q+1)*KS<=S*KS)%nat) by (apply Nat.mul_le_mono_r;lia).
  rewrite Same by lia;reflexivity.
Qed.

(** The reduce word at a gh position is the gh word of the state. *)
Lemma rk_gh_word : forall w bias h d b j i,(d<D)%nat -> (b<B)%nat -> (j<H)%nat -> (i<NG)%nat ->
  rk_reduce_word dims (rk_partial_word dims w (rk_flat h)) bias (rk_ghpos dims d b j i)=rn_gh dims w bias h d (i*H+j) b.
Proof.
  intros w bias h d b j i Ld Lb Lj Li;destruct (rk_dims dims Dims) as [G0 [H0 [B0 [S0 [T0 [D0 _]]]]]].
  assert (Ln:(i*H+j<N)%nat) by (assert ((i+1)*H<=NG*H)%nat by (apply Nat.mul_le_mono_r;lia);unfold rn_rows;lia).
  unfold rk_reduce_word,rk_ghpos;cbv zeta.
  rewrite (rk_mod_rad _ _ _ Lb),(rk_div_rad _ _ _ Lb),(rk_div_rad _ _ _ Ln),(rk_mod_rad _ _ _ Ln).
  unfold rn_gh,rn_bias_index;f_equal;apply rk_fold_ext;intros a q Mq;apply in_seq in Mq;f_equal.
  replace (d*(S*N*B)+(i*H+j)*B+b+q*(N*B))%nat with (((d*S+q)*N+(i*H+j))*B+b)%nat by ring.
  unfold rk_partial_word;cbv zeta.
  rewrite (rk_mod_rad _ _ _ Lb),(rk_div_rad _ _ _ Lb),(rk_div_rad _ _ _ Ln),(rk_mod_rad _ _ _ Ln).
  rewrite (rk_div_rad d S q ltac:(lia)),(rk_mod_rad d S q ltac:(lia)).
  apply rk_partial_ext;[lia|intros k Lk;unfold rk_state,rn_state_index;apply rk_flat_state;assumption].
Qed.

Lemma rk_cell_inj : forall d b j d' b' j',(b<B)%nat -> (j<H)%nat -> (b'<B)%nat -> (j'<H)%nat ->
  ((d*B+b)*H+j=(d'*B+b')*H+j')%nat -> d=d' /\ b=b' /\ j=j'.
Proof.
  intros d b j d' b' j' Lb Lj Lb' Lj' E.
  destruct (rk_rad_inj _ _ _ _ _ Lj Lj' E) as [E1 ->];destruct (rk_rad_inj _ _ _ _ _ Lb Lb' E1) as [-> ->];tauto.
Qed.
Lemma rk_ghpos_ne : forall d b j d' b' j' i i',(b<B)%nat -> (j<H)%nat -> (b'<B)%nat -> (j'<H)%nat -> (i<NG)%nat -> (i'<NG)%nat ->
  ((d*B+b)*H+j<>(d'*B+b')*H+j')%nat -> rk_ghpos dims d b j i<>rk_ghpos dims d' b' j' i'.
Proof.
  intros d b j d' b' j' i i' Lb Lj Lb' Lj' Li Li' Ne E;apply Ne;unfold rk_ghpos in E.
  assert (Ln:(i*H+j<N)%nat) by (assert ((i+1)*H<=NG*H)%nat by (apply Nat.mul_le_mono_r;lia);unfold rn_rows;lia).
  assert (Ln':(i'*H+j'<N)%nat) by (assert ((i'+1)*H<=NG*H)%nat by (apply Nat.mul_le_mono_r;lia);unfold rn_rows;lia).
  destruct (rk_rad_inj _ _ _ _ _ Lb Lb' E) as [E1 ->].
  destruct (rk_rad_inj _ _ _ _ _ Ln Ln' E1) as [-> E2].
  destruct (rk_rad_inj _ _ _ _ _ Lj Lj' E2) as [_ ->];reflexivity.
Qed.
Lemma rk_out_inj : forall t b d j t' b' d' j',(b<B)%nat -> (d<D)%nat -> (j<H)%nat -> (b'<B)%nat -> (d'<D)%nat -> (j'<H)%nat ->
  rn_out_index dims t b d j=rn_out_index dims t' b' d' j' -> t=t' /\ b=b' /\ d=d' /\ j=j'.
Proof.
  intros t b d j t' b' d' j' Lb Ld Lj Lb' Ld' Lj' E;unfold rn_out_index in E.
  destruct (rk_rad_inj _ _ _ _ _ Lj Lj' E) as [E1 ->].
  destruct (rk_rad_inj _ _ _ _ _ Ld Ld' E1) as [E2 ->].
  destruct (rk_rad_inj _ _ _ _ _ Lb Lb' E2) as [-> ->];tauto.
Qed.
Lemma rk_time_inj : forall d g g',(g<T)%nat -> (g'<T)%nat -> rn_time dims d g=rn_time dims d g' -> g=g'.
Proof. intros d g g' L L' E;unfold rn_time in E;destruct (Nat.eqb d 0);lia. Qed.
Lemma rk_time_lt : forall d g,(g<T)%nat -> (rn_time dims d g<T)%nat.
Proof. intros d g L;unfold rn_time;destruct (Nat.eqb d 0);lia. Qed.

(** Every root constant is small. *)
Lemma rk_constants_small : forall ids x v,
  (List.length (ri_gates ids)=NG)%nat -> In (x,v) (rt_constants ids dims) -> Z.of_nat v<2^62.
Proof.
  intros ids x v L M;destruct (rk_dims dims Dims) as [G0 [H0 [B0 [S0 [T0 [D0 [D2 [SK _]]]]]]]].
  pose proof (rk_caps dims) as [C1 [C2 [C3 [C4 [C5 C6]]]]].
  assert (N0:(0<N)%nat) by (unfold rn_rows;apply Nat.mul_pos;lia).
  assert (A1:(1*1*1*B<=D*S*N*B)%nat) by (repeat apply Nat.mul_le_mono;lia).
  assert (A2:(1*S*1*1<=D*S*N*B)%nat) by (repeat apply Nat.mul_le_mono;lia).
  assert (A3:(1*1*N*1<=D*S*N*B)%nat) by (repeat apply Nat.mul_le_mono;lia).
  assert (A4:(D*1*1*1<=D*S*N*B)%nat) by (repeat apply Nat.mul_le_mono;lia).
  assert (A5:(1*S*N*B<=D*S*N*B)%nat) by (repeat apply Nat.mul_le_mono;lia).
  assert (A6:(1*1*N*B<=D*S*N*B)%nat) by (repeat apply Nat.mul_le_mono;lia).
  assert (A7:(T*1*1*1<=T*B*D*N)%nat) by (repeat apply Nat.mul_le_mono;lia).
  assert (A8:(1*KS<=S*KS)%nat) by (apply Nat.mul_le_mono_r;lia).
  assert (A9:(1*1*1*H<=D*B*H)%nat) by (replace (D*B*H)%nat with (D*B*1*H)%nat by ring;repeat apply Nat.mul_le_mono;lia).
  unfold rt_constants in M;apply in_app_or in M as [M|M].
  - cbn in M;repeat destruct M as [E|M];try contradiction;injection E as <- <-;apply (rk_small dims Dims);lia.
  - destruct (rk_in_combine _ _ _ _ M) as [i [_ E]].
    pose proof (proj1 (nth_error_Some (map (fun gate=>(gate*H)%nat) (seq 0 NG)) i) ltac:(congruence)) as Li.
    rewrite length_map,length_seq in Li.
    rewrite nth_error_map in E;rewrite (nth_error_nth' _ 0%nat) in E by (rewrite length_seq;exact Li).
    rewrite seq_nth in E by exact Li;injection E as <-.
    assert ((i+1)*H<=NG*H)%nat by (apply Nat.mul_le_mono_r;lia).
    apply (rk_small dims Dims);unfold rn_rows in *;lia.
Qed.
End Layout.

Ltac rk_in := cbn;repeat (first [left;reflexivity|right]).

Lemma rk_view_present : forall cfg context mode m V n,rs_view cfg context mode m V n -> m (view_allocation V)<>None.
Proof. intros cfg context mode m V n [dm [bs [al [Ready _]]]];rewrite (ready_found _ _ _ _ _ _ _ _ Ready);discriminate. Qed.

Lemma rk_transfer3 : forall cfg m1 Ao Ah Ac o e x y X p bytes,word_at m1 X p bytes -> (X<>Ao \/ p<>o) -> (X<>Ah \/ p<>e) -> (X<>Ac \/ p<>e) ->
  word_at (store_word (store_word (store_word m1 Ao o (flat_store_bytes cfg x)) Ah e (flat_store_bytes cfg x)) Ac e (flat_store_bytes cfg y)) X p bytes.
Proof.
  intros cfg m1 Ao Ah Ac o e x y X p bytes W A1 A2 A3.
  apply word_at_store_other;[apply store_bytes_shape|exact A3|].
  apply word_at_store_other;[apply store_bytes_shape|exact A2|].
  apply word_at_store_other;[apply store_bytes_shape|exact A1|exact W].
Qed.

(** ** The serial run *)
Section Main.
Variable cfg:byte_memory_config.
Variable context:thread_execution_context.
Hypothesis Context:check_execution_context Index64 context=Returned tt.
Variable ids:rnn_ids.
Variable dims:rnn_dims.
Variable cell:rnn_cell.
Hypothesis Lstm:rt_lstm cell=true.
Hypothesis Dims:rt_dims_okb dims=true.
Hypothesis Cellb:rt_cellb ids dims cell=true.
Local Notation H:=(rn_hidden dims).
Local Notation B:=(rn_batch dims).
Local Notation S:=(rn_slices dims).
Local Notation N:=(rn_rows dims).
Local Notation D:=(rn_dirs dims).
Local Notation T:=(rn_steps dims).
Local Notation NG:=(rn_gates dims).
Variables Vw Vbias Vgx Vh0 Vc0 Vout Vcn Vhs Vws Vgh:memref_descriptor.
Variables w bias gx h0w c0w:nat->Z.
Variable m0:byte_memory.
Local Notation aw:=(view_allocation Vw).
Local Notation abias:=(view_allocation Vbias).
Local Notation agx:=(view_allocation Vgx).
Local Notation ah0:=(view_allocation Vh0).
Local Notation ac0:=(view_allocation Vc0).
Local Notation aout:=(view_allocation Vout).
Local Notation acn:=(view_allocation Vcn).
Local Notation ahs:=(view_allocation Vhs).
Local Notation aws:=(view_allocation Vws).
Local Notation agh:=(view_allocation Vgh).
Definition rk_written := [aout;acn;ahs;aws;agh].
Definition rk_inputs := [aw;abias;agx;ah0;ac0].
Hypothesis Distinct:NoDup rk_written.
Hypothesis Inputs:forall a,In a rk_inputs -> ~In a rk_written.
Hypothesis Rw:rs_view cfg context ReadAccess m0 Vw (Z.of_nat (D*N*H)).
Hypothesis Rbias:rs_view cfg context ReadAccess m0 Vbias (Z.of_nat (D*N)).
Hypothesis Rgx:rs_view cfg context ReadAccess m0 Vgx (Z.of_nat (T*B*D*N)).
Hypothesis Rh0:rs_view cfg context ReadAccess m0 Vh0 (Z.of_nat (D*B*H)).
Hypothesis Rc0:rs_view cfg context ReadAccess m0 Vc0 (Z.of_nat (D*B*H)).
Hypothesis Rhs:rs_view cfg context ReadAccess m0 Vhs (Z.of_nat (D*B*H)).
Hypothesis Rcn:rs_view cfg context ReadAccess m0 Vcn (Z.of_nat (D*B*H)).
Hypothesis Rws:rs_view cfg context ReadAccess m0 Vws (Z.of_nat (D*S*N*B)).
Hypothesis Rgh:rs_view cfg context ReadAccess m0 Vgh (Z.of_nat (D*N*B)).
Hypothesis Whs:rs_view cfg context WriteAccess m0 Vhs (Z.of_nat (D*B*H)).
Hypothesis Wcn:rs_view cfg context WriteAccess m0 Vcn (Z.of_nat (D*B*H)).
Hypothesis Wws:rs_view cfg context WriteAccess m0 Vws (Z.of_nat (D*S*N*B)).
Hypothesis Wgh:rs_view cfg context WriteAccess m0 Vgh (Z.of_nat (D*N*B)).
Hypothesis Wout:rs_view cfg context WriteAccess m0 Vout (Z.of_nat (T*B*D*H)).
Hypothesis Ww:rk_words cfg m0 Vw (D*N*H) w.
Hypothesis Wbias:rk_words cfg m0 Vbias (D*N) bias.
Hypothesis Wgx:rk_words cfg m0 Vgx (T*B*D*N) gx.
Hypothesis Wh0:rk_words cfg m0 Vh0 (D*B*H) h0w.
Hypothesis Wc0:rk_words cfg m0 Vc0 (D*B*H) c0w.

Definition rk_run g := rn_run (config_hardware cfg) dims cell w bias gx g (rn_initial dims h0w) (rn_initial dims c0w).
Definition rk_hs g := fst (rk_run g).
Definition rk_cs g := snd (rk_run g).

Definition rk_inv (g:nat) (m:byte_memory) :=
  memory_headers_equal m0 m /\ (forall a,~In a rk_written -> m a=m0 a) /\
  (forall d b j,(d<D)%nat -> (b<B)%nat -> (j<H)%nat ->
    word_at m ahs (Z.of_nat (rn_state_index dims d b j)) (flat_store_bytes cfg (rk_hs g d b j)) /\ rs_valid (rk_hs g d b j) /\
    word_at m acn (Z.of_nat (rn_state_index dims d b j)) (flat_store_bytes cfg (rk_cs g d b j)) /\ rs_valid (rk_cs g d b j)) /\
  (forall g' d b j,(g'<g)%nat -> (d<D)%nat -> (b<B)%nat -> (j<H)%nat ->
    word_at m aout (Z.of_nat (rn_out_index dims (rn_time dims d g') b d j)) (flat_store_bytes cfg (rk_hs (Datatypes.S g') d b j))).

Definition rk_env (env:runtime_environment) :=
  rk_consts ids dims env /\ env (ri_fzero ids)=Some (rs_word_binding 0) /\
  env (ri_w ids)=Some (FloatingMemrefBinding Binary32 Vw) /\ env (ri_bias ids)=Some (FloatingMemrefBinding Binary32 Vbias) /\
  env (ri_gx ids)=Some (FloatingMemrefBinding Binary32 Vgx) /\ env (ri_h0 ids)=Some (FloatingMemrefBinding Binary32 Vh0) /\
  env (ri_c0 ids)=Some (FloatingMemrefBinding Binary32 Vc0) /\ env (ri_out ids)=Some (FloatingMemrefBinding Binary32 Vout) /\
  env (ri_cn ids)=Some (FloatingMemrefBinding Binary32 Vcn) /\ env (ri_hs ids)=Some (FloatingMemrefBinding Binary32 Vhs) /\
  env (ri_ws ids)=Some (FloatingMemrefBinding Binary32 Vws) /\ env (ri_gh ids)=Some (FloatingMemrefBinding Binary32 Vgh).
Lemma rk_env_keep : forall env env',rk_env env -> tc_keeps env env' -> rk_env env'.
Proof.
  intros env env' [C [F [A1 [A2 [A3 [A4 [A5 [A6 [A7 [A8 [A9 A10]]]]]]]]]]] K.
  split;[exact (rk_consts_keep _ _ _ _ C K)|repeat split;apply K;assumption].
Qed.
Lemma rk_c : forall env x v,rk_consts ids dims env ->
  In (x,v) [(ri_zero ids,0%nat);(ri_one ids,1%nat);(ri_ks ids,rn_ks dims);(ri_slices ids,S);(ri_batch ids,B);
   (ri_hidden ids,H);(ri_rows ids,N);(ri_dirs ids,D);(ri_last ids,(T-1)%nat);(ri_cells ids,(D*B*H)%nat);(ri_parts ids,(D*S*N*B)%nat);
   (ri_reds ids,(D*N*B)%nat);(ri_snb ids,(S*N*B)%nat);(ri_nb ids,(N*B)%nat)] -> env x=rk_index v.
Proof. intros env x v C M;apply C,rk_const_in,M. Qed.

Lemma rk_ne : forall i j,(i<5)%nat -> (j<5)%nat -> i<>j -> nth i rk_written 0%nat<>nth j rk_written 0%nat.
Proof.
  intros i j Li Lj Ne E;apply Ne,(proj1 (NoDup_nth_error rk_written) Distinct i j Li).
  rewrite (nth_error_nth' _ 0%nat) by exact Li;rewrite (nth_error_nth' _ 0%nat) by exact Lj;rewrite E;reflexivity.
Qed.
Lemma rk_apart : aout<>acn /\ aout<>ahs /\ aout<>aws /\ aout<>agh /\ acn<>ahs /\ acn<>aws /\ acn<>agh /\ ahs<>aws /\ ahs<>agh /\ aws<>agh.
Proof.
  repeat split;[exact (rk_ne 0 1 ltac:(lia) ltac:(lia) ltac:(lia))|exact (rk_ne 0 2 ltac:(lia) ltac:(lia) ltac:(lia))
    |exact (rk_ne 0 3 ltac:(lia) ltac:(lia) ltac:(lia))|exact (rk_ne 0 4 ltac:(lia) ltac:(lia) ltac:(lia))
    |exact (rk_ne 1 2 ltac:(lia) ltac:(lia) ltac:(lia))|exact (rk_ne 1 3 ltac:(lia) ltac:(lia) ltac:(lia))
    |exact (rk_ne 1 4 ltac:(lia) ltac:(lia) ltac:(lia))|exact (rk_ne 2 3 ltac:(lia) ltac:(lia) ltac:(lia))
    |exact (rk_ne 2 4 ltac:(lia) ltac:(lia) ltac:(lia))|exact (rk_ne 3 4 ltac:(lia) ltac:(lia) ltac:(lia))].
Qed.
Lemma rk_input_apart : forall a,In a rk_inputs -> a<>aout /\ a<>acn /\ a<>ahs /\ a<>aws /\ a<>agh.
Proof. intros a M;pose proof (Inputs a M) as Out;repeat split;intros E;apply Out;rewrite E;unfold rk_written;rk_in. Qed.
Lemma rk_written_in : forall a,~In a rk_written -> a<>aout /\ a<>acn /\ a<>ahs /\ a<>aws /\ a<>agh.
Proof. intros a Out;repeat split;intros E;apply Out;rewrite E;unfold rk_written;rk_in. Qed.

Lemma rk_partials_loop : forall fuel env m out m1 g,rk_env env -> rk_inv g m ->
  run_runtime_for fuel Index64 [] (rs_unit_body (eval_region_in_context fuel Index64 cfg context) env (ri_ae ids) (rt_partials_body ids))
    0 (Z.of_nat (D*S*N*B)) 1 [] m=Returned (out,m1) ->
  memory_headers_equal m m1 /\ (forall a,a<>aws -> m1 a=m a) /\
  forall e,(e<D*S*N*B)%nat -> word_at m1 aws (Z.of_nat e) (flat_store_bytes cfg (rk_partial_word dims w (rk_flat dims (rk_hs g)) e)).
Proof.
  intros fuel env m out m1 g E [Hd [Fr [Hst _]]] Loop.
  pose proof (rk_caps dims) as [C1 [C2 [C3 [C4 [C5 C6]]]]].
  destruct rk_apart as [A1 [A2 [A3 [A4 [A5 [A6 [A7 [A8 [A9 A10]]]]]]]]].
  refine (rk_fill cfg aws _ fuel _ (D*S*N*B) m out m1 (rk_present _ _ _ Hd (rk_view_present _ _ _ _ _ _ Rws)) _ Loop).
  intros i mc vals mc' Li Hdc Frc Body.
  destruct (rk_enter _ _ _ _ i mc vals mc' Body ltac:(apply (rk_small dims Dims);lia)) as [loc [Hi [Kl Run]]].
  destruct (rk_env_keep _ _ E Kl) as [C [Hf [Hw [_ [_ [_ [_ [_ [_ [Hhs [Hws _]]]]]]]]]]].
  assert (Hdm:memory_headers_equal m0 mc) by exact (memory_headers_equal_trans' _ _ _ Hd Hdc).
  apply (rk_partials_body cfg context Context ids dims Dims fuel loc mc vals mc' i Vw Vhs Vws w (rk_flat dims (rk_hs g)) Hi Li
    (rk_c _ (ri_batch ids) B C ltac:(rk_in)) (rk_c _ (ri_rows ids) N C ltac:(rk_in)) (rk_c _ (ri_slices ids) S C ltac:(rk_in))
    (rk_c _ (ri_hidden ids) H C ltac:(rk_in)) (rk_c _ (ri_ks ids) (rn_ks dims) C ltac:(rk_in)) (rk_c _ (ri_zero ids) 0%nat C ltac:(rk_in))
    (rk_c _ (ri_one ids) 1%nat C ltac:(rk_in)) Hf Hw Hhs Hws
    (rs_view_headers _ _ _ _ _ _ _ Rw Hdm) (rs_view_headers _ _ _ _ _ _ _ Rhs Hdm) (rs_view_headers _ _ _ _ _ _ _ Wws Hdm));[| |exact Run].
  - apply (rk_words_frame cfg m0);[exact Ww|].
    destruct (rk_input_apart aw ltac:(unfold rk_inputs;rk_in)) as [_ [_ [_ [N4 _]]]];rewrite (Frc _ N4);apply Fr,Inputs;unfold rk_inputs;rk_in.
  - intros e Le;destruct (rk_decode3 dims Dims e Le) as [Ld [Lb [Lj Ee]]].
    remember (e/H/B)%nat as d;remember ((e/H) mod B)%nat as b;remember (e mod H)%nat as j;subst e.
    rewrite (rk_flat_state dims) by assumption.
    destruct (Hst d b j Ld Lb Lj) as [W [V _]];split;[|exact V].
    apply (rk_word_frame m);[exact W|apply Frc,A8].
Qed.

Lemma rk_reduce_loop : forall fuel env m1 out m2 (x:nat->Z),rk_env env -> memory_headers_equal m0 m1 -> m1 abias=m0 abias ->
  rk_words cfg m1 Vws (D*S*N*B) x ->
  run_runtime_for fuel Index64 [] (rs_unit_body (eval_region_in_context fuel Index64 cfg context) env (ri_re ids) (rt_reduce_body ids))
    0 (Z.of_nat (D*N*B)) 1 [] m1=Returned (out,m2) ->
  memory_headers_equal m1 m2 /\ (forall a,a<>agh -> m2 a=m1 a) /\
  forall e,(e<D*N*B)%nat -> word_at m2 agh (Z.of_nat e) (flat_store_bytes cfg (rk_reduce_word dims x bias e)).
Proof.
  intros fuel env m1 out m2 x E Hd Fb Wx Loop.
  pose proof (rk_caps dims) as [C1 [C2 [C3 [C4 [C5 C6]]]]].
  destruct rk_apart as [A1 [A2 [A3 [A4 [A5 [A6 [A7 [A8 [A9 A10]]]]]]]]].
  refine (rk_fill cfg agh _ fuel _ (D*N*B) m1 out m2 (rk_present _ _ _ Hd (rk_view_present _ _ _ _ _ _ Rgh)) _ Loop).
  intros i mc vals mc' Li Hdc Frc Body.
  destruct (rk_enter _ _ _ _ i mc vals mc' Body ltac:(apply (rk_small dims Dims);lia)) as [loc [Hi [Kl Run]]].
  destruct (rk_env_keep _ _ E Kl) as [C [Hf [_ [Hbias [_ [_ [_ [_ [_ [_ [Hws Hgh]]]]]]]]]]].
  assert (Hdm:memory_headers_equal m0 mc) by exact (memory_headers_equal_trans' _ _ _ Hd Hdc).
  apply (rk_reduce_body cfg context Context ids dims Dims fuel loc mc vals mc' i Vws Vbias Vgh x bias Hi Li
    (rk_c _ (ri_batch ids) B C ltac:(rk_in)) (rk_c _ (ri_rows ids) N C ltac:(rk_in)) (rk_c _ (ri_slices ids) S C ltac:(rk_in))
    (rk_c _ (ri_snb ids) (S*N*B)%nat C ltac:(rk_in)) (rk_c _ (ri_nb ids) (N*B)%nat C ltac:(rk_in)) (rk_c _ (ri_zero ids) 0%nat C ltac:(rk_in))
    (rk_c _ (ri_one ids) 1%nat C ltac:(rk_in)) Hf Hws Hbias Hgh
    (rs_view_headers _ _ _ _ _ _ _ Rws Hdm) (rs_view_headers _ _ _ _ _ _ _ Rbias Hdm) (rs_view_headers _ _ _ _ _ _ _ Wgh Hdm));
    [| |exact Run].
  - apply (rk_words_frame cfg m1);[exact Wx|apply Frc,A10].
  - apply (rk_words_frame cfg m0);[exact Wbias|].
    destruct (rk_input_apart abias ltac:(unfold rk_inputs;rk_in)) as [_ [_ [_ [_ N5]]]];rewrite (Frc _ N5);exact Fb.
Qed.

Lemma rk_next : forall g d b j,
  rk_hs (Datatypes.S g) d b j=rn_cell_h (config_hardware cfg) cell
    (map (fun i=>rn_gate_word (config_hardware cfg) (rk_gate cell i) (rn_gh dims w bias (rk_hs g) d (i*H+j) b) (rn_gx dims gx g d b j i)) (seq 0 NG))
    (rn_gx dims gx g d b j) (rk_cs g d b j) 0 /\
  rk_cs (Datatypes.S g) d b j=rn_cell_c (config_hardware cfg) cell
    (map (fun i=>rn_gate_word (config_hardware cfg) (rk_gate cell i) (rn_gh dims w bias (rk_hs g) d (i*H+j) b) (rn_gx dims gx g d b j i)) (seq 0 NG))
    (rn_gx dims gx g d b j) (rk_cs g d b j) 0.
Proof.
  intros g d b j;destruct (rk_cell_check ids dims cell Lstm Cellb) as [_ [_ [_ [_ [_ [_ [Hh _]]]]]]].
  unfold rk_hs,rk_cs,rk_run;cbn [rn_run].
  destruct (rn_run _ _ _ _ _ _ g _ _) as [h c];cbn [fst snd rn_step].
  unfold rn_cell_h,rn_cell_c,rn_cell_inputs;rewrite Hh;cbn [rs_opt];split;reflexivity.
Qed.

Lemma rk_cell_loop : forall fuel env m2 out m3 g,rk_env env -> env (ri_g ids)=rk_index g -> (g<T)%nat ->
  memory_headers_equal m0 m2 -> (forall a,~In a rk_written -> m2 a=m0 a) ->
  (forall d b j i,(d<D)%nat -> (b<B)%nat -> (j<H)%nat -> (i<NG)%nat ->
     word_at m2 agh (Z.of_nat (rk_ghpos dims d b j i)) (flat_store_bytes cfg (rn_gh dims w bias (rk_hs g) d (i*H+j) b))) ->
  (forall d b j,(d<D)%nat -> (b<B)%nat -> (j<H)%nat ->
     word_at m2 acn (Z.of_nat ((d*B+b)*H+j)) (flat_store_bytes cfg (rk_cs g d b j)) /\ rs_valid (rk_cs g d b j)) ->
  (forall g' d b j,(g'<g)%nat -> (d<D)%nat -> (b<B)%nat -> (j<H)%nat ->
     word_at m2 aout (Z.of_nat (rn_out_index dims (rn_time dims d g') b d j)) (flat_store_bytes cfg (rk_hs (Datatypes.S g') d b j))) ->
  run_runtime_for fuel Index64 [] (rs_unit_body (eval_region_in_context fuel Index64 cfg context) env (ri_ce ids) (rt_cell_body ids cell))
    0 (Z.of_nat (D*B*H)) 1 [] m2=Returned (out,m3) ->
  rk_inv (Datatypes.S g) m3.
Proof.
  intros fuel env m2 out m3 g E Hg Lg Hd2 Fr2 Gh2 Cn2 Prev2 Loop.
  pose proof (rk_caps dims) as [C1 [C2 [C3 [C4 [C5 C6]]]]].
  destruct rk_apart as [A1 [A2 [A3 [A4 [A5 [A6 [A7 [A8 [A9 A10]]]]]]]]].
  pose (Inv:=fun (z:Z) (m:byte_memory)=>
    memory_headers_equal m2 m /\ (forall a,a<>agh -> a<>aout -> a<>ahs -> a<>acn -> m a=m2 a) /\
    (forall d b j i,(d<D)%nat -> (b<B)%nat -> (j<H)%nat -> (i<NG)%nat -> z<=Z.of_nat ((d*B+b)*H+j) ->
       word_at m agh (Z.of_nat (rk_ghpos dims d b j i)) (flat_store_bytes cfg (rn_gh dims w bias (rk_hs g) d (i*H+j) b))) /\
    (forall d b j,(d<D)%nat -> (b<B)%nat -> (j<H)%nat -> z<=Z.of_nat ((d*B+b)*H+j) ->
       word_at m acn (Z.of_nat ((d*B+b)*H+j)) (flat_store_bytes cfg (rk_cs g d b j))) /\
    (forall d b j,(d<D)%nat -> (b<B)%nat -> (j<H)%nat -> Z.of_nat ((d*B+b)*H+j)<z ->
       word_at m acn (Z.of_nat ((d*B+b)*H+j)) (flat_store_bytes cfg (rk_cs (Datatypes.S g) d b j)) /\ rs_valid (rk_cs (Datatypes.S g) d b j) /\
       word_at m ahs (Z.of_nat ((d*B+b)*H+j)) (flat_store_bytes cfg (rk_hs (Datatypes.S g) d b j)) /\ rs_valid (rk_hs (Datatypes.S g) d b j) /\
       word_at m aout (Z.of_nat (rn_out_index dims (rn_time dims d g) b d j)) (flat_store_bytes cfg (rk_hs (Datatypes.S g) d b j))) /\
    (forall g' d b j,(g'<g)%nat -> (d<D)%nat -> (b<B)%nat -> (j<H)%nat ->
       word_at m aout (Z.of_nat (rn_out_index dims (rn_time dims d g') b d j)) (flat_store_bytes cfg (rk_hs (Datatypes.S g') d b j)))).
  assert (Final:Inv (Z.of_nat (D*B*H)) m3).
  { refine (rs_unit_loop Inv fuel _ 0 (Z.of_nat (D*B*H)) m2 out m3 ltac:(lia) _ _ Loop);[|intros z m vals m' Range [Hd [Fr [Gh [Cold [New Prev]]]]] Body].
    - split;[intros id;reflexivity|split;[reflexivity|split;[intros;apply Gh2;assumption|split;[intros;apply Cn2;assumption|
        split;[intros;lia|exact Prev2]]]]].
    - remember (Z.to_nat z) as e eqn:Ee;assert (Ez:z=Z.of_nat e) by lia;subst z;clear Ee.
      assert (Le:(e<D*B*H)%nat) by lia.
      destruct (rk_decode3 dims Dims e Le) as [Ld [Lb [Lj Ed]]].
      remember (e/H/B)%nat as d;remember ((e/H) mod B)%nat as b;remember (e mod H)%nat as j;subst e;clear Heqd Heqb Heqj.
      destruct (rk_enter _ _ _ _ _ m vals m' Body ltac:(apply (rk_small dims Dims);lia)) as [loc [Hi [Kl Run]]].
      destruct (rk_env_keep _ _ E Kl) as [C [Hf [_ [_ [Hgx [_ [_ [Hout [Hcn [Hhs [_ Hgh]]]]]]]]]]].
      assert (Hdm:memory_headers_equal m0 m) by exact (memory_headers_equal_trans' _ _ _ Hd2 Hd).
      pose proof (rk_time_lt dims d g Lg) as Lt.
      destruct (rk_cell_facts dims Dims d b j (rn_time dims d g) 0 Ld Lb Lj Lt
        ltac:(destruct (rk_dims dims Dims);lia)) as [_ [_ [_ [_ [F5 [F6 _]]]]]].
      assert (WGh:forall i,(i<NG)%nat -> word_at m agh (Z.of_nat (rk_ghpos dims d b j i))
          (flat_store_bytes cfg ((fun i=>rn_gh dims w bias (rk_hs g) d (i*H+j) b) i)) /\ rs_valid ((fun i=>rn_gh dims w bias (rk_hs g) d (i*H+j) b) i)).
      { intros i Li;split;[apply Gh;try assumption;lia|unfold rn_gh;apply rs_add_valid]. }
      assert (WGx:forall i,(i<NG)%nat -> word_at m agx (Z.of_nat (rn_gx_index dims (rn_time dims d g) b d (i*H+j)))
          (flat_store_bytes cfg (rn_gx dims gx g d b j i)) /\ rs_valid (rn_gx dims gx g d b j i)).
      { intros i Li;destruct (rk_cell_facts dims Dims d b j (rn_time dims d g) i Ld Lb Lj Lt Li) as [_ [_ [_ [F4 _]]]].
        destruct (Wgx _ F4) as [W V];split;[|exact V].
        apply (rk_word_frame m0);[exact W|].
        destruct (rk_input_apart agx ltac:(unfold rk_inputs;rk_in)) as [N1 [N2 [N3 [_ N5]]]].
        rewrite (Fr _ N5 N1 N3 N2);apply Fr2,Inputs;unfold rk_inputs;rk_in. }
      assert (Wc:word_at m acn (Z.of_nat ((d*B+b)*H+j)) (flat_store_bytes cfg (rk_cs g d b j))) by (apply Cold;try assumption;lia).
      pose proof (rk_cell_body cfg context Context ids dims cell Lstm Dims Cellb fuel loc m vals m' d b j g Vgh Vgx Vout Vhs Vcn
        (fun i=>rn_gh dims w bias (rk_hs g) d (i*H+j) b) (rn_gx dims gx g d b j) (rk_cs g d b j) C Hi Ld Lb Lj (Kl _ _ Hg) Lg
        Hgh Hgx Hout Hhs Hcn (rs_view_headers _ _ _ _ _ _ _ Rgh Hdm) (rs_view_headers _ _ _ _ _ _ _ Wgh Hdm)
        (rs_view_headers _ _ _ _ _ _ _ Rgx Hdm) (rs_view_headers _ _ _ _ _ _ _ Wout Hdm) (rs_view_headers _ _ _ _ _ _ _ Whs Hdm)
        (rs_view_headers _ _ _ _ _ _ _ Rcn Hdm) (rs_view_headers _ _ _ _ _ _ _ Wcn Hdm) WGh WGx Wc (proj2 (Cn2 d b j Ld Lb Lj)) Run) as CB.
      destruct CB as [Vh [Vc [m1 [Hd1 [Fr1 [Pres1 Em]]]]]].
      cbv beta zeta in Vh,Vc,Em.
        destruct (rk_next g d b j) as [Nh Nc];rewrite <-Nh in Vh,Em;rewrite <-Nc in Vc,Em;subst m'.
        assert (HdA:memory_headers_equal m0 m1) by exact (memory_headers_equal_trans' _ _ _ Hdm Hd1).
        set (m1o:=store_word m1 aout (Z.of_nat (rn_out_index dims (rn_time dims d g) b d j)) (flat_store_bytes cfg (rk_hs (Datatypes.S g) d b j))) in *.
        assert (HdB:memory_headers_equal m0 m1o) by exact (memory_headers_equal_trans' _ _ _ HdA (store_word_headers _ _ _ _)).
        set (m1h:=store_word m1o ahs (Z.of_nat ((d*B+b)*H+j)) (flat_store_bytes cfg (rk_hs (Datatypes.S g) d b j))) in *.
        assert (HdC:memory_headers_equal m0 m1h) by exact (memory_headers_equal_trans' _ _ _ HdB (store_word_headers _ _ _ _)).
        assert (Keep1:forall X p bytes,X<>agh -> word_at m X p bytes -> word_at m1 X p bytes)
          by (intros X p bytes NX W;apply (rk_word_frame m);[exact W|apply Fr1,NX]).
        split;[|split;[|split;[|split;[|split]]]].
        * exact (memory_headers_equal_trans' _ _ _ Hd (memory_headers_equal_trans' _ _ _ Hd1
            (memory_headers_equal_trans' _ _ _ (store_word_headers _ _ _ _)
              (memory_headers_equal_trans' _ _ _ (store_word_headers _ _ _ _) (store_word_headers _ _ _ _))))).
        * intros a N1 N2 N3 N4;unfold m1h,m1o;rewrite !store_word_other_allocation by assumption;rewrite Fr1 by exact N1;exact (Fr a N1 N2 N3 N4).
        * intros d' b' j' i Ld' Lb' Lj' Li Lz.
          apply rk_transfer3;[|left;exact (not_eq_sym A4)|left;exact (not_eq_sym A9)|left;exact (not_eq_sym A7)].
          apply Pres1;[|apply Gh;try assumption;lia].
          intros i' Li' Eq;apply Nat2Z.inj in Eq;revert Eq.
          apply (rk_ghpos_ne dims);try assumption;lia.
        * intros d' b' j' Ld' Lb' Lj' Lz.
          apply rk_transfer3;[|left;exact (not_eq_sym A1)|left;exact A5|right;lia].
          apply Keep1;[exact A7|apply Cold;try assumption;lia].
        * intros d' b' j' Ld' Lb' Lj' Lz.
          destruct (Nat.eq_dec ((d'*B+b')*H+j') ((d*B+b)*H+j)) as [Eq|Ne].
          -- destruct (rk_cell_inj dims d' b' j' d b j Lb' Lj' Lb Lj Eq) as [-> [-> ->]].
             split;[|split;[exact Vc|split;[|split;[exact Vh|]]]].
             ++ apply word_at_store_same;[exact (rk_present _ _ _ HdC (rk_view_present _ _ _ _ _ _ Rcn))|apply store_bytes_shape|apply store_bytes_shape].
             ++ apply word_at_store_other;[apply store_bytes_shape|left;exact (not_eq_sym A5)|].
                apply word_at_store_same;[exact (rk_present _ _ _ HdB (rk_view_present _ _ _ _ _ _ Rhs))|apply store_bytes_shape|apply store_bytes_shape].
             ++ apply word_at_store_other;[apply store_bytes_shape|left;exact A1|].
                apply word_at_store_other;[apply store_bytes_shape|left;exact A2|].
                apply word_at_store_same;[exact (rk_present _ _ _ HdA (rk_view_present _ _ _ _ _ _ Wout))|apply store_bytes_shape|apply store_bytes_shape].
          -- destruct (New d' b' j' Ld' Lb' Lj' ltac:(lia)) as [Wc2 [Vc' [Wh [Vh' Wo]]]].
             split;[|split;[exact Vc'|split;[|split;[exact Vh'|]]]].
             ++ apply rk_transfer3;[apply Keep1;[exact A7|exact Wc2]|left;exact (not_eq_sym A1)|left;exact A5|right;lia].
             ++ apply rk_transfer3;[apply Keep1;[exact A9|exact Wh]|left;exact (not_eq_sym A2)|right;lia|left;exact (not_eq_sym A5)].
             ++ apply rk_transfer3;[apply Keep1;[exact A4|exact Wo]| |left;exact A2|left;exact A1].
                right;intros Eq;apply Nat2Z.inj in Eq.
                destruct (rk_out_inj dims _ _ _ _ _ _ _ _ Lb' Ld' Lj' Lb Ld Lj Eq) as [_ [-> [-> ->]]];apply Ne;reflexivity.
        * intros g' d' b' j' Lg' Ld' Lb' Lj'.
          apply rk_transfer3;[apply Keep1;[exact A4|exact (Prev g' d' b' j' Lg' Ld' Lb' Lj')]| |left;exact A2|left;exact A1].
          right;intros Eq;apply Nat2Z.inj in Eq.
          destruct (rk_out_inj dims _ _ _ _ _ _ _ _ Lb' Ld' Lj' Lb Ld Lj Eq) as [Et [_ [-> _]]].
          apply (rk_time_inj dims d) in Et;lia. }
  destruct Final as [Hd [Fr [_ [_ [New Prev]]]]].
  split;[exact (memory_headers_equal_trans' _ _ _ Hd2 Hd)|split;[|split]].
  - intros a Out;destruct (rk_written_in a Out) as [N1 [N2 [N3 [N4 N5]]]];rewrite (Fr a N5 N1 N3 N2);exact (Fr2 a Out).
  - intros d b j Ld Lb Lj;destruct (rk_cell_facts dims Dims d b j 0 0 Ld Lb Lj ltac:(destruct (rk_dims dims Dims) as [_ [_ [_ [_ [T0 _]]]]];lia)
      ltac:(destruct (rk_dims dims Dims);lia)) as [_ [_ [_ [_ [_ [F6 _]]]]]].
    destruct (New d b j Ld Lb Lj ltac:(lia)) as [Wc [Vc [Wh [Vh _]]]];unfold rn_state_index;tauto.
  - intros g' d b j Lg' Ld Lb Lj;destruct (Nat.eq_dec g' g) as [->|Ne];[|apply Prev;try assumption;lia].
    destruct (rk_cell_facts dims Dims d b j 0 0 Ld Lb Lj ltac:(destruct (rk_dims dims Dims) as [_ [_ [_ [_ [T0 _]]]]];lia)
      ltac:(destruct (rk_dims dims Dims);lia)) as [_ [_ [_ [_ [_ [F6 _]]]]]].
    exact (proj2 (proj2 (proj2 (proj2 (New d b j Ld Lb Lj ltac:(lia)))))).
Qed.

Lemma rk_step : forall fuel env m vals m' g,rk_env env -> env (ri_g ids)=rk_index g -> (g<T)%nat -> rk_inv g m ->
  eval_region_in_context fuel Index64 cfg context YieldExit [] (rt_step_body ids cell) env m=Returned (vals,m') ->
  rk_inv (Datatypes.S g) m'.
Proof.
  intros fuel env m vals m' g E Hg Lg Inv Run.
  pose proof (rk_caps dims) as [C1 [C2 [C3 [C4 [C5 C6]]]]].
  destruct rk_apart as [A1 [A2 [A3 [A4 [A5 [A6 [A7 [A8 [A9 A10]]]]]]]]].
  pose proof E as [C _].
  assert (Hz:env (ri_zero ids)=Some (ScalarBinding (Bits Index 0))) by exact (rk_c _ (ri_zero ids) 0%nat C ltac:(rk_in)).
  assert (Ho:env (ri_one ids)=Some (ScalarBinding (Bits Index 1))) by exact (rk_c _ (ri_one ids) 1%nat C ltac:(rk_in)).
  unfold rt_step_body,rt_unit_for in Run.
  rs_head Run.
  destruct (rs_for_unit cfg context Context _ _ _ _ _ _ _ _ _ _ _ 0 (Z.of_nat (D*S*N*B)) I Hz
    (rk_c _ (ri_parts ids) (D*S*N*B)%nat C ltac:(rk_in)) Ho ltac:(change (scalar_half Index64 Index) with (2^63);lia)
    ltac:(pose proof (rk_small dims Dims _ C1);change (scalar_half Index64 Index) with (2^63);lia)) as [-> [o1 L1]];clear I.
  destruct (rk_partials_loop _ _ _ _ _ g E Inv L1) as [Hd1 [Fr1 Ws1]].
  rs_head Run.
  destruct (rs_for_unit cfg context Context _ _ _ _ _ _ _ _ _ _ _ 0 (Z.of_nat (D*N*B)) I Hz
    (rk_c _ (ri_reds ids) (D*N*B)%nat C ltac:(rk_in)) Ho ltac:(change (scalar_half Index64 Index) with (2^63);lia)
    ltac:(pose proof (rk_small dims Dims _ C6);change (scalar_half Index64 Index) with (2^63);lia)) as [-> [o2 L2]];clear I.
  destruct Inv as [Hd [Fr [Hst Hout]]].
  set (xws:=rk_partial_word dims w (rk_flat dims (rk_hs g))) in *.
  destruct (rk_reduce_loop _ _ _ _ _ xws E (memory_headers_equal_trans' _ _ _ Hd Hd1)
    ltac:(destruct (rk_input_apart abias ltac:(unfold rk_inputs;rk_in)) as [_ [_ [_ [N4 _]]]];rewrite (Fr1 _ N4);
      apply Fr,Inputs;unfold rk_inputs;rk_in)
    ltac:(intros e Le;split;[exact (Ws1 e Le)|unfold xws,rk_partial_word;cbv zeta;unfold rn_partial;
      apply rk_fold_valid;[intros;apply rs_fma_valid|exact rs_zero_valid]]) L2) as [Hd2 [Fr2 Gh2]].
  rs_head Run.
  destruct (rs_for_unit cfg context Context _ _ _ _ _ _ _ _ _ _ _ 0 (Z.of_nat (D*B*H)) I Hz
    (rk_c _ (ri_cells ids) (D*B*H)%nat C ltac:(rk_in)) Ho ltac:(change (scalar_half Index64 Index) with (2^63);lia)
    ltac:(pose proof (rk_small dims Dims _ C3);change (scalar_half Index64 Index) with (2^63);lia)) as [-> [o3 L3]];clear I.
  rewrite (rs_yield_unit _ _ _ _ _ _ _ Context Run).
  refine (rk_cell_loop _ _ _ o3 _ g E Hg Lg (memory_headers_equal_trans' _ _ _ (memory_headers_equal_trans' _ _ _ Hd Hd1) Hd2) _ _ _ _ L3).
  - intros a Out;destruct (rk_written_in a Out) as [N1 [N2 [N3 [N4 N5]]]];rewrite (Fr2 _ N5),(Fr1 _ N4);exact (Fr a Out).
  - intros d b j i Ld Lb Lj Li;rewrite <-(rk_gh_word dims Dims w bias (rk_hs g) d b j i Ld Lb Lj Li).
    apply Gh2,(rk_ghpos_lt dims Dims d b j i Ld Lb Lj Li).
  - intros d b j Ld Lb Lj;destruct (Hst d b j Ld Lb Lj) as [_ [_ [W V]]];split;[|exact V].
    apply (rk_word_frame m);[exact W|rewrite (Fr2 _ A7);exact (Fr1 _ A6)].
  - intros g' d b j Lg' Ld Lb Lj;apply (rk_word_frame m);[exact (Hout g' d b j Lg' Ld Lb Lj)|rewrite (Fr2 _ A4);exact (Fr1 _ A3)].
Qed.

Theorem rk_main : forall env fuel expected types kernel vals final (G:nat),
  rnn_source_checkb ids dims cell kernel=true ->
  env (ri_w ids)=Some (FloatingMemrefBinding Binary32 Vw) -> env (ri_bias ids)=Some (FloatingMemrefBinding Binary32 Vbias) ->
  env (ri_gx ids)=Some (FloatingMemrefBinding Binary32 Vgx) -> env (ri_h0 ids)=Some (FloatingMemrefBinding Binary32 Vh0) ->
  env (ri_c0 ids)=Some (FloatingMemrefBinding Binary32 Vc0) -> env (ri_out ids)=Some (FloatingMemrefBinding Binary32 Vout) ->
  env (ri_cn ids)=Some (FloatingMemrefBinding Binary32 Vcn) -> env (ri_hs ids)=Some (FloatingMemrefBinding Binary32 Vhs) ->
  env (ri_ws ids)=Some (FloatingMemrefBinding Binary32 Vws) -> env (ri_gh ids)=Some (FloatingMemrefBinding Binary32 Vgh) ->
  env (ri_count ids)=Some (ScalarBinding (Bits Index (Z.of_nat G))) -> (G<=T)%nat ->
  eval_region_in_context fuel Index64 cfg context expected types kernel env m0=Returned (vals,final) ->
  rk_inv G final.
Proof.
  intros env fuel expected types kernel vals final G Check Hw Hbias Hgx Hh0 Hc0 Hout Hcn Hhs Hws Hgh Hcount LG Run.
  pose proof (rk_caps dims) as [C1 [C2 [C3 [C4 [C5 C6]]]]].
  destruct rk_apart as [A1 [A2 [A3 [A4 [A5 [A6 [A7 [A8 [A9 A10]]]]]]]]].
  destruct (rk_cell_check ids dims cell Lstm Cellb) as [Lg _].
  apply rs_erase_run in Run.
  unfold rnn_source_checkb in Check;apply Bool.andb_true_iff in Check as [Check _];apply Bool.andb_true_iff in Check as [Eq _].
  apply structured_region_equalb_spec in Eq;rewrite Eq in Run;clear Eq.
  unfold rt_kernel,rt_root in Run;rewrite rs_prepend_app in Run.
  destruct (rk_root_constants cfg context (rt_constants ids dims) _ _ _ _ env m0 _ Context
    (fun x v M=>rk_constants_small dims Dims ids x v Lg M) Run) as [f1 [e1 [Run1 [K1 Consts1]]]];clear Run.
  cbn [rs_prepend] in Run1.
  destruct (subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ Run1) as [f2 [e2 [mz [_ [I Run]]]]];clear Run1.
  destruct (tc_floating_instruction _ _ _ _ _ _ _ _ _ _ _ Context I) as [vs [v [L [V [B ->]]]]];clear I.
  cbn [lookup_bindings] in L;injection L as <-.
  cbn [eval_floating_in] in V;rewrite eval_floating_constant_bits in V by (apply rs_valid_raw,rs_zero_valid);injection V as <-.
  pose proof (tc_keeps_trans _ _ _ K1 (tc_keeps_fresh _ _ _ _ B)) as K12.
  assert (E2:rk_env e2).
  { pose proof K12 as K.
    split;[intros x u M;apply (tc_keeps_fresh _ _ _ _ B),Consts1,M|split;[exact (tc_fresh _ _ _ _ B)|]].
    repeat split;apply K;assumption. }
  clear B.
  pose proof E2 as [C _].
  assert (Hz:e2 (ri_zero ids)=Some (ScalarBinding (Bits Index 0))) by exact (rk_c _ (ri_zero ids) 0%nat C ltac:(rk_in)).
  assert (Ho:e2 (ri_one ids)=Some (ScalarBinding (Bits Index 1))) by exact (rk_c _ (ri_one ids) 1%nat C ltac:(rk_in)).
  (* prologue *)
  rs_head Run;unfold rt_unit_for in I.
  destruct (rs_for_unit cfg context Context _ _ _ _ _ _ _ _ _ _ _ 0 (Z.of_nat (D*B*H)) I Hz
    (rk_c _ (ri_cells ids) (D*B*H)%nat C ltac:(rk_in)) Ho ltac:(change (scalar_half Index64 Index) with (2^63);lia)
    ltac:(pose proof (rk_small dims Dims _ C3);change (scalar_half Index64 Index) with (2^63);lia)) as [-> [op Lp]];clear I.
  match type of Lp with _=Returned (_,?mm)=>rename mm into mp end.
  match type of Lp with run_runtime_for _ _ _ ?bd _ _ _ _ _=_=>
    assert (StepP:forall (i:nat) mc vals' mc',(i<D*B*H)%nat -> memory_headers_equal m0 mc -> (forall a,a<>ahs -> a<>acn -> mc a=m0 a) ->
      bd (Z.of_nat i) [] mc=Returned (vals',mc') ->
      mc'=store_word (store_word mc ahs (Z.of_nat i) (flat_store_bytes cfg (h0w i))) acn (Z.of_nat i) (flat_store_bytes cfg (c0w i))) end.
  { intros i mc vals' mc' Li Hdc Frc Body.
    destruct (rk_enter _ _ _ _ i mc vals' mc' Body ltac:(apply (rk_small dims Dims);lia)) as [loc [Hi [Kl Runp]]].
    destruct (rk_env_keep _ _ E2 Kl) as [_ [_ [_ [_ [_ [Hh0' [Hc0' [_ [Hcn' [Hhs' _]]]]]]]]]].
    destruct (rk_input_apart ah0 ltac:(unfold rk_inputs;rk_in)) as [_ [P2 [P3 _]]].
    destruct (rk_input_apart ac0 ltac:(unfold rk_inputs;rk_in)) as [_ [Q2 [Q3 _]]].
    apply (rk_prologue_body cfg context Context ids dims cell Lstm _ loc mc vals' mc' i Vh0 Vc0 Vhs Vcn h0w c0w Hi Li Hh0' Hc0' Hhs' Hcn'
      (rs_view_headers _ _ _ _ _ _ _ Rh0 Hdc) (rs_view_headers _ _ _ _ _ _ _ Rc0 Hdc)
      (rs_view_headers _ _ _ _ _ _ _ Whs Hdc) (rs_view_headers _ _ _ _ _ _ _ Wcn Hdc) (not_eq_sym Q3)
      (rk_words_frame cfg m0 mc Vh0 _ _ Wh0 (Frc _ P3 P2)) (rk_words_frame cfg m0 mc Vc0 _ _ Wc0 (Frc _ Q3 Q2)) Runp). }
  destruct (rk_fill2 cfg ahs acn h0w c0w _ _ (D*B*H) m0 op _ (rk_view_present _ _ _ _ _ _ Whs) (rk_view_present _ _ _ _ _ _ Wcn)
    (not_eq_sym A5) StepP Lp) as [HdP [FrP WP]].
  assert (Inv0:rk_inv 0 mp).
  { split;[exact HdP|split;[intros a Out;destruct (rk_written_in a Out) as [_ [N2 [N3 _]]];exact (FrP a N3 N2)|split;[|intros;lia]]].
    intros d b j Ld Lb Lj.
    destruct (rk_cell_facts dims Dims d b j 0 0 Ld Lb Lj ltac:(destruct (rk_dims dims Dims) as [_ [_ [_ [_ [T0 _]]]]];lia)
      ltac:(destruct (rk_dims dims Dims);lia)) as [_ [_ [_ [_ [_ [F6 _]]]]]].
    destruct (WP _ F6) as [W1 W2].
    split;[exact W1|split;[exact (proj2 (Wh0 _ F6))|split;[exact W2|exact (proj2 (Wc0 _ F6))]]]. }
  (* the step loop *)
  rs_head Run;unfold rt_unit_for in I.
  assert (ST:Z.of_nat T<2^62).
  { destruct (rk_dims dims Dims) as [G0 [H0 [B0 [S0 [T0 [D0 _]]]]]].
    assert (N0:(0<N)%nat) by (unfold rn_rows;apply Nat.mul_pos;lia).
    assert (TT:(T*1*1*1<=T*B*D*N)%nat) by (repeat apply Nat.mul_le_mono;lia).
    apply (rk_small dims Dims);lia. }
  destruct (rs_for_unit cfg context Context _ _ _ _ _ _ _ _ _ _ _ 0 (Z.of_nat G) I Hz (K12 _ _ Hcount) Ho
    ltac:(change (scalar_half Index64 Index) with (2^63);lia) ltac:(change (scalar_half Index64 Index) with (2^63);lia))
    as [-> [og Lgp]];clear I.
  pose proof (rk_end _ _ _ _ _ _ _ _ _ _ Context Run) as ->.
  match type of Lgp with run_runtime_for ?fu _ _ ?bd _ _ _ _ _=Returned (_,?mm)=>
    pose proof (rs_unit_loop (fun z m=>rk_inv (Z.to_nat z) m) fu bd 0 (Z.of_nat G) mp og mm ltac:(lia) Inv0) as Loop end.
  cbv beta in Loop;rewrite Nat2Z.id in Loop;apply Loop;[|exact Lgp].
  intros z mi vals' mi' Range Inv Body.
  replace z with (Z.of_nat (Z.to_nat z)) in Body by lia.
  destruct (rk_enter _ _ _ _ (Z.to_nat z) mi vals' mi' Body ltac:(lia)) as [loc [Hi [Kl Rung]]].
  replace (Z.to_nat (z+1)) with (Datatypes.S (Z.to_nat z)) by lia.
  exact (rk_step _ _ _ _ _ _ (rk_env_keep _ _ E2 Kl) Hi ltac:(lia) Inv Rung).
Qed.
End Main.

(** ** The M10 theorem (LSTM)

    A kernel accepted by [rnn_source_checkb] with an LSTM cell, run serially
    ([eval_region_in_context]) from an environment binding the ten views of
    the certificate and the step count [G <= T], over a memory where the
    caller views are ready and hold the caller words (each a valid FP32 word),
    ends in a memory holding the [Ok G] words of RnnStep.v: [out] at time
    [rn_time dir g] holds h_{g+1} for [g < G], [cn] holds c_G; every allocation
    other than [out], [cn] and the scratch [hs], [ws], [gh] is unchanged. *)
Theorem rnn_source_run : forall cfg context ids dims cell kernel env m0 fuel expected types vals final (G:nat)
  (Vw Vbias Vgx Vh0 Vc0 Vout Vcn Vhs Vws Vgh:memref_descriptor) (w bias gx h0w c0w:nat->Z),
  check_execution_context Index64 context=Returned tt ->
  rnn_source_checkb ids dims cell kernel=true -> rt_lstm cell=true ->
  env (ri_w ids)=Some (FloatingMemrefBinding Binary32 Vw) -> env (ri_bias ids)=Some (FloatingMemrefBinding Binary32 Vbias) ->
  env (ri_gx ids)=Some (FloatingMemrefBinding Binary32 Vgx) -> env (ri_h0 ids)=Some (FloatingMemrefBinding Binary32 Vh0) ->
  env (ri_c0 ids)=Some (FloatingMemrefBinding Binary32 Vc0) -> env (ri_out ids)=Some (FloatingMemrefBinding Binary32 Vout) ->
  env (ri_cn ids)=Some (FloatingMemrefBinding Binary32 Vcn) -> env (ri_hs ids)=Some (FloatingMemrefBinding Binary32 Vhs) ->
  env (ri_ws ids)=Some (FloatingMemrefBinding Binary32 Vws) -> env (ri_gh ids)=Some (FloatingMemrefBinding Binary32 Vgh) ->
  env (ri_count ids)=Some (ScalarBinding (Bits Index (Z.of_nat G))) -> (G<=rn_steps dims)%nat ->
  NoDup [view_allocation Vout;view_allocation Vcn;view_allocation Vhs;view_allocation Vws;view_allocation Vgh] ->
  (forall a,In a [view_allocation Vw;view_allocation Vbias;view_allocation Vgx;view_allocation Vh0;view_allocation Vc0] ->
    ~In a [view_allocation Vout;view_allocation Vcn;view_allocation Vhs;view_allocation Vws;view_allocation Vgh]) ->
  let H:=rn_hidden dims in let B:=rn_batch dims in let S:=rn_slices dims in let N:=rn_rows dims in let D:=rn_dirs dims in
  let T:=rn_steps dims in
  rs_view cfg context ReadAccess m0 Vw (Z.of_nat (D*N*H)) -> rs_view cfg context ReadAccess m0 Vbias (Z.of_nat (D*N)) ->
  rs_view cfg context ReadAccess m0 Vgx (Z.of_nat (T*B*D*N)) -> rs_view cfg context ReadAccess m0 Vh0 (Z.of_nat (D*B*H)) ->
  rs_view cfg context ReadAccess m0 Vc0 (Z.of_nat (D*B*H)) -> rs_view cfg context ReadAccess m0 Vhs (Z.of_nat (D*B*H)) ->
  rs_view cfg context ReadAccess m0 Vcn (Z.of_nat (D*B*H)) -> rs_view cfg context ReadAccess m0 Vws (Z.of_nat (D*S*N*B)) ->
  rs_view cfg context ReadAccess m0 Vgh (Z.of_nat (D*N*B)) ->
  rs_view cfg context WriteAccess m0 Vhs (Z.of_nat (D*B*H)) -> rs_view cfg context WriteAccess m0 Vcn (Z.of_nat (D*B*H)) ->
  rs_view cfg context WriteAccess m0 Vws (Z.of_nat (D*S*N*B)) -> rs_view cfg context WriteAccess m0 Vgh (Z.of_nat (D*N*B)) ->
  rs_view cfg context WriteAccess m0 Vout (Z.of_nat (T*B*D*H)) ->
  rk_words cfg m0 Vw (D*N*H) w -> rk_words cfg m0 Vbias (D*N) bias -> rk_words cfg m0 Vgx (T*B*D*N) gx ->
  rk_words cfg m0 Vh0 (D*B*H) h0w -> rk_words cfg m0 Vc0 (D*B*H) c0w ->
  eval_region_in_context fuel Index64 cfg context expected types kernel env m0=Returned (vals,final) ->
  (forall g d b j,(g<G)%nat -> (d<D)%nat -> (b<B)%nat -> (j<H)%nat ->
    word_at final (view_allocation Vout) (Z.of_nat (rn_out_index dims (rn_time dims d g) b d j))
      (flat_store_bytes cfg (fst (rn_run (config_hardware cfg) dims cell w bias gx (Datatypes.S g) (rn_initial dims h0w) (rn_initial dims c0w)) d b j))) /\
  (forall d b j,(d<D)%nat -> (b<B)%nat -> (j<H)%nat ->
    word_at final (view_allocation Vcn) (Z.of_nat (rn_state_index dims d b j))
      (flat_store_bytes cfg (snd (rn_run (config_hardware cfg) dims cell w bias gx G (rn_initial dims h0w) (rn_initial dims c0w)) d b j))) /\
  (forall a,~In a [view_allocation Vout;view_allocation Vcn;view_allocation Vhs;view_allocation Vws;view_allocation Vgh] -> final a=m0 a).
Proof.
  intros cfg context ids dims cell kernel env m0 fuel expected types vals final G Vw Vbias Vgx Vh0 Vc0 Vout Vcn Vhs Vws Vgh w bias gx h0w c0w
    Context Check Lstm Hw Hbias Hgx Hh0 Hc0 Hout Hcn Hhs Hws Hgh Hcount LG Distinct Inputs H B S N D T
    Rw Rbias Rgx Rh0 Rc0 Rhs Rcn Rws Rgh Whs Wcn Wws Wgh Wout Ww Wbias Wgx Wh0 Wc0 Run.
  pose proof Check as Ok;unfold rnn_source_checkb in Ok;apply Bool.andb_true_iff in Ok as [Ok Cellb];
    apply Bool.andb_true_iff in Ok as [_ Dims].
  destruct (rk_main cfg context Context ids dims cell Lstm Dims Cellb Vw Vbias Vgx Vh0 Vc0 Vout Vcn Vhs Vws Vgh w bias gx h0w c0w m0
    Distinct Inputs Rw Rbias Rgx Rh0 Rc0 Rhs Rcn Rws Rgh Whs Wcn Wws Wgh Wout Ww Wbias Wgx Wh0 Wc0
    env fuel expected types kernel vals final G Check Hw Hbias Hgx Hh0 Hc0 Hout Hcn Hhs Hws Hgh Hcount LG Run) as [_ [Fr [Hst Hout']]].
  split;[|split;[|exact Fr]].
  - intros g d b j Lg Ld Lb Lj;exact (Hout' g d b j Lg Ld Lb Lj).
  - intros d b j Ld Lb Lj;exact (proj1 (proj2 (proj2 (Hst d b j Ld Lb Lj)))).
Qed.
