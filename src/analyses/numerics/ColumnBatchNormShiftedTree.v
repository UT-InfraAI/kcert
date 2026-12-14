(** An exact FP32 roundoff bound for the native worker and tile joins.
    Bound by tree depth to retain a useful estimate for a tall reduction. *)
From Stdlib Require Import Lists.List Sorting.Permutation Reals.Reals ZArith.ZArith Arith.PeanoNat Lia Lra Psatz.
From Kcert.Spec.numerics Require Import FloatingExpInput FloatingApproxRounding PolicyOperations PolicySums PolicyChains PolicyBracket.
Import ListNotations.
Local Open Scope R_scope.

Inductive cbh_tree :=
| CbhZero
| CbhWord (word:Z)
| CbhJoin (left right:cbh_tree).

Fixpoint cbh_depth tree :=
  match tree with
  | CbhZero | CbhWord _=>O
  | CbhJoin x y=>S (Nat.max (cbh_depth x) (cbh_depth y))
  end.
Fixpoint cbh_eval tree :=
  match tree with
  | CbhZero=>0%Z
  | CbhWord word=>word
  | CbhJoin x y=>policy_add (cbh_eval x) (cbh_eval y)
  end.
Fixpoint cbh_ideal tree :=
  match tree with
  | CbhZero=>0
  | CbhWord word=>fp32_word_real word
  | CbhJoin x y=>cbh_ideal x+cbh_ideal y
  end.
Fixpoint cbh_norm tree :=
  match tree with
  | CbhZero=>0
  | CbhWord word=>Rabs (fp32_word_real word)
  | CbhJoin x y=>cbh_norm x+cbh_norm y
  end.
Fixpoint cbh_finite tree : Prop :=
  match tree with
  | CbhZero=>True
  | CbhWord word=>policy_finite word
  | CbhJoin x y=>cbh_finite x /\ cbh_finite y
  end.

Lemma cbh_abs_ideal : forall tree, Rabs (cbh_ideal tree)<=cbh_norm tree.
Proof.
  induction tree;cbn;[rewrite Rabs_R0;lra|lra|].
  pose proof (Rabs_triang (cbh_ideal tree1) (cbh_ideal tree2)). lra.
Qed.

Lemma cbh_norm_nonnegative : forall tree, 0<=cbh_norm tree.
Proof. intros. pose proof (cbh_abs_ideal tree). pose proof (Rabs_pos (cbh_ideal tree)). lra. Qed.

Theorem cbh_tree_roundoff : forall tree,
  cbh_finite tree ->
  (1+fp32_u)^cbh_depth tree*cbh_norm tree<=policy_overflow ->
  policy_finite (cbh_eval tree) /\
  Rabs (fp32_word_real (cbh_eval tree)-cbh_ideal tree)<=
    ((1+fp32_u)^cbh_depth tree-1)*cbh_norm tree.
Proof.
  induction tree as [|word|a A b B];intros Domain Room.
  - cbn [cbh_eval cbh_depth cbh_norm cbh_ideal pow]. destruct policy_zero_finite as [Zero Value].
    rewrite Value,Rminus_diag,Rabs_R0. split;[exact Zero|lra].
  - cbn in *. rewrite Rminus_diag,Rabs_R0. split;[exact Domain|ring_simplify;lra].
  - cbn [cbh_depth cbh_norm cbh_eval cbh_finite cbh_ideal] in *.
    destruct Domain as [FA FB].
    set (l:=cbh_depth a) in *. set (r:=cbh_depth b) in *.
    set (P:=(1+fp32_u)^Nat.max l r) in *.
    set (na:=cbh_norm a) in *. set (nb:=cbh_norm b) in *.
    pose proof policy_u_range as U.
    assert (P1:1<=P) by (unfold P;apply policy_pow_ge_one;lra).
    assert (LA:(1+fp32_u)^l<=P) by (apply policy_pow_monotone;[lra|apply Nat.le_max_l]).
    assert (LB:(1+fp32_u)^r<=P) by (apply policy_pow_monotone;[lra|apply Nat.le_max_r]).
    assert (A0:0<=na) by apply cbh_norm_nonnegative.
    assert (B0:0<=nb) by apply cbh_norm_nonnegative.
    assert (AB:P*(na+nb)<=policy_overflow).
    { change ((1+fp32_u)*P*(na+nb)<=policy_overflow) in Room.
      assert (0<=P*(na+nb)) by nra. nra. }
    destruct (A FA ltac:(nra)) as [Ea DA].
    destruct (B FB ltac:(nra)) as [Eb DB].
    set (va:=fp32_word_real (cbh_eval a)) in *.
    set (vb:=fp32_word_real (cbh_eval b)) in *.
    set (ia:=cbh_ideal a) in *. set (ib:=cbh_ideal b) in *.
    assert (Prior:Rabs (va+vb-(ia+ib))<=(P-1)*(na+nb)).
    { replace (va+vb-(ia+ib)) with ((va-ia)+(vb-ib)) by ring.
      pose proof (Rabs_triang (va-ia) (vb-ib)). nra. }
    assert (AddInput:Rabs (va+vb)<=P*(na+nb)).
    { replace (va+vb) with ((va+vb-(ia+ib))+(ia+ib)) at 1 by ring.
      pose proof (Rabs_triang (va+vb-(ia+ib)) (ia+ib)).
      pose proof (Rabs_triang ia ib).
      pose proof (cbh_abs_ideal a) as LastA. pose proof (cbh_abs_ideal b) as LastB.
      change (Rabs ia<=na) in LastA. change (Rabs ib<=nb) in LastB. nra. }
    assert (LocalRoom:Rabs (va+vb)<=policy_overflow) by lra.
    destruct (policy_add_relative (cbh_eval a) (cbh_eval b) Ea Eb LocalRoom) as [Finite [_ Step]].
    split;[exact Finite|].
    set (out:=fp32_word_real (policy_add (cbh_eval a) (cbh_eval b))) in *.
    fold va vb in Step.
    change (Rabs (out-(ia+ib))<=((1+fp32_u)*P-1)*(na+nb)).
    replace (out-(ia+ib)) with ((out-(va+vb))+(va+vb-(ia+ib))) by ring.
    pose proof (Rabs_triang (out-(va+vb)) (va+vb-(ia+ib))).
    pose proof (Rmult_le_compat_l fp32_u _ _ ltac:(lra) AddInput).
    nra.
Qed.

Definition cbh_serial (leaves:list cbh_tree) := fold_left CbhJoin leaves CbhZero.
Definition cbh_four (word:nat->cbh_tree) :=
  CbhJoin (CbhJoin (word 0%nat) (word 1%nat)) (CbhJoin (word 2%nat) (word 3%nat)).
Definition cbh_tile (sample:nat->Z) leaves workers tile worker :=
  cbh_serial (map (fun i=>CbhWord (sample (tile*leaves*workers+i*workers+worker)%nat)) (seq 0 leaves)).
Definition cbh_tile_tree sample rows workers tile :=
  cbh_four (cbh_tile sample rows workers tile).
Definition cbh_finish_group (tile:nat->cbh_tree) leaves workers worker :=
  cbh_serial (map (fun i=>tile (i*workers+worker)%nat) (seq 0 leaves)).
Definition cbh_finish_tree (tile:nat->cbh_tree) leaves worker_count :=
  let worker:=cbh_finish_group tile leaves worker_count in
  fold_left CbhJoin (map worker (seq 1 (worker_count-1))) (worker 0%nat).
Definition cbh_batch_tree_for leaf_steps sample :=
  cbh_finish_tree (cbh_tile_tree sample leaf_steps 4) 8 8.
Definition cbh_batch_tree sample := cbh_batch_tree_for 64 sample.

Lemma cbh_fold_depth : forall leaves seed bound,
  (forall t,In t leaves -> (cbh_depth t<=bound)%nat) ->
  (cbh_depth seed<=bound)%nat ->
  (cbh_depth (fold_left CbhJoin leaves seed)<=bound+length leaves)%nat.
Proof.
  induction leaves as [|leaf remaining IH];intros seed bound Leaves Start;cbn [fold_left length];[lia|].
  assert (L:(cbh_depth leaf<=bound)%nat) by (apply Leaves;simpl;auto).
  assert (Combined:(cbh_depth (CbhJoin seed leaf)<=S bound)%nat) by (simpl;lia).
  specialize (IH (CbhJoin seed leaf) (S bound)
    ltac:(intros t Inside;assert (In t (leaf::remaining)) by (simpl;auto);specialize (Leaves t H);lia) Combined).
  lia.
Qed.

Theorem cbh_batch_tree_depth_for : forall leaf_steps sample,
  (cbh_depth (cbh_batch_tree_for leaf_steps sample)<=leaf_steps+17)%nat.
Proof.
  intros leaf_steps sample.
  assert (Tile:forall chunk,(cbh_depth (cbh_tile_tree sample leaf_steps 4 chunk)<=leaf_steps+2)%nat).
  { intros chunk. unfold cbh_tile_tree,cbh_four.
    assert (Worker:forall worker,(cbh_depth (cbh_tile sample leaf_steps 4 chunk worker)<=leaf_steps)%nat).
    { intros worker. unfold cbh_tile,cbh_serial.
      set (terms:=map (fun i=>CbhWord (sample (chunk*leaf_steps*4+i*4+worker)%nat)) (seq 0 leaf_steps)).
      assert (Length:length terms=leaf_steps) by (unfold terms;now rewrite length_map,length_seq).
      rewrite <-Length. change (cbh_depth (fold_left CbhJoin terms CbhZero)<=0+length terms)%nat.
      apply cbh_fold_depth;[intros t Member;unfold terms in Member;apply in_map_iff in Member as [? [<- _]];reflexivity|reflexivity]. }
    change (S (Nat.max
      (S (Nat.max (cbh_depth (cbh_tile sample leaf_steps 4 chunk 0)) (cbh_depth (cbh_tile sample leaf_steps 4 chunk 1))))
      (S (Nat.max (cbh_depth (cbh_tile sample leaf_steps 4 chunk 2)) (cbh_depth (cbh_tile sample leaf_steps 4 chunk 3)))))<=leaf_steps+2)%nat.
    generalize (Worker 0%nat) (Worker 1%nat) (Worker 2%nat) (Worker 3%nat). lia. }
  unfold cbh_batch_tree_for,cbh_finish_tree.
  assert (Worker:forall worker,(cbh_depth (cbh_finish_group (cbh_tile_tree sample leaf_steps 4) 8 8 worker)<=leaf_steps+10)%nat).
  { intros worker. unfold cbh_finish_group,cbh_serial.
    replace (leaf_steps+10)%nat with
      (leaf_steps+2+length (map (fun i=>cbh_tile_tree sample leaf_steps 4 (i*8+worker)%nat) (seq 0 8)))%nat
      by (rewrite length_map,length_seq;lia).
    apply cbh_fold_depth;[intros t Member;apply in_map_iff in Member as [? [<- _]];apply Tile|cbn;lia]. }
  replace (leaf_steps+17)%nat with (leaf_steps+10+length (map (cbh_finish_group (cbh_tile_tree sample leaf_steps 4) 8 8) (seq 1 7)))%nat
    by (rewrite length_map,length_seq;lia).
  apply cbh_fold_depth;[intros t Member;apply in_map_iff in Member as [? [<- _]];apply Worker|apply Worker].
Qed.

Theorem cbh_batch_tree_depth : forall sample, (cbh_depth (cbh_batch_tree sample)<=81)%nat.
Proof. intros sample; exact (cbh_batch_tree_depth_for 64 sample). Qed.

Fixpoint cbh_terms tree : list Z :=
  match tree with
  | CbhZero=>[]
  | CbhWord word=>[word]
  | CbhJoin x y=>cbh_terms x++cbh_terms y
  end.

Lemma cbh_fold_terms : forall trees seed,
  cbh_terms (fold_left CbhJoin trees seed)=cbh_terms seed++flat_map cbh_terms trees.
Proof.
  induction trees as [|tree rest IH];intros seed;[simpl;now rewrite app_nil_r|].
  cbn [fold_left flat_map]. rewrite IH. cbn [cbh_terms]. now rewrite app_assoc.
Qed.

Lemma cbh_flat_map_words : forall (indices:list nat) sample,
  flat_map cbh_terms (map (fun index=>CbhWord (sample index)) indices)=map sample indices.
Proof. induction indices;intros sample;simpl;[reflexivity|now rewrite IHindices]. Qed.

Lemma cbh_strided_index_permutation : forall steps workers,
  Permutation
    (flat_map (fun worker=>map (fun step=>(step*workers+worker)%nat) (seq 0 steps)) (seq 0 workers))
    (seq 0 (steps*workers)).
Proof.
  intros steps workers. symmetry. apply NoDup_Permutation_bis.
  - apply seq_NoDup.
  - assert (Length: forall indices,
       length (flat_map (fun worker=>map (fun step=>(step*workers+worker)%nat) (seq 0 steps)) indices)=
       (length indices*steps)%nat).
    { induction indices;cbn [length flat_map Nat.mul];[reflexivity|].
      rewrite length_app,length_map,length_seq,IHindices. lia. }
    rewrite Length,!length_seq. lia.
  - intros row Row. apply in_seq in Row.
    assert (Positive:(0<workers)%nat) by nia.
    apply in_flat_map. exists (row mod workers)%nat.
    split;[apply in_seq;pose proof (Nat.mod_upper_bound row workers ltac:(lia));lia|].
    apply in_map_iff. exists (row/workers)%nat.
    split.
    + rewrite Nat.mul_comm. symmetry. apply Nat.div_mod_eq.
    + apply in_seq. split;[lia|]. apply Nat.Div0.div_lt_upper_bound. nia.
Qed.

Lemma cbh_tile_terms_for : forall leaf_steps sample tile,
  cbh_terms (cbh_tile_tree sample leaf_steps 4 tile)=
  map (fun row=>sample (tile*leaf_steps*4+row)%nat)
      (flat_map (fun worker=>map (fun step=>(step*4+worker)%nat) (seq 0 leaf_steps)) (seq 0 4)).
Proof.
  intros leaf_steps sample tile. unfold cbh_tile_tree,cbh_four.
  cbn [cbh_terms]. unfold cbh_tile,cbh_serial. rewrite !cbh_fold_terms.
  cbn [cbh_terms app]. rewrite !cbh_flat_map_words.
  replace (seq 0 4) with [0%nat;1%nat;2%nat;3%nat] by reflexivity.
  cbn [flat_map]. rewrite !map_app,!map_map,!app_nil_r,!app_assoc.
  assert (At:forall worker,
    map (fun row=>sample (tile*leaf_steps*4+row*4+worker)%nat) (seq 0 leaf_steps)=
    map (fun row=>sample (tile*leaf_steps*4+(row*4+worker))%nat) (seq 0 leaf_steps)).
  { intros worker. apply map_ext. intros row. f_equal. lia. }
  now rewrite !At.
Qed.

Lemma cbh_tile_terms : forall sample tile,
  cbh_terms (cbh_tile_tree sample 64 4 tile)=
  map (fun row=>sample (tile*256+row)%nat)
      (flat_map (fun worker=>map (fun step=>(step*4+worker)%nat) (seq 0 64)) (seq 0 4)).
Proof.
  intros sample tile.
  replace (tile*256)%nat with (tile*64*4)%nat by lia.
  exact (cbh_tile_terms_for 64 sample tile).
Qed.

Lemma cbh_finish_terms : forall (tile:nat->cbh_tree),
  cbh_terms (cbh_finish_tree tile 8 8)=
  flat_map (fun worker=>flat_map (fun sub=>cbh_terms (tile (sub*8+worker)%nat)) (seq 0 8))
    (seq 0 8).
Proof.
  intros tile. unfold cbh_finish_tree,cbh_finish_group,cbh_serial.
  rewrite cbh_fold_terms. cbn [cbh_terms app].
  assert (Group:forall worker,
    cbh_terms (fold_left CbhJoin (map (fun i=>tile (i*8+worker)%nat) (seq 0 8)) CbhZero)=
    flat_map (fun i=>cbh_terms (tile (i*8+worker)%nat)) (seq 0 8)).
  { intros worker. rewrite cbh_fold_terms. cbn [cbh_terms app].
    now rewrite flat_map_concat_map, map_map, <-flat_map_concat_map. }
  rewrite Group.
  set (worker_terms:=fun worker=>flat_map (fun i=>cbh_terms (tile (i*8+worker)%nat)) (seq 0 8)).
  change (worker_terms 0%nat ++
    flat_map cbh_terms (map (fun worker=>fold_left CbhJoin
      (map (fun i=>tile (i*8+worker)%nat) (seq 0 8)) CbhZero) (seq 1 7)) =
    flat_map worker_terms (0%nat::seq 1 7)).
  cbn [flat_map]. f_equal.
  rewrite flat_map_concat_map,map_map,<-flat_map_concat_map.
  apply flat_map_ext. intros worker. apply Group.
Qed.

Lemma cbh_map_seq_add : forall len offset base,
  map (fun i=>(offset+i)%nat) (seq base len)=seq (offset+base)%nat len.
Proof.
  induction len as [|len IH];intros offset base;[reflexivity|].
  simpl. rewrite IH,Nat.add_succ_r. reflexivity.
Qed.

Lemma cbh_contiguous_tiles : forall chunks tile_rows (sample:nat->Z),
  flat_map (fun tile=>map (fun row=>sample (tile*tile_rows+row)%nat) (seq 0 tile_rows)) (seq 0 chunks)=
  map sample (seq 0 (chunks*tile_rows)).
Proof.
  induction chunks as [|chunks IH];intros tile_rows sample;[reflexivity|].
  cbn [Nat.mul].
  replace (tile_rows+chunks*tile_rows)%nat with (chunks*tile_rows+tile_rows)%nat by lia.
  rewrite (seq_S chunks 0),flat_map_app,seq_app,map_app. cbn [flat_map].
  rewrite app_nil_r,IH.
  f_equal. rewrite <-map_map,cbh_map_seq_add,Nat.add_0_r. reflexivity.
Qed.

Lemma cbh_flat_map_map : forall (A B C:Type) (f:B->list C) (g:A->B) indices,
  flat_map f (map g indices) = flat_map (fun i=>f (g i)) indices.
Proof. intros. rewrite !flat_map_concat_map,map_map. reflexivity. Qed.

Lemma cbh_flat_map_nested : forall (A B C:Type) (f:B->list C) (g:A->list B) indices,
  flat_map (fun i=>flat_map f (g i)) indices = flat_map f (flat_map g indices).
Proof.
  intros A B C f g indices;induction indices;cbn [flat_map];[reflexivity|].
  now rewrite flat_map_app,IHindices.
Qed.

Lemma cbh_flat_map_permutation : forall (A B:Type) (f g:A->list B) indices,
  (forall i,In i indices -> Permutation (f i) (g i)) ->
  Permutation (flat_map f indices) (flat_map g indices).
Proof.
  intros A B f g indices;induction indices as [|i rest IH];intros Terms;cbn [flat_map];[reflexivity|].
  apply Permutation_app;[apply Terms;now left|apply IH;intros k In;apply Terms;now right].
Qed.

Theorem cbh_native_schedule_visits_all_terms_for : forall leaf_steps sample,
  Permutation (cbh_terms (cbh_batch_tree_for leaf_steps sample)) (map sample (seq 0 (64*(leaf_steps*4)))).
Proof.
  intros leaf_steps sample. unfold cbh_batch_tree_for. rewrite cbh_finish_terms.
  set (subterms:=fun tile=>cbh_terms (cbh_tile_tree sample leaf_steps 4 tile)).
  change (Permutation (flat_map (fun worker=>flat_map (fun j=>subterms (j*8+worker)%nat) (seq 0 8))
    (seq 0 8)) (map sample (seq 0 (64*(leaf_steps*4))))).
  assert (Terms:
    flat_map (fun worker=>flat_map (fun j=>subterms (j*8+worker)%nat) (seq 0 8)) (seq 0 8)=
    flat_map subterms (flat_map (fun worker=>map (fun j=>(j*8+worker)%nat) (seq 0 8)) (seq 0 8))).
  { rewrite <-cbh_flat_map_nested. apply flat_map_ext. intros worker. symmetry. apply cbh_flat_map_map. }
  rewrite Terms.
  transitivity (flat_map subterms (seq 0 (8*8))).
  - apply Permutation_flat_map,cbh_strided_index_permutation.
  - change (seq 0 (8*8)) with (seq 0 64).
    rewrite <-cbh_contiguous_tiles.
    apply cbh_flat_map_permutation. intros tile _.
    unfold subterms. rewrite cbh_tile_terms_for.
    replace (tile*(leaf_steps*4))%nat with (tile*leaf_steps*4)%nat by nia.
    apply Permutation_map.
    apply (cbh_strided_index_permutation leaf_steps 4).
Qed.

Theorem cbh_native_schedule_visits_all_terms : forall sample,
  Permutation (cbh_terms (cbh_batch_tree sample)) (map sample (seq 0 (64*256))).
Proof. intros sample; exact (cbh_native_schedule_visits_all_terms_for 64 sample). Qed.

Lemma cbh_weighted_list_append : forall (f:Z->R) left_words right_words,
  fold_right (fun word sum=>f word+sum) 0 (left_words++right_words)=
  fold_right (fun word sum=>f word+sum) 0 left_words+
  fold_right (fun word sum=>f word+sum) 0 right_words.
Proof.
  intros f left_words right_words. induction left_words;cbn [fold_right app];[ring|rewrite IHleft_words;ring].
Qed.

Lemma cbh_tree_term_properties : forall tree,
  cbh_ideal tree=fold_right (fun word sum=>fp32_word_real word+sum) 0 (cbh_terms tree) /\
  cbh_norm tree=fold_right (fun word sum=>Rabs (fp32_word_real word)+sum) 0 (cbh_terms tree) /\
  (cbh_finite tree <-> Forall policy_finite (cbh_terms tree)).
Proof.
  induction tree as [|word|a [IA [NA FA]] b [IB [NB FB]]];cbn [cbh_ideal cbh_norm cbh_finite cbh_terms].
  - repeat split;constructor.
  - cbn [fold_right]. split;[ring|split;[ring|split]].
    + now constructor.
    + intros Words. now inversion Words.
  - rewrite IA,NA,FA,IB,NB,FB,Forall_app,!cbh_weighted_list_append.
    tauto.
Qed.

Lemma cbh_sum_real_permutation : forall (f:Z->R) words replay,
  Permutation words replay ->
  fold_right (fun word sum=>f word+sum) 0 words=fold_right (fun word sum=>f word+sum) 0 replay.
Proof. intros f words replay Perm. induction Perm;cbn;try rewrite IHPerm;try ring;congruence. Qed.

Lemma cbh_real_indexed_sum : forall count f (sample:nat->Z),
  fold_right (fun word sum=>f word+sum) 0 (map sample (seq 0 count))=
  policy_sum count (fun i=>f (sample i)).
Proof.
  induction count as [|count IH];intros f sample;[reflexivity|].
  rewrite seq_S,map_app,cbh_weighted_list_append,Nat.add_0_l, IH.
  cbn [fold_right map policy_sum]. ring.
Qed.

Theorem cbh_native_schedule_roundoff_for : forall leaf_steps sample,
  let count:= (64*(leaf_steps*4))%nat in
  let norm:=policy_sum count (fun row=>Rabs (fp32_word_real (sample row))) in
  (forall row,(row<count)%nat -> policy_finite (sample row)) ->
  (1+fp32_u)^(leaf_steps+17)*norm<=policy_overflow ->
  policy_finite (cbh_eval (cbh_batch_tree_for leaf_steps sample)) /\
  Rabs (fp32_word_real (cbh_eval (cbh_batch_tree_for leaf_steps sample))-
    policy_sum count (fun row=>fp32_word_real (sample row)))<=((1+fp32_u)^(leaf_steps+17)-1)*norm.
Proof.
  intros leaf_steps sample count norm Domain Room.
  set (tree:=cbh_batch_tree_for leaf_steps sample).
  pose proof (cbh_native_schedule_visits_all_terms_for leaf_steps sample) as Visits.
  change (Permutation (cbh_terms tree) (map sample (seq 0 count))) in Visits.
  destruct (cbh_tree_term_properties tree) as [Ideal [Norm Finite]].
  rewrite (cbh_sum_real_permutation fp32_word_real _ _ Visits),cbh_real_indexed_sum in Ideal.
  rewrite (cbh_sum_real_permutation (fun word=>Rabs (fp32_word_real word)) _ _ Visits),cbh_real_indexed_sum in Norm.
  fold norm in Norm.
  assert (N:0<=norm) by (rewrite <-Norm;apply cbh_norm_nonnegative).
  assert (F:cbh_finite tree).
  { apply Finite. apply Forall_forall. intros term Present.
    apply (Permutation_in _ Visits) in Present. apply in_map_iff in Present as [row [<- Row]].
    apply Domain. apply in_seq in Row. lia. }
  assert (Growth:(1+fp32_u)^cbh_depth tree<=(1+fp32_u)^(leaf_steps+17)).
  { pose proof policy_u_range. apply policy_pow_monotone;[lra|apply cbh_batch_tree_depth_for]. }
  destruct (cbh_tree_roundoff tree F ltac:(rewrite Norm;nra)) as [Result Bound].
  rewrite Ideal,Norm in Bound. split;[exact Result|]. nra.
Qed.

Theorem cbh_native_schedule_roundoff : forall sample,
  let count:= (64*256)%nat in
  let norm:=policy_sum count (fun row=>Rabs (fp32_word_real (sample row))) in
  (forall row,(row<count)%nat -> policy_finite (sample row)) ->
  (1+fp32_u)^81*norm<=policy_overflow ->
  policy_finite (cbh_eval (cbh_batch_tree sample)) /\
  Rabs (fp32_word_real (cbh_eval (cbh_batch_tree sample))-
    policy_sum count (fun row=>fp32_word_real (sample row)))<=((1+fp32_u)^81-1)*norm.
Proof. intros sample; exact (cbh_native_schedule_roundoff_for 64 sample). Qed.
