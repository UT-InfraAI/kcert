(** * End-to-End Sharded Multi-GPU Pipeline Value Preservation (Layer 1 — 0 TCB)

    Closes the formal seam between:
    - [Kcert.Spec.ir.ShardedPipelineProgram] (sharded buffer distributions
      [DistReplicated], [DistSharded], [DistPartialSum], [DistSymmetricScratch],
      decidable [sharded_pipeline_ok], and concrete [gemm_allreduce_rmsnorm_sharded_pipeline]),
    - [Kcert.Analyses.collective.CollectiveFloatBounds] (IEEE 754 binary32 atomic,
      balanced-tree, and linear-ring collective envelopes + [gemm_collective_error_compose]),
    - [Kcert.Analyses.collective.CollectiveMultiPrecBounds] (BF16/FP16 native and
      FP32-accumulated envelopes + [gemm_allreduce_rmsnorm_vector_end_to_end]).

    Provides:
    1. Abstract tensor-level semantics for distributed multi-GPU buffers
       ([dist_buf_typed]), exact reconstruction maps ([reconstruct_sharded],
       [reconstruct_partial_sum], [reconstruct_replicated], [reconstruct_dist]),
       and exact unsharded reference evaluation ([eval_unsharded_ref]).
    2. Stage-level preservation theorems:
       - [allgather_reconstructs_exact]: exact bit-level value preservation (0 error)
         turning [DistSharded] into [DistReplicated] across all [W] ranks.
       - [allreduce_sum_preserves_within_bound] (plus FP32 atomic/tree/linear and
         BF16/FP16 native & FP32-accumulated specializations): turns [DistPartialSum]
         into [DistReplicated] within the proved Flocq/Reals error envelope.
       - [reducescatter_preserves_shards_within_bound] (plus FP32/BF16/FP16
         specializations): turns [DistPartialSum] into [DistSharded] within the
         proved error envelope shard-for-shard and after reconstruction.
       - [local_gemm_partial_sum_preserves_within_bound] &
         [local_col_parallel_gemm_preserves_within_bound]: K-sharded row-parallel
         GEMM and column-parallel GEMM preserve unsharded matmul semantics.
    3. End-to-end composite pipeline preservation theorems:
       - [tp_gemm_reducescatter_value_preservation] (& FP32 instantiation)
       - [tp_allgather_gemm_value_preservation] (0 collective error)
       - [tp_gemm_allreduce_rmsnorm_value_preservation] (& concrete [W = 8]
         instantiation certified against [gemm_allreduce_rmsnorm_sharded_pipeline_ok]).

    Strictly Layer 1 ([Kcert.Analyses]). Zero custom axioms (only KCert's 4
    standard Reals/Flocq axioms audited under [ci/floating_foundation_policy.json]).
    Zero Admitted. *)

From Stdlib Require Import Lists.List Sorting.Permutation ZArith.ZArith
  Arith.PeanoNat Bool.Bool Lia Reals.Reals Lra.
From Flocq.Core Require Import Core.
From Flocq.IEEE754 Require Import Binary BinarySingleNaN.
From Kcert.Spec.ir Require Import ShardedPipelineProgram.
From Kcert.Analyses.numerics Require Import AtomicFloatReduction.
From Kcert.Analyses.collective Require Import
  CollectiveFloatBounds CollectiveMultiPrecBounds.
Import ListNotations.
Open Scope R_scope.

(** ** 1. Distributed Buffer Semantics, Reconstruction Maps, and Unsharded Reference *)

(** Exact concatenation of [W] per-rank shards into the unsharded logical vector. *)
Definition reconstruct_sharded {A : Type} (shards : list (list A)) : list A :=
  concat shards.

(** Exact elementwise sum of [W] per-rank partial-sum vectors of dimension [D]. *)
Definition rank_slice_at {A : Type} (def : A) (db : list (list A)) (j : nat) : list A :=
  map (fun v => nth j v def) db.

Definition reconstruct_partial_sum (partials : list (list R)) (D : nat) : list R :=
  map (fun j => sum_list_R (rank_slice_at 0 partials j)) (seq 0 D).

(** Exact logical vector of a replicated multi-GPU buffer. *)
Definition reconstruct_replicated {A : Type} (reps : list (list A)) : list A :=
  hd [] reps.

(** Distribution-indexed exact reconstruction map ([None] for [DistSymmetricScratch]). *)
Definition reconstruct_dist (d : buffer_distribution) (D : nat)
    (db : list (list R)) : option (list R) :=
  match d with
  | DistReplicated => Some (reconstruct_replicated db)
  | DistSharded _ _ => Some (reconstruct_sharded db)
  | DistPartialSum => Some (reconstruct_partial_sum db D)
  | DistSymmetricScratch _ => None
  end.

(** Typing / shape discipline tying a multi-GPU buffer [db : list (list R)] to
    [ShardedPipelineProgram.buffer_distribution]. *)
Definition dist_buf_typed (W D : nat) (d : buffer_distribution)
    (db : list (list R)) : Prop :=
  length db = W /\
  match d with
  | DistReplicated =>
      Forall (fun v => length v = D) db
  | DistSharded _ shard_elems =>
      (0 < shard_elems)%Z /\
      D = (W * Z.to_nat shard_elems)%nat /\
      Forall (fun v => length v = Z.to_nat shard_elems) db
  | DistPartialSum =>
      Forall (fun v => length v = D) db
  | DistSymmetricScratch elem_bytes =>
      (0 < elem_bytes)%Z
  end.

(** Exact real inner product, row-vector-matrix product, and unsharded reference IR. *)
Definition dot_R (u v : list R) : R :=
  sum_list_R (map (fun '(a, b) => a * b) (combine u v)).

Definition rowvec_matmul_R (x : list R) (B_cols : list (list R)) : list R :=
  map (fun col => dot_R x col) B_cols.

Definition rmsnorm_weighted_vec (w x : list R) (eps_rms : R) : list R :=
  map (rmsnorm_weighted_coord w x eps_rms) (seq 0 (length x)).

Inductive unsharded_ref_op : Type :=
| RefIdentity
| RefRowVecMatMul (B_cols : list (list R))
| RefRMSNormWeighted (w : list R) (eps_rms : R)
| RefSeq (op1 op2 : unsharded_ref_op).

Fixpoint eval_unsharded_ref (op : unsharded_ref_op) (x : list R) : list R :=
  match op with
  | RefIdentity => x
  | RefRowVecMatMul B_cols => rowvec_matmul_R x B_cols
  | RefRMSNormWeighted w eps_rms => rmsnorm_weighted_vec w x eps_rms
  | RefSeq op1 op2 => eval_unsharded_ref op2 (eval_unsharded_ref op1 x)
  end.

(** ** 2. Algebraic & Indexing Helpers *)

Lemma nth_concat_uniform : forall (A : Type) (def : A) (shard_len : nat)
    (shards : list (list A)) (p k : nat),
  Forall (fun s => length s = shard_len) shards ->
  (p < length shards)%nat ->
  (k < shard_len)%nat ->
  nth (p * shard_len + k) (concat shards) def = nth k (nth p shards []) def.
Proof.
  intros A def shard_len shards.
  induction shards as [|s rest IH]; intros p k Hlen Hp Hk; [cbn in Hp; lia |].
  inversion Hlen as [|? ? Hs Hrest]; clear Hlen.
  destruct p as [|p']; cbn [concat nth length] in *.
  - rewrite app_nth1 by lia. reflexivity.
  - rewrite app_nth2 by (rewrite Hs; lia).
    replace (S p' * shard_len + k - length s)%nat with (p' * shard_len + k)%nat by lia.
    apply IH; [exact Hrest | lia | exact Hk].
Qed.

Lemma length_concat_uniform : forall (A : Type) (shard_len : nat) (shards : list (list A)),
  Forall (fun s => length s = shard_len) shards ->
  length (concat shards) = (length shards * shard_len)%nat.
Proof.
  intros A shard_len shards H.
  induction H as [|s rest Hs Hrest IH]; cbn; [reflexivity |].
  rewrite length_app, Hs, IH. reflexivity.
Qed.

Lemma nth_repeat_lt : forall (A : Type) (x def : A) (n r : nat),
  (r < n)%nat ->
  nth r (repeat x n) def = x.
Proof.
  intros A x def n. induction n as [|n IH]; intros [|r] Hlt; cbn; try lia; try reflexivity.
  apply IH; lia.
Qed.

Lemma nth_map_lt : forall (A B : Type) (f : A -> B) (da : A) (db : B) (l : list A) (i : nat),
  (i < length l)%nat ->
  nth i (map f l) db = f (nth i l da).
Proof.
  intros A B f da db l i Hi.
  rewrite nth_indep with (d' := f da) by (rewrite length_map; exact Hi).
  apply map_nth.
Qed.

Lemma nth_map_seq : forall (A : Type) (f : nat -> A) (def : A) (n i : nat),
  (i < n)%nat ->
  nth i (map f (seq 0 n)) def = f i.
Proof.
  intros A f def n i Hi.
  rewrite (nth_map_lt nat A f 0%nat def (seq 0 n) i) by (rewrite length_seq; exact Hi).
  rewrite seq_nth by exact Hi. reflexivity.
Qed.

Lemma nth_reconstruct_partial_sum : forall partials D j,
  (j < D)%nat ->
  nth j (reconstruct_partial_sum partials D) 0 =
  sum_list_R (rank_slice_at 0 partials j).
Proof.
  intros partials D j Hj.
  unfold reconstruct_partial_sum.
  apply nth_map_seq; exact Hj.
Qed.

Lemma length_reconstruct_partial_sum : forall partials D,
  length (reconstruct_partial_sum partials D) = D.
Proof.
  intros partials D. unfold reconstruct_partial_sum.
  rewrite length_map, length_seq. reflexivity.
Qed.

Lemma nth_rowvec_matmul_R : forall x B_cols j,
  (j < length B_cols)%nat ->
  nth j (rowvec_matmul_R x B_cols) 0 = dot_R x (nth j B_cols []).
Proof.
  intros x B_cols j Hj. unfold rowvec_matmul_R.
  apply (nth_map_lt (list R) R (fun col => dot_R x col) [] 0 B_cols j Hj).
Qed.

Lemma nth_rmsnorm_weighted_vec : forall w x eps_rms i,
  (i < length x)%nat ->
  nth i (rmsnorm_weighted_vec w x eps_rms) 0 = rmsnorm_weighted_coord w x eps_rms i.
Proof.
  intros w x eps_rms i Hi. unfold rmsnorm_weighted_vec.
  apply nth_map_seq; exact Hi.
Qed.

Lemma rank_slice_at_length : forall (A : Type) (def : A) (db : list (list A)) (j : nat),
  length (rank_slice_at def db j) = length db.
Proof.
  intros A def db j. unfold rank_slice_at. apply length_map.
Qed.

Lemma rank_slice_at_map : forall (A B : Type) (f : A -> B) (da : A) (db : B)
    (m : list (list A)) (j : nat),
  f da = db ->
  rank_slice_at db (map (map f) m) j = map f (rank_slice_at da m j).
Proof.
  intros A B f da db m j Hdef.
  unfold rank_slice_at. rewrite !map_map. apply map_ext. intro v.
  rewrite <- Hdef. apply map_nth.
Qed.

Lemma Forall_rank_slice_at : forall (A : Type) (P : A -> Prop) (def : A)
    (db : list (list A)) (D j : nat),
  Forall (fun v => length v = D) db ->
  Forall (fun v => Forall P v) db ->
  (j < D)%nat ->
  Forall P (rank_slice_at def db j).
Proof.
  intros A P def db D j Hlen Hfin Hj.
  unfold rank_slice_at. rewrite Forall_map. apply Forall_forall. intros v Hv.
  apply Forall_forall with (l := v); [exact (proj1 (Forall_forall _ _) Hfin v Hv) |].
  apply nth_In. rewrite (proj1 (Forall_forall _ _) Hlen v Hv). exact Hj.
Qed.

Lemma sum_list_R_app_svp : forall xs ys,
  sum_list_R (xs ++ ys) = sum_list_R xs + sum_list_R ys.
Proof.
  induction xs as [|x rest IH]; intros ys; cbn; [lra | rewrite IH; ring].
Qed.

Lemma combine_app_same_len : forall (A B : Type) (x1 x2 : list A) (y1 y2 : list B),
  length x1 = length y1 ->
  combine (x1 ++ x2) (y1 ++ y2) = combine x1 y1 ++ combine x2 y2.
Proof.
  intros A B x1. induction x1 as [|a r1 IH]; intros x2 [|b s1] y2 Hlen;
    cbn in *; try lia; [reflexivity |].
  f_equal. apply IH. lia.
Qed.

Lemma dot_R_app : forall u1 u2 v1 v2,
  length u1 = length v1 ->
  dot_R (u1 ++ u2) (v1 ++ v2) = dot_R u1 v1 + dot_R u2 v2.
Proof.
  intros u1 u2 v1 v2 Hlen. unfold dot_R.
  rewrite combine_app_same_len by exact Hlen.
  rewrite map_app, sum_list_R_app_svp. reflexivity.
Qed.

(** Core Algebraic Partition Identity for K-Sharded Row-Parallel GEMM:
    The exact dot product of concatenated K-shards equals the exact sum of the
    per-rank dot products over matching K-shards. *)
Theorem dot_R_concat_partition : forall (xs ys : list (list R)),
  Forall2 (fun x y => length x = length y) xs ys ->
  dot_R (concat xs) (concat ys) =
  sum_list_R (map (fun '(x, y) => dot_R x y) (combine xs ys)).
Proof.
  intros xs ys H.
  induction H as [|x y rx ry Hlen Hrest IH]; cbn [concat combine map sum_list_R].
  - unfold dot_R; cbn; reflexivity.
  - rewrite dot_R_app by exact Hlen. rewrite IH. reflexivity.
Qed.

Lemma forall2_nth_ext : forall (A B : Type) (P : A -> B -> Prop) (da : A) (db : B)
    (xs : list A) (ys : list B),
  length xs = length ys ->
  (forall i, (i < length xs)%nat -> P (nth i xs da) (nth i ys db)) ->
  Forall2 P xs ys.
Proof.
  intros A B P da db xs.
  induction xs as [|x rx IH]; intros [|y ry] Hlen Hnth; cbn in *; try lia.
  - constructor.
  - constructor.
    + exact (Hnth 0%nat ltac:(lia)).
    + apply IH; [lia |].
      intros i Hi. exact (Hnth (S i) ltac:(lia)).
Qed.

Lemma nth_Forall2 : forall (A B : Type) (P : A -> B -> Prop) (da : A) (db : B)
    (xs : list A) (ys : list B) (i : nat),
  Forall2 P xs ys ->
  (i < length xs)%nat ->
  P (nth i xs da) (nth i ys db).
Proof.
  intros A B P da db xs ys i H. revert i.
  induction H as [|x y rx ry Hxy Hrest IH]; intros [|i'] Hi; cbn in *; try lia.
  - exact Hxy.
  - apply IH; lia.
Qed.

Lemma map_combine_rank_slice : forall (xs ys : list (list R)) (r : nat),
  length xs = length ys ->
  (r < length xs)%nat ->
  nth r (map (fun '(x, y) => dot_R x y) (combine xs ys)) 0 =
  dot_R (nth r xs []) (nth r ys []).
Proof.
  intros xs. induction xs as [|x rx IH]; intros [|y ry] [|r'] Hlen Hr; cbn in *; try lia.
  - reflexivity.
  - apply IH; lia.
Qed.

(** ** 3. Stage-Level Value Preservation Lemmas *)

(** *** 3.1 AllGather: Exact Bit-Level Preservation ([DistSharded] -> [DistReplicated], 0 Error) *)

Definition allgather_exec {A : Type} (shards : list (list A)) : list (list A) :=
  repeat (reconstruct_sharded shards) (length shards).

Theorem allgather_reconstructs_exact :
  forall (A : Type) (def : A) (axis shard_len : nat) (shards : list (list A)),
    let W := length shards in
    let ag := allgather_exec shards in
    (1 <= W)%nat ->
    (1 <= shard_len)%nat ->
    Forall (fun s => length s = shard_len) shards ->
    collective_transition_valid CollAllGather (DistSharded axis (Z.of_nat shard_len)) DistReplicated /\
    length ag = W /\
    reconstruct_replicated ag = reconstruct_sharded shards /\
    Forall (fun v => length v = (W * shard_len)%nat) ag /\
    (forall r, (r < W)%nat -> nth r ag [] = reconstruct_sharded shards) /\
    (forall r p k, (r < W)%nat -> (p < W)%nat -> (k < shard_len)%nat ->
       nth (p * shard_len + k) (nth r ag []) def = nth k (nth p shards []) def).
Proof.
  intros A def axis shard_len shards W ag HW Hsh Hlen.
  assert (Hcat_len : length (reconstruct_sharded shards) = (W * shard_len)%nat).
  { unfold reconstruct_sharded, W. apply length_concat_uniform; exact Hlen. }
  split; [exact I |].
  split; [unfold ag, allgather_exec, W; apply repeat_length |].
  split; [unfold reconstruct_replicated, ag, allgather_exec;
          destruct shards as [|s rest]; [cbn in HW; lia | reflexivity] |].
  split; [unfold ag, allgather_exec; apply Forall_forall;
          intros v Hv; apply repeat_spec in Hv; subst v; exact Hcat_len |].
  split; [intros r Hr; unfold ag, allgather_exec; apply nth_repeat_lt; exact Hr |].
  intros r p k Hr Hp Hk.
  unfold ag, allgather_exec. rewrite nth_repeat_lt by exact Hr.
  unfold reconstruct_sharded. apply nth_concat_uniform; assumption.
Qed.

Corollary allgather_reconstructs_exact_R :
  forall (axis shard_len : nat) (shards : list (list R)),
    let W := length shards in
    let ag := allgather_exec shards in
    (1 <= W)%nat ->
    (1 <= shard_len)%nat ->
    dist_buf_typed W (W * shard_len)%nat (DistSharded axis (Z.of_nat shard_len)) shards ->
    dist_buf_typed W (W * shard_len)%nat DistReplicated ag /\
    reconstruct_dist DistReplicated (W * shard_len)%nat ag =
      reconstruct_dist (DistSharded axis (Z.of_nat shard_len)) (W * shard_len)%nat shards /\
    (forall r j, (r < W)%nat -> (j < W * shard_len)%nat ->
       Rabs (nth j (nth r ag []) 0 - nth j (reconstruct_sharded shards) 0) = 0).
Proof.
  intros axis shard_len shards W ag HW Hsh [_ [_ [_ Hlens]]].
  rewrite Nat2Z.id in Hlens.
  destruct (allgather_reconstructs_exact R 0 axis shard_len shards HW Hsh Hlens)
    as (_ & Hlen_ag & Hrep & Hfor & Hnth_r & _).
  repeat split.
  - exact Hlen_ag.
  - exact Hfor.
  - cbn [reconstruct_dist]. f_equal. exact Hrep.
  - intros r j Hr Hj. rewrite Hnth_r by exact Hr.
    replace (nth j (reconstruct_sharded shards) 0 - nth j (reconstruct_sharded shards) 0) with 0 by ring.
    apply Rabs_R0.
Qed.

(** *** 3.2 AllReduce: [DistPartialSum] -> [DistReplicated] Within Proved Flocq Envelopes *)

(** Mode 1: FP32 Concurrent Atomic AllReduce ([atom.add.sys.global.f32], arbitrary arrival permutation). *)
Theorem allreduce_sum_f32_atomic_preserves_within_bound :
  forall (W D : nat) (partials : list (list f32)) (perm_sched : nat -> nat -> list f32),
    let partials_R := map (map f32_to_R) partials in
    let exact_vec := reconstruct_partial_sum partials_R D in
    let out_f32 := map (fun r => map (fun j => fold_f32_add f32_zero (perm_sched r j)) (seq 0 D)) (seq 0 W) in
    let out_R := map (map f32_to_R) out_f32 in
    (1 <= W)%nat ->
    length partials = W ->
    Forall (fun v => length v = D) partials ->
    Forall (fun v => Forall (fun x => f32_is_finite x = true) v) partials ->
    (forall r j, (r < W)%nat -> (j < D)%nat ->
       Permutation (rank_slice_at f32_zero partials j) (perm_sched r j)) ->
    INR (W - 1)%nat * u_f32 < 1 ->
    (forall j, (j < D)%nat ->
       let S_j := sum_R_abs (rank_slice_at f32_zero partials j) in
       (1 + u_f32) * (S_j + atomic_f32_envelope (W - 1)%nat S_j) + eta_f32 < f32_max_R) ->
    collective_transition_valid CollAllReduce DistPartialSum DistReplicated /\
    dist_buf_typed W D DistReplicated out_R /\
    (forall r j, (r < W)%nat -> (j < D)%nat ->
       let xs_j := rank_slice_at f32_zero partials j in
       f32_is_finite (nth j (nth r out_f32 []) f32_zero) = true /\
       Rabs (nth j (nth r out_R []) 0 - nth j exact_vec 0) <=
         atomic_f32_envelope (W - 1)%nat (sum_R_abs xs_j)).
Proof.
  intros W D partials perm_sched partials_R exact_vec out_f32 out_R
         HW HlenW HlenD Hfin Hperm Hwu Hnoov.
  assert (Hout_len : length out_R = W).
  { unfold out_R, out_f32. rewrite !length_map, length_seq. reflexivity. }
  assert (Hout_D : Forall (fun v => length v = D) out_R).
  { unfold out_R, out_f32. apply Forall_forall. intros v Hv.
    apply in_map_iff in Hv as [vf [<- Hvf]].
    apply in_map_iff in Hvf as [r [<- _]].
    rewrite !length_map, length_seq. reflexivity. }
  split; [exact I |].
  split; [exact (conj Hout_len Hout_D) |].
  intros r j Hr Hj xs_j.
  assert (Hxs_len : length xs_j = W) by (unfold xs_j; rewrite rank_slice_at_length; exact HlenW).
  assert (Hxs_fin : Forall (fun x => f32_is_finite x = true) xs_j)
    by (eapply Forall_rank_slice_at; eassumption).
  pose proof (multigpu_atomic_f32_allreduce_envelope xs_j) as Henv.
  rewrite Hxs_len in Henv.
  destruct (Henv HW Hxs_fin Hwu (Hnoov j Hj)) as [Hseq _].
  destruct (Hseq (perm_sched r j) (Hperm r j Hr Hj)) as [Hf_res Herr_res].
  assert (Hnth_f32 : nth j (nth r out_f32 []) f32_zero = fold_f32_add f32_zero (perm_sched r j)).
  { unfold out_f32. rewrite !nth_map_seq by assumption. reflexivity. }
  assert (Hnth_R : nth j (nth r out_R []) 0 = f32_to_R (fold_f32_add f32_zero (perm_sched r j))).
  { unfold out_R.
    rewrite (nth_map_lt _ _ (map f32_to_R) [] [] out_f32 r) by (unfold out_f32; rewrite length_map, length_seq; exact Hr).
    rewrite <- f32_zero_to_R, map_nth, Hnth_f32. reflexivity. }
  assert (Hex_eq : nth j exact_vec 0 = sum_R xs_j).
  { unfold exact_vec. rewrite nth_reconstruct_partial_sum by exact Hj.
    unfold partials_R. rewrite (rank_slice_at_map f32 R f32_to_R f32_zero 0 partials j f32_zero_to_R).
    rewrite sum_list_R_map_f32. reflexivity. }
  rewrite Hnth_f32, Hnth_R, Hex_eq.
  exact (conj Hf_res Herr_res).
Qed.

(** Mode 2: FP32 Balanced Binary-Tree AllReduce (depth [Nat.log2_up W]). *)
Theorem allreduce_sum_f32_tree_preserves_within_bound :
  forall (W D : nat) (partials : list (list f32)),
    let d := Nat.log2_up W in
    let partials_R := map (map f32_to_R) partials in
    let exact_vec := reconstruct_partial_sum partials_R D in
    let reduced_vec := map (fun j => tree_eval (build_balanced_tree (rank_slice_at f32_zero partials j))) (seq 0 D) in
    let out_f32 := repeat reduced_vec W in
    let out_R := map (map f32_to_R) out_f32 in
    (1 <= W)%nat ->
    length partials = W ->
    Forall (fun v => length v = D) partials ->
    Forall (fun v => Forall (fun x => f32_is_finite x = true) v) partials ->
    INR d * u_f32 < 1 ->
    (forall j, (j < D)%nat ->
       let S_j := sum_R_abs (rank_slice_at f32_zero partials j) in
       (1 + u_f32) * (S_j + tree_f32_envelope d (W - 1)%nat S_j) + eta_f32 < f32_max_R) ->
    collective_transition_valid CollAllReduce DistPartialSum DistReplicated /\
    dist_buf_typed W D DistReplicated out_R /\
    (forall r j, (r < W)%nat -> (j < D)%nat ->
       let xs_j := rank_slice_at f32_zero partials j in
       f32_is_finite (nth j (nth r out_f32 []) f32_zero) = true /\
       Rabs (nth j (nth r out_R []) 0 - nth j exact_vec 0) <=
         tree_f32_envelope d (W - 1)%nat (sum_R_abs xs_j)).
Proof.
  intros W D partials d partials_R exact_vec reduced_vec out_f32 out_R
         HW HlenW HlenD Hfin Hdu Hnoov.
  assert (Hout_len : length out_R = W).
  { unfold out_R, out_f32. rewrite length_map, repeat_length. reflexivity. }
  assert (Hout_D : Forall (fun v => length v = D) out_R).
  { unfold out_R, out_f32. apply Forall_forall. intros v Hv.
    apply in_map_iff in Hv as [vf [<- Hvf]].
    apply repeat_spec in Hvf. subst vf.
    unfold reduced_vec. rewrite !length_map, length_seq. reflexivity. }
  split; [exact I |].
  split; [exact (conj Hout_len Hout_D) |].
  intros r j Hr Hj xs_j.
  assert (Hxs_len : length xs_j = W) by (unfold xs_j; rewrite rank_slice_at_length; exact HlenW).
  assert (Hxs_fin : Forall (fun x => f32_is_finite x = true) xs_j)
    by (eapply Forall_rank_slice_at; eassumption).
  pose proof (balanced_tree_f32_allreduce_envelope xs_j) as Henv.
  rewrite Hxs_len in Henv. fold d in Henv.
  destruct (Henv HW Hxs_fin Hdu (Hnoov j Hj)) as [Hf_res Herr_res].
  assert (Hnth_f32 : nth j (nth r out_f32 []) f32_zero = tree_eval (build_balanced_tree xs_j)).
  { unfold out_f32. rewrite nth_repeat_lt by exact Hr.
    unfold reduced_vec. rewrite nth_map_seq by exact Hj. reflexivity. }
  assert (Hnth_R : nth j (nth r out_R []) 0 = f32_to_R (tree_eval (build_balanced_tree xs_j))).
  { unfold out_R.
    rewrite (nth_map_lt _ _ (map f32_to_R) [] [] out_f32 r) by (unfold out_f32; rewrite repeat_length; exact Hr).
    rewrite <- f32_zero_to_R, map_nth, Hnth_f32. reflexivity. }
  assert (Hex_eq : nth j exact_vec 0 = sum_R xs_j).
  { unfold exact_vec. rewrite nth_reconstruct_partial_sum by exact Hj.
    unfold partials_R. rewrite (rank_slice_at_map f32 R f32_to_R f32_zero 0 partials j f32_zero_to_R).
    rewrite sum_list_R_map_f32. reflexivity. }
  rewrite Hnth_f32, Hnth_R, Hex_eq.
  exact (conj Hf_res Herr_res).
Qed.

(** Mode 3: FP32 Linear Ring / Two-Shot AllReduce (per-rank cyclic rotation). *)
Theorem allreduce_sum_f32_linear_preserves_within_bound :
  forall (W D : nat) (partials : list (list f32)),
    let partials_R := map (map f32_to_R) partials in
    let exact_vec := reconstruct_partial_sum partials_R D in
    let out_f32 := map (fun r => map (fun j => linear_f32_reduce (ring_rotate r (rank_slice_at f32_zero partials j))) (seq 0 D)) (seq 0 W) in
    let out_R := map (map f32_to_R) out_f32 in
    (1 <= W)%nat ->
    length partials = W ->
    Forall (fun v => length v = D) partials ->
    Forall (fun v => Forall (fun x => f32_is_finite x = true) v) partials ->
    INR (W - 1)%nat * u_f32 < 1 ->
    (forall j, (j < D)%nat ->
       let S_j := sum_R_abs (rank_slice_at f32_zero partials j) in
       (1 + u_f32) * (S_j + atomic_f32_envelope (W - 1)%nat S_j) + eta_f32 < f32_max_R) ->
    collective_transition_valid CollAllReduce DistPartialSum DistReplicated /\
    dist_buf_typed W D DistReplicated out_R /\
    (forall r j, (r < W)%nat -> (j < D)%nat ->
       let xs_j := rank_slice_at f32_zero partials j in
       f32_is_finite (nth j (nth r out_f32 []) f32_zero) = true /\
       Rabs (nth j (nth r out_R []) 0 - nth j exact_vec 0) <=
         atomic_f32_envelope (W - 1)%nat (sum_R_abs xs_j)).
Proof.
  intros W D partials partials_R exact_vec out_f32 out_R
         HW HlenW HlenD Hfin Hwu Hnoov.
  assert (Hout_len : length out_R = W).
  { unfold out_R, out_f32. rewrite !length_map, length_seq. reflexivity. }
  assert (Hout_D : Forall (fun v => length v = D) out_R).
  { unfold out_R, out_f32. apply Forall_forall. intros v Hv.
    apply in_map_iff in Hv as [vf [<- Hvf]].
    apply in_map_iff in Hvf as [r [<- _]].
    rewrite !length_map, length_seq. reflexivity. }
  split; [exact I |].
  split; [exact (conj Hout_len Hout_D) |].
  intros r j Hr Hj xs_j.
  assert (Hxs_len : length xs_j = W) by (unfold xs_j; rewrite rank_slice_at_length; exact HlenW).
  assert (Hxs_fin : Forall (fun x => f32_is_finite x = true) xs_j)
    by (eapply Forall_rank_slice_at; eassumption).
  pose proof (linear_ring_f32_allreduce_envelope r xs_j) as Henv.
  rewrite Hxs_len in Henv.
  destruct (Henv HW Hxs_fin Hwu (Hnoov j Hj)) as [Hf_res Herr_res].
  assert (Hnth_f32 : nth j (nth r out_f32 []) f32_zero = linear_f32_reduce (ring_rotate r xs_j)).
  { unfold out_f32. rewrite !nth_map_seq by assumption. reflexivity. }
  assert (Hnth_R : nth j (nth r out_R []) 0 = f32_to_R (linear_f32_reduce (ring_rotate r xs_j))).
  { unfold out_R.
    rewrite (nth_map_lt _ _ (map f32_to_R) [] [] out_f32 r) by (unfold out_f32; rewrite length_map, length_seq; exact Hr).
    rewrite <- f32_zero_to_R, map_nth, Hnth_f32. reflexivity. }
  assert (Hex_eq : nth j exact_vec 0 = sum_R xs_j).
  { unfold exact_vec. rewrite nth_reconstruct_partial_sum by exact Hj.
    unfold partials_R. rewrite (rank_slice_at_map f32 R f32_to_R f32_zero 0 partials j f32_zero_to_R).
    rewrite sum_list_R_map_f32. reflexivity. }
  rewrite Hnth_f32, Hnth_R, Hex_eq.
  exact (conj Hf_res Herr_res).
Qed.

Lemma fmt_zero_finite : forall F, fmt_is_finite F (fmt_zero F) = true.
Proof. intro F. reflexivity. Qed.

Lemma fmt_zero_to_R : forall F, fmt_to_R F (fmt_zero F) = 0.
Proof. intro F. reflexivity. Qed.

Lemma sum_list_R_map_fmt : forall F xs,
  sum_list_R (map (fmt_to_R F) xs) = fmt_sum_R F xs.
Proof.
  intros F xs. induction xs as [|x rest IH]; cbn; [reflexivity | rewrite IH; reflexivity].
Qed.

(** Mode 4: Native BF16 AllReduce (arbitrary depth-[<= d_cap] reduction tree per rank). *)
Theorem allreduce_sum_bf16_preserves_within_bound :
  forall (W D d_cap : nat) (partials : list (list bf16))
         (trees : nat -> nat -> fmt_red_tree bf16_fmt),
    let partials_R := map (map (fmt_to_R bf16_fmt)) partials in
    let exact_vec := reconstruct_partial_sum partials_R D in
    let out_bf16 := map (fun r => map (fun j => ftree_eval bf16_fmt (trees r j)) (seq 0 D)) (seq 0 W) in
    let out_R := map (map (fmt_to_R bf16_fmt)) out_bf16 in
    (1 <= W)%nat ->
    length partials = W ->
    Forall (fun v => length v = D) partials ->
    Forall (fun v => Forall (fun x => fmt_is_finite bf16_fmt x = true) v) partials ->
    (forall r j, (r < W)%nat -> (j < D)%nat ->
       Permutation (rank_slice_at (fmt_zero bf16_fmt) partials j) (ftree_leaves bf16_fmt (trees r j)) /\
       (ftree_depth bf16_fmt (trees r j) <= d_cap)%nat) ->
    INR d_cap * u_bf16 < 1 ->
    (forall j, (j < D)%nat ->
       let S_j := fmt_sum_R_abs bf16_fmt (rank_slice_at (fmt_zero bf16_fmt) partials j) in
       (1 + gamma_bf16 d_cap) * S_j +
         (INR (W - 1)%nat / (1 - INR d_cap * u_bf16)) * eta_bf16 <= fmax_bf16) ->
    collective_transition_valid CollAllReduce DistPartialSum DistReplicated /\
    dist_buf_typed W D DistReplicated out_R /\
    (forall r j, (r < W)%nat -> (j < D)%nat ->
       let xs_j := rank_slice_at (fmt_zero bf16_fmt) partials j in
       fmt_is_finite bf16_fmt (nth j (nth r out_bf16 []) (fmt_zero bf16_fmt)) = true /\
       Rabs (nth j (nth r out_R []) 0 - nth j exact_vec 0) <=
         bf16_envelope d_cap (W - 1)%nat (fmt_sum_R_abs bf16_fmt xs_j)).
Proof.
  intros W D d_cap partials trees partials_R exact_vec out_bf16 out_R
         HW HlenW HlenD Hfin Htrees Hdu Hnoov.
  assert (Hout_len : length out_R = W).
  { unfold out_R, out_bf16. rewrite !length_map, length_seq. reflexivity. }
  assert (Hout_D : Forall (fun v => length v = D) out_R).
  { unfold out_R, out_bf16. apply Forall_forall. intros v Hv.
    apply in_map_iff in Hv as [vf [<- Hvf]].
    apply in_map_iff in Hvf as [r [<- _]].
    rewrite !length_map, length_seq. reflexivity. }
  split; [exact I |].
  split; [exact (conj Hout_len Hout_D) |].
  intros r j Hr Hj xs_j.
  assert (Hxs_len : length xs_j = W) by (unfold xs_j; rewrite rank_slice_at_length; exact HlenW).
  assert (Hxs_fin : Forall (fun x => fmt_is_finite bf16_fmt x = true) xs_j)
    by (eapply Forall_rank_slice_at; eassumption).
  destruct (Htrees r j Hr Hj) as [Hperm Hdep].
  pose proof (bf16_native_allreduce_envelope xs_j (trees r j) d_cap Hperm Hxs_fin Hdep) as Henv.
  cbn zeta in Henv. change (fmt_float bf16_fmt) with bf16 in Hxs_len.
  rewrite Hxs_len in Henv.
  destruct (Henv Hdu (Hnoov j Hj)) as [Hf_res [_ Herr_res]].
  assert (Hnth_bf : nth j (nth r out_bf16 []) (fmt_zero bf16_fmt) = ftree_eval bf16_fmt (trees r j)).
  { unfold out_bf16. rewrite !nth_map_seq by assumption. reflexivity. }
  assert (Hnth_R : nth j (nth r out_R []) 0 = fmt_to_R bf16_fmt (ftree_eval bf16_fmt (trees r j))).
  { unfold out_R.
    rewrite (nth_map_lt _ _ (map (fmt_to_R bf16_fmt)) [] [] out_bf16 r)
      by (unfold out_bf16; rewrite length_map, length_seq; exact Hr).
    rewrite <- (fmt_zero_to_R bf16_fmt), map_nth, Hnth_bf. reflexivity. }
  assert (Hex_eq : nth j exact_vec 0 = fmt_sum_R bf16_fmt xs_j).
  { unfold exact_vec. rewrite nth_reconstruct_partial_sum by exact Hj.
    unfold partials_R.
    rewrite (rank_slice_at_map _ R (fmt_to_R bf16_fmt) (fmt_zero bf16_fmt) 0 partials j (fmt_zero_to_R bf16_fmt)).
    rewrite sum_list_R_map_fmt. reflexivity. }
  rewrite Hnth_bf, Hnth_R, Hex_eq.
  exact (conj Hf_res Herr_res).
Qed.

(** Mode 5: Native FP16 AllReduce with explicit [65504] overflow guard. *)
Theorem allreduce_sum_fp16_preserves_within_bound :
  forall (W D d_cap : nat) (partials : list (list f16))
         (trees : nat -> nat -> fmt_red_tree f16_fmt),
    let partials_R := map (map (fmt_to_R f16_fmt)) partials in
    let exact_vec := reconstruct_partial_sum partials_R D in
    let out_f16 := map (fun r => map (fun j => ftree_eval f16_fmt (trees r j)) (seq 0 D)) (seq 0 W) in
    let out_R := map (map (fmt_to_R f16_fmt)) out_f16 in
    (1 <= W)%nat ->
    length partials = W ->
    Forall (fun v => length v = D) partials ->
    Forall (fun v => Forall (fun x => fmt_is_finite f16_fmt x = true) v) partials ->
    (forall r j, (r < W)%nat -> (j < D)%nat ->
       Permutation (rank_slice_at (fmt_zero f16_fmt) partials j) (ftree_leaves f16_fmt (trees r j)) /\
       (ftree_depth f16_fmt (trees r j) <= d_cap)%nat) ->
    INR d_cap * u_f16 < 1 ->
    (forall j, (j < D)%nat ->
       let S_j := fmt_sum_R_abs f16_fmt (rank_slice_at (fmt_zero f16_fmt) partials j) in
       (1 + gamma_f16 d_cap) * S_j +
         (INR (W - 1)%nat / (1 - INR d_cap * u_f16)) * eta_f16 < 65504) ->
    collective_transition_valid CollAllReduce DistPartialSum DistReplicated /\
    dist_buf_typed W D DistReplicated out_R /\
    (forall r j, (r < W)%nat -> (j < D)%nat ->
       let xs_j := rank_slice_at (fmt_zero f16_fmt) partials j in
       fmt_is_finite f16_fmt (nth j (nth r out_f16 []) (fmt_zero f16_fmt)) = true /\
       Rabs (nth j (nth r out_R []) 0) < 65504 /\
       Rabs (nth j (nth r out_R []) 0 - nth j exact_vec 0) <=
         f16_envelope d_cap (W - 1)%nat (fmt_sum_R_abs f16_fmt xs_j)).
Proof.
  intros W D d_cap partials trees partials_R exact_vec out_f16 out_R
         HW HlenW HlenD Hfin Htrees Hdu Hnoov.
  assert (Hout_len : length out_R = W).
  { unfold out_R, out_f16. rewrite !length_map, length_seq. reflexivity. }
  assert (Hout_D : Forall (fun v => length v = D) out_R).
  { unfold out_R, out_f16. apply Forall_forall. intros v Hv.
    apply in_map_iff in Hv as [vf [<- Hvf]].
    apply in_map_iff in Hvf as [r [<- _]].
    rewrite !length_map, length_seq. reflexivity. }
  split; [exact I |].
  split; [exact (conj Hout_len Hout_D) |].
  intros r j Hr Hj xs_j.
  assert (Hxs_len : length xs_j = W) by (unfold xs_j; rewrite rank_slice_at_length; exact HlenW).
  assert (Hxs_fin : Forall (fun x => fmt_is_finite f16_fmt x = true) xs_j)
    by (eapply Forall_rank_slice_at; eassumption).
  destruct (Htrees r j Hr Hj) as [Hperm Hdep].
  pose proof (fp16_native_allreduce_envelope xs_j (trees r j) d_cap Hperm Hxs_fin Hdep) as Henv.
  cbn zeta in Henv. change (fmt_float f16_fmt) with f16 in Hxs_len.
  rewrite Hxs_len in Henv.
  destruct (Henv Hdu (Hnoov j Hj)) as [Hf_res [Hlt65504 [Herr_res _]]].
  assert (Hnth_f16 : nth j (nth r out_f16 []) (fmt_zero f16_fmt) = ftree_eval f16_fmt (trees r j)).
  { unfold out_f16. rewrite !nth_map_seq by assumption. reflexivity. }
  assert (Hnth_R : nth j (nth r out_R []) 0 = fmt_to_R f16_fmt (ftree_eval f16_fmt (trees r j))).
  { unfold out_R.
    rewrite (nth_map_lt _ _ (map (fmt_to_R f16_fmt)) [] [] out_f16 r)
      by (unfold out_f16; rewrite length_map, length_seq; exact Hr).
    rewrite <- (fmt_zero_to_R f16_fmt), map_nth, Hnth_f16. reflexivity. }
  assert (Hex_eq : nth j exact_vec 0 = fmt_sum_R f16_fmt xs_j).
  { unfold exact_vec. rewrite nth_reconstruct_partial_sum by exact Hj.
    unfold partials_R.
    rewrite (rank_slice_at_map _ R (fmt_to_R f16_fmt) (fmt_zero f16_fmt) 0 partials j (fmt_zero_to_R f16_fmt)).
    rewrite sum_list_R_map_fmt. reflexivity. }
  rewrite Hnth_f16, Hnth_R, Hex_eq.
  repeat split; assumption.
Qed.

(** Unified AllReduce stage preservation lemma (abstract relative+additive envelope
    instantiated by all 5 concrete FP32/BF16/FP16 theorems above). *)
Theorem allreduce_sum_preserves_within_bound :
  forall (W D : nat) (partials_R out_R : list (list R)) (eps_coll delta_coll : R),
    let exact_vec := reconstruct_partial_sum partials_R D in
    dist_buf_typed W D DistPartialSum partials_R ->
    length out_R = W ->
    Forall (fun v => length v = D) out_R ->
    (forall r j, (r < W)%nat -> (j < D)%nat ->
       Rabs (nth j (nth r out_R []) 0 - sum_list_R (rank_slice_at 0 partials_R j)) <=
         eps_coll * sum_list_R_abs (rank_slice_at 0 partials_R j) + delta_coll) ->
    collective_transition_valid CollAllReduce DistPartialSum DistReplicated /\
    dist_buf_typed W D DistReplicated out_R /\
    (forall r j, (r < W)%nat -> (j < D)%nat ->
       Rabs (nth j (nth r out_R []) 0 - nth j exact_vec 0) <=
         eps_coll * sum_list_R_abs (rank_slice_at 0 partials_R j) + delta_coll).
Proof.
  intros W D partials_R out_R eps_coll delta_coll exact_vec _ HlenW HlenD Hbound.
  split; [exact I |].
  split; [exact (conj HlenW HlenD) |].
  intros r j Hr Hj.
  unfold exact_vec. rewrite nth_reconstruct_partial_sum by exact Hj.
  exact (Hbound r j Hr Hj).
Qed.

(** *** 3.3 ReduceScatter: [DistPartialSum] -> [DistSharded] Within Proved Bounds *)

Theorem reducescatter_preserves_shards_within_bound :
  forall (W axis shard_len : nat) (partials_R rs_out : list (list R))
         (eps_coll delta_coll : R),
    let D := (W * shard_len)%nat in
    let exact_vec := reconstruct_partial_sum partials_R D in
    (1 <= W)%nat ->
    (1 <= shard_len)%nat ->
    dist_buf_typed W D DistPartialSum partials_R ->
    length rs_out = W ->
    Forall (fun v => length v = shard_len) rs_out ->
    (forall r k, (r < W)%nat -> (k < shard_len)%nat ->
       let j := (r * shard_len + k)%nat in
       Rabs (nth k (nth r rs_out []) 0 - sum_list_R (rank_slice_at 0 partials_R j)) <=
         eps_coll * sum_list_R_abs (rank_slice_at 0 partials_R j) + delta_coll) ->
    collective_transition_valid CollReduceScatter DistPartialSum
      (DistSharded axis (Z.of_nat shard_len)) /\
    dist_buf_typed W D (DistSharded axis (Z.of_nat shard_len)) rs_out /\
    (forall r k, (r < W)%nat -> (k < shard_len)%nat ->
       let j := (r * shard_len + k)%nat in
       Rabs (nth k (nth r rs_out []) 0 - nth j exact_vec 0) <=
         eps_coll * sum_list_R_abs (rank_slice_at 0 partials_R j) + delta_coll) /\
    (forall j, (j < D)%nat ->
       Rabs (nth j (reconstruct_sharded rs_out) 0 - nth j exact_vec 0) <=
         eps_coll * sum_list_R_abs (rank_slice_at 0 partials_R j) + delta_coll).
Proof.
  intros W axis shard_len partials_R rs_out eps_coll delta_coll D exact_vec
         HW Hsh _ HlenW HlenS Hbound.
  assert (Hshard_pos : (0 < Z.of_nat shard_len)%Z) by lia.
  split; [exact I |].
  split.
  - unfold dist_buf_typed. split; [exact HlenW |].
    rewrite Nat2Z.id. repeat split; assumption.
  - split.
    + intros r k Hr Hk j.
      assert (Hj_lt : (j < D)%nat) by (unfold j, D; nia).
      unfold exact_vec. rewrite nth_reconstruct_partial_sum by exact Hj_lt.
      exact (Hbound r k Hr Hk).
    + intros j Hj.
      set (r := (j / shard_len)%nat).
      set (k := (j mod shard_len)%nat).
      assert (Hr_lt : (r < W)%nat).
      { unfold r. apply Nat.Div0.div_lt_upper_bound. unfold D in Hj; lia. }
      assert (Hk_lt : (k < shard_len)%nat) by (unfold k; apply Nat.mod_upper_bound; lia).
      assert (Hj_eq : j = (r * shard_len + k)%nat).
      { unfold r, k. pose proof (Nat.div_mod j shard_len ltac:(lia)). lia. }
      unfold reconstruct_sharded.
      rewrite Hj_eq.
      rewrite nth_concat_uniform with (shard_len := shard_len)
        by (assumption || lia).
      rewrite <- Hj_eq.
      unfold exact_vec. rewrite nth_reconstruct_partial_sum by exact Hj.
      rewrite Hj_eq. exact (Hbound r k Hr_lt Hk_lt).
Qed.

(** Concrete FP32 Linear Ring / Two-Shot ReduceScatter specialization. *)
Theorem reducescatter_f32_linear_preserves_shards_within_bound :
  forall (W axis shard_len : nat) (partials : list (list f32)),
    let D := (W * shard_len)%nat in
    let partials_R := map (map f32_to_R) partials in
    let exact_vec := reconstruct_partial_sum partials_R D in
    let rs_f32 := map (fun r =>
          map (fun k =>
            linear_f32_reduce (ring_rotate r (rank_slice_at f32_zero partials (r * shard_len + k))))
            (seq 0 shard_len)) (seq 0 W) in
    let rs_R := map (map f32_to_R) rs_f32 in
    (1 <= W)%nat ->
    (1 <= shard_len)%nat ->
    length partials = W ->
    Forall (fun v => length v = D) partials ->
    Forall (fun v => Forall (fun x => f32_is_finite x = true) v) partials ->
    INR (W - 1)%nat * u_f32 < 1 ->
    (forall j, (j < D)%nat ->
       let S_j := sum_R_abs (rank_slice_at f32_zero partials j) in
       (1 + u_f32) * (S_j + atomic_f32_envelope (W - 1)%nat S_j) + eta_f32 < f32_max_R) ->
    collective_transition_valid CollReduceScatter DistPartialSum
      (DistSharded axis (Z.of_nat shard_len)) /\
    dist_buf_typed W D (DistSharded axis (Z.of_nat shard_len)) rs_R /\
    (forall r k, (r < W)%nat -> (k < shard_len)%nat ->
       let j := (r * shard_len + k)%nat in
       f32_is_finite (nth k (nth r rs_f32 []) f32_zero) = true /\
       Rabs (nth k (nth r rs_R []) 0 - nth j exact_vec 0) <=
         atomic_f32_envelope (W - 1)%nat (sum_R_abs (rank_slice_at f32_zero partials j))) /\
    (forall j, (j < D)%nat ->
       Rabs (nth j (reconstruct_sharded rs_R) 0 - nth j exact_vec 0) <=
         atomic_f32_envelope (W - 1)%nat (sum_R_abs (rank_slice_at f32_zero partials j))).
Proof.
  intros W axis shard_len partials D partials_R exact_vec rs_f32 rs_R
         HW Hsh HlenW HlenD Hfin Hwu Hnoov.
  assert (HpR_typed : dist_buf_typed W D DistPartialSum partials_R).
  { unfold dist_buf_typed, partials_R. split; [rewrite length_map; exact HlenW |].
    rewrite Forall_map. apply Forall_forall. intros v Hv.
    rewrite length_map. exact (proj1 (Forall_forall _ _) HlenD v Hv). }
  assert (Hrs_len : length rs_R = W).
  { unfold rs_R, rs_f32. rewrite !length_map, length_seq. reflexivity. }
  assert (Hrs_S : Forall (fun v => length v = shard_len) rs_R).
  { unfold rs_R, rs_f32. apply Forall_forall. intros v Hv.
    apply in_map_iff in Hv as [vf [<- Hvf]].
    apply in_map_iff in Hvf as [r [<- _]].
    rewrite !length_map, length_seq. reflexivity. }
  assert (Hstep_ok : forall r k, (r < W)%nat -> (k < shard_len)%nat ->
    let j := (r * shard_len + k)%nat in
    let xs_j := rank_slice_at f32_zero partials j in
    f32_is_finite (nth k (nth r rs_f32 []) f32_zero) = true /\
    Rabs (nth k (nth r rs_R []) 0 - sum_list_R (rank_slice_at 0 partials_R j)) <=
      atomic_f32_envelope (W - 1)%nat (sum_R_abs xs_j)).
  { intros r k Hr Hk j xs_j.
    assert (Hj_lt : (j < D)%nat) by (unfold j, D; nia).
    assert (Hxs_len : length xs_j = W) by (unfold xs_j; rewrite rank_slice_at_length; exact HlenW).
    assert (Hxs_fin : Forall (fun x => f32_is_finite x = true) xs_j)
      by (eapply Forall_rank_slice_at; eassumption).
    pose proof (linear_ring_f32_allreduce_envelope r xs_j) as Henv.
    rewrite Hxs_len in Henv.
    destruct (Henv HW Hxs_fin Hwu (Hnoov j Hj_lt)) as [Hf_res Herr_res].
    assert (Hnth_f32 : nth k (nth r rs_f32 []) f32_zero = linear_f32_reduce (ring_rotate r xs_j)).
    { unfold rs_f32. rewrite !nth_map_seq by assumption. reflexivity. }
    assert (Hnth_R : nth k (nth r rs_R []) 0 = f32_to_R (linear_f32_reduce (ring_rotate r xs_j))).
    { unfold rs_R.
      rewrite (nth_map_lt _ _ (map f32_to_R) [] [] rs_f32 r)
        by (unfold rs_f32; rewrite length_map, length_seq; exact Hr).
      rewrite <- f32_zero_to_R, map_nth, Hnth_f32. reflexivity. }
    assert (Hsum_eq : sum_list_R (rank_slice_at 0 partials_R j) = sum_R xs_j).
    { unfold partials_R.
      rewrite (rank_slice_at_map f32 R f32_to_R f32_zero 0 partials j f32_zero_to_R).
      apply sum_list_R_map_f32. }
    rewrite Hnth_f32, Hnth_R, Hsum_eq.
    exact (conj Hf_res Herr_res). }
  destruct (reducescatter_preserves_shards_within_bound W axis shard_len partials_R rs_R
              (gamma_f32 (W - 1)%nat)
              ((INR (W - 1)%nat / (1 - INR (W - 1)%nat * u_f32)) * eta_f32)
              HW Hsh HpR_typed Hrs_len Hrs_S)
    as [Htr [Htyp [Hrk Hglob]]].
  - intros r k Hr Hk j.
    destruct (Hstep_ok r k Hr Hk) as [_ Herr].
    unfold atomic_f32_envelope in Herr.
    fold j in Herr. unfold partials_R in *.
    rewrite (rank_slice_at_map f32 R f32_to_R f32_zero 0 partials j f32_zero_to_R) in *.
    rewrite sum_list_R_abs_map_f32. exact Herr.
  - split; [exact Htr |].
    split; [exact Htyp |].
    split.
    + intros r k Hr Hk j.
      destruct (Hstep_ok r k Hr Hk) as [Hfin_rk _].
      split; [exact Hfin_rk |].
      specialize (Hrk r k Hr Hk).
      fold j in Hrk. unfold partials_R in Hrk.
      rewrite (rank_slice_at_map f32 R f32_to_R f32_zero 0 partials j f32_zero_to_R) in Hrk.
      rewrite sum_list_R_abs_map_f32 in Hrk. exact Hrk.
    + intros j Hj.
      specialize (Hglob j Hj).
      unfold partials_R in Hglob.
      rewrite (rank_slice_at_map f32 R f32_to_R f32_zero 0 partials j f32_zero_to_R) in Hglob.
      rewrite sum_list_R_abs_map_f32 in Hglob. exact Hglob.
Qed.

(** *** 3.4 Local GEMM Preservation: Row-Parallel ([DistPartialSum]) & Column-Parallel ([DistSharded]) *)

(** Exact per-rank partial sum for K-sharded row-parallel GEMM:
    rank [r] holds input activation chunk [nth r X_shards []] and column chunk
    [nth r (nth j B_cols_shards []) []] for each output column [j < D]. *)
Definition exact_row_parallel_partials (W D : nat)
    (X_shards : list (list R)) (B_cols_shards : list (list (list R))) : list (list R) :=
  map (fun r =>
    map (fun j => dot_R (nth r X_shards []) (nth r (nth j B_cols_shards []) []))
        (seq 0 D)) (seq 0 W).

Lemma rank_slice_exact_row_parallel : forall W D X_shards B_cols_shards j,
  length X_shards = W ->
  (j < D)%nat ->
  length (nth j B_cols_shards []) = W ->
  rank_slice_at 0 (exact_row_parallel_partials W D X_shards B_cols_shards) j =
  map (fun '(x, b) => dot_R x b) (combine X_shards (nth j B_cols_shards [])).
Proof.
  intros W D X_shards B_cols_shards j HlenX Hj HlenB.
  apply nth_ext with (d := 0) (d' := 0).
  - rewrite rank_slice_at_length. unfold exact_row_parallel_partials.
    rewrite !length_map, length_combine, length_seq, HlenX, HlenB. lia.
  - intros r Hr.
    rewrite rank_slice_at_length in Hr. unfold exact_row_parallel_partials in Hr.
    rewrite length_map, length_seq in Hr.
    unfold rank_slice_at, exact_row_parallel_partials.
    rewrite (nth_map_lt _ _ (fun v => nth j v 0) [] 0 _ r) by (rewrite length_map, length_seq; exact Hr).
    rewrite !nth_map_seq by assumption.
    rewrite map_combine_rank_slice by lia. reflexivity.
Qed.

(** Row-Parallel Local GEMM Preservation:
    1. Exact per-rank partial sums reconstruct the exact unsharded
       [eval_unsharded_ref (RefRowVecMatMul B_cols_full) x_full].
    2. Computed per-rank GEMM partials with local error [<= eps_gemm] satisfy
       [dist_buf_typed W D DistPartialSum comp_partials], provide the exact
       per-coordinate [Forall2] premise required by [gemm_collective_error_compose],
       and reconstruct the unsharded matmul within [INR W * eps_gemm]. *)
Theorem local_gemm_partial_sum_preserves_within_bound :
  forall (W D : nat)
         (X_shards : list (list R))
         (B_cols_shards : list (list (list R)))
         (comp_partials : list (list R))
         (eps_gemm : R),
    let x_full := reconstruct_sharded X_shards in
    let B_cols_full := map reconstruct_sharded B_cols_shards in
    let exact_partials := exact_row_parallel_partials W D X_shards B_cols_shards in
    let exact_ref := eval_unsharded_ref (RefRowVecMatMul B_cols_full) x_full in
    length X_shards = W ->
    length B_cols_shards = D ->
    (forall j, (j < D)%nat ->
       Forall2 (fun x b => length x = length b) X_shards (nth j B_cols_shards [])) ->
    length comp_partials = W ->
    Forall (fun v => length v = D) comp_partials ->
    0 <= eps_gemm ->
    (forall r j, (r < W)%nat -> (j < D)%nat ->
       Rabs (nth j (nth r comp_partials []) 0 -
             dot_R (nth r X_shards []) (nth r (nth j B_cols_shards []) [])) <= eps_gemm) ->
    dist_buf_typed W D DistPartialSum exact_partials /\
    dist_buf_typed W D DistPartialSum comp_partials /\
    reconstruct_partial_sum exact_partials D = exact_ref /\
    (forall j, (j < D)%nat ->
       Forall2 (fun c e => Rabs (c - e) <= eps_gemm)
         (rank_slice_at 0 comp_partials j)
         (rank_slice_at 0 exact_partials j) /\
       sum_list_R (rank_slice_at 0 exact_partials j) = nth j exact_ref 0) /\
    (forall j, (j < D)%nat ->
       Rabs (nth j (reconstruct_partial_sum comp_partials D) 0 - nth j exact_ref 0) <=
         INR W * eps_gemm).
Proof.
  intros W D X_shards B_cols_shards comp_partials eps_gemm
         x_full B_cols_full exact_partials exact_ref
         HlenX HlenB Hsh_lens HlenC HlenCD Heps Hgemm_err.
  assert (Hex_typed : dist_buf_typed W D DistPartialSum exact_partials).
  { unfold dist_buf_typed, exact_partials, exact_row_parallel_partials.
    split; [rewrite length_map, length_seq; reflexivity |].
    apply Forall_forall. intros v Hv.
    apply in_map_iff in Hv as [r [<- _]].
    rewrite length_map, length_seq. reflexivity. }
  assert (Hcomp_typed : dist_buf_typed W D DistPartialSum comp_partials)
    by (exact (conj HlenC HlenCD)).
  assert (Hcoord_exact : forall j, (j < D)%nat ->
    sum_list_R (rank_slice_at 0 exact_partials j) = nth j exact_ref 0).
  { intros j Hj.
    specialize (Hsh_lens j Hj).
    assert (HlenBj : length (nth j B_cols_shards []) = W).
    { rewrite <- HlenX. symmetry. eapply Forall2_length; exact Hsh_lens. }
    unfold exact_partials.
    rewrite rank_slice_exact_row_parallel by assumption.
    rewrite <- (dot_R_concat_partition X_shards (nth j B_cols_shards []) Hsh_lens).
    unfold exact_ref, eval_unsharded_ref.
    rewrite nth_rowvec_matmul_R by (unfold B_cols_full; rewrite length_map; lia).
    unfold B_cols_full, x_full.
    rewrite (nth_map_lt _ _ (@reconstruct_sharded R) [] [] B_cols_shards j) by lia.
    reflexivity. }
  assert (Hrecon_eq : reconstruct_partial_sum exact_partials D = exact_ref).
  { apply nth_ext with (d := 0) (d' := 0).
    - rewrite length_reconstruct_partial_sum.
      unfold exact_ref, eval_unsharded_ref, rowvec_matmul_R, B_cols_full.
      rewrite !length_map. lia.
    - intros j Hj. rewrite length_reconstruct_partial_sum in Hj.
      rewrite nth_reconstruct_partial_sum by exact Hj.
      apply Hcoord_exact; exact Hj. }
  assert (Hfor2 : forall j, (j < D)%nat ->
    Forall2 (fun c e => Rabs (c - e) <= eps_gemm)
      (rank_slice_at 0 comp_partials j)
      (rank_slice_at 0 exact_partials j)).
  { intros j Hj.
    apply forall2_nth_ext with (da := 0) (db := 0).
    - rewrite !rank_slice_at_length, HlenC.
      unfold exact_partials, exact_row_parallel_partials.
      rewrite length_map, length_seq. reflexivity.
    - intros r Hr.
      rewrite rank_slice_at_length, HlenC in Hr.
      unfold rank_slice_at.
      rewrite (nth_map_lt _ _ (fun v => nth j v 0) [] 0 comp_partials r) by lia.
      rewrite (nth_map_lt _ _ (fun v => nth j v 0) [] 0 exact_partials r)
        by (unfold exact_partials, exact_row_parallel_partials; rewrite length_map, length_seq; exact Hr).
      unfold exact_partials, exact_row_parallel_partials.
      rewrite !nth_map_seq by assumption.
      exact (Hgemm_err r j Hr Hj). }
  split; [exact Hex_typed |].
  split; [exact Hcomp_typed |].
  split; [exact Hrecon_eq |].
  split.
  - intros j Hj. exact (conj (Hfor2 j Hj) (Hcoord_exact j Hj)).
  - intros j Hj.
    rewrite nth_reconstruct_partial_sum by exact Hj.
    rewrite <- (Hcoord_exact j Hj).
    pose proof (forall2_sum_diff_bound
                  (rank_slice_at 0 comp_partials j)
                  (rank_slice_at 0 exact_partials j)
                  eps_gemm (Hfor2 j Hj)) as Hbd.
    rewrite rank_slice_at_length in Hbd.
    unfold exact_partials, exact_row_parallel_partials in Hbd.
    rewrite length_map, length_seq in Hbd. exact Hbd.
Qed.

(** Column-Parallel Local GEMM Preservation:
    Replicated input [x_full] multiplied by column-sharded weights [W_col_shards]
    ([W] ranks, each holding [shard_len] output columns) produces [DistSharded]
    whose [reconstruct_sharded] approximates unsharded [x_full @ concat W_col_shards]
    within [eps_gemm] (zero cross-GPU communication error). *)
Theorem local_col_parallel_gemm_preserves_within_bound :
  forall (W axis shard_len : nat)
         (x_full : list R)
         (W_col_shards : list (list (list R)))
         (comp_shards : list (list R))
         (eps_gemm : R),
    let D := (W * shard_len)%nat in
    let W_cols_full := reconstruct_sharded W_col_shards in
    let exact_ref := eval_unsharded_ref (RefRowVecMatMul W_cols_full) x_full in
    (1 <= W)%nat ->
    (1 <= shard_len)%nat ->
    length W_col_shards = W ->
    Forall (fun cols => length cols = shard_len) W_col_shards ->
    length comp_shards = W ->
    Forall (fun v => length v = shard_len) comp_shards ->
    (forall r k, (r < W)%nat -> (k < shard_len)%nat ->
       Rabs (nth k (nth r comp_shards []) 0 -
             dot_R x_full (nth k (nth r W_col_shards []) [])) <= eps_gemm) ->
    dist_buf_typed W D (DistSharded axis (Z.of_nat shard_len)) comp_shards /\
    (forall r k, (r < W)%nat -> (k < shard_len)%nat ->
       let j := (r * shard_len + k)%nat in
       Rabs (nth k (nth r comp_shards []) 0 - nth j exact_ref 0) <= eps_gemm) /\
    (forall j, (j < D)%nat ->
       Rabs (nth j (reconstruct_sharded comp_shards) 0 - nth j exact_ref 0) <= eps_gemm).
Proof.
  intros W axis shard_len x_full W_col_shards comp_shards eps_gemm
         D W_cols_full exact_ref HW Hsh HlenW HcolsS HlenC HcompS Hgemm.
  assert (Hfull_len : length W_cols_full = D).
  { unfold W_cols_full, reconstruct_sharded, D.
    rewrite (length_concat_uniform (list R) shard_len W_col_shards HcolsS), HlenW. reflexivity. }
  assert (Hrk : forall r k, (r < W)%nat -> (k < shard_len)%nat ->
    let j := (r * shard_len + k)%nat in
    Rabs (nth k (nth r comp_shards []) 0 - nth j exact_ref 0) <= eps_gemm).
  { intros r k Hr Hk j.
    assert (Hj_lt : (j < D)%nat) by (unfold j, D; nia).
    unfold exact_ref, eval_unsharded_ref.
    rewrite nth_rowvec_matmul_R by (rewrite Hfull_len; exact Hj_lt).
    unfold W_cols_full, reconstruct_sharded, j.
    rewrite nth_concat_uniform with (shard_len := shard_len) by (assumption || lia).
    exact (Hgemm r k Hr Hk). }
  split.
  - unfold dist_buf_typed. split; [exact HlenC |].
    rewrite Nat2Z.id. split; [lia | split; [reflexivity | exact HcompS]].
  - split; [exact Hrk |].
    intros j Hj.
    set (r := (j / shard_len)%nat).
    set (k := (j mod shard_len)%nat).
    assert (Hr_lt : (r < W)%nat) by (unfold r; apply Nat.Div0.div_lt_upper_bound; unfold D in Hj; lia).
    assert (Hk_lt : (k < shard_len)%nat) by (unfold k; apply Nat.mod_upper_bound; lia).
    assert (Hj_eq : j = (r * shard_len + k)%nat)
      by (unfold r, k; pose proof (Nat.div_mod j shard_len ltac:(lia)); lia).
    unfold reconstruct_sharded. rewrite Hj_eq.
    rewrite nth_concat_uniform with (shard_len := shard_len) by (assumption || lia).
    exact (Hrk r k Hr_lt Hk_lt).
Qed.

(** ** 4. End-to-End Composite Pipeline Value Preservation Theorems *)

(** *** 4.1 Row-Parallel GEMM + ReduceScatter ([DistPartialSum] -> [DistSharded]) *)
Theorem tp_gemm_reducescatter_value_preservation :
  forall (W axis shard_len : nat)
         (X_shards : list (list R))
         (B_cols_shards : list (list (list R)))
         (comp_partials rs_out : list (list R))
         (eps_gemm eps_coll delta_coll : R),
    let D := (W * shard_len)%nat in
    let x_full := reconstruct_sharded X_shards in
    let B_cols_full := map reconstruct_sharded B_cols_shards in
    let exact_partials := exact_row_parallel_partials W D X_shards B_cols_shards in
    let exact_ref := eval_unsharded_ref (RefRowVecMatMul B_cols_full) x_full in
    (1 <= W)%nat ->
    (1 <= shard_len)%nat ->
    0 <= eps_gemm ->
    0 <= eps_coll ->
    0 <= delta_coll ->
    length X_shards = W ->
    length B_cols_shards = D ->
    (forall j, (j < D)%nat ->
       Forall2 (fun x b => length x = length b) X_shards (nth j B_cols_shards [])) ->
    length comp_partials = W ->
    Forall (fun v => length v = D) comp_partials ->
    (forall r j, (r < W)%nat -> (j < D)%nat ->
       Rabs (nth j (nth r comp_partials []) 0 -
             dot_R (nth r X_shards []) (nth r (nth j B_cols_shards []) [])) <= eps_gemm) ->
    length rs_out = W ->
    Forall (fun v => length v = shard_len) rs_out ->
    (forall r k, (r < W)%nat -> (k < shard_len)%nat ->
       let j := (r * shard_len + k)%nat in
       Rabs (nth k (nth r rs_out []) 0 - sum_list_R (rank_slice_at 0 comp_partials j)) <=
         eps_coll * sum_list_R_abs (rank_slice_at 0 comp_partials j) + delta_coll) ->
    collective_transition_valid CollReduceScatter DistPartialSum
      (DistSharded axis (Z.of_nat shard_len)) /\
    dist_buf_typed W D (DistSharded axis (Z.of_nat shard_len)) rs_out /\
    (* Per-rank shard preservation *)
    (forall r k, (r < W)%nat -> (k < shard_len)%nat ->
       let j := (r * shard_len + k)%nat in
       let S_exact_j := sum_list_R_abs (rank_slice_at 0 exact_partials j) in
       Rabs (nth k (nth r rs_out []) 0 - nth j exact_ref 0) <=
         (1 + eps_coll) * (INR W * eps_gemm) + eps_coll * S_exact_j + delta_coll) /\
    (* Reconstructed full-tensor preservation *)
    (forall j, (j < D)%nat ->
       let S_exact_j := sum_list_R_abs (rank_slice_at 0 exact_partials j) in
       Rabs (nth j (reconstruct_sharded rs_out) 0 - nth j exact_ref 0) <=
         (1 + eps_coll) * (INR W * eps_gemm) + eps_coll * S_exact_j + delta_coll).
Proof.
  intros W axis shard_len X_shards B_cols_shards comp_partials rs_out
         eps_gemm eps_coll delta_coll D x_full B_cols_full exact_partials exact_ref
         HW Hsh Heg Hec Hdc HlenX HlenB Hsh_lens HlenC HlenCD Hgemm HrsW HrsS Hrs_err.
  destruct (local_gemm_partial_sum_preserves_within_bound
              W D X_shards B_cols_shards comp_partials eps_gemm
              HlenX HlenB Hsh_lens HlenC HlenCD Heg Hgemm)
    as (_ & Hcomp_typed & _ & Hfor2_exact & _).
  destruct (reducescatter_preserves_shards_within_bound
              W axis shard_len comp_partials rs_out eps_coll delta_coll
              HW Hsh Hcomp_typed HrsW HrsS Hrs_err)
    as [Htr [Hrs_typed _]].
  assert (Hrk_bound : forall r k, (r < W)%nat -> (k < shard_len)%nat ->
    let j := (r * shard_len + k)%nat in
    let S_exact_j := sum_list_R_abs (rank_slice_at 0 exact_partials j) in
    Rabs (nth k (nth r rs_out []) 0 - nth j exact_ref 0) <=
      (1 + eps_coll) * (INR W * eps_gemm) + eps_coll * S_exact_j + delta_coll).
  { intros r k Hr Hk j S_exact_j.
    assert (Hj_lt : (j < D)%nat) by (unfold j, D; nia).
    destruct (Hfor2_exact j Hj_lt) as [Hfor2 Hsum_ex].
    pose proof (gemm_collective_error_compose
                  (rank_slice_at 0 exact_partials j)
                  (rank_slice_at 0 comp_partials j)
                  (nth k (nth r rs_out []) 0)
                  eps_gemm eps_coll delta_coll
                  Heg Hec Hdc Hfor2 (Hrs_err r k Hr Hk)) as Hcomp.
    fold exact_partials in Hsum_ex.
    rewrite Hsum_ex in Hcomp.
    rewrite rank_slice_at_length in Hcomp.
    unfold exact_partials, exact_row_parallel_partials in Hcomp.
    rewrite length_map, length_seq in Hcomp. exact Hcomp. }
  split; [exact Htr |].
  split; [exact Hrs_typed |].
  split; [exact Hrk_bound |].
  intros j Hj S_exact_j.
  set (r := (j / shard_len)%nat).
  set (k := (j mod shard_len)%nat).
  assert (Hr_lt : (r < W)%nat) by (unfold r; apply Nat.Div0.div_lt_upper_bound; unfold D in Hj; lia).
  assert (Hk_lt : (k < shard_len)%nat) by (unfold k; apply Nat.mod_upper_bound; lia).
  assert (Hj_eq : j = (r * shard_len + k)%nat)
    by (unfold r, k; pose proof (Nat.div_mod j shard_len ltac:(lia)); lia).
  unfold reconstruct_sharded. rewrite Hj_eq.
  rewrite nth_concat_uniform with (shard_len := shard_len) by (assumption || lia).
  rewrite <- Hj_eq. unfold S_exact_j. rewrite Hj_eq.
  exact (Hrk_bound r k Hr_lt Hk_lt).
Qed.

(** Concrete FP32 instantiation of Row-Parallel GEMM + Linear Ring ReduceScatter. *)
Theorem tp_gemm_reducescatter_f32_value_preservation :
  forall (W axis shard_len : nat)
         (X_shards : list (list R))
         (B_cols_shards : list (list (list R)))
         (partials_f32 : list (list f32))
         (eps_gemm : R),
    let D := (W * shard_len)%nat in
    let x_full := reconstruct_sharded X_shards in
    let B_cols_full := map reconstruct_sharded B_cols_shards in
    let exact_partials := exact_row_parallel_partials W D X_shards B_cols_shards in
    let exact_ref := eval_unsharded_ref (RefRowVecMatMul B_cols_full) x_full in
    let rs_f32 := map (fun r =>
          map (fun k =>
            linear_f32_reduce (ring_rotate r (rank_slice_at f32_zero partials_f32 (r * shard_len + k))))
            (seq 0 shard_len)) (seq 0 W) in
    let rs_R := map (map f32_to_R) rs_f32 in
    (1 <= W)%nat ->
    (1 <= shard_len)%nat ->
    0 <= eps_gemm ->
    length X_shards = W ->
    length B_cols_shards = D ->
    (forall j, (j < D)%nat ->
       Forall2 (fun x b => length x = length b) X_shards (nth j B_cols_shards [])) ->
    length partials_f32 = W ->
    Forall (fun v => length v = D) partials_f32 ->
    Forall (fun v => Forall (fun x => f32_is_finite x = true) v) partials_f32 ->
    (forall r j, (r < W)%nat -> (j < D)%nat ->
       Rabs (f32_to_R (nth j (nth r partials_f32 []) f32_zero) -
             dot_R (nth r X_shards []) (nth r (nth j B_cols_shards []) [])) <= eps_gemm) ->
    INR (W - 1)%nat * u_f32 < 1 ->
    (forall j, (j < D)%nat ->
       let S_j := sum_R_abs (rank_slice_at f32_zero partials_f32 j) in
       (1 + u_f32) * (S_j + atomic_f32_envelope (W - 1)%nat S_j) + eta_f32 < f32_max_R) ->
    dist_buf_typed W D (DistSharded axis (Z.of_nat shard_len)) rs_R /\
    (forall r k, (r < W)%nat -> (k < shard_len)%nat ->
       let j := (r * shard_len + k)%nat in
       let S_exact_j := sum_list_R_abs (rank_slice_at 0 exact_partials j) in
       f32_is_finite (nth k (nth r rs_f32 []) f32_zero) = true /\
       Rabs (nth k (nth r rs_R []) 0 - nth j exact_ref 0) <=
         (1 + gamma_f32 (W - 1)%nat) * (INR W * eps_gemm) +
         gamma_f32 (W - 1)%nat * S_exact_j +
         (INR (W - 1)%nat / (1 - INR (W - 1)%nat * u_f32)) * eta_f32) /\
    (forall j, (j < D)%nat ->
       let S_exact_j := sum_list_R_abs (rank_slice_at 0 exact_partials j) in
       Rabs (nth j (reconstruct_sharded rs_R) 0 - nth j exact_ref 0) <=
         (1 + gamma_f32 (W - 1)%nat) * (INR W * eps_gemm) +
         gamma_f32 (W - 1)%nat * S_exact_j +
         (INR (W - 1)%nat / (1 - INR (W - 1)%nat * u_f32)) * eta_f32).
Proof.
  intros W axis shard_len X_shards B_cols_shards partials_f32 eps_gemm
         D x_full B_cols_full exact_partials exact_ref rs_f32 rs_R
         HW Hsh Heg HlenX HlenB Hsh_lens HlenP HlenPD Hfin Hgemm Hwu Hnoov.
  set (comp_partials := map (map f32_to_R) partials_f32).
  assert (HlenC : length comp_partials = W) by (unfold comp_partials; rewrite length_map; exact HlenP).
  assert (HlenCD : Forall (fun v => length v = D) comp_partials).
  { unfold comp_partials. rewrite Forall_map. apply Forall_forall. intros v Hv.
    rewrite length_map. exact (proj1 (Forall_forall _ _) HlenPD v Hv). }
  assert (Hgemm_R : forall r j, (r < W)%nat -> (j < D)%nat ->
    Rabs (nth j (nth r comp_partials []) 0 -
          dot_R (nth r X_shards []) (nth r (nth j B_cols_shards []) [])) <= eps_gemm).
  { intros r j Hr Hj. unfold comp_partials.
    rewrite nth_indep with (d' := map f32_to_R []) by (rewrite length_map; lia).
    rewrite map_nth, <- f32_zero_to_R, map_nth. exact (Hgemm r j Hr Hj). }
  destruct (reducescatter_f32_linear_preserves_shards_within_bound
              W axis shard_len partials_f32 HW Hsh HlenP HlenPD Hfin Hwu Hnoov)
    as (_ & Hrs_typed & Hrs_rk & _).
  assert (HrsW : length rs_R = W) by exact (proj1 Hrs_typed).
  assert (HrsS : Forall (fun v => length v = shard_len) rs_R).
  { destruct Hrs_typed as [_ [_ [_ H]]]. rewrite Nat2Z.id in H. exact H. }
  assert (Hec : 0 <= gamma_f32 (W - 1)%nat) by (apply gamma_f32_nonneg; exact Hwu).
  assert (Hdc : 0 <= (INR (W - 1)%nat / (1 - INR (W - 1)%nat * u_f32)) * eta_f32).
  { unfold Rdiv. apply Rmult_le_pos;
      [apply Rmult_le_pos; [apply pos_INR | left; apply Rinv_0_lt_compat; lra]
      |apply Rlt_le, eta_f32_pos]. }
  assert (Hrs_err : forall r k, (r < W)%nat -> (k < shard_len)%nat ->
    let j := (r * shard_len + k)%nat in
    Rabs (nth k (nth r rs_R []) 0 - sum_list_R (rank_slice_at 0 comp_partials j)) <=
      gamma_f32 (W - 1)%nat * sum_list_R_abs (rank_slice_at 0 comp_partials j) +
      (INR (W - 1)%nat / (1 - INR (W - 1)%nat * u_f32)) * eta_f32).
  { intros r k Hr Hk j.
    destruct (Hrs_rk r k Hr Hk) as [_ Hbd].
    assert (Hj_lt : (j < D)%nat) by (unfold j, D; nia).
    rewrite nth_reconstruct_partial_sum in Hbd by exact Hj_lt.
    unfold atomic_f32_envelope in Hbd.
    fold j in Hbd. unfold comp_partials.
    rewrite (rank_slice_at_map f32 R f32_to_R f32_zero 0 partials_f32 j f32_zero_to_R) in *.
    rewrite sum_list_R_abs_map_f32. exact Hbd. }
  destruct (tp_gemm_reducescatter_value_preservation
              W axis shard_len X_shards B_cols_shards comp_partials rs_R
              eps_gemm (gamma_f32 (W - 1)%nat)
              ((INR (W - 1)%nat / (1 - INR (W - 1)%nat * u_f32)) * eta_f32)
              HW Hsh Heg Hec Hdc HlenX HlenB Hsh_lens HlenC HlenCD Hgemm_R HrsW HrsS Hrs_err)
    as (_ & _ & Hrk_end & Hglob_end).
  split; [exact Hrs_typed |].
  split.
  - intros r k Hr Hk j S_exact_j.
    split; [exact (proj1 (Hrs_rk r k Hr Hk)) | exact (Hrk_end r k Hr Hk)].
  - exact Hglob_end.
Qed.

(** *** 4.2 AllGather + Column-Parallel GEMM ([DistSharded] -> [DistReplicated] -> [DistSharded], 0 Collective Error) *)
Theorem tp_allgather_gemm_value_preservation :
  forall (W axis_in in_shard_len axis_out out_shard_len : nat)
         (X_shards : list (list R))
         (W_col_shards : list (list (list R)))
         (comp_out_shards : list (list R))
         (eps_gemm : R),
    let D_in := (W * in_shard_len)%nat in
    let D_out := (W * out_shard_len)%nat in
    let ag_X := allgather_exec X_shards in
    let x_full := reconstruct_sharded X_shards in
    let W_cols_full := reconstruct_sharded W_col_shards in
    let exact_ref := eval_unsharded_ref (RefRowVecMatMul W_cols_full) x_full in
    (1 <= W)%nat ->
    (1 <= in_shard_len)%nat ->
    (1 <= out_shard_len)%nat ->
    length X_shards = W ->
    Forall (fun s => length s = in_shard_len) X_shards ->
    length W_col_shards = W ->
    Forall (fun cols => length cols = out_shard_len) W_col_shards ->
    length comp_out_shards = W ->
    Forall (fun v => length v = out_shard_len) comp_out_shards ->
    (* Each rank [r] multiplies its locally AllGathered activation [nth r ag_X []]
       by its owned weight column shard [nth r W_col_shards []] within [eps_gemm]. *)
    (forall r k, (r < W)%nat -> (k < out_shard_len)%nat ->
       Rabs (nth k (nth r comp_out_shards []) 0 -
             dot_R (nth r ag_X []) (nth k (nth r W_col_shards []) [])) <= eps_gemm) ->
    collective_transition_valid CollAllGather (DistSharded axis_in (Z.of_nat in_shard_len)) DistReplicated /\
    dist_buf_typed W D_in DistReplicated ag_X /\
    dist_buf_typed W D_out (DistSharded axis_out (Z.of_nat out_shard_len)) comp_out_shards /\
    (* Per-rank output shard matches unsharded matmul within [eps_gemm] (0 collective error) *)
    (forall r k, (r < W)%nat -> (k < out_shard_len)%nat ->
       let j := (r * out_shard_len + k)%nat in
       Rabs (nth k (nth r comp_out_shards []) 0 - nth j exact_ref 0) <= eps_gemm) /\
    (* Reconstructed full output tensor matches unsharded matmul within [eps_gemm] *)
    (forall j, (j < D_out)%nat ->
       Rabs (nth j (reconstruct_sharded comp_out_shards) 0 - nth j exact_ref 0) <= eps_gemm).
Proof.
  intros W axis_in in_shard_len axis_out out_shard_len
         X_shards W_col_shards comp_out_shards eps_gemm
         D_in D_out ag_X x_full W_cols_full exact_ref
         HW HinS HoutS HlenX HX_sh HlenW HW_sh HlenC HC_sh Hgemm_ag.
  assert (HX_typed : dist_buf_typed W D_in (DistSharded axis_in (Z.of_nat in_shard_len)) X_shards).
  { unfold dist_buf_typed. split; [exact HlenX |].
    rewrite Nat2Z.id. split; [lia | split; [reflexivity | exact HX_sh]]. }
  pose proof (allgather_reconstructs_exact R 0 axis_in in_shard_len X_shards
                ltac:(rewrite HlenX; exact HW) HinS HX_sh)
    as (Htr_ag & Hag_len & _ & Hag_D & Hag_r & _).
  rewrite HlenX in Hag_len, Hag_D, Hag_r.
  assert (Hgemm_full : forall r k, (r < W)%nat -> (k < out_shard_len)%nat ->
    Rabs (nth k (nth r comp_out_shards []) 0 -
          dot_R x_full (nth k (nth r W_col_shards []) [])) <= eps_gemm).
  { intros r k Hr Hk.
    specialize (Hgemm_ag r k Hr Hk).
    unfold ag_X in Hgemm_ag. rewrite (Hag_r r Hr) in Hgemm_ag. exact Hgemm_ag. }
  destruct (local_col_parallel_gemm_preserves_within_bound
              W axis_out out_shard_len x_full W_col_shards comp_out_shards eps_gemm
              HW HoutS HlenW HW_sh HlenC HC_sh Hgemm_full)
    as [Hout_typed [Hrk_err Hglob_err]].
  split; [exact Htr_ag |].
  split; [exact (conj Hag_len Hag_D) |].
  split; [exact Hout_typed |].
  exact (conj Hrk_err Hglob_err).
Qed.

(** *** 4.3 Fused GEMM + AllReduce + Weighted RMSNorm End-to-End Value Preservation

    Directly bridges [ShardedPipelineProgram.gemm_allreduce_rmsnorm_sharded_pipeline]
    and [CollectiveMultiPrecBounds.gemm_allreduce_rmsnorm_vector_end_to_end]:
    every rank [r < W] computes [RMSNorm(X @ W)] within
      [L_rms * ((1 + eps_coll) * (W * eps_gemm) + eps_coll * S_exact_max + delta_coll) + eps_norm_op]
    of the exact unsharded reference [eval_unsharded_ref (RefSeq (RefRowVecMatMul B_cols_full) (RefRMSNormWeighted w eps_rms)) x_full]! *)
Theorem tp_gemm_allreduce_rmsnorm_value_preservation :
  forall (W D : nat)
         (X_shards : list (list R))
         (B_cols_shards : list (list (list R)))
         (comp_partials ar_out y_hat_ranks : list (list R))
         (w : list R)
         (S_exact_max eps_gemm eps_coll delta_coll eps_rms W_max eps_norm_op : R),
    let x_full := reconstruct_sharded X_shards in
    let B_cols_full := map reconstruct_sharded B_cols_shards in
    let exact_partials := exact_row_parallel_partials W D X_shards B_cols_shards in
    let exact_ref := eval_unsharded_ref
                       (RefSeq (RefRowVecMatMul B_cols_full) (RefRMSNormWeighted w eps_rms))
                       x_full in
    let L_rms := W_max * ((1 + sqrt (INR D)) / sqrt eps_rms) in
    let delta_ga := (1 + eps_coll) * (INR W * eps_gemm) +
                    eps_coll * S_exact_max + delta_coll in
    (1 <= W)%nat ->
    (1 <= D)%nat ->
    0 <= S_exact_max ->
    0 <= eps_gemm ->
    0 <= eps_coll ->
    0 <= delta_coll ->
    0 < eps_rms ->
    0 <= W_max ->
    0 <= eps_norm_op ->
    (* Stage 1: Row-parallel GEMM [DistSharded] x [DistSharded] -> [DistPartialSum] *)
    length X_shards = W ->
    length B_cols_shards = D ->
    (forall j, (j < D)%nat ->
       Forall2 (fun x b => length x = length b) X_shards (nth j B_cols_shards [])) ->
    (forall j, (j < D)%nat ->
       sum_list_R_abs (rank_slice_at 0 exact_partials j) <= S_exact_max) ->
    length comp_partials = W ->
    Forall (fun v => length v = D) comp_partials ->
    (forall r j, (r < W)%nat -> (j < D)%nat ->
       Rabs (nth j (nth r comp_partials []) 0 -
             dot_R (nth r X_shards []) (nth r (nth j B_cols_shards []) [])) <= eps_gemm) ->
    (* Stage 2: AllReduce [DistPartialSum] -> [DistReplicated] *)
    length ar_out = W ->
    Forall (fun v => length v = D) ar_out ->
    (forall r j, (r < W)%nat -> (j < D)%nat ->
       Rabs (nth j (nth r ar_out []) 0 - sum_list_R (rank_slice_at 0 comp_partials j)) <=
         eps_coll * sum_list_R_abs (rank_slice_at 0 comp_partials j) + delta_coll) ->
    (* Stage 3: Local Weighted RMSNorm [DistReplicated] -> [DistReplicated] *)
    (forall i, (i < D)%nat -> Rabs (nth i w 0) <= W_max) ->
    length y_hat_ranks = W ->
    Forall (fun v => length v = D) y_hat_ranks ->
    (forall r i, (r < W)%nat -> (i < D)%nat ->
       Rabs (nth i (nth r y_hat_ranks []) 0 -
             rmsnorm_weighted_coord w (nth r ar_out []) eps_rms i) <= eps_norm_op) ->
    collective_transition_valid CollAllReduce DistPartialSum DistReplicated /\
    dist_buf_typed W D DistReplicated ar_out /\
    dist_buf_typed W D DistReplicated y_hat_ranks /\
    (forall r i, (r < W)%nat -> (i < D)%nat ->
       Rabs (nth i (nth r y_hat_ranks []) 0 - nth i exact_ref 0) <=
         L_rms * delta_ga + eps_norm_op).
Proof.
  intros W D X_shards B_cols_shards comp_partials ar_out y_hat_ranks w
         S_exact_max eps_gemm eps_coll delta_coll eps_rms W_max eps_norm_op
         x_full B_cols_full exact_partials exact_ref L_rms delta_ga
         HW HD HS Heg Hec Hdc Herms HWmax Henop
         HlenX HlenB Hsh_lens Hmass HlenC HlenCD Hgemm HarW HarD Har_err
         Hw_bd HyW HyD Hy_err.
  set (x_exact := eval_unsharded_ref (RefRowVecMatMul B_cols_full) x_full).
  assert (Hx_len : length x_exact = D).
  { unfold x_exact, eval_unsharded_ref, rowvec_matmul_R, B_cols_full.
    rewrite !length_map. exact HlenB. }
  destruct (local_gemm_partial_sum_preserves_within_bound
              W D X_shards B_cols_shards comp_partials eps_gemm
              HlenX HlenB Hsh_lens HlenC HlenCD Heg Hgemm)
    as (_ & Hcomp_typed & _ & Hfor2_exact & _).
  destruct (allreduce_sum_preserves_within_bound
              W D comp_partials ar_out eps_coll delta_coll
              Hcomp_typed HarW HarD Har_err)
    as [Htr_ar [Har_typed _]].
  split; [exact Htr_ar |].
  split; [exact Har_typed |].
  split; [exact (conj HyW HyD) |].
  intros r i Hr Hi.
  assert (Har_r_len : length (nth r ar_out []) = D).
  { pose proof (proj1 (Forall_forall _ _) HarD (nth r ar_out [])) as Hfr.
    apply Hfr. apply nth_In. lia. }
  assert (Hcoords : Forall2 (fun red ex =>
    exists exact_ranks computed_ranks : list R,
      length exact_ranks = W /\
      sum_list_R exact_ranks = ex /\
      sum_list_R_abs exact_ranks <= S_exact_max /\
      Forall2 (fun c e => Rabs (c - e) <= eps_gemm) computed_ranks exact_ranks /\
      Rabs (red - sum_list_R computed_ranks) <=
        eps_coll * sum_list_R_abs computed_ranks + delta_coll)
    (nth r ar_out []) x_exact).
  { apply forall2_nth_ext with (da := 0) (db := 0); [lia |].
    intros j Hj. rewrite Har_r_len in Hj.
    destruct (Hfor2_exact j Hj) as [Hfor2 Hsum_ex].
    exists (rank_slice_at 0 exact_partials j), (rank_slice_at 0 comp_partials j).
    repeat split.
    - rewrite rank_slice_at_length.
      unfold exact_partials, exact_row_parallel_partials.
      rewrite length_map, length_seq. reflexivity.
    - exact Hsum_ex.
    - exact (Hmass j Hj).
    - exact Hfor2.
    - exact (Har_err r j Hr Hj). }
  pose proof (gemm_allreduce_rmsnorm_vector_end_to_end
                W w x_exact (nth r ar_out []) (nth r y_hat_ranks [])
                S_exact_max eps_gemm eps_coll delta_coll eps_rms W_max eps_norm_op i) as Hend.
  rewrite Hx_len in Hend.
  fold L_rms delta_ga in Hend.
  specialize (Hend HD Hi HS Heg Hec Hdc Herms HWmax Henop (Hw_bd i Hi) Hcoords (Hy_err r i Hr Hi)).
  assert (Href_eq : nth i exact_ref 0 = rmsnorm_weighted_coord w x_exact eps_rms i).
  { unfold exact_ref. cbn [eval_unsharded_ref].
    change (rowvec_matmul_R x_full B_cols_full) with x_exact.
    rewrite nth_rmsnorm_weighted_vec by lia. reflexivity. }
  rewrite Href_eq. exact Hend.
Qed.

(** Concrete [W = 8] certification directly linked to
    [ShardedPipelineProgram.gemm_allreduce_rmsnorm_sharded_pipeline_ok] and
    FP32 balanced-tree AllReduce (depth [Nat.log2_up 8 = 3]). *)
Theorem gemm_allreduce_rmsnorm_sharded_pipeline_value_preservation :
  forall (D : nat)
         (X_shards : list (list R))
         (B_cols_shards : list (list (list R)))
         (partials_f32 : list (list f32))
         (y_hat_ranks : list (list R))
         (w : list R)
         (S_exact_max eps_gemm eps_rms W_max eps_norm_op : R),
    let W := spp_world_size gemm_allreduce_rmsnorm_sharded_pipeline in
    let x_full := reconstruct_sharded X_shards in
    let B_cols_full := map reconstruct_sharded B_cols_shards in
    let exact_partials := exact_row_parallel_partials W D X_shards B_cols_shards in
    let exact_ref := eval_unsharded_ref
                       (RefSeq (RefRowVecMatMul B_cols_full) (RefRMSNormWeighted w eps_rms))
                       x_full in
    let reduced_f32 := map (fun j => tree_eval (build_balanced_tree (rank_slice_at f32_zero partials_f32 j))) (seq 0 D) in
    let ar_out := repeat (map f32_to_R reduced_f32) W in
    let L_rms := W_max * ((1 + sqrt (INR D)) / sqrt eps_rms) in
    let delta_ga := (1 + gamma_f32 3%nat) * (INR 8%nat * eps_gemm) +
                    gamma_f32 3%nat * S_exact_max +
                    (INR 7%nat / (1 - INR 3%nat * u_f32)) * eta_f32 in
    (1 <= D)%nat ->
    0 <= S_exact_max ->
    0 <= eps_gemm ->
    0 < eps_rms ->
    0 <= W_max ->
    0 <= eps_norm_op ->
    length X_shards = W ->
    length B_cols_shards = D ->
    (forall j, (j < D)%nat ->
       Forall2 (fun x b => length x = length b) X_shards (nth j B_cols_shards [])) ->
    (forall j, (j < D)%nat ->
       sum_list_R_abs (rank_slice_at 0 exact_partials j) <= S_exact_max) ->
    length partials_f32 = W ->
    Forall (fun v => length v = D) partials_f32 ->
    Forall (fun v => Forall (fun x => f32_is_finite x = true) v) partials_f32 ->
    (forall r j, (r < W)%nat -> (j < D)%nat ->
       Rabs (f32_to_R (nth j (nth r partials_f32 []) f32_zero) -
             dot_R (nth r X_shards []) (nth r (nth j B_cols_shards []) [])) <= eps_gemm) ->
    (forall j, (j < D)%nat ->
       let S_j := sum_R_abs (rank_slice_at f32_zero partials_f32 j) in
       (1 + u_f32) * (S_j + tree_f32_envelope 3%nat 7%nat S_j) + eta_f32 < f32_max_R) ->
    (forall i, (i < D)%nat -> Rabs (nth i w 0) <= W_max) ->
    length y_hat_ranks = W ->
    Forall (fun v => length v = D) y_hat_ranks ->
    (forall r i, (r < W)%nat -> (i < D)%nat ->
       Rabs (nth i (nth r y_hat_ranks []) 0 -
             rmsnorm_weighted_coord w (nth r ar_out []) eps_rms i) <= eps_norm_op) ->
    sharded_pipeline_ok gemm_allreduce_rmsnorm_sharded_pipeline = true /\
    (forall j, (j < D)%nat -> f32_is_finite (nth j reduced_f32 f32_zero) = true) /\
    dist_buf_typed W D DistReplicated y_hat_ranks /\
    (forall r i, (r < W)%nat -> (i < D)%nat ->
       Rabs (nth i (nth r y_hat_ranks []) 0 - nth i exact_ref 0) <=
         L_rms * delta_ga + eps_norm_op).
Proof.
  intros D X_shards B_cols_shards partials_f32 y_hat_ranks w
         S_exact_max eps_gemm eps_rms W_max eps_norm_op
         W x_full B_cols_full exact_partials exact_ref reduced_f32 ar_out L_rms delta_ga
         HD HS Heg Herms HWmax Henop
         HlenX HlenB Hsh_lens Hmass HlenP HlenPD Hfin Hgemm Hnoov
         Hw_bd HyW HyD Hy_err.
  assert (HW_eq : W = 8%nat) by reflexivity.
  assert (H3u : INR 3%nat * u_f32 < 1).
  { unfold u_f32. replace (INR 3%nat) with 3 by (cbn; lra).
    assert (Hle : bpow radix2 (-24) <= bpow radix2 (-2)) by (apply bpow_le; lia).
    assert (Hb2 : bpow radix2 (-2) = / 4) by (cbn; lra).
    lra. }
  assert (Hec : 0 <= gamma_f32 3%nat) by (apply gamma_f32_nonneg; exact H3u).
  assert (Hdc : 0 <= (INR 7%nat / (1 - INR 3%nat * u_f32)) * eta_f32).
  { unfold Rdiv. apply Rmult_le_pos;
      [apply Rmult_le_pos; [apply pos_INR | left; apply Rinv_0_lt_compat; lra]
      |apply Rlt_le, eta_f32_pos]. }
  assert (Hlog8 : Nat.log2_up W = 3%nat) by reflexivity.
  assert (Har_eq : ar_out = map (map f32_to_R) (repeat reduced_f32 W)).
  { unfold ar_out. rewrite map_repeat. reflexivity. }
  destruct (allreduce_sum_f32_tree_preserves_within_bound W D partials_f32
              ltac:(lia) HlenP HlenPD Hfin ltac:(rewrite Hlog8; exact H3u)
              ltac:(rewrite Hlog8; exact Hnoov))
    as (_ & Har_typed & Har_rj).
  fold reduced_f32 in Har_typed, Har_rj.
  rewrite <- Har_eq in Har_typed, Har_rj.
  rewrite Hlog8 in Har_rj.
  set (comp_partials := map (map f32_to_R) partials_f32).
  assert (HlenC : length comp_partials = W) by (unfold comp_partials; rewrite length_map; exact HlenP).
  assert (HlenCD : Forall (fun v => length v = D) comp_partials).
  { unfold comp_partials. rewrite Forall_map. apply Forall_forall. intros v Hv.
    rewrite length_map. exact (proj1 (Forall_forall _ _) HlenPD v Hv). }
  assert (Hgemm_R : forall r j, (r < W)%nat -> (j < D)%nat ->
    Rabs (nth j (nth r comp_partials []) 0 -
          dot_R (nth r X_shards []) (nth r (nth j B_cols_shards []) [])) <= eps_gemm).
  { intros r j Hr Hj. unfold comp_partials.
    rewrite nth_indep with (d' := map f32_to_R []) by (rewrite length_map; lia).
    rewrite map_nth, <- f32_zero_to_R, map_nth. exact (Hgemm r j Hr Hj). }
  assert (Har_err : forall r j, (r < W)%nat -> (j < D)%nat ->
    Rabs (nth j (nth r ar_out []) 0 - sum_list_R (rank_slice_at 0 comp_partials j)) <=
      gamma_f32 3%nat * sum_list_R_abs (rank_slice_at 0 comp_partials j) +
      (INR 7%nat / (1 - INR 3%nat * u_f32)) * eta_f32).
  { intros r j Hr Hj.
    destruct (Har_rj r j Hr Hj) as [_ Hbd].
    rewrite nth_reconstruct_partial_sum in Hbd by exact Hj.
    unfold tree_f32_envelope in Hbd.
    unfold comp_partials.
    rewrite (rank_slice_at_map f32 R f32_to_R f32_zero 0 partials_f32 j f32_zero_to_R) in *.
    rewrite sum_list_R_abs_map_f32. exact Hbd. }
  destruct (tp_gemm_allreduce_rmsnorm_value_preservation
              W D X_shards B_cols_shards comp_partials ar_out y_hat_ranks w
              S_exact_max eps_gemm (gamma_f32 3%nat)
              ((INR 7%nat / (1 - INR 3%nat * u_f32)) * eta_f32)
              eps_rms W_max eps_norm_op
              ltac:(lia) HD HS Heg Hec Hdc Herms HWmax Henop
              HlenX HlenB Hsh_lens Hmass HlenC HlenCD Hgemm_R
              (proj1 Har_typed) (proj2 Har_typed) Har_err
              Hw_bd HyW HyD Hy_err)
    as (_ & _ & Hy_typed & Hy_end).
  split; [exact gemm_allreduce_rmsnorm_sharded_pipeline_ok |].
  split.
  - intros j Hj.
    destruct (Har_rj 0%nat j ltac:(lia) Hj) as [Hf _].
    rewrite nth_repeat_lt in Hf by lia. exact Hf.
  - split; [exact Hy_typed | exact Hy_end].
Qed.
