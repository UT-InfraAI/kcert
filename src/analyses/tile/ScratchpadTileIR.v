(** * Target-Neutral 2D Scratchpad Tile IR and Two-State Numerical Policy.

    Defines a minimal, workload-agnostic 2D [(P, F)] tile-SSA intermediate
    representation shared by AWS Trainium ([trn1@v0], [trn2@v0]) and Google TPU
    ([tpu_v5e@v0], [tpu_v6e@v0]) backends, together with:
    - The two-state numerical policy ([TilePolicyExact] / [TilePolicyBounded])
      and its round-trip parser.
    - Executable policy validation ([tile_ops_policy_okb]) and its soundness
      theorem ([tile_policy_exact_sound]).
    - Static tile-peeling decomposition ([tile_peel_chunks]) with proofs of
      non-emptiness, upper-bound validity, ordering, pairwise disjointness,
      and full coverage of [[0, total)).

    All theorems in this module are proved without axioms or admitted proofs
    (100% [Closed under the global context]). *)

From Stdlib Require Import ZArith.ZArith Strings.String Lists.List
  Arith.PeanoNat Bool.Bool Lia.
Import ListNotations.

(** ** 1. Minimal Two-State Numerical Policy *)

Inductive tile_numerical_policy : Type :=
| TilePolicyExact
| TilePolicyBounded.

Definition tile_numerical_policy_name (pol : tile_numerical_policy) : string :=
  match pol with
  | TilePolicyExact => "exact"%string
  | TilePolicyBounded => "bounded"%string
  end.

Definition parse_tile_numerical_policy (s : string) : option tile_numerical_policy :=
  if String.eqb s "exact"%string then Some TilePolicyExact
  else if String.eqb s "bounded"%string then Some TilePolicyBounded
  else None.

Theorem parse_tile_numerical_policy_roundtrip : forall pol,
  parse_tile_numerical_policy (tile_numerical_policy_name pol) = Some pol.
Proof.
  intros []; reflexivity.
Qed.

Theorem parse_tile_numerical_policy_sound : forall s pol,
  parse_tile_numerical_policy s = Some pol ->
  s = tile_numerical_policy_name pol.
Proof.
  intros s pol H.
  unfold parse_tile_numerical_policy in H.
  destruct (String.eqb s "exact"%string) eqn:E1.
  - apply String.eqb_eq in E1. injection H as <-. exact E1.
  - destruct (String.eqb s "bounded"%string) eqn:E2.
    + apply String.eqb_eq in E2. injection H as <-. exact E2.
    + discriminate.
Qed.

Theorem parse_tile_numerical_policy_rejects_other : forall s,
  s <> "exact"%string ->
  s <> "bounded"%string ->
  parse_tile_numerical_policy s = None.
Proof.
  intros s H1 H2.
  unfold parse_tile_numerical_policy.
  destruct (String.eqb s "exact"%string) eqn:E1.
  - apply String.eqb_eq in E1. contradiction.
  - destruct (String.eqb s "bounded"%string) eqn:E2.
    + apply String.eqb_eq in E2. contradiction.
    + reflexivity.
Qed.

(** ** 2. Target-Neutral 2D [(P, F)] Tile IR *)

Inductive tile_dtype : Type :=
| TileF32
| TileBF16
| TileF8E4M3.

Definition tile_dtype_bytes (dt : tile_dtype) : Z :=
  match dt with
  | TileF32 => 4%Z
  | TileBF16 => 2%Z
  | TileF8E4M3 => 1%Z
  end.

Lemma tile_dtype_bytes_pos : forall dt,
  (0 < tile_dtype_bytes dt)%Z.
Proof.
  intros []; cbn; lia.
Qed.

Inductive tile_reduce_op : Type :=
| TileRedAdd
| TileRedMax.

Inductive tile_bin_op : Type :=
| TileBinAdd
| TileBinSub
| TileBinMul
| TileBinDiv
| TileBinMax
| TileBinMin.

Inductive tile_lut_op : Type :=
| TileLutExp
| TileLutTanh
| TileLutSilu
| TileLutRsqrt
| TileLutRecip.

Inductive tile_exact_uop : Type :=
| TileUnaryNeg
| TileUnaryAbs
| TileUnarySqrt
| TileUnarySquare
| TileUnaryCopy
| TileUnaryCast (to_dt : tile_dtype).

Record tile_shape : Type := {
  ts_p : nat;
  ts_f : nat;
  ts_dtype : tile_dtype
}.

Definition tile_shape_f_bytes (sh : tile_shape) : Z :=
  (Z.of_nat (ts_f sh) * tile_dtype_bytes (ts_dtype sh))%Z.

Definition tile_shape_total_bytes (sh : tile_shape) : Z :=
  (Z.of_nat (ts_p sh) * tile_shape_f_bytes sh)%Z.

Lemma tile_shape_f_bytes_nonneg : forall sh,
  (0 <= tile_shape_f_bytes sh)%Z.
Proof.
  intro sh. unfold tile_shape_f_bytes.
  pose proof (tile_dtype_bytes_pos (ts_dtype sh)).
  nia.
Qed.

Lemma tile_shape_total_bytes_nonneg : forall sh,
  (0 <= tile_shape_total_bytes sh)%Z.
Proof.
  intro sh. unfold tile_shape_total_bytes.
  pose proof (tile_shape_f_bytes_nonneg sh).
  nia.
Qed.

Lemma tile_shape_total_bytes_pos : forall sh,
  (0 < ts_p sh)%nat ->
  (0 < ts_f sh)%nat ->
  (0 < tile_shape_total_bytes sh)%Z.
Proof.
  intros sh Hp Hf.
  unfold tile_shape_total_bytes, tile_shape_f_bytes.
  pose proof (tile_dtype_bytes_pos (ts_dtype sh)).
  nia.
Qed.

Inductive tile_op : Type :=
| ToAllocTile (tid : nat) (sh : tile_shape) (zeroed : bool)
| ToFreeTile (tid : nat)
| ToHbmLoad (dst_tid hbm_arg : nat) (sh : tile_shape) (zero_pad : bool)
| ToHbmStore (hbm_arg src_tid : nat) (sh : tile_shape)
| ToContraction (psum_bank : Z) (lhs_stat_tid rhs_mov_tid : nat)
    (m k n : nat) (in_dt : tile_dtype) (accumulate : bool)
| ToAccumDrain (dst_tid : nat) (psum_bank : Z) (m n : nat)
    (use_scalar_engine : bool)
| ToTranspose (dst_tid : nat) (psum_tmp_bank : Z) (src_tid : nat)
    (rows cols : nat) (dt : tile_dtype) (bit_exact : bool)
| ToRowReduce (dst_tid src_tid : nat) (rop : tile_reduce_op) (p f : nat)
| ToBroadcastRow (dst_tid src_tid : nat) (p f : nat) (dt : tile_dtype)
| ToElemBinary (dst_tid lhs_tid rhs_tid : nat) (bop : tile_bin_op)
    (p f : nat) (dt : tile_dtype)
| ToElemScalar (dst_tid src_tid : nat) (op0 : tile_bin_op)
    (c0_num c0_den : Z) (op1_opt : option (tile_bin_op * Z * Z))
    (p f : nat) (use_scalar_engine : bool)
| ToElemLut (dst_tid src_tid : nat) (lop : tile_lut_op)
    (scale_num scale_den : Z) (p f : nat)
| ToElemUnaryExact (dst_tid src_tid : nat) (uop : tile_exact_uop)
    (p f : nat) (use_scalar_engine : bool)
| ToAffineScan (dst_tid a_tid b_tid init_tid : nat) (p f : nat)
| ToCoreBarrier
| ToFor (trip_count : nat) (body : list tile_op).

Record tile_stage : Type := {
  tst_name : string;
  tst_inputs : list (nat * tile_shape);
  tst_outputs : list (nat * tile_shape);
  tst_m : nat;
  tst_n : nat;
  tst_k : nat;
  tst_batch : nat;
  tst_body : list tile_op
}.

Definition tile_pipeline : Type := list tile_stage.

(** ** 3. Policy Validator and Exact-Policy Soundness *)

Fixpoint tile_op_exact_okb (op : tile_op) : bool :=
  match op with
  | ToContraction _ _ _ _ _ _ _ _ => false
  | ToElemLut _ _ _ _ _ _ _ => false
  | ToTranspose _ _ _ _ _ _ bit_exact => bit_exact
  | ToRowReduce _ _ TileRedAdd _ f => negb (Nat.ltb 1 f)
  | ToFor _ body => forallb tile_op_exact_okb body
  | _ => true
  end.

Definition tile_ops_policy_okb (pol : tile_numerical_policy) (ops : list tile_op) : bool :=
  match pol with
  | TilePolicyBounded => true
  | TilePolicyExact => forallb tile_op_exact_okb ops
  end.

Definition tile_stage_policy_okb (pol : tile_numerical_policy) (st : tile_stage) : bool :=
  tile_ops_policy_okb pol (tst_body st).

Definition tile_pipeline_policy_okb (pol : tile_numerical_policy) (pipe : tile_pipeline) : bool :=
  forallb (tile_stage_policy_okb pol) pipe.

(** Deep membership of a [tile_op] anywhere in an op list (including nested [ToFor] bodies). *)
Inductive tile_op_in_ops (target : tile_op) : list tile_op -> Prop :=
| ToInHere : forall ops,
    In target ops ->
    tile_op_in_ops target ops
| ToInFor : forall trip body ops,
    In (ToFor trip body) ops ->
    tile_op_in_ops target body ->
    tile_op_in_ops target ops.

Definition tile_op_exact_safe (op : tile_op) : Prop :=
  match op with
  | ToContraction _ _ _ _ _ _ _ _ => False
  | ToElemLut _ _ _ _ _ _ _ => False
  | ToTranspose _ _ _ _ _ _ bit_exact => bit_exact = true
  | ToRowReduce _ _ TileRedAdd _ f => (f <= 1)%nat
  | _ => True
  end.

Lemma tile_op_exact_okb_safe : forall op,
  tile_op_exact_okb op = true ->
  tile_op_exact_safe op.
Proof.
  intros op Hok.
  destruct op; cbn in *; try exact I; try discriminate; try exact Hok.
  destruct rop; [|exact I].
  destruct f as [|[|f']]; cbn in Hok; try discriminate; lia.
Qed.

Theorem tile_ops_policy_exact_sound : forall ops op,
  tile_ops_policy_okb TilePolicyExact ops = true ->
  tile_op_in_ops op ops ->
  tile_op_exact_safe op.
Proof.
  intros ops op Hok Hin.
  induction Hin as [ops' Hmem | trip body ops' Hfor Hsub IH].
  - cbn in Hok. rewrite forallb_forall in Hok.
    apply tile_op_exact_okb_safe. apply Hok. exact Hmem.
  - cbn in Hok. rewrite forallb_forall in Hok.
    specialize (Hok (ToFor trip body) Hfor).
    cbn in Hok. apply IH. exact Hok.
Qed.

Theorem tile_policy_exact_sound : forall st op,
  tile_ops_policy_okb TilePolicyExact (tst_body st) = true ->
  tile_op_in_ops op (tst_body st) ->
  tile_op_exact_safe op /\
  (forall bank l r m k n dt acc, op <> ToContraction bank l r m k n dt acc) /\
  (forall d s lop sn sd p f, op <> ToElemLut d s lop sn sd p f) /\
  (forall d tb s r c dt be, op = ToTranspose d tb s r c dt be -> be = true) /\
  (forall d s p f, op = ToRowReduce d s TileRedAdd p f -> (f <= 1)%nat).
Proof.
  intros st op Hok Hin.
  pose proof (tile_ops_policy_exact_sound (tst_body st) op Hok Hin) as Hsafe.
  repeat split.
  - exact Hsafe.
  - intros bank l r m k n dt acc Heq. subst op. exact Hsafe.
  - intros d s lop sn sd p f Heq. subst op. exact Hsafe.
  - intros d tb s r c dt be Heq. subst op. exact Hsafe.
  - intros d s p f Heq. subst op. exact Hsafe.
Qed.

(** ** 4. Static Tile-Peeling Decomposition *)

Section TilePeelChunks.
Open Scope nat_scope.

Definition tile_peel_chunks (total tile : nat) : list (nat * nat) :=
  if Nat.eqb tile 0 then []
  else
    let full := total / tile in
    let rem := total mod tile in
    let full_chunks := map (fun i => (i * tile, tile)) (seq 0 full) in
    if Nat.eqb rem 0 then full_chunks
    else full_chunks ++ [(full * tile, rem)].

Theorem tile_peel_chunks_nonempty : forall total tile,
  0 < total ->
  0 < tile ->
  tile_peel_chunks total tile <> [].
Proof.
  intros total tile Htot Htile.
  unfold tile_peel_chunks.
  destruct (Nat.eqb_spec tile 0) as [->|_]; [lia|].
  pose proof (Nat.div_mod total tile ltac:(lia)) as Hdm.
  destruct (Nat.eqb_spec (total mod tile) 0) as [Hrem|Hrem].
  - assert (Hfull : 0 < total / tile) by nia.
    destruct (total / tile) as [|k]; [lia|].
    cbn. discriminate.
  - intro Hnil. apply app_eq_nil in Hnil as [_ Htail]. discriminate.
Qed.

Theorem tile_peel_chunks_bounds : forall total tile off len,
  0 < tile ->
  In (off, len) (tile_peel_chunks total tile) ->
  1 <= len <= tile /\ off + len <= total.
Proof.
  intros total tile off len Htile Hin.
  unfold tile_peel_chunks in Hin.
  destruct (Nat.eqb_spec tile 0) as [->|_]; [lia|].
  pose proof (Nat.div_mod total tile ltac:(lia)) as Hdm.
  pose proof (Nat.mod_upper_bound total tile ltac:(lia)) as Hmod.
  destruct (Nat.eqb_spec (total mod tile) 0) as [Hrem|Hrem].
  - apply in_map_iff in Hin. destruct Hin as [i [Heq Hseq]].
    apply in_seq in Hseq. inversion Heq; subst. nia.
  - apply in_app_iff in Hin. destruct Hin as [Hfull|Htail].
    + apply in_map_iff in Hfull. destruct Hfull as [i [Heq Hseq]].
      apply in_seq in Hseq. inversion Heq; subst. nia.
    + cbn in Htail. destruct Htail as [Heq|[]].
      inversion Heq; subst. nia.
Qed.

Local Lemma nth_map_seq_peel : forall {A : Type} (f : nat -> A) len i d,
  i < len ->
  nth i (map f (seq 0 len)) d = f i.
Proof.
  intros A f len i d Hi.
  rewrite nth_indep with (d' := f 0); [|rewrite length_map, length_seq; exact Hi].
  rewrite map_nth, seq_nth; [reflexivity|exact Hi].
Qed.

Theorem tile_peel_chunks_ordered : forall total tile i1 i2,
  0 < tile ->
  i1 < i2 ->
  i2 < length (tile_peel_chunks total tile) ->
  let '(o1, l1) := nth i1 (tile_peel_chunks total tile) (0, 0) in
  let '(o2, l2) := nth i2 (tile_peel_chunks total tile) (0, 0) in
  o1 + l1 <= o2.
Proof.
  intros total tile i1 i2 Htile Hlt Hlen.
  unfold tile_peel_chunks in *.
  destruct (Nat.eqb_spec tile 0) as [->|_]; [lia|].
  set (full := total / tile) in *.
  set (rem := total mod tile) in *.
  destruct (Nat.eqb_spec rem 0) as [Hrem|Hrem].
  - rewrite length_map, length_seq in Hlen.
    rewrite !nth_map_seq_peel by lia. nia.
  - rewrite length_app, length_map, length_seq in Hlen. cbn [length] in Hlen.
    rewrite app_nth1 by (rewrite length_map, length_seq; lia).
    rewrite nth_map_seq_peel by lia.
    destruct (Nat.lt_ge_cases i2 full) as [Hi2|Hi2].
    + rewrite app_nth1 by (rewrite length_map, length_seq; lia).
      rewrite nth_map_seq_peel by lia. nia.
    + rewrite app_nth2 by (rewrite length_map, length_seq; lia).
      rewrite length_map, length_seq.
      replace (i2 - full) with 0 by lia. cbn [nth]. nia.
Qed.

Theorem tile_peel_chunks_disjoint : forall total tile i1 i2 x,
  0 < tile ->
  i1 <> i2 ->
  i1 < length (tile_peel_chunks total tile) ->
  i2 < length (tile_peel_chunks total tile) ->
  let '(o1, l1) := nth i1 (tile_peel_chunks total tile) (0, 0) in
  let '(o2, l2) := nth i2 (tile_peel_chunks total tile) (0, 0) in
  ~ (o1 <= x < o1 + l1 /\ o2 <= x < o2 + l2).
Proof.
  intros total tile i1 i2 x Htile Hneq H1 H2.
  destruct (Nat.lt_ge_cases i1 i2) as [Hlt|Hge].
  - pose proof (tile_peel_chunks_ordered total tile i1 i2 Htile Hlt H2) as Hord.
    destruct (nth i1 (tile_peel_chunks total tile) (0, 0)) as [o1 l1].
    destruct (nth i2 (tile_peel_chunks total tile) (0, 0)) as [o2 l2].
    lia.
  - assert (Hgt : i2 < i1) by lia.
    pose proof (tile_peel_chunks_ordered total tile i2 i1 Htile Hgt H1) as Hord.
    destruct (nth i1 (tile_peel_chunks total tile) (0, 0)) as [o1 l1].
    destruct (nth i2 (tile_peel_chunks total tile) (0, 0)) as [o2 l2].
    lia.
Qed.

Theorem tile_peel_chunks_complete : forall total tile x,
  0 < tile ->
  x < total ->
  exists off len,
    In (off, len) (tile_peel_chunks total tile) /\
    off <= x < off + len.
Proof.
  intros total tile x Htile Hx.
  unfold tile_peel_chunks.
  destruct (Nat.eqb_spec tile 0) as [->|_]; [lia|].
  pose proof (Nat.div_mod total tile ltac:(lia)) as Hdm.
  pose proof (Nat.mod_upper_bound total tile ltac:(lia)) as Hmod.
  pose proof (Nat.div_mod x tile ltac:(lia)) as Hxdm.
  pose proof (Nat.mod_upper_bound x tile ltac:(lia)) as Hxmod.
  destruct (Nat.lt_ge_cases (x / tile) (total / tile)) as [Hlt|Hge].
  - exists ((x / tile) * tile), tile. split.
    + destruct (Nat.eqb (total mod tile) 0).
      * apply in_map_iff. exists (x / tile). split; [reflexivity|apply in_seq; lia].
      * apply in_app_iff. left. apply in_map_iff. exists (x / tile).
        split; [reflexivity|apply in_seq; lia].
    + nia.
  - assert (Hq : x / tile = total / tile) by nia.
    assert (Hrem : total mod tile <> 0) by nia.
    destruct (Nat.eqb_spec (total mod tile) 0) as [Hz|_]; [contradiction|].
    exists ((total / tile) * tile), (total mod tile). split.
    + apply in_app_iff. right. left. reflexivity.
    + nia.
Qed.

Local Lemma fold_right_add_app : forall l1 l2,
  fold_right Nat.add 0 (l1 ++ l2) = fold_right Nat.add 0 l1 + fold_right Nat.add 0 l2.
Proof.
  induction l1 as [|a l1 IH]; intro l2; cbn; [lia|rewrite IH; lia].
Qed.

Local Lemma fold_right_add_const_seq : forall c start len,
  fold_right Nat.add 0 (map (fun _ => c) (seq start len)) = len * c.
Proof.
  intros c start len. revert start.
  induction len as [|len IH]; intro start; cbn; [lia|rewrite IH; lia].
Qed.

Theorem tile_peel_chunks_sum_lengths : forall total tile,
  0 < tile ->
  fold_right Nat.add 0 (map snd (tile_peel_chunks total tile)) = total.
Proof.
  intros total tile Htile.
  unfold tile_peel_chunks.
  destruct (Nat.eqb_spec tile 0) as [->|_]; [lia|].
  pose proof (Nat.div_mod total tile ltac:(lia)) as Hdm.
  destruct (Nat.eqb_spec (total mod tile) 0) as [Hrem|Hrem].
  - rewrite map_map. cbn [snd]. rewrite fold_right_add_const_seq. nia.
  - rewrite map_app, fold_right_add_app, map_map. cbn [map snd fold_right].
    rewrite fold_right_add_const_seq. nia.
Qed.

End TilePeelChunks.
