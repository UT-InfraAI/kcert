(** * Inductive Verified Scratchpad Allocators over [TileProgramIR].

    Layer 1 ([Kcert.Analyses.tile], 0 TCB). Imports ONLY [Stdlib.*],
    [Kcert.Spec.*], and [Kcert.Analyses.*]. Zero axioms, zero [Admitted],
    zero [Reals] (100% [Closed under the global context]).

    Provides O(|body|) inductive 1-iteration scratchpad allocators (with NO
    trip-count unrolling, supporting symbolic and arbitrarily large loops):
    1. **Trainium 64B-Aligned 2D SBUF & 8-Bank PSUM Allocator**
       ([allocate_trn_tile_program]):
       - First-fit 64B-aligned [sbuf_f_byte_start] placement across live SBUF
         tiles with exact (unpadded) [sbuf_f_byte_len = tile_dims_prod f_dims *
         tile_dtype_bytes dt] matching [NkiAtomicPrinter.NsSbufAlloc] and
         [NsSbufAllocNd], and immediate reuse on [TsFreeTile].
       - Unique placement per [tid] (rejecting duplicate [tid] reuse).
       - Inductive 1-iteration [trn_lifecycle_stepb] checking over [TsFor] and
         sequential [TsIf] branches matching [NkiAtomicPrinter.extract_nki_lifecycle].
       - Full asymmetric engine-port legality and LNC core gating.
       - Closed soundness ([allocate_trn_tile_program_sound]) and NCv2 -> NCv3
         forward compatibility ([allocate_trn_tile_program_ncv2_to_ncv3]).
    2. **TPU Monotonic 4096B-Aligned VMEM & 8-Semaphore DMA Allocator**
       ([allocate_tpu_tile_program]):
       - Enforces top-level-only [TsAllocTile], 1D/2D shapes only, MXU geometry
         within [tpu_mxu_dim gen], and rejects unsupported ops ([TsIf],
         [TsCoreBarrier], [TsActReduce], [TsCausalMask], [TsAffineScan]).
       - Monotonic 4096B-aligned bump allocation (never reusing freed VMEM
         ranges) guaranteeing global pairwise non-overlap across all allocated
         [tpu_vmem_buf]s.
       - Inductive 1-iteration [tpu_dma_stepb] checking matching
         [MosaicAtomicPrinter.extract_mosaic_dma].
       - Closed soundness ([allocate_tpu_tile_program_sound]) and v5e -> v6e
         forward compatibility ([allocate_tpu_tile_program_v5e_to_v6e]).
    3. **Unified Target-Dispatched Allocator** ([allocate_tile_program] and
       [allocate_tile_program_sound]). *)

From Stdlib Require Import ZArith.ZArith Strings.String Lists.List
  Arith.PeanoNat Bool.Bool Lia.
From Kcert.Spec.target Require Import
  TrnScratchpad TrnTileLifecycle TpuScratchpad TpuDmaLifecycle.
From Kcert.Spec.profiles.trn1_v0 Require Import Limits.
From Kcert.Spec.profiles.trn2_v0 Require Import Limits.
From Kcert.Analyses.trainium Require Import
  TrnLifecycleTheory Trn2ExtensionsTheory.
From Kcert.Analyses.tpu Require Import TpuDmaLifecycleTheory.
From Kcert.Analyses.tile Require Import
  ScratchpadTileIR TileSchedulePasses TileScratchpadAlloc TileProgramIR.
Import ListNotations.
Open Scope Z_scope.

(** ** 1. Concrete Placement Types & Generic Map/List Lemmas *)

Definition trn_tile_placement : Type := list (nat * trn_sbuf_rect).
Definition tpu_tile_placement : Type := list (nat * tpu_vmem_buf).

Inductive tile_program_placement : Type :=
| PlTrn (pl : trn_tile_placement)
| PlTpu (pl : tpu_tile_placement).

Fixpoint lookup_tid_assoc {A : Type} (pl : list (nat * A)) (tid : nat) : option A :=
  match pl with
  | [] => None
  | (i, v) :: rest => if Nat.eqb i tid then Some v else lookup_tid_assoc rest tid
  end.

Definition lookup_trn_placement (pl : trn_tile_placement) (tid : nat)
    : option trn_sbuf_rect :=
  lookup_tid_assoc pl tid.

Definition lookup_tpu_placement (pl : tpu_tile_placement) (tid : nat)
    : option tpu_vmem_buf :=
  lookup_tid_assoc pl tid.

Local Lemma lookup_tid_assoc_none_not_in : forall {A : Type} (pl : list (nat * A)) tid,
  lookup_tid_assoc pl tid = None ->
  ~ In tid (map fst pl).
Proof.
  intros A pl tid.
  induction pl as [|[i v] rest IH]; cbn; intro H; [tauto|].
  destruct (Nat.eqb_spec i tid) as [->|Hne]; [discriminate|].
  intros [Heq | Hin]; [congruence | exact (IH H Hin)].
Qed.

Local Lemma lookup_tid_assoc_some_in : forall {A : Type} (pl : list (nat * A)) tid v,
  lookup_tid_assoc pl tid = Some v ->
  In (tid, v) pl.
Proof.
  intros A pl tid v.
  induction pl as [|[i x] rest IH]; cbn; intro H; [discriminate|].
  destruct (Nat.eqb_spec i tid) as [->|Hne].
  - injection H as <-. left. reflexivity.
  - right. exact (IH H).
Qed.

Local Lemma in_nodup_lookup_tid_assoc : forall {A : Type} (pl : list (nat * A)) tid v,
  NoDup (map fst pl) ->
  In (tid, v) pl ->
  lookup_tid_assoc pl tid = Some v.
Proof.
  intros A pl tid v Hnd Hin.
  induction pl as [|[i x] rest IH]; [inversion Hin|].
  cbn in Hnd. inversion Hnd as [|? ? Hnotin Hnd']; subst.
  cbn. destruct (Nat.eqb_spec i tid) as [->|Hne].
  - destruct Hin as [Heq | Hin].
    + injection Heq as ->. reflexivity.
    + exfalso. apply Hnotin. change tid with (fst (tid, v)). apply in_map. exact Hin.
  - destruct Hin as [Heq | Hin].
    + injection Heq as Heq _. congruence.
    + exact (IH Hnd' Hin).
Qed.

Local Lemma nodup_map_fst_rev : forall {A : Type} (pl : list (nat * A)),
  NoDup (map fst pl) ->
  NoDup (map fst (rev pl)).
Proof.
  intros A pl Hnd.
  rewrite map_rev. apply NoDup_rev. exact Hnd.
Qed.

Local Lemma ForallOrdPairs_app : forall {A : Type} (R : A -> A -> Prop) l1 l2,
  ForallOrdPairs R l1 ->
  ForallOrdPairs R l2 ->
  (forall x y, In x l1 -> In y l2 -> R x y) ->
  ForallOrdPairs R (l1 ++ l2).
Proof.
  intros A R l1 l2 H1 H2 Hcross.
  induction H1 as [|a rest Hall Hord IH]; cbn; [exact H2|].
  constructor.
  - apply Forall_app. split; [exact Hall|].
    apply Forall_forall. intros y Hy.
    apply Hcross; [left; reflexivity | exact Hy].
  - apply IH. intros x y Hx Hy. apply Hcross; [right; exact Hx | exact Hy].
Qed.

Local Lemma ForallOrdPairs_rev_sym : forall {A : Type} (R : A -> A -> Prop) l,
  (forall x y, R x y -> R y x) ->
  ForallOrdPairs R l ->
  ForallOrdPairs R (rev l).
Proof.
  intros A R l Hsym Hord.
  induction Hord as [|a rest Hall Hord IH]; cbn; [constructor|].
  apply ForallOrdPairs_app; [exact IH | constructor; constructor |].
  intros x y Hx Hy.
  cbn in Hy. destruct Hy as [<- | []].
  apply in_rev in Hx.
  apply Hsym. rewrite Forall_forall in Hall. exact (Hall x Hx).
Qed.

Local Lemma trn_lifecycle_run_app : forall gen limit ops1 ops2 st,
  trn_lifecycle_run gen limit st (ops1 ++ ops2) =
  match trn_lifecycle_run gen limit st ops1 with
  | Some st1 => trn_lifecycle_run gen limit st1 ops2
  | None => None
  end.
Proof.
  intros gen limit ops1.
  induction ops1 as [|op rest IH]; intros ops2 st; cbn; [reflexivity|].
  destruct (trn_lifecycle_stepb gen limit st op) as [st1|]; [apply IH | reflexivity].
Qed.

Local Lemma tpu_dma_run_app : forall limit ops1 ops2 st,
  tpu_dma_run limit st (ops1 ++ ops2) =
  match tpu_dma_run limit st ops1 with
  | Some st1 => tpu_dma_run limit st1 ops2
  | None => None
  end.
Proof.
  intros limit ops1.
  induction ops1 as [|op rest IH]; intros ops2 st; cbn; [reflexivity|].
  destruct (tpu_dma_stepb limit st op) as [st1|]; [apply IH | reflexivity].
Qed.

(** ** 2. Trainium 64B-Aligned Inductive SBUF & PSUM Allocator *)

Definition align64_z (n : Z) : Z :=
  if n <=? 0 then 0
  else ((n + 63) / 64) * 64.

Lemma align64_z_mod : forall n,
  Z.modulo (align64_z n) 64 = 0.
Proof.
  intro n. unfold align64_z.
  destruct (n <=? 0); [reflexivity | apply Z.mod_mul; lia].
Qed.

Lemma align64_z_ge : forall n,
  0 <= n -> n <= align64_z n.
Proof.
  intro n. unfold align64_z.
  destruct (n <=? 0) eqn:Hle; intro Hnn.
  - apply Z.leb_le in Hle. lia.
  - apply Z.leb_gt in Hle.
    pose proof (Z.div_mod (n + 63) 64 ltac:(lia)) as Hdm.
    pose proof (Z.mod_pos_bound (n + 63) 64 ltac:(lia)) as Hmb.
    lia.
Qed.

Definition trn_first_fit_aligned64 (limit p_len f_len : Z)
    (live : list (nat * trn_sbuf_rect * bool)) : option Z :=
  let live_rects := map (fun entry => match entry with (i, r, _) => (i, r) end) live in
  let cands :=
    0 :: map (fun entry =>
                match entry with
                | (_, r, _) => align64_z (sbuf_f_byte_start r + sbuf_f_byte_len r)
                end) live in
  first_fit_fold (trn_candidate_fits p_len f_len live_rects) limit cands.

Local Lemma first_fit_fold_some_in_and_fits :
  forall (fits : Z -> Z -> bool) lim cands r,
    first_fit_fold fits lim cands = Some r ->
    In r cands /\ fits lim r = true.
Proof.
  intros fits lim cands r H.
  unfold first_fit_fold in H.
  assert (Hacc : forall xs b x,
            fold_left (first_fit_step fits lim) xs (Some b) = Some x ->
            x = b \/ (In x xs /\ fits lim x = true)).
  { intros xs. induction xs as [|c rest IH]; intros b x Hx; cbn in Hx.
    - injection Hx as <-. left. reflexivity.
    - unfold first_fit_step in Hx.
      destruct (fits lim c) eqn:Hc.
      + apply IH in Hx as [Heq | [Hin Hfit]].
        * destruct (Z.le_gt_cases b c);
            [left; lia | right; split; [left; lia | replace x with c by lia; exact Hc]].
        * right. split; [right; exact Hin | exact Hfit].
      + apply IH in Hx as [Heq | [Hin Hfit]];
          [left; exact Heq | right; split; [right; exact Hin | exact Hfit]]. }
  induction cands as [|c rest IH]; cbn in H; [discriminate|].
  unfold first_fit_step in H.
  destruct (fits lim c) eqn:Hc.
  - apply Hacc in H as [Heq | [Hin Hfit]].
    + subst r. split; [left; reflexivity | exact Hc].
    + split; [right; exact Hin | exact Hfit].
  - apply IH in H as [Hin Hfit].
    split; [right; exact Hin | exact Hfit].
Qed.

Lemma trn_first_fit_aligned64_spec : forall limit p_len f_len live f_start,
  trn_first_fit_aligned64 limit p_len f_len live = Some f_start ->
  trn_sbuf_rect_validb limit
    {| sbuf_p_start := 0; sbuf_p_len := p_len;
       sbuf_f_byte_start := f_start; sbuf_f_byte_len := f_len |} = true /\
  Z.modulo f_start 64 = 0.
Proof.
  intros limit p_len f_len live f_start H.
  unfold trn_first_fit_aligned64 in H.
  apply first_fit_fold_some_in_and_fits in H as [Hin Hfit].
  unfold trn_candidate_fits in Hfit.
  apply Bool.andb_true_iff in Hfit as [Hval _].
  split; [exact Hval|].
  destruct Hin as [<- | Hin]; [reflexivity|].
  apply in_map_iff in Hin as [[[i r] z] [<- _]].
  apply align64_z_mod.
Qed.

Lemma trn_first_fit_aligned64_mono : forall l1 l2 p_len f_len live x,
  l1 <= l2 ->
  trn_first_fit_aligned64 l1 p_len f_len live = Some x ->
  trn_first_fit_aligned64 l2 p_len f_len live = Some x.
Proof.
  intros l1 l2 p_len f_len live x Hle H1.
  unfold trn_first_fit_aligned64 in *.
  eapply first_fit_fold_mono; [| |exact H1].
  - intros c Hc. unfold trn_candidate_fits in *.
    rewrite Bool.andb_true_iff in Hc |- *. destruct Hc as [Hv Hd].
    split; [eapply trn_sbuf_rect_validb_mono; eassumption | exact Hd].
  - intros c y Hc Hy Hlt. unfold trn_candidate_fits in *.
    rewrite Bool.andb_true_iff in Hc, Hy |- *.
    destruct Hc as [Hvc Hdc], Hy as [Hvy _].
    split; [|exact Hdc].
    unfold trn_sbuf_rect_validb in *. cbn in *.
    repeat rewrite Bool.andb_true_iff in *.
    repeat rewrite Z.leb_le in *.
    repeat rewrite Z.ltb_lt in *.
    lia.
Qed.

Definition trn_gen_is_v3b (gen : trn_nc_gen) : bool :=
  match gen with
  | TrnNCv3 => true
  | TrnNCv2 => false
  end.

Definition trn_lnc_cores_legalb (gen : trn_nc_gen) (cores : Z) : bool :=
  match gen with
  | TrnNCv2 => Z.eqb cores 1
  | TrnNCv3 => Z.eqb cores 1 || Z.eqb cores 2
  end.

Definition trn_drain_lifecycle_op (bank : Z) (scale_opt : option tile_scalar) (use_se : bool)
    : trn_lifecycle_op :=
  match scale_opt, use_se with
  | Some _, false => OpPsumDrain bank TrnVector (TrnOpTensorScalar TrnPsum TrnSbuf)
  | Some _, true  => OpPsumDrain bank TrnScalar TrnOpDmaLoad
  | None, false   => OpPsumDrain bank TrnVector TrnOpTensorCopy
  | None, true    => OpPsumDrain bank TrnScalar (TrnOpActivation TrnPsum TrnSbuf)
  end.

Fixpoint trn_tile_stmt_ports_legalb (gen : trn_nc_gen) (st : tile_stmt) {struct st} : bool :=
  match st with
  | TsAllocTile _ _ _ _ _ false | TsFreeTile _ | TsLet _ _ => true
  | TsAllocTile _ _ _ _ _ true | TsZeroTile _ _ =>
      trn_port_legalb gen TrnVector TrnOpMemset
  | TsAllocAccum bank _ p_dim f_dim =>
      trn_psum_bank_validb bank &&
      (0 <? Z.of_nat p_dim) && (Z.of_nat p_dim <=? trn_sbuf_partitions) &&
      (0 <? Z.of_nat f_dim) && (Z.of_nat f_dim <=? trn_psum_bank_fp32_elems)
  | TsFor _ _ _ _ _ body => forallb (trn_tile_stmt_ports_legalb gen) body
  | TsIf _ tb eb =>
      forallb (trn_tile_stmt_ports_legalb gen) tb &&
      forallb (trn_tile_stmt_ports_legalb gen) eb
  | TsHbmLoad _ _ _ _ zero_pad =>
      trn_port_legalb gen TrnDma TrnOpDmaLoad &&
      (if zero_pad then trn_port_legalb gen TrnVector TrnOpMemset else true)
  | TsHbmStore _ _ _ _ => trn_port_legalb gen TrnDma TrnOpDmaStore
  | TsContraction bank _ _ _ _ _ _ _ _ double_row =>
      trn_psum_bank_validb bank &&
      trn_port_legalb gen TrnTensor TrnOpMatmul &&
      (negb double_row || trn_gen_is_v3b gen)
  | TsAccumDrain _ bank _ _ _ scale_opt use_se =>
      trn_psum_bank_validb bank &&
      match scale_opt, use_se with
      | Some _, false => trn_port_legalb gen TrnVector (TrnOpTensorScalar TrnPsum TrnSbuf)
      | Some _, true  => false
      | None, false   => trn_port_legalb gen TrnVector TrnOpTensorCopy
      | None, true    => trn_port_legalb gen TrnScalar (TrnOpActivation TrnPsum TrnSbuf)
      end
  | TsTranspose tmp_bank _ _ _ _ _ _ bit_exact =>
      let use_te := negb bit_exact in
      trn_psum_bank_validb tmp_bank &&
      trn_port_legalb gen (if use_te then TrnTensor else TrnVector)
        (TrnOpTranspose bit_exact) &&
      trn_port_legalb gen TrnVector TrnOpTensorCopy
  | TsRowReduce _ _ _ _ _ _ =>
      trn_port_legalb gen TrnVector (TrnOpTensorReduce TrnSbuf TrnSbuf)
  | TsBroadcastRow _ _ _ _ _ =>
      trn_port_legalb gen TrnVector TrnOpTensorCopy
  | TsElemBinary _ _ _ _ _ =>
      trn_port_legalb gen TrnVector (TrnOpTensorTensor TrnSbuf TrnSbuf TrnSbuf)
  | TsElemScalar _ _ _ _ _ use_se _ =>
      let '(eng, pop) := trn_elem_scalar_port use_se in
      trn_port_legalb gen eng pop
  | TsFillScalar _ _ _ =>
      trn_port_legalb gen TrnVector TrnOpMemset
  | TsElemLut _ _ lop _ _ use_ve_recip _ =>
      match lop, use_ve_recip with
      | TileLutRecip, true => trn_port_legalb gen TrnVector (TrnOpTensorScalar TrnSbuf TrnSbuf)
      | _, _ => trn_port_legalb gen TrnScalar (TrnOpActivation TrnSbuf TrnSbuf)
      end
  | TsElemUnaryExact _ _ uop use_se _ =>
      let '(eng, pop) := trn_elem_unary_port uop use_se in
      trn_port_legalb gen eng pop
  | TsActReduce _ _ _ _ _ _ =>
      trn_port_legalb gen TrnScalar (TrnOpActivation TrnSbuf TrnSbuf)
  | TsCausalMask _ _ _ _ _ =>
      trn_port_legalb gen TrnGpSimd (TrnOpTensorScalar TrnSbuf TrnSbuf)
  | TsAffineScan _ _ _ _ _ _ _ _ =>
      trn_port_legalb gen TrnVector (TrnOpTensorTensor TrnSbuf TrnSbuf TrnSbuf)
  | TsCoreBarrier _ => trn_gen_is_v3b gen
  end.

Definition trn_tile_stmts_ports_legalb (gen : trn_nc_gen) (stmts : list tile_stmt) : bool :=
  forallb (trn_tile_stmt_ports_legalb gen) stmts.

Local Fixpoint trn_tile_stmt_ports_legalb_ncv2_to_ncv3 (st : tile_stmt) {struct st} :
  trn_tile_stmt_ports_legalb TrnNCv2 st = true ->
  trn_tile_stmt_ports_legalb TrnNCv3 st = true.
Proof.
  destruct st; cbn; intro H; try exact H; try reflexivity.
  - induction body as [|hd tl IH]; cbn in *; [reflexivity|].
    apply Bool.andb_true_iff in H as [H1 H2].
    apply Bool.andb_true_iff. split;
      [apply trn_tile_stmt_ports_legalb_ncv2_to_ncv3; exact H1 | apply IH; exact H2].
  - apply Bool.andb_true_iff in H as [Ht He].
    apply Bool.andb_true_iff. split.
    + induction then_b as [|hd tl IH]; cbn in *; [reflexivity|].
      apply Bool.andb_true_iff in Ht as [H1 H2].
      apply Bool.andb_true_iff. split;
        [apply trn_tile_stmt_ports_legalb_ncv2_to_ncv3; exact H1 | apply IH; exact H2].
    + induction else_b as [|hd tl IH]; cbn in *; [reflexivity|].
      apply Bool.andb_true_iff in He as [H1 H2].
      apply Bool.andb_true_iff. split;
        [apply trn_tile_stmt_ports_legalb_ncv2_to_ncv3; exact H1 | apply IH; exact H2].
  - destruct double_row; cbn in *;
      [rewrite Bool.andb_false_r in H; discriminate | exact H].
  - destruct bit_exact; exact H.
  - destruct use_se; exact H.
  - destruct uop, use_se; cbn in *; try exact H; try reflexivity.
Qed.

Lemma trn_tile_stmts_ports_legalb_ncv2_to_ncv3 : forall stmts,
  trn_tile_stmts_ports_legalb TrnNCv2 stmts = true ->
  trn_tile_stmts_ports_legalb TrnNCv3 stmts = true.
Proof.
  intro stmts. unfold trn_tile_stmts_ports_legalb.
  induction stmts as [|s rest IH]; cbn; intro H; [reflexivity|].
  apply Bool.andb_true_iff in H as [H1 H2].
  apply Bool.andb_true_iff. split;
    [apply trn_tile_stmt_ports_legalb_ncv2_to_ncv3; exact H1 | apply IH; exact H2].
Qed.

Definition trn_invalid_rect : trn_sbuf_rect :=
  {| sbuf_p_start := 0; sbuf_p_len := 0; sbuf_f_byte_start := 0; sbuf_f_byte_len := 0 |}.

Fixpoint extract_trn_tile_lifecycle_stmt (pl : trn_tile_placement) (st : tile_stmt)
    {struct st} : list trn_lifecycle_op :=
  let fix go (xs : list tile_stmt) {struct xs} : list trn_lifecycle_op :=
    match xs with
    | [] => []
    | s :: rest => extract_trn_tile_lifecycle_stmt pl s ++ go rest
    end in
  match st with
  | TsAllocTile tid _ _ _ _ zeroed =>
      let r := match lookup_trn_placement pl tid with
               | Some rect => rect
               | None => trn_invalid_rect
               end in
      [OpSbufAlloc tid r zeroed]
  | TsZeroTile tid _ => [OpSbufZero tid]
  | TsFreeTile tid => [OpSbufFree tid]
  | TsContraction bank _ _ _ _ _ _ _ acc _ =>
      match acc with
      | TamOverwrite => [OpPsumOverwrite bank]
      | TamAccum => [OpPsumAccum bank]
      | TamOnLoopIv _ => [OpPsumOverwrite bank; OpPsumAccum bank]
      end
  | TsAccumDrain _ bank _ _ _ scale_opt use_se =>
      [trn_drain_lifecycle_op bank scale_opt use_se]
  | TsTranspose tmp_bank _ _ _ _ _ _ _ =>
      [OpPsumOverwrite tmp_bank; OpPsumDrain tmp_bank TrnVector TrnOpTensorCopy]
  | TsFor _ _ _ _ _ body => go body
  | TsIf _ tb eb => go tb ++ go eb
  | _ => []
  end.

Fixpoint extract_trn_tile_lifecycle (pl : trn_tile_placement) (stmts : list tile_stmt)
    : list trn_lifecycle_op :=
  match stmts with
  | [] => []
  | s :: rest => extract_trn_tile_lifecycle_stmt pl s ++ extract_trn_tile_lifecycle pl rest
  end.

Record trn_prog_alloc_state : Type := mk_trn_pas {
  tpas_life : trn_lifecycle_state;
  tpas_pl_rev : trn_tile_placement
}.

Definition trn_pas_init : trn_prog_alloc_state :=
  mk_trn_pas trn_lifecycle_init [].

Fixpoint trn_alloc_stmt (gen : trn_nc_gen) (limit : Z) (st : tile_stmt)
    (pas : trn_prog_alloc_state) {struct st} : option trn_prog_alloc_state :=
  let fix go (xs : list tile_stmt) (s0 : trn_prog_alloc_state) {struct xs}
      : option trn_prog_alloc_state :=
    match xs with
    | [] => Some s0
    | s :: rest =>
        match trn_alloc_stmt gen limit s s0 with
        | Some s1 => go rest s1
        | None => None
        end
    end in
  match st with
  | TsAllocTile tid _ p_dim f_dims dt zeroed =>
      if Nat.ltb 0%nat p_dim &&
         negb (Nat.eqb (length f_dims) 0%nat) &&
         forallb (Nat.ltb 0%nat) f_dims then
        match lookup_trn_placement (tpas_pl_rev pas) tid with
        | Some _ => None
        | None =>
            let p_len := Z.of_nat p_dim in
            let f_len := Z.of_nat (tile_dims_prod f_dims) * tile_dtype_bytes dt in
            match trn_first_fit_aligned64 limit p_len f_len (tls_sbuf_live (tpas_life pas)) with
            | None => None
            | Some f_start =>
                let r := {| sbuf_p_start := 0;
                            sbuf_p_len := p_len;
                            sbuf_f_byte_start := f_start;
                            sbuf_f_byte_len := f_len |} in
                match trn_lifecycle_stepb gen limit (tpas_life pas) (OpSbufAlloc tid r zeroed) with
                | None => None
                | Some life' => Some (mk_trn_pas life' ((tid, r) :: tpas_pl_rev pas))
                end
            end
        end
      else None
  | TsFor _ _ _ _ _ body => go body pas
  | TsIf _ tb eb =>
      match go tb pas with
      | Some pas1 => go eb pas1
      | None => None
      end
  | _ =>
      match trn_lifecycle_run gen limit (tpas_life pas)
              (extract_trn_tile_lifecycle_stmt [] st) with
      | None => None
      | Some life' => Some (mk_trn_pas life' (tpas_pl_rev pas))
      end
  end.

Fixpoint trn_alloc_stmts (gen : trn_nc_gen) (limit : Z) (stmts : list tile_stmt)
    (pas : trn_prog_alloc_state) : option trn_prog_alloc_state :=
  match stmts with
  | [] => Some pas
  | s :: rest =>
      match trn_alloc_stmt gen limit s pas with
      | Some pas1 => trn_alloc_stmts gen limit rest pas1
      | None => None
      end
  end.

Definition allocate_trn_tile_program (gen : trn_nc_gen) (tp : tile_program)
    : option trn_tile_placement :=
  let limit := trn_sbuf_part_bytes gen in
  if trn_lnc_cores_legalb gen (tp_lnc_cores tp) &&
     trn_tile_stmts_ports_legalb gen (tp_body tp) then
    match trn_alloc_stmts gen limit (tp_body tp) trn_pas_init with
    | None => None
    | Some pas' =>
        if trn_psum_all_emptyb (tls_psum_banks (tpas_life pas')) then
          Some (rev (tpas_pl_rev pas'))
        else None
    end
  else None.

Definition trn_pas_inv (limit : Z) (pas : trn_prog_alloc_state) : Prop :=
  NoDup (map fst (tpas_pl_rev pas)) /\
  Forall (fun entry =>
    match entry with
    | (_, r) => trn_sbuf_rect_validb limit r = true /\ Z.modulo (sbuf_f_byte_start r) 64 = 0
    end) (tpas_pl_rev pas).

Local Lemma trn_pas_init_inv : forall limit, trn_pas_inv limit trn_pas_init.
Proof.
  intro limit. split; constructor.
Qed.

Local Fixpoint trn_alloc_stmt_inv (gen : trn_nc_gen) (limit : Z) (st : tile_stmt)
    {struct st} :
  forall pas pas',
    trn_pas_inv limit pas ->
    trn_alloc_stmt gen limit st pas = Some pas' ->
    trn_pas_inv limit pas' /\
    (forall x, In x (tpas_pl_rev pas) -> In x (tpas_pl_rev pas')).
Proof.
  destruct st; intros pas pas' [Hnd Hval] Hstep; cbn [trn_alloc_stmt] in Hstep;
    try (destruct (trn_lifecycle_run gen limit (tpas_life pas) _); [|discriminate];
         injection Hstep as <-; repeat split; auto).
  - destruct (Nat.ltb 0%nat p_dim && negb (Nat.eqb (length f_dims) 0%nat) &&
              forallb (Nat.ltb 0%nat) f_dims); [|discriminate].
    destruct (lookup_trn_placement (tpas_pl_rev pas) tid) eqn:Hlk; [discriminate|].
    destruct (trn_first_fit_aligned64 limit (Z.of_nat p_dim)
                (Z.of_nat (tile_dims_prod f_dims) * tile_dtype_bytes dt)
                (tls_sbuf_live (tpas_life pas))) as [f_start|] eqn:Hff; [|discriminate].
    destruct (trn_lifecycle_stepb gen limit (tpas_life pas) _) as [life'|]; [|discriminate].
    injection Hstep as <-.
    pose proof (trn_first_fit_aligned64_spec _ _ _ _ _ Hff) as [Hrval Hmod].
    split; [split; cbn|].
    + constructor; [apply lookup_tid_assoc_none_not_in; exact Hlk | exact Hnd].
    + constructor; [split; [exact Hrval | exact Hmod] | exact Hval].
    + intros x Hx. right. exact Hx.
  - revert pas pas' Hnd Hval Hstep.
    induction body as [|hd tl IH]; intros pas pas' Hnd Hval Hstep; cbn in Hstep.
    + injection Hstep as <-. repeat split; auto.
    + destruct (trn_alloc_stmt gen limit hd pas) as [pas1|] eqn:Hhd; [|discriminate].
      destruct (trn_alloc_stmt_inv gen limit hd pas pas1 (conj Hnd Hval) Hhd)
        as [[Hnd1 Hval1] Hsub1].
      destruct (IH pas1 pas' Hnd1 Hval1 Hstep) as [Hinv' Hsub2].
      split; [exact Hinv' | intros x Hx; exact (Hsub2 x (Hsub1 x Hx))].
  - set (go :=
      fix go (xs : list tile_stmt) (s0 : trn_prog_alloc_state) {struct xs}
          : option trn_prog_alloc_state :=
        match xs with
        | [] => Some s0
        | s :: rest =>
            match trn_alloc_stmt gen limit s s0 with
            | Some s1 => go rest s1
            | None => None
            end
        end) in *.
    assert (Htb : forall s0 s1,
              trn_pas_inv limit s0 -> go then_b s0 = Some s1 ->
              trn_pas_inv limit s1 /\ (forall x, In x (tpas_pl_rev s0) -> In x (tpas_pl_rev s1))).
    { clear Hstep pas pas' Hnd Hval.
      induction then_b as [|hd tl IH]; intros s0 s1 H0 Hg; cbn in Hg.
      - injection Hg as <-. split; [exact H0 | auto].
      - destruct (trn_alloc_stmt gen limit hd s0) as [sm|] eqn:Hhd; [|discriminate].
        destruct (trn_alloc_stmt_inv gen limit hd s0 sm H0 Hhd) as [Hm Hsub1].
        destruct (IH sm s1 Hm Hg) as [H1 Hsub2].
        split; [exact H1 | intros x Hx; exact (Hsub2 x (Hsub1 x Hx))]. }
    assert (Heb : forall s0 s1,
              trn_pas_inv limit s0 -> go else_b s0 = Some s1 ->
              trn_pas_inv limit s1 /\ (forall x, In x (tpas_pl_rev s0) -> In x (tpas_pl_rev s1))).
    { clear Htb Hstep pas pas' Hnd Hval.
      induction else_b as [|hd tl IH]; intros s0 s1 H0 Hg; cbn in Hg.
      - injection Hg as <-. split; [exact H0 | auto].
      - destruct (trn_alloc_stmt gen limit hd s0) as [sm|] eqn:Hhd; [|discriminate].
        destruct (trn_alloc_stmt_inv gen limit hd s0 sm H0 Hhd) as [Hm Hsub1].
        destruct (IH sm s1 Hm Hg) as [H1 Hsub2].
        split; [exact H1 | intros x Hx; exact (Hsub2 x (Hsub1 x Hx))]. }
    destruct (go then_b pas) as [pas1|] eqn:H1; [|discriminate].
    destruct (Htb pas pas1 (conj Hnd Hval) H1) as [Hinv1 Hsub1].
    destruct (Heb pas1 pas' Hinv1 Hstep) as [Hinv' Hsub2].
    split; [exact Hinv' | intros x Hx; exact (Hsub2 x (Hsub1 x Hx))].
Qed.

Local Lemma trn_alloc_stmts_inv : forall gen limit stmts pas pas',
  trn_pas_inv limit pas ->
  trn_alloc_stmts gen limit stmts pas = Some pas' ->
  trn_pas_inv limit pas' /\
  (forall x, In x (tpas_pl_rev pas) -> In x (tpas_pl_rev pas')).
Proof.
  intros gen limit stmts.
  induction stmts as [|s rest IH]; intros pas pas' Hinv Hrun; cbn in Hrun.
  - injection Hrun as <-. split; [exact Hinv | auto].
  - destruct (trn_alloc_stmt gen limit s pas) as [pas1|] eqn:Hs; [|discriminate].
    destruct (trn_alloc_stmt_inv gen limit s pas pas1 Hinv Hs) as [Hinv1 Hsub1].
    destruct (IH pas1 pas' Hinv1 Hrun) as [Hinv' Hsub2].
    split; [exact Hinv' | intros x Hx; exact (Hsub2 x (Hsub1 x Hx))].
Qed.

Local Fixpoint trn_alloc_stmt_simulates (gen : trn_nc_gen) (limit : Z)
    (pl_full : trn_tile_placement) (st : tile_stmt) {struct st} :
  forall pas pas',
    NoDup (map fst pl_full) ->
    trn_pas_inv limit pas ->
    trn_alloc_stmt gen limit st pas = Some pas' ->
    (forall x, In x (tpas_pl_rev pas') -> In x pl_full) ->
    trn_lifecycle_run gen limit (tpas_life pas)
      (extract_trn_tile_lifecycle_stmt pl_full st) = Some (tpas_life pas').
Proof.
  destruct st; intros pas pas' Hnd_full Hinv Hstep Hsub; cbn [trn_alloc_stmt] in Hstep;
    try (match type of Hstep with
         | context [trn_lifecycle_run ?g ?l ?s ?ops] =>
             destruct (trn_lifecycle_run g l s ops) as [life'|] eqn:Hr
         end;
         [|discriminate]; injection Hstep as <-;
         cbn [extract_trn_tile_lifecycle_stmt tpas_life] in Hr |- *; exact Hr).
  - destruct (Nat.ltb 0%nat p_dim && negb (Nat.eqb (length f_dims) 0%nat) &&
              forallb (Nat.ltb 0%nat) f_dims); [|discriminate].
    destruct (lookup_trn_placement (tpas_pl_rev pas) tid); [discriminate|].
    destruct (trn_first_fit_aligned64 limit _ _ _) as [f_start|]; [|discriminate].
    set (r := {| sbuf_p_start := 0;
                 sbuf_p_len := Z.of_nat p_dim;
                 sbuf_f_byte_start := f_start;
                 sbuf_f_byte_len := Z.of_nat (tile_dims_prod f_dims) * tile_dtype_bytes dt |}) in *.
    destruct (trn_lifecycle_stepb gen limit (tpas_life pas) (OpSbufAlloc tid r zeroed))
      as [life'|] eqn:Hl; [|discriminate].
    injection Hstep as <-.
    assert (Hin : In (tid, r) pl_full) by (apply Hsub; left; reflexivity).
    assert (Hlk : lookup_trn_placement pl_full tid = Some r)
      by (apply in_nodup_lookup_tid_assoc; assumption).
    cbn [extract_trn_tile_lifecycle_stmt]. rewrite Hlk.
    cbn [trn_lifecycle_run]. rewrite Hl. reflexivity.
  - cbn [extract_trn_tile_lifecycle_stmt].
    revert pas pas' Hinv Hstep Hsub.
    induction body as [|hd tl IH]; intros pas pas' Hinv Hstep Hsub; cbn in Hstep |- *.
    + injection Hstep as <-. reflexivity.
    + destruct (trn_alloc_stmt gen limit hd pas) as [pas1|] eqn:Hhd; [|discriminate].
      destruct (trn_alloc_stmt_inv gen limit hd pas pas1 Hinv Hhd) as [Hinv1 _].
      assert (Htl_sub : forall x, In x (tpas_pl_rev pas1) -> In x (tpas_pl_rev pas')).
      { clear IH Hhd Hsub Hnd_full Hinv pas.
        revert pas1 pas' Hinv1 Hstep.
        induction tl as [|s rs IHrs]; intros s0 s1 Hi Hg; cbn in Hg.
        - injection Hg as <-. auto.
        - destruct (trn_alloc_stmt gen limit s s0) as [sm|] eqn:Hs; [|discriminate].
          destruct (trn_alloc_stmt_inv gen limit s s0 sm Hi Hs) as [Hm Hsub1].
          intros x Hx. exact (IHrs sm s1 Hm Hg x (Hsub1 x Hx)). }
      rewrite trn_lifecycle_run_app.
      rewrite (trn_alloc_stmt_simulates gen limit pl_full hd pas pas1 Hnd_full Hinv Hhd
                 (fun x Hx => Hsub x (Htl_sub x Hx))).
      exact (IH pas1 pas' Hinv1 Hstep Hsub).
  - cbn [extract_trn_tile_lifecycle_stmt].
    set (go_alloc :=
      fix go (xs : list tile_stmt) (s0 : trn_prog_alloc_state) {struct xs}
          : option trn_prog_alloc_state :=
        match xs with
        | [] => Some s0
        | s :: rest =>
            match trn_alloc_stmt gen limit s s0 with
            | Some s1 => go rest s1
            | None => None
            end
        end) in *.
    set (go_ext :=
      fix go (xs : list tile_stmt) {struct xs} : list trn_lifecycle_op :=
        match xs with
        | [] => []
        | s :: rest => extract_trn_tile_lifecycle_stmt pl_full s ++ go rest
        end) in *.
    assert (Htb : forall s0 s1,
              trn_pas_inv limit s0 -> go_alloc then_b s0 = Some s1 ->
              (forall x, In x (tpas_pl_rev s1) -> In x pl_full) ->
              trn_pas_inv limit s1 /\
              (forall x, In x (tpas_pl_rev s0) -> In x (tpas_pl_rev s1)) /\
              trn_lifecycle_run gen limit (tpas_life s0) (go_ext then_b) = Some (tpas_life s1)).
    { clear Hstep Hsub Hinv pas pas'.
      induction then_b as [|hd tl IH]; intros s0 s1 H0 Hg Hs; cbn in Hg |- *.
      - injection Hg as <-. split; [exact H0 | split; [auto | reflexivity]].
      - destruct (trn_alloc_stmt gen limit hd s0) as [sm|] eqn:Hhd; [|discriminate].
        destruct (trn_alloc_stmt_inv gen limit hd s0 sm H0 Hhd) as [Hm Hsub1].
        destruct (IH sm s1 Hm Hg Hs) as [H1 [Hsub2 Hrun]].
        split; [exact H1 | split; [intros x Hx; exact (Hsub2 x (Hsub1 x Hx))|]].
        change (go_ext (hd :: tl)) with (extract_trn_tile_lifecycle_stmt pl_full hd ++ go_ext tl).
        rewrite trn_lifecycle_run_app.
        rewrite (trn_alloc_stmt_simulates gen limit pl_full hd s0 sm Hnd_full H0 Hhd
                   (fun x Hx => Hs x (Hsub2 x Hx))).
        exact Hrun. }
    assert (Heb : forall s0 s1,
              trn_pas_inv limit s0 -> go_alloc else_b s0 = Some s1 ->
              (forall x, In x (tpas_pl_rev s1) -> In x pl_full) ->
              trn_pas_inv limit s1 /\
              (forall x, In x (tpas_pl_rev s0) -> In x (tpas_pl_rev s1)) /\
              trn_lifecycle_run gen limit (tpas_life s0) (go_ext else_b) = Some (tpas_life s1)).
    { clear Htb Hstep Hsub Hinv pas pas'.
      induction else_b as [|hd tl IH]; intros s0 s1 H0 Hg Hs; cbn in Hg |- *.
      - injection Hg as <-. split; [exact H0 | split; [auto | reflexivity]].
      - destruct (trn_alloc_stmt gen limit hd s0) as [sm|] eqn:Hhd; [|discriminate].
        destruct (trn_alloc_stmt_inv gen limit hd s0 sm H0 Hhd) as [Hm Hsub1].
        destruct (IH sm s1 Hm Hg Hs) as [H1 [Hsub2 Hrun]].
        split; [exact H1 | split; [intros x Hx; exact (Hsub2 x (Hsub1 x Hx))|]].
        change (go_ext (hd :: tl)) with (extract_trn_tile_lifecycle_stmt pl_full hd ++ go_ext tl).
        rewrite trn_lifecycle_run_app.
        rewrite (trn_alloc_stmt_simulates gen limit pl_full hd s0 sm Hnd_full H0 Hhd
                   (fun x Hx => Hs x (Hsub2 x Hx))).
        exact Hrun. }
    destruct (go_alloc then_b pas) as [pas1|] eqn:H1; [|discriminate].
    assert (Hinv1 : trn_pas_inv limit pas1).
    { clear Htb Heb Hstep Hsub Hnd_full.
      revert pas pas1 Hinv H1.
      induction then_b as [|hd tl IH]; intros s0 s1 H0 Hg; cbn in Hg.
      - injection Hg as <-. exact H0.
      - destruct (trn_alloc_stmt gen limit hd s0) as [sm|] eqn:Hhd; [|discriminate].
        destruct (trn_alloc_stmt_inv gen limit hd s0 sm H0 Hhd) as [Hm _].
        exact (IH sm s1 Hm Hg). }
    destruct (Heb pas1 pas' Hinv1 Hstep Hsub) as [_ [Hsub_eb Hrun_eb]].
    destruct (Htb pas pas1 Hinv H1 (fun x Hx => Hsub x (Hsub_eb x Hx))) as [_ [_ Hrun_tb]].
    rewrite trn_lifecycle_run_app, Hrun_tb. exact Hrun_eb.
Qed.

Local Lemma trn_alloc_stmts_simulates : forall gen limit pl_full stmts pas pas',
  NoDup (map fst pl_full) ->
  trn_pas_inv limit pas ->
  trn_alloc_stmts gen limit stmts pas = Some pas' ->
  (forall x, In x (tpas_pl_rev pas') -> In x pl_full) ->
  trn_lifecycle_run gen limit (tpas_life pas)
    (extract_trn_tile_lifecycle pl_full stmts) = Some (tpas_life pas').
Proof.
  intros gen limit pl_full stmts.
  induction stmts as [|s rest IH]; intros pas pas' Hnd Hinv Hrun Hsub; cbn in Hrun |- *.
  - injection Hrun as <-. reflexivity.
  - destruct (trn_alloc_stmt gen limit s pas) as [pas1|] eqn:Hs; [|discriminate].
    destruct (trn_alloc_stmt_inv gen limit s pas pas1 Hinv Hs) as [Hinv1 _].
    destruct (trn_alloc_stmts_inv gen limit rest pas1 pas' Hinv1 Hrun) as [_ Hsub_rest].
    rewrite trn_lifecycle_run_app.
    rewrite (trn_alloc_stmt_simulates gen limit pl_full s pas pas1 Hnd Hinv Hs
               (fun x Hx => Hsub x (Hsub_rest x Hx))).
    exact (IH pas1 pas' Hnd Hinv1 Hrun Hsub).
Qed.

Definition trn_tile_program_sound_prop (gen : trn_nc_gen) (tp : tile_program)
    (pl : trn_tile_placement) : Prop :=
  trn_lnc_cores_legalb gen (tp_lnc_cores tp) = true /\
  trn_tile_stmts_ports_legalb gen (tp_body tp) = true /\
  NoDup (map fst pl) /\
  Forall (fun entry =>
    match entry with
    | (_, r) =>
        trn_sbuf_rect_validb (trn_sbuf_part_bytes gen) r = true /\
        Z.modulo (sbuf_f_byte_start r) 64 = 0
    end) pl /\
  trn_lifecycle_checkb gen (trn_sbuf_part_bytes gen) trn_lifecycle_init
    (extract_trn_tile_lifecycle pl (tp_body tp)) = true /\
  exists st',
    trn_lifecycle_run gen (trn_sbuf_part_bytes gen) trn_lifecycle_init
      (extract_trn_tile_lifecycle pl (tp_body tp)) = Some st' /\
    trn_lifecycle_inv (trn_sbuf_part_bytes gen) st' /\
    (forall b, trn_psum_bank_validb b = true -> tls_psum_banks st' b = PsumEmpty).

Theorem allocate_trn_tile_program_sound : forall gen tp pl,
  allocate_trn_tile_program gen tp = Some pl ->
  trn_tile_program_sound_prop gen tp pl.
Proof.
  intros gen tp pl Halloc.
  unfold allocate_trn_tile_program in Halloc.
  destruct (trn_lnc_cores_legalb gen (tp_lnc_cores tp)) eqn:Hlnc;
  destruct (trn_tile_stmts_ports_legalb gen (tp_body tp)) eqn:Hports;
    cbn [andb] in Halloc; try discriminate.
  destruct (trn_alloc_stmts gen (trn_sbuf_part_bytes gen) (tp_body tp) trn_pas_init)
    as [pas'|] eqn:Hrun; [|discriminate].
  destruct (trn_psum_all_emptyb (tls_psum_banks (tpas_life pas'))) eqn:Hemp;
    [|discriminate].
  injection Halloc as <-.
  destruct (trn_alloc_stmts_inv gen (trn_sbuf_part_bytes gen) (tp_body tp)
              trn_pas_init pas' (trn_pas_init_inv _) Hrun) as [[Hnd_rev Hval_rev] _].
  assert (Hnd : NoDup (map fst (rev (tpas_pl_rev pas'))))
    by (apply nodup_map_fst_rev; exact Hnd_rev).
  assert (Hsim :
    trn_lifecycle_run gen (trn_sbuf_part_bytes gen) trn_lifecycle_init
      (extract_trn_tile_lifecycle (rev (tpas_pl_rev pas')) (tp_body tp)) =
    Some (tpas_life pas')).
  { apply (trn_alloc_stmts_simulates gen (trn_sbuf_part_bytes gen)
             (rev (tpas_pl_rev pas')) (tp_body tp) trn_pas_init pas');
      [exact Hnd | apply trn_pas_init_inv | exact Hrun|].
    intros x Hx. rewrite <- in_rev. exact Hx. }
  assert (Hchk :
    trn_lifecycle_checkb gen (trn_sbuf_part_bytes gen) trn_lifecycle_init
      (extract_trn_tile_lifecycle (rev (tpas_pl_rev pas')) (tp_body tp)) = true).
  { unfold trn_lifecycle_checkb. rewrite Hsim. exact Hemp. }
  destruct (trn_lifecycle_checkb_sound _ _ _ Hchk) as [st' [Hrun' [Hinv' Hempty']]].
  repeat split; try assumption.
  - apply Forall_rev. exact Hval_rev.
  - exists st'. split; [exact Hrun' | split; [exact Hinv' | exact Hempty']].
Qed.

Local Fixpoint trn_alloc_stmt_ncv2_to_ncv3 (l1 l2 : Z) (st : tile_stmt) {struct st} :
  l1 <= l2 ->
  forall pas pas',
    trn_alloc_stmt TrnNCv2 l1 st pas = Some pas' ->
    trn_alloc_stmt TrnNCv3 l2 st pas = Some pas'.
Proof.
  destruct st; intros Hle pas pas' Hstep; cbn [trn_alloc_stmt] in *;
    try (destruct (trn_lifecycle_run TrnNCv2 l1 (tpas_life pas) _) as [life'|] eqn:Hr;
         [|discriminate];
         rewrite (trn_lifecycle_run_ncv2_to_ncv3 l1 l2 _ _ _ Hle Hr);
         exact Hstep).
  - destruct (Nat.ltb 0%nat p_dim && negb (Nat.eqb (length f_dims) 0%nat) &&
              forallb (Nat.ltb 0%nat) f_dims); [|discriminate].
    destruct (lookup_trn_placement (tpas_pl_rev pas) tid); [discriminate|].
    destruct (trn_first_fit_aligned64 l1 _ _ _) as [f_start|] eqn:Hff; [|discriminate].
    rewrite (trn_first_fit_aligned64_mono l1 l2 _ _ _ _ Hle Hff).
    destruct (trn_lifecycle_stepb TrnNCv2 l1 (tpas_life pas) _) as [life'|] eqn:Hl; [|discriminate].
    rewrite (trn_lifecycle_stepb_ncv2_to_ncv3 l1 l2 _ _ _ Hle Hl).
    exact Hstep.
  - revert pas pas' Hstep.
    induction body as [|hd tl IH]; intros pas pas' Hstep; cbn in *; [exact Hstep|].
    destruct (trn_alloc_stmt TrnNCv2 l1 hd pas) as [pas1|] eqn:Hhd; [|discriminate].
    rewrite (trn_alloc_stmt_ncv2_to_ncv3 l1 l2 hd Hle pas pas1 Hhd).
    exact (IH pas1 pas' Hstep).
  - set (go1 :=
      fix go (xs : list tile_stmt) (s0 : trn_prog_alloc_state) {struct xs}
          : option trn_prog_alloc_state :=
        match xs with
        | [] => Some s0
        | s :: rest =>
            match trn_alloc_stmt TrnNCv2 l1 s s0 with
            | Some s1 => go rest s1
            | None => None
            end
        end) in *.
    set (go2 :=
      fix go (xs : list tile_stmt) (s0 : trn_prog_alloc_state) {struct xs}
          : option trn_prog_alloc_state :=
        match xs with
        | [] => Some s0
        | s :: rest =>
            match trn_alloc_stmt TrnNCv3 l2 s s0 with
            | Some s1 => go rest s1
            | None => None
            end
        end) in *.
    assert (Htb : forall s0 s1, go1 then_b s0 = Some s1 -> go2 then_b s0 = Some s1).
    { clear Hstep pas pas'.
      induction then_b as [|hd tl IH]; intros s0 s1 Hg; cbn in *; [exact Hg|].
      destruct (trn_alloc_stmt TrnNCv2 l1 hd s0) as [sm|] eqn:Hhd; [|discriminate].
      rewrite (trn_alloc_stmt_ncv2_to_ncv3 l1 l2 hd Hle s0 sm Hhd).
      exact (IH sm s1 Hg). }
    assert (Heb : forall s0 s1, go1 else_b s0 = Some s1 -> go2 else_b s0 = Some s1).
    { clear Htb Hstep pas pas'.
      induction else_b as [|hd tl IH]; intros s0 s1 Hg; cbn in *; [exact Hg|].
      destruct (trn_alloc_stmt TrnNCv2 l1 hd s0) as [sm|] eqn:Hhd; [|discriminate].
      rewrite (trn_alloc_stmt_ncv2_to_ncv3 l1 l2 hd Hle s0 sm Hhd).
      exact (IH sm s1 Hg). }
    destruct (go1 then_b pas) as [pas1|] eqn:H1; [|discriminate].
    rewrite (Htb pas pas1 H1). exact (Heb pas1 pas' Hstep).
Qed.

Local Lemma trn_alloc_stmts_ncv2_to_ncv3 : forall l1 l2 stmts pas pas',
  l1 <= l2 ->
  trn_alloc_stmts TrnNCv2 l1 stmts pas = Some pas' ->
  trn_alloc_stmts TrnNCv3 l2 stmts pas = Some pas'.
Proof.
  intros l1 l2 stmts.
  induction stmts as [|s rest IH]; intros pas pas' Hle Hrun; cbn in *; [exact Hrun|].
  destruct (trn_alloc_stmt TrnNCv2 l1 s pas) as [pas1|] eqn:Hs; [|discriminate].
  rewrite (trn_alloc_stmt_ncv2_to_ncv3 l1 l2 s Hle pas pas1 Hs).
  exact (IH pas1 pas' Hle Hrun).
Qed.

Theorem allocate_trn_tile_program_ncv2_to_ncv3 : forall tp pl,
  allocate_trn_tile_program TrnNCv2 tp = Some pl ->
  allocate_trn_tile_program TrnNCv3 tp = Some pl.
Proof.
  intros tp pl H.
  unfold allocate_trn_tile_program in *.
  destruct (trn_lnc_cores_legalb TrnNCv2 (tp_lnc_cores tp)) eqn:Hlnc;
  destruct (trn_tile_stmts_ports_legalb TrnNCv2 (tp_body tp)) eqn:Hports;
    cbn [andb] in H; try discriminate.
  destruct (trn_alloc_stmts TrnNCv2 (trn_sbuf_part_bytes TrnNCv2) (tp_body tp) trn_pas_init)
    as [pas'|] eqn:Hrun; [|discriminate].
  assert (Hlnc3 : trn_lnc_cores_legalb TrnNCv3 (tp_lnc_cores tp) = true)
    by (cbn in *; rewrite Hlnc; reflexivity).
  pose proof (trn_tile_stmts_ports_legalb_ncv2_to_ncv3 _ Hports) as Hports3.
  pose proof (trn_alloc_stmts_ncv2_to_ncv3
                (trn_sbuf_part_bytes TrnNCv2) (trn_sbuf_part_bytes TrnNCv3)
                (tp_body tp) trn_pas_init pas'
                ltac:(cbn; unfold trn1_sbuf_partition_bytes, trn2_sbuf_partition_bytes; lia)
                Hrun) as Hrun3.
  rewrite Hlnc3, Hports3. cbn [andb]. rewrite Hrun3. exact H.
Qed.

(** ** 3. TPU Monotonic 4096B-Aligned Inductive VMEM & DMA Allocator *)

Definition tpu_shape_validb (p_dim : nat) (f_dims : list nat) : bool :=
  Nat.ltb 0%nat p_dim &&
  Nat.leb (length f_dims) 1%nat &&
  forallb (Nat.ltb 0%nat) f_dims.

Definition tpu_mxu_dims_validb (gen : tpu_gen) (m k n : nat) : bool :=
  let mxu := tpu_mxu_dim gen in
  (1 <=? Z.of_nat m) && (Z.of_nat m <=? mxu) &&
  (1 <=? Z.of_nat k) && (Z.of_nat k <=? mxu) &&
  (1 <=? Z.of_nat n) && (Z.of_nat n <=? mxu).

Definition tile_ref_is_tileb (r : tile_ref) : bool :=
  match tr_id r with
  | TbrTile _ _ => true
  | _ => false
  end.

Definition tpu_dims_opt_validb (dims_opt : option (nat * nat)) : bool :=
  match dims_opt with
  | Some (r, c) => Nat.ltb 0%nat r && Nat.ltb 0%nat c
  | None => true
  end.

Fixpoint tpu_tile_stmt_validb (gen : tpu_gen) (top_level : bool) (st : tile_stmt)
    {struct st} : bool :=
  match st with
  | TsAllocTile _ _ p_dim f_dims _ _ =>
      top_level && tpu_shape_validb p_dim f_dims
  | TsZeroTile _ _ | TsFreeTile _ | TsAllocAccum _ _ _ _ | TsLet _ _ => true
  | TsFor _ _ _ _ _ body =>
      forallb (tpu_tile_stmt_validb gen false) body
  | TsIf _ _ _ => false
  | TsHbmLoad dst _ p_len _ _ =>
      tile_ref_is_tileb dst && Nat.ltb 0%nat p_len
  | TsHbmStore _ src p_len _ =>
      tile_ref_is_tileb src && Nat.ltb 0%nat p_len
  | TsContraction _ acc lhs rhs m k n _ _ double_row =>
      tile_ref_is_tileb acc && tile_ref_is_tileb lhs && tile_ref_is_tileb rhs &&
      tpu_mxu_dims_validb gen m k n && negb double_row
  | TsAccumDrain _ _ _ _ _ _ _ => true
  | TsTranspose _ _ _ _ rows cols _ _ =>
      Nat.ltb 0%nat rows && Nat.ltb 0%nat cols
  | TsRowReduce _ _ _ axis p f =>
      (Nat.eqb axis 0%nat || Nat.eqb axis 1%nat) &&
      Nat.ltb 0%nat p && Nat.ltb 0%nat f
  | TsBroadcastRow _ _ p f _ =>
      Nat.ltb 0%nat p && Nat.ltb 0%nat f
  | TsElemBinary _ _ _ _ dims_opt
  | TsElemScalar _ _ _ _ _ _ dims_opt
  | TsFillScalar _ _ dims_opt
  | TsElemLut _ _ _ _ _ _ dims_opt
  | TsElemUnaryExact _ _ _ _ dims_opt =>
      tpu_dims_opt_validb dims_opt
  | TsActReduce _ _ _ _ _ _ => false
  | TsCausalMask _ _ _ _ _ => false
  | TsAffineScan _ _ _ _ _ _ _ _ => false
  | TsCoreBarrier _ => false
  end.

Definition tpu_tile_stmts_validb (gen : tpu_gen) (top_level : bool)
    (stmts : list tile_stmt) : bool :=
  forallb (tpu_tile_stmt_validb gen top_level) stmts.

Local Fixpoint tpu_tile_stmt_validb_v5e_to_v6e (top_level : bool) (st : tile_stmt)
    {struct st} :
  tpu_tile_stmt_validb TpuV5e top_level st = true ->
  tpu_tile_stmt_validb TpuV6e top_level st = true.
Proof.
  destruct st; cbn; intro H; try exact H.
  - induction body as [|hd tl IH]; cbn in *; [reflexivity|].
    apply Bool.andb_true_iff in H as [H1 H2].
    apply Bool.andb_true_iff. split;
      [apply tpu_tile_stmt_validb_v5e_to_v6e; exact H1 | apply IH; exact H2].
  - unfold tpu_mxu_dims_validb in *. cbn in *.
    repeat rewrite Bool.andb_true_iff in *.
    repeat rewrite Z.leb_le in *.
    intuition lia.
Qed.

Lemma tpu_tile_stmts_validb_v5e_to_v6e : forall top_level stmts,
  tpu_tile_stmts_validb TpuV5e top_level stmts = true ->
  tpu_tile_stmts_validb TpuV6e top_level stmts = true.
Proof.
  intros top_level stmts. unfold tpu_tile_stmts_validb.
  induction stmts as [|s rest IH]; cbn; intro H; [reflexivity|].
  apply Bool.andb_true_iff in H as [H1 H2].
  apply Bool.andb_true_iff. split;
    [apply tpu_tile_stmt_validb_v5e_to_v6e; exact H1 | apply IH; exact H2].
Qed.

Definition tpu_invalid_buf : tpu_vmem_buf :=
  {| tvb_byte_start := 0; tvb_byte_len := 0 |}.

Definition tile_ref_tpu_use (r : tile_ref) : list tpu_dma_op :=
  match tr_id r with
  | TbrTile tid _ => [OpVmemUse tid false]
  | _ => []
  end.

Definition tile_scalar_tpu_use (sc : tile_scalar) : list tpu_dma_op :=
  match sc with
  | TscRef r => tile_ref_tpu_use r
  | _ => []
  end.

Definition tile_scalar_opt_tpu_use (o : option tile_scalar) : list tpu_dma_op :=
  match o with
  | Some sc => tile_scalar_tpu_use sc
  | None => []
  end.

Fixpoint extract_tpu_tile_dma_stmt (pl : tpu_tile_placement) (st : tile_stmt)
    {struct st} : list tpu_dma_op :=
  let fix go (xs : list tile_stmt) {struct xs} : list tpu_dma_op :=
    match xs with
    | [] => []
    | s :: rest => extract_tpu_tile_dma_stmt pl s ++ go rest
    end in
  match st with
  | TsAllocTile tid _ _ _ _ zeroed =>
      let buf := match lookup_tpu_placement pl tid with
                 | Some b => b
                 | None => tpu_invalid_buf
                 end in
      [OpVmemAlloc tid buf zeroed]
  | TsZeroTile tid _ => [OpVmemZero tid]
  | TsFreeTile tid => [OpVmemFree tid]
  | TsAllocAccum _ _ _ _ | TsLet _ _ => []
  | TsFor _ _ _ _ _ body => go body
  | TsIf _ _ _ | TsActReduce _ _ _ _ _ _ | TsCausalMask _ _ _ _ _
  | TsAffineScan _ _ _ _ _ _ _ _ | TsCoreBarrier _ => [OpDmaWait (-1)]
  | TsHbmLoad dst _ _ _ zero_pad =>
      match tr_id dst with
      | TbrTile tid _ =>
          match lookup_tpu_placement pl tid with
          | Some buf =>
              if zero_pad then
                [OpVmemZero tid; OpDmaStart 0 tid (tvb_byte_len buf); OpDmaWait 0]
              else
                [OpDmaStart 0 tid (tvb_byte_len buf); OpDmaWait 0]
          | None => [OpDmaWait (-1)]
          end
      | _ => [OpDmaWait (-1)]
      end
  | TsHbmStore _ src _ _ =>
      match tr_id src with
      | TbrTile tid _ =>
          match lookup_tpu_placement pl tid with
          | Some buf => [OpDmaStart 0 tid (tvb_byte_len buf); OpDmaWait 0]
          | None => [OpDmaWait (-1)]
          end
      | _ => [OpDmaWait (-1)]
      end
  | TsContraction _ acc lhs rhs _ _ _ _ _ _ =>
      tile_ref_tpu_use lhs ++ tile_ref_tpu_use rhs ++ tile_ref_tpu_use acc
  | TsAccumDrain dst _ _ _ _ _ _ => tile_ref_tpu_use dst
  | TsTranspose _ _ dst src _ _ _ _ =>
      tile_ref_tpu_use src ++ tile_ref_tpu_use dst
  | TsRowReduce dst src _ _ _ _ =>
      tile_ref_tpu_use src ++ tile_ref_tpu_use dst
  | TsBroadcastRow dst src _ _ _ =>
      tile_ref_tpu_use src ++ tile_ref_tpu_use dst
  | TsElemBinary dst lhs rhs _ _ =>
      tile_ref_tpu_use lhs ++ tile_ref_tpu_use rhs ++ tile_ref_tpu_use dst
  | TsElemScalar dst src _ c0 op1_opt _ _ =>
      tile_ref_tpu_use src ++ tile_scalar_tpu_use c0 ++
      (match op1_opt with Some (_, c1) => tile_scalar_tpu_use c1 | None => [] end) ++
      tile_ref_tpu_use dst
  | TsFillScalar dst c0 _ =>
      tile_scalar_tpu_use c0 ++ tile_ref_tpu_use dst
  | TsElemLut dst src _ sc_opt dom_opt _ _ =>
      tile_ref_tpu_use src ++ tile_scalar_opt_tpu_use sc_opt ++
      (match dom_opt with
       | Some (lo, hi) => tile_scalar_tpu_use lo ++ tile_scalar_tpu_use hi
       | None => []
       end) ++
      tile_ref_tpu_use dst
  | TsElemUnaryExact dst src _ _ _ =>
      tile_ref_tpu_use src ++ tile_ref_tpu_use dst
  end.

Fixpoint extract_tpu_tile_dma (pl : tpu_tile_placement) (stmts : list tile_stmt)
    : list tpu_dma_op :=
  match stmts with
  | [] => []
  | s :: rest => extract_tpu_tile_dma_stmt pl s ++ extract_tpu_tile_dma pl rest
  end.

Record tpu_prog_alloc_state : Type := mk_tpu_pas {
  tpu_pas_dma : tpu_dma_state;
  tpu_pas_next_off : Z;
  tpu_pas_pl_rev : tpu_tile_placement
}.

Definition tpu_pas_init : tpu_prog_alloc_state :=
  mk_tpu_pas tpu_dma_init 0 [].

Fixpoint tpu_alloc_stmt (limit : Z) (top_level : bool) (st : tile_stmt)
    (pas : tpu_prog_alloc_state) {struct st} : option tpu_prog_alloc_state :=
  let fix go (tl : bool) (xs : list tile_stmt) (s0 : tpu_prog_alloc_state) {struct xs}
      : option tpu_prog_alloc_state :=
    match xs with
    | [] => Some s0
    | s :: rest =>
        match tpu_alloc_stmt limit tl s s0 with
        | Some s1 => go tl rest s1
        | None => None
        end
    end in
  match st with
  | TsAllocTile tid _ p_dim f_dims dt zeroed =>
      if top_level && tpu_shape_validb p_dim f_dims then
        match lookup_tpu_placement (tpu_pas_pl_rev pas) tid with
        | Some _ => None
        | None =>
            let exact_bytes :=
              Z.of_nat (p_dim * tile_dims_prod f_dims) * tile_dtype_bytes dt in
            let byte_len := tpu_align_vreg_bytes (Z.max tpu_vreg_bytes exact_bytes) in
            let off := tpu_pas_next_off pas in
            let next_off := off + byte_len in
            if next_off <=? limit then
              let buf := {| tvb_byte_start := off; tvb_byte_len := byte_len |} in
              match tpu_dma_stepb limit (tpu_pas_dma pas) (OpVmemAlloc tid buf zeroed) with
              | None => None
              | Some dma' =>
                  Some (mk_tpu_pas dma' next_off ((tid, buf) :: tpu_pas_pl_rev pas))
              end
            else None
        end
      else None
  | TsFor _ _ _ _ _ body => go false body pas
  | TsIf _ _ _ | TsActReduce _ _ _ _ _ _ | TsCausalMask _ _ _ _ _
  | TsAffineScan _ _ _ _ _ _ _ _ | TsCoreBarrier _ => None
  | _ =>
      match tpu_dma_run limit (tpu_pas_dma pas)
              (extract_tpu_tile_dma_stmt (tpu_pas_pl_rev pas) st) with
      | None => None
      | Some dma' =>
          Some (mk_tpu_pas dma' (tpu_pas_next_off pas) (tpu_pas_pl_rev pas))
      end
  end.

Fixpoint tpu_alloc_stmts (limit : Z) (top_level : bool) (stmts : list tile_stmt)
    (pas : tpu_prog_alloc_state) : option tpu_prog_alloc_state :=
  match stmts with
  | [] => Some pas
  | s :: rest =>
      match tpu_alloc_stmt limit top_level s pas with
      | Some pas1 => tpu_alloc_stmts limit top_level rest pas1
      | None => None
      end
  end.

Definition allocate_tpu_tile_program (gen : tpu_gen) (tp : tile_program)
    : option tpu_tile_placement :=
  let limit := tpu_vmem_bytes_limit gen in
  if tpu_tile_stmts_validb gen true (tp_body tp) then
    match tpu_alloc_stmts limit true (tp_body tp) tpu_pas_init with
    | None => None
    | Some pas' =>
        if tpu_dma_all_idleb (tds_sems (tpu_pas_dma pas')) then
          Some (rev (tpu_pas_pl_rev pas'))
        else None
    end
  else None.

(** Monotonic bump invariant: every previously allocated VMEM buffer lies strictly
    below [tpu_pas_next_off], guaranteeing global pairwise non-overlap even after
    buffers are freed. *)
Definition tpu_pas_inv (limit : Z) (pas : tpu_prog_alloc_state) : Prop :=
  0 <= tpu_pas_next_off pas /\
  Z.modulo (tpu_pas_next_off pas) tpu_vreg_bytes = 0 /\
  tpu_pas_next_off pas <= limit /\
  NoDup (map fst (tpu_pas_pl_rev pas)) /\
  Forall (fun entry =>
    match entry with
    | (_, b) =>
        tpu_vmem_buf_valid_prop limit b /\
        tvb_byte_start b + tvb_byte_len b <= tpu_pas_next_off pas
    end) (tpu_pas_pl_rev pas) /\
  ForallOrdPairs (fun e1 e2 =>
    match e1, e2 with
    | (i1, b1), (i2, b2) => i1 <> i2 /\ tpu_vmem_disjointb b1 b2 = true
    end) (tpu_pas_pl_rev pas).

Local Lemma tpu_pas_init_inv : forall limit,
  0 <= limit ->
  tpu_pas_inv limit tpu_pas_init.
Proof.
  intros limit Hlim.
  unfold tpu_pas_inv. cbn. repeat split; try lia; try reflexivity; constructor.
Qed.

Local Fixpoint tpu_alloc_stmt_inv (limit : Z) (top_level : bool) (st : tile_stmt)
    {struct st} :
  forall pas pas',
    tpu_pas_inv limit pas ->
    tpu_alloc_stmt limit top_level st pas = Some pas' ->
    tpu_pas_inv limit pas' /\
    (forall x, In x (tpu_pas_pl_rev pas) -> In x (tpu_pas_pl_rev pas')).
Proof.
  destruct st; intros pas pas' [Hoff_nn [Hoff_mod [Hoff_le [Hnd [Hval Hord]]]]] Hstep;
    cbn [tpu_alloc_stmt] in Hstep; try discriminate;
    try (destruct (tpu_dma_run limit (tpu_pas_dma pas) _); [|discriminate];
         injection Hstep as <-; repeat split; auto).
  - destruct (top_level && tpu_shape_validb p_dim f_dims); [|discriminate].
    destruct (lookup_tpu_placement (tpu_pas_pl_rev pas) tid) eqn:Hlk; [discriminate|].
    set (exact_bytes := Z.of_nat (p_dim * tile_dims_prod f_dims) * tile_dtype_bytes dt) in *.
    set (blen := tpu_align_vreg_bytes (Z.max tpu_vreg_bytes exact_bytes)) in *.
    destruct (tpu_pas_next_off pas + blen <=? limit) eqn:Hlim; [|discriminate].
    set (buf := {| tvb_byte_start := tpu_pas_next_off pas; tvb_byte_len := blen |}) in *.
    destruct (tpu_dma_stepb limit (tpu_pas_dma pas) (OpVmemAlloc tid buf zeroed))
      as [dma'|]; [|discriminate].
    injection Hstep as <-.
    apply Z.leb_le in Hlim.
    pose proof (tpu_align_vreg_bytes_spec (Z.max tpu_vreg_bytes exact_bytes))
      as [Hblen_pos [_ Hblen_mod]].
    fold blen in Hblen_pos, Hblen_mod.
    assert (Hnext_mod : Z.modulo (tpu_pas_next_off pas + blen) tpu_vreg_bytes = 0).
    { rewrite Zplus_mod, Hoff_mod, Hblen_mod. reflexivity. }
    assert (Hbuf_val : tpu_vmem_buf_valid_prop limit buf).
    { unfold tpu_vmem_buf_valid_prop, buf. cbn. repeat split; assumption. }
    split; [repeat split; cbn|].
    + lia.
    + exact Hnext_mod.
    + exact Hlim.
    + constructor; [apply lookup_tid_assoc_none_not_in; exact Hlk | exact Hnd].
    + constructor.
      * split; [exact Hbuf_val | cbn; lia].
      * eapply Forall_impl; [|exact Hval].
        intros [i b] [Hb Hble]. split; [exact Hb | lia].
    + constructor; [|exact Hord].
      apply Forall_forall. intros [i2 b2] Hin2.
      split.
      * intro Heq. subst i2.
        pose proof (lookup_tid_assoc_none_not_in _ _ Hlk) as Hnot.
        apply Hnot. change tid with (fst (tid, b2)). apply in_map. exact Hin2.
      * rewrite Forall_forall in Hval.
        destruct (Hval (i2, b2) Hin2) as [_ Hb2le].
        unfold tpu_vmem_disjointb, buf. cbn.
        apply Bool.orb_true_iff. right. apply Z.leb_le. exact Hb2le.
    + intros x Hx. right. exact Hx.
  - assert (Hinv0 : tpu_pas_inv limit pas)
      by (repeat split; assumption).
    clear Hoff_nn Hoff_mod Hoff_le Hnd Hval Hord.
    revert pas pas' Hinv0 Hstep.
    induction body as [|hd tl IH]; intros pas pas' Hinv0 Hstep; cbn in Hstep.
    + injection Hstep as <-. split; [exact Hinv0 | auto].
    + destruct (tpu_alloc_stmt limit false hd pas) as [pas1|] eqn:Hhd; [|discriminate].
      destruct (tpu_alloc_stmt_inv limit false hd pas pas1 Hinv0 Hhd) as [Hinv1 Hsub1].
      destruct (IH pas1 pas' Hinv1 Hstep) as [Hinv' Hsub2].
      split; [exact Hinv' | intros x Hx; exact (Hsub2 x (Hsub1 x Hx))].
Qed.

Local Lemma tpu_alloc_stmts_inv : forall limit top_level stmts pas pas',
  tpu_pas_inv limit pas ->
  tpu_alloc_stmts limit top_level stmts pas = Some pas' ->
  tpu_pas_inv limit pas' /\
  (forall x, In x (tpu_pas_pl_rev pas) -> In x (tpu_pas_pl_rev pas')).
Proof.
  intros limit top_level stmts.
  induction stmts as [|s rest IH]; intros pas pas' Hinv Hrun; cbn in Hrun.
  - injection Hrun as <-. split; [exact Hinv | auto].
  - destruct (tpu_alloc_stmt limit top_level s pas) as [pas1|] eqn:Hs; [|discriminate].
    destruct (tpu_alloc_stmt_inv limit top_level s pas pas1 Hinv Hs) as [Hinv1 Hsub1].
    destruct (IH pas1 pas' Hinv1 Hrun) as [Hinv' Hsub2].
    split; [exact Hinv' | intros x Hx; exact (Hsub2 x (Hsub1 x Hx))].
Qed.

Local Lemma tpu_dma_wait_neg1_none : forall limit st,
  tpu_dma_run limit st [OpDmaWait (-1)] = None.
Proof.
  intros limit st. reflexivity.
Qed.

Local Lemma lookup_tpu_placement_extends : forall pl1 pl2 tid b,
  NoDup (map fst pl2) ->
  (forall x, In x pl1 -> In x pl2) ->
  lookup_tpu_placement pl1 tid = Some b ->
  lookup_tpu_placement pl2 tid = Some b.
Proof.
  intros pl1 pl2 tid b Hnd Hsub Hlk.
  apply in_nodup_lookup_tid_assoc; [exact Hnd|].
  apply Hsub. apply lookup_tid_assoc_some_in. exact Hlk.
Qed.

Local Fixpoint tpu_alloc_stmt_simulates (limit : Z) (pl_full : tpu_tile_placement)
    (top_level : bool) (st : tile_stmt) {struct st} :
  forall pas pas',
    NoDup (map fst pl_full) ->
    tpu_pas_inv limit pas ->
    tpu_alloc_stmt limit top_level st pas = Some pas' ->
    (forall x, In x (tpu_pas_pl_rev pas') -> In x pl_full) ->
    tpu_dma_run limit (tpu_pas_dma pas)
      (extract_tpu_tile_dma_stmt pl_full st) = Some (tpu_pas_dma pas').
Proof.
  destruct st; intros pas pas' Hnd_full Hinv Hstep Hsub;
    cbn [tpu_alloc_stmt] in Hstep; try discriminate;
    try (match type of Hstep with
         | context [tpu_dma_run ?l ?s ?ops] =>
             destruct (tpu_dma_run l s ops) as [dma'|] eqn:Hr
         end;
         [|discriminate]; injection Hstep as <-;
         cbn [extract_tpu_tile_dma_stmt tpu_pas_dma] in Hr |- *; exact Hr).
  - destruct (top_level && tpu_shape_validb p_dim f_dims); [|discriminate].
    destruct (lookup_tpu_placement (tpu_pas_pl_rev pas) tid); [discriminate|].
    set (exact_bytes := Z.of_nat (p_dim * tile_dims_prod f_dims) * tile_dtype_bytes dt) in *.
    set (blen := tpu_align_vreg_bytes (Z.max tpu_vreg_bytes exact_bytes)) in *.
    destruct (tpu_pas_next_off pas + blen <=? limit); [|discriminate].
    set (buf := {| tvb_byte_start := tpu_pas_next_off pas; tvb_byte_len := blen |}) in *.
    destruct (tpu_dma_stepb limit (tpu_pas_dma pas) (OpVmemAlloc tid buf zeroed))
      as [dma'|] eqn:Hd; [|discriminate].
    injection Hstep as <-.
    assert (Hin : In (tid, buf) pl_full) by (apply Hsub; left; reflexivity).
    assert (Hlk : lookup_tpu_placement pl_full tid = Some buf)
      by (apply in_nodup_lookup_tid_assoc; assumption).
    cbn [extract_tpu_tile_dma_stmt]. rewrite Hlk.
    cbn [tpu_dma_run]. rewrite Hd. reflexivity.
  - cbn [extract_tpu_tile_dma_stmt].
    revert pas pas' Hinv Hstep Hsub.
    induction body as [|hd tl IH]; intros pas pas' Hinv Hstep Hsub; cbn in Hstep |- *.
    + injection Hstep as <-. reflexivity.
    + destruct (tpu_alloc_stmt limit false hd pas) as [pas1|] eqn:Hhd; [|discriminate].
      destruct (tpu_alloc_stmt_inv limit false hd pas pas1 Hinv Hhd) as [Hinv1 _].
      assert (Htl_sub : forall x, In x (tpu_pas_pl_rev pas1) -> In x (tpu_pas_pl_rev pas')).
      { clear IH Hhd Hsub Hnd_full Hinv pas.
        revert pas1 pas' Hinv1 Hstep.
        induction tl as [|s rs IHrs]; intros s0 s1 Hi Hg; cbn in Hg.
        - injection Hg as <-. auto.
        - destruct (tpu_alloc_stmt limit false s s0) as [sm|] eqn:Hs; [|discriminate].
          destruct (tpu_alloc_stmt_inv limit false s s0 sm Hi Hs) as [Hm Hsub1].
          intros x Hx. exact (IHrs sm s1 Hm Hg x (Hsub1 x Hx)). }
      rewrite tpu_dma_run_app.
      rewrite (tpu_alloc_stmt_simulates limit pl_full false hd pas pas1 Hnd_full Hinv Hhd
                 (fun x Hx => Hsub x (Htl_sub x Hx))).
      exact (IH pas1 pas' Hinv1 Hstep Hsub).
  - destruct (tpu_dma_run limit (tpu_pas_dma pas)
                (extract_tpu_tile_dma_stmt (tpu_pas_pl_rev pas)
                   (TsHbmLoad dst src p_len f_len zero_pad))) as [dma'|] eqn:Hr; [|discriminate].
    injection Hstep as <-.
    cbn [extract_tpu_tile_dma_stmt] in Hr |- *.
    destruct (tr_id dst) as [|tid _| |]; try discriminate.
    destruct (lookup_tpu_placement (tpu_pas_pl_rev pas) tid) as [buf|] eqn:Hlk; [|discriminate].
    rewrite (lookup_tpu_placement_extends (tpu_pas_pl_rev pas) pl_full tid buf Hnd_full Hsub Hlk).
    exact Hr.
  - destruct (tpu_dma_run limit (tpu_pas_dma pas)
                (extract_tpu_tile_dma_stmt (tpu_pas_pl_rev pas)
                   (TsHbmStore dst src p_len f_len))) as [dma'|] eqn:Hr; [|discriminate].
    injection Hstep as <-.
    cbn [extract_tpu_tile_dma_stmt] in Hr |- *.
    destruct (tr_id src) as [|tid _| |]; try discriminate.
    destruct (lookup_tpu_placement (tpu_pas_pl_rev pas) tid) as [buf|] eqn:Hlk; [|discriminate].
    rewrite (lookup_tpu_placement_extends (tpu_pas_pl_rev pas) pl_full tid buf Hnd_full Hsub Hlk).
    exact Hr.
Qed.

Local Lemma tpu_alloc_stmts_simulates : forall limit pl_full top_level stmts pas pas',
  NoDup (map fst pl_full) ->
  tpu_pas_inv limit pas ->
  tpu_alloc_stmts limit top_level stmts pas = Some pas' ->
  (forall x, In x (tpu_pas_pl_rev pas') -> In x pl_full) ->
  tpu_dma_run limit (tpu_pas_dma pas)
    (extract_tpu_tile_dma pl_full stmts) = Some (tpu_pas_dma pas').
Proof.
  intros limit pl_full top_level stmts.
  induction stmts as [|s rest IH]; intros pas pas' Hnd Hinv Hrun Hsub; cbn in Hrun |- *.
  - injection Hrun as <-. reflexivity.
  - destruct (tpu_alloc_stmt limit top_level s pas) as [pas1|] eqn:Hs; [|discriminate].
    destruct (tpu_alloc_stmt_inv limit top_level s pas pas1 Hinv Hs) as [Hinv1 _].
    destruct (tpu_alloc_stmts_inv limit top_level rest pas1 pas' Hinv1 Hrun) as [_ Hsub_rest].
    rewrite tpu_dma_run_app.
    rewrite (tpu_alloc_stmt_simulates limit pl_full top_level s pas pas1 Hnd Hinv Hs
               (fun x Hx => Hsub x (Hsub_rest x Hx))).
    exact (IH pas1 pas' Hnd Hinv1 Hrun Hsub).
Qed.

Definition tpu_tile_program_sound_prop (gen : tpu_gen) (tp : tile_program)
    (pl : tpu_tile_placement) : Prop :=
  tpu_tile_stmts_validb gen true (tp_body tp) = true /\
  NoDup (map fst pl) /\
  Forall (fun entry =>
    match entry with
    | (_, b) => tpu_vmem_buf_valid_prop (tpu_vmem_bytes_limit gen) b
    end) pl /\
  ForallOrdPairs (fun e1 e2 =>
    match e1, e2 with
    | (i1, b1), (i2, b2) => i1 <> i2 /\ tpu_vmem_disjointb b1 b2 = true
    end) pl /\
  tpu_dma_checkb (tpu_vmem_bytes_limit gen) tpu_dma_init
    (extract_tpu_tile_dma pl (tp_body tp)) = true /\
  exists st',
    tpu_dma_run (tpu_vmem_bytes_limit gen) tpu_dma_init
      (extract_tpu_tile_dma pl (tp_body tp)) = Some st' /\
    tpu_dma_inv (tpu_vmem_bytes_limit gen) st' /\
    (forall sem, tpu_dma_sem_validb sem = true -> tds_sems st' sem = DmaIdle).

Theorem allocate_tpu_tile_program_sound : forall gen tp pl,
  allocate_tpu_tile_program gen tp = Some pl ->
  tpu_tile_program_sound_prop gen tp pl.
Proof.
  intros gen tp pl Halloc.
  unfold allocate_tpu_tile_program in Halloc.
  destruct (tpu_tile_stmts_validb gen true (tp_body tp)) eqn:Hval; [|discriminate].
  destruct (tpu_alloc_stmts (tpu_vmem_bytes_limit gen) true (tp_body tp) tpu_pas_init)
    as [pas'|] eqn:Hrun; [|discriminate].
  destruct (tpu_dma_all_idleb (tds_sems (tpu_pas_dma pas'))) eqn:Hidle; [|discriminate].
  injection Halloc as <-.
  assert (Hlim_nn : 0 <= tpu_vmem_bytes_limit gen) by (destruct gen; cbn; lia).
  destruct (tpu_alloc_stmts_inv (tpu_vmem_bytes_limit gen) true (tp_body tp)
              tpu_pas_init pas' (tpu_pas_init_inv _ Hlim_nn) Hrun)
    as [[_ [_ [_ [Hnd_rev [Hbufs_rev Hord_rev]]]]] _].
  assert (Hnd : NoDup (map fst (rev (tpu_pas_pl_rev pas'))))
    by (apply nodup_map_fst_rev; exact Hnd_rev).
  assert (Hsim :
    tpu_dma_run (tpu_vmem_bytes_limit gen) tpu_dma_init
      (extract_tpu_tile_dma (rev (tpu_pas_pl_rev pas')) (tp_body tp)) =
    Some (tpu_pas_dma pas')).
  { apply (tpu_alloc_stmts_simulates (tpu_vmem_bytes_limit gen)
             (rev (tpu_pas_pl_rev pas')) true (tp_body tp) tpu_pas_init pas');
      [exact Hnd | apply tpu_pas_init_inv; exact Hlim_nn | exact Hrun|].
    intros x Hx. rewrite <- in_rev. exact Hx. }
  assert (Hchk :
    tpu_dma_checkb (tpu_vmem_bytes_limit gen) tpu_dma_init
      (extract_tpu_tile_dma (rev (tpu_pas_pl_rev pas')) (tp_body tp)) = true).
  { unfold tpu_dma_checkb. rewrite Hsim. exact Hidle. }
  destruct (tpu_dma_checkb_sound _ _ Hchk) as [st' [Hrun' [Hinv' Hidle']]].
  repeat split; try assumption.
  - apply Forall_rev. eapply Forall_impl; [|exact Hbufs_rev].
    intros [i b] [Hb _]. exact Hb.
  - apply ForallOrdPairs_rev_sym; [|exact Hord_rev].
    intros [i1 b1] [i2 b2] [Hne Hdisj].
    split; [congruence | rewrite tpu_vmem_disjointb_sym; exact Hdisj].
  - exists st'. split; [exact Hrun' | split; [exact Hinv' | exact Hidle']].
Qed.

Local Fixpoint tpu_alloc_stmt_mono (l1 l2 : Z) (top_level : bool) (st : tile_stmt)
    {struct st} :
  l1 <= l2 ->
  forall pas pas',
    tpu_alloc_stmt l1 top_level st pas = Some pas' ->
    tpu_alloc_stmt l2 top_level st pas = Some pas'.
Proof.
  destruct st; intros Hle pas pas' Hstep; cbn [tpu_alloc_stmt] in *; try discriminate;
    try (destruct (tpu_dma_run l1 (tpu_pas_dma pas) _) as [dma'|] eqn:Hr; [|discriminate];
         rewrite (tpu_dma_run_mono l1 l2 _ _ _ Hle Hr); exact Hstep).
  - destruct (top_level && tpu_shape_validb p_dim f_dims); [|discriminate].
    destruct (lookup_tpu_placement (tpu_pas_pl_rev pas) tid); [discriminate|].
    set (exact_bytes := Z.of_nat (p_dim * tile_dims_prod f_dims) * tile_dtype_bytes dt) in *.
    set (blen := tpu_align_vreg_bytes (Z.max tpu_vreg_bytes exact_bytes)) in *.
    destruct (tpu_pas_next_off pas + blen <=? l1) eqn:Hlim1; [|discriminate].
    assert (Hlim2 : (tpu_pas_next_off pas + blen <=? l2) = true)
      by (apply Z.leb_le in Hlim1; apply Z.leb_le; lia).
    rewrite Hlim2.
    destruct (tpu_dma_stepb l1 (tpu_pas_dma pas) _) as [dma'|] eqn:Hd; [|discriminate].
    rewrite (tpu_dma_stepb_mono l1 l2 _ _ _ Hle Hd). exact Hstep.
  - revert pas pas' Hstep.
    induction body as [|hd tl IH]; intros pas pas' Hstep; cbn in *; [exact Hstep|].
    destruct (tpu_alloc_stmt l1 false hd pas) as [pas1|] eqn:Hhd; [|discriminate].
    rewrite (tpu_alloc_stmt_mono l1 l2 false hd Hle pas pas1 Hhd).
    exact (IH pas1 pas' Hstep).
Qed.

Local Lemma tpu_alloc_stmts_mono : forall l1 l2 top_level stmts pas pas',
  l1 <= l2 ->
  tpu_alloc_stmts l1 top_level stmts pas = Some pas' ->
  tpu_alloc_stmts l2 top_level stmts pas = Some pas'.
Proof.
  intros l1 l2 top_level stmts.
  induction stmts as [|s rest IH]; intros pas pas' Hle Hrun; cbn in *; [exact Hrun|].
  destruct (tpu_alloc_stmt l1 top_level s pas) as [pas1|] eqn:Hs; [|discriminate].
  rewrite (tpu_alloc_stmt_mono l1 l2 top_level s Hle pas pas1 Hs).
  exact (IH pas1 pas' Hle Hrun).
Qed.

Theorem allocate_tpu_tile_program_v5e_to_v6e : forall tp pl,
  allocate_tpu_tile_program TpuV5e tp = Some pl ->
  allocate_tpu_tile_program TpuV6e tp = Some pl.
Proof.
  intros tp pl H.
  unfold allocate_tpu_tile_program in *.
  destruct (tpu_tile_stmts_validb TpuV5e true (tp_body tp)) eqn:Hv; [|discriminate].
  destruct (tpu_alloc_stmts (tpu_vmem_bytes_limit TpuV5e) true (tp_body tp) tpu_pas_init)
    as [pas'|] eqn:Hrun; [|discriminate].
  pose proof (tpu_tile_stmts_validb_v5e_to_v6e true _ Hv) as Hv6.
  pose proof (tpu_alloc_stmts_mono
                (tpu_vmem_bytes_limit TpuV5e) (tpu_vmem_bytes_limit TpuV6e)
                true (tp_body tp) tpu_pas_init pas' ltac:(cbn; lia) Hrun) as Hrun6.
  rewrite Hv6, Hrun6. exact H.
Qed.

(** ** 4. Unified Target-Dispatched Allocator *)

Definition allocate_tile_program (arch : string) (tp : tile_program)
    : option tile_program_placement :=
  if String.eqb arch "nc_v2"%string then
    option_map PlTrn (allocate_trn_tile_program TrnNCv2 tp)
  else if String.eqb arch "nc_v3"%string then
    option_map PlTrn (allocate_trn_tile_program TrnNCv3 tp)
  else if String.eqb arch "tpu_v5e"%string then
    option_map PlTpu (allocate_tpu_tile_program TpuV5e tp)
  else if String.eqb arch "tpu_v6e"%string then
    option_map PlTpu (allocate_tpu_tile_program TpuV6e tp)
  else None.

Definition tile_program_alloc_sound_prop (arch : string) (tp : tile_program)
    (pl : tile_program_placement) : Prop :=
  match pl with
  | PlTrn trn_pl =>
      (arch = "nc_v2"%string /\ trn_tile_program_sound_prop TrnNCv2 tp trn_pl) \/
      (arch = "nc_v3"%string /\ trn_tile_program_sound_prop TrnNCv3 tp trn_pl)
  | PlTpu tpu_pl =>
      (arch = "tpu_v5e"%string /\ tpu_tile_program_sound_prop TpuV5e tp tpu_pl) \/
      (arch = "tpu_v6e"%string /\ tpu_tile_program_sound_prop TpuV6e tp tpu_pl)
  end.

Theorem allocate_tile_program_sound : forall arch tp pl,
  allocate_tile_program arch tp = Some pl ->
  tile_program_alloc_sound_prop arch tp pl.
Proof.
  intros arch tp pl Halloc.
  unfold allocate_tile_program in Halloc.
  destruct (String.eqb arch "nc_v2"%string) eqn:E1.
  - apply String.eqb_eq in E1.
    destruct (allocate_trn_tile_program TrnNCv2 tp) as [trn_pl|] eqn:H; [|discriminate].
    cbn in Halloc. injection Halloc as <-.
    left. split; [exact E1 | apply allocate_trn_tile_program_sound; exact H].
  - destruct (String.eqb arch "nc_v3"%string) eqn:E2.
    + apply String.eqb_eq in E2.
      destruct (allocate_trn_tile_program TrnNCv3 tp) as [trn_pl|] eqn:H; [|discriminate].
      cbn in Halloc. injection Halloc as <-.
      right. split; [exact E2 | apply allocate_trn_tile_program_sound; exact H].
    + destruct (String.eqb arch "tpu_v5e"%string) eqn:E3.
      * apply String.eqb_eq in E3.
        destruct (allocate_tpu_tile_program TpuV5e tp) as [tpu_pl|] eqn:H; [|discriminate].
        cbn in Halloc. injection Halloc as <-.
        left. split; [exact E3 | apply allocate_tpu_tile_program_sound; exact H].
      * destruct (String.eqb arch "tpu_v6e"%string) eqn:E4.
        -- apply String.eqb_eq in E4.
           destruct (allocate_tpu_tile_program TpuV6e tp) as [tpu_pl|] eqn:H; [|discriminate].
           cbn in Halloc. injection Halloc as <-.
           right. split; [exact E4 | apply allocate_tpu_tile_program_sound; exact H].
        -- discriminate.
Qed.

Theorem allocate_tile_program_rejects_cuda : forall tp,
  allocate_tile_program "sm_80"%string tp = None /\
  allocate_tile_program "sm_90a"%string tp = None.
Proof.
  intro tp. unfold allocate_tile_program. split; reflexivity.
Qed.

(** ** 5. Executable Positive & Negative Controls *)

Local Definition mk_test_tp (arch : string) (lnc : Z) (body : list tile_stmt) : tile_program :=
  mk_tile_program "test_k"%string arch [] [] ["out"%string] [] [] [] lnc false body.

(** (1) Symbolic-bound GEMM K-loop on Trainium (nc_v2 & nc_v3), exact f_byte_len
        with 64B-aligned reuse and TamOnLoopIv inductive checking. *)
Local Definition test_trn_sym_gemm : tile_program :=
  mk_test_tp "nc_v2"%string 1
    [ TsAllocTile 0%nat "a_tile"%string 128%nat [128%nat] TileBF16 false;
      TsAllocTile 1%nat "b_tile"%string 128%nat [512%nat] TileBF16 false;
      TsAllocTile 2%nat "row_stat"%string 128%nat [1%nat] TileF32 false;
      TsAllocTile 3%nat "c_tile"%string 128%nat [512%nat] TileF32 false;
      TsAllocAccum 0 "acc"%string 128%nat 512%nat;
      TsFor "ki"%string (TixConst 0) (TixVar "n_k_tiles"%string) (TixConst 1) TlkReduce
        [ TsHbmLoad (tile_var_ref 0%nat "a_tile"%string) (hbm_var_ref 0%nat "A"%string) 128%nat 128%nat false;
          TsHbmLoad (tile_var_ref 1%nat "b_tile"%string) (hbm_var_ref 1%nat "B"%string) 128%nat 512%nat false;
          TsContraction 0 (accum_var_ref 0 "acc"%string)
            (tile_var_ref 0%nat "a_tile"%string) (tile_var_ref 1%nat "b_tile"%string)
            128%nat 128%nat 512%nat TileBF16 (TamOnLoopIv "ki"%string) false ];
      TsAccumDrain (tile_var_ref 3%nat "c_tile"%string) 0 "acc"%string 128%nat 512%nat None false;
      TsHbmStore (hbm_var_ref 2%nat "C"%string) (tile_var_ref 3%nat "c_tile"%string) 128%nat 512%nat;
      TsFreeTile 3%nat; TsFreeTile 2%nat; TsFreeTile 1%nat; TsFreeTile 0%nat ].

Theorem pos_trn_sym_gemm_alloc_ok :
  is_some (allocate_tile_program "nc_v2"%string test_trn_sym_gemm) = true /\
  is_some (allocate_tile_program "nc_v3"%string test_trn_sym_gemm) = true /\
  (match allocate_trn_tile_program TrnNCv2 test_trn_sym_gemm with
   | Some pl =>
       match lookup_trn_placement pl 2%nat, lookup_trn_placement pl 3%nat with
       | Some r2, Some r3 =>
           Z.eqb (sbuf_f_byte_len r2) 4 &&
           Z.eqb (Z.modulo (sbuf_f_byte_start r3) 64) 0
       | _, _ => false
       end
   | None => false
   end) = true.
Proof.
  vm_compute. repeat split; reflexivity.
Qed.

(** (2) Symbolic-bound GEMM K-loop + 1D tile on TPU (tpu_v5e & tpu_v6e) with
        monotonic bump non-overlap across [TsFreeTile]. *)
Local Definition test_tpu_sym_gemm : tile_program :=
  mk_test_tp "tpu_v5e"%string 1
    [ TsAllocTile 0%nat "a_tile"%string 128%nat [128%nat] TileBF16 false;
      TsAllocTile 1%nat "b_tile"%string 128%nat [128%nat] TileBF16 false;
      TsAllocTile 2%nat "c_tile"%string 128%nat [128%nat] TileF32 true;
      TsAllocTile 3%nat "vec1d"%string 128%nat [] TileF32 false;
      TsFor "ki"%string (TixConst 0) (TixVar "n_k_tiles"%string) (TixConst 1) TlkReduce
        [ TsHbmLoad (tile_var_ref 0%nat "a_tile"%string) (hbm_var_ref 0%nat "A"%string) 128%nat 128%nat true;
          TsHbmLoad (tile_var_ref 1%nat "b_tile"%string) (hbm_var_ref 1%nat "B"%string) 128%nat 128%nat true;
          TsContraction 0 (tile_var_ref 2%nat "c_tile"%string)
            (tile_var_ref 0%nat "a_tile"%string) (tile_var_ref 1%nat "b_tile"%string)
            128%nat 128%nat 128%nat TileBF16 (TamOnLoopIv "ki"%string) false ];
      TsHbmLoad (tile_var_ref 3%nat "vec1d"%string) (hbm_var_ref 3%nat "V"%string) 128%nat 0%nat false;
      TsHbmStore (hbm_var_ref 2%nat "C"%string) (tile_var_ref 2%nat "c_tile"%string) 128%nat 128%nat;
      TsFreeTile 3%nat; TsFreeTile 2%nat; TsFreeTile 1%nat; TsFreeTile 0%nat ].

Theorem pos_tpu_sym_gemm_alloc_ok :
  is_some (allocate_tile_program "tpu_v5e"%string test_tpu_sym_gemm) = true /\
  is_some (allocate_tile_program "tpu_v6e"%string test_tpu_sym_gemm) = true.
Proof.
  vm_compute. split; reflexivity.
Qed.

(** (3) Negative controls: overflow, generation gating, TPU structural restrictions,
        duplicate [tid], undrained PSUM, illegal scaled SE drain. *)
Theorem neg_tile_program_alloc_controls :
  (* NCv2 25 MiB overflow rejected, NCv3 accepts *)
  allocate_trn_tile_program TrnNCv2
    (mk_test_tp "nc_v2"%string 1 [TsAllocTile 0%nat "big"%string 128%nat [(50 * 1024)%nat] TileF32 false; TsFreeTile 0%nat]) = None /\
  is_some (allocate_trn_tile_program TrnNCv3
    (mk_test_tp "nc_v3"%string 1 [TsAllocTile 0%nat "big"%string 128%nat [(50 * 1024)%nat] TileF32 false; TsFreeTile 0%nat])) = true /\
  (* NCv2 rejects CoreBarrier & LNC=2; NCv3 accepts *)
  allocate_trn_tile_program TrnNCv2
    (mk_test_tp "nc_v2"%string 1 [TsCoreBarrier None]) = None /\
  is_some (allocate_trn_tile_program TrnNCv3
    (mk_test_tp "nc_v3"%string 2 [TsCoreBarrier None])) = true /\
  (* Trainium rejects undrained PSUM bank *)
  allocate_trn_tile_program TrnNCv2
    (mk_test_tp "nc_v2"%string 1
      [TsContraction 0 (accum_var_ref 0 "acc"%string) (tile_var_ref 0%nat "a"%string)
         (tile_var_ref 1%nat "b"%string) 128%nat 128%nat 512%nat TileBF16 TamOverwrite false]) = None /\
  (* Trainium rejects duplicate tid even after free *)
  allocate_trn_tile_program TrnNCv2
    (mk_test_tp "nc_v2"%string 1
      [TsAllocTile 0%nat "a"%string 128%nat [64%nat] TileF32 false;
       TsFreeTile 0%nat;
       TsAllocTile 0%nat "b"%string 128%nat [64%nat] TileF32 false;
       TsFreeTile 0%nat]) = None /\
  (* Trainium rejects scaled drain with use_se = true *)
  allocate_trn_tile_program TrnNCv2
    (mk_test_tp "nc_v2"%string 1
      [TsContraction 0 (accum_var_ref 0 "acc"%string) (tile_var_ref 0%nat "a"%string)
         (tile_var_ref 1%nat "b"%string) 128%nat 128%nat 512%nat TileBF16 TamOverwrite false;
       TsAccumDrain (tile_var_ref 2%nat "c"%string) 0 "acc"%string 128%nat 512%nat
         (Some (TscInt 2)) true]) = None /\
  (* TPU rejects nested TsAllocTile inside TsFor *)
  allocate_tpu_tile_program TpuV5e
    (mk_test_tp "tpu_v5e"%string 1
      [TsFor "i"%string (TixConst 0) (TixConst 4) (TixConst 1) TlkSequential
         [TsAllocTile 0%nat "t"%string 128%nat [128%nat] TileF32 false; TsFreeTile 0%nat]]) = None /\
  (* TPU rejects TsIf, TsCoreBarrier, TsActReduce, TsCausalMask, TsAffineScan, duplicate tid *)
  allocate_tpu_tile_program TpuV5e
    (mk_test_tp "tpu_v5e"%string 1
      [TsIf (TcondCmp TcmpLt (TixConst 0) (TixConst 1)) [] []]) = None /\
  allocate_tpu_tile_program TpuV5e
    (mk_test_tp "tpu_v5e"%string 1 [TsCoreBarrier None]) = None /\
  allocate_tpu_tile_program TpuV5e
    (mk_test_tp "tpu_v5e"%string 1
      [TsAllocTile 0%nat "a"%string 128%nat [128%nat] TileF32 false;
       TsFreeTile 0%nat;
       TsAllocTile 0%nat "b"%string 128%nat [128%nat] TileF32 false;
       TsFreeTile 0%nat]) = None /\
  (* TPU v5e rejects 17 MiB VMEM overflow, v6e accepts *)
  allocate_tpu_tile_program TpuV5e
    (mk_test_tp "tpu_v5e"%string 1
      [TsAllocTile 0%nat "big"%string 128%nat [(34 * 1024)%nat] TileF32 false; TsFreeTile 0%nat]) = None /\
  is_some (allocate_tpu_tile_program TpuV6e
    (mk_test_tp "tpu_v6e"%string 1
      [TsAllocTile 0%nat "big"%string 128%nat [(34 * 1024)%nat] TileF32 false; TsFreeTile 0%nat])) = true /\
  (* TPU v5e rejects 256x256 MXU contraction, v6e accepts *)
  allocate_tpu_tile_program TpuV5e
    (mk_test_tp "tpu_v5e"%string 1
      [TsAllocTile 0%nat "a"%string 256%nat [256%nat] TileBF16 false;
       TsAllocTile 1%nat "b"%string 256%nat [256%nat] TileBF16 false;
       TsAllocTile 2%nat "c"%string 256%nat [256%nat] TileF32 true;
       TsContraction 0 (tile_var_ref 2%nat "c"%string) (tile_var_ref 0%nat "a"%string)
         (tile_var_ref 1%nat "b"%string) 256%nat 256%nat 256%nat TileBF16 TamOverwrite false;
       TsFreeTile 2%nat; TsFreeTile 1%nat; TsFreeTile 0%nat]) = None /\
  is_some (allocate_tpu_tile_program TpuV6e
    (mk_test_tp "tpu_v6e"%string 1
      [TsAllocTile 0%nat "a"%string 256%nat [256%nat] TileBF16 false;
       TsAllocTile 1%nat "b"%string 256%nat [256%nat] TileBF16 false;
       TsAllocTile 2%nat "c"%string 256%nat [256%nat] TileF32 true;
       TsContraction 0 (tile_var_ref 2%nat "c"%string) (tile_var_ref 0%nat "a"%string)
         (tile_var_ref 1%nat "b"%string) 256%nat 256%nat 256%nat TileBF16 TamOverwrite false;
       TsFreeTile 2%nat; TsFreeTile 1%nat; TsFreeTile 0%nat])) = true.
Proof.
  vm_compute. repeat split; reflexivity.
Qed.
