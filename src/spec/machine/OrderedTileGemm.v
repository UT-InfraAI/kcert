(** * Native machine for the exact ordered FP32 tiled GEMM (#252).

    The reference scalar IR is unchanged. This optional native machine models
    the CUDA-core kernel printed by emit/OrderedTileGemmPrinter.v for the
    ordered GEMM source

      for r < rows { for c < N { acc = +0; for k < kact { acc = step(A[ia(r,k)], B[ib(r,k,c)], acc) }; C[r*N+c] = acc } }

    where [step] is either one FP32 FMA [fma(a, b, acc)] or the strict pair
    [add(acc, mul(a, b))], as the source spells it, or (#433) the split-TF32
    triple [fma(hi a, hi b, fma(hi a, lo b, fma(lo a, hi b, acc)))] with
    [hi w = rna(w)] and [lo w = rna(w - hi w)] ([tf32-rna/v1], strict FP32
    subtraction). The operand layout (#411)
    fixes the word indices: [ia(r,k)] is [r*P+k], or [k*P+r] for a transposed
    A; [ib(r,k,c)] is [k*N+c], or [c*Q+k] for a transposed B, plus
    [(r/RB)*SB] when the rows are batched [RB] at a time with B batch stride [SB].
    A batched A (#425) reads [(r/RB)*SA + (r mod RB)*P + k]: batch [r/RB] of A
    starts [SA] words after the previous one, and its rows are [P] apart (a
    fixed split of K into slices is a batched product with [SA] the slice width).
    A batched transposed A (#457) reads [k*P + ((r/RB)*SA + r mod RB)]: batch
    [r/RB] of a K-major A starts [SA] words on, and its K rows are [P] apart
    (the K slices of a transposed A).
    The row-major layout without batches is the original form (#252). A masked
    epilogue (#425) stores the chain where the source's triangle predicate
    holds and +0 elsewhere; a tile whose owned outputs the predicate discards
    entirely publishes +0 without staging.

    - The grid has one block per [BM x BN] output tile; tile [tile] is tile row
      [tile / TN_] and tile column [tile mod TN_]. Its first owned row and
      column are [row0] and [col0]. A tile that would cross the row or column
      capacity is staged from the shifted origin [min row0 (M-BM)] (resp.
      [min col0 (N-BN)]), so every staged word lies inside the caller views.
    - The tile's K range is split into [BK]-wide windows. Window [kt] stages
      the words [A[ia(row_base+rho, kt*BK+k)]] and [B[ib(row_base, kt*BK+k, col_base+gam)]]
      for [kt*BK + k < kact], and [+0] elsewhere. A batched tile lies inside
      one batch, so its B window is the batch of its staged origin. A thread consumes only the
      first [min BK (kact - kt*BK)] staged positions of every window, in
      increasing order, so it applies exactly [kact] steps.
    - Thread [tid] owns the [TM x TN] register tile of local rows
      [gt_local_row t tid i] and columns [gt_local_col t tid j]. It publishes
      the outputs of rows [r >= row0], [r < rows] and columns [c >= col0]
      (shifted rows and columns belong to the neighbouring tile).

    One machine action is a thread publishing all of its outputs. Shared-memory
    copies, barriers, register fragments and the guarded stores of the printed
    kernel are inside the external printer/backend correspondence boundary
    (docs/SOURCE_REFINEMENT_MODEL.md). No device premise is involved: every
    step is the source's own FP32 operation. *)
From Stdlib Require Import ZArith.ZArith Lists.List Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import FloatingBits FloatingCompute.
From Kcert.Spec.target Require Import Tf32Numerics.
Import ListNotations.
Open Scope nat_scope.

(** The split-TF32 body (#433) is a third arithmetic. Only
    [contraction.split_tf32_mma] maps it; [contraction.ordered_fp32_tiles]
    refuses it. The single-TF32 body (#581) is a fourth: one FP32 FMA of the
    two [tf32-rna/v1] words. Only [contraction.tf32_wgmma] maps it; the other
    GEMM passes refuse it. *)
Inductive gt_arithmetic := GtFma | GtMulAdd | GtSplitTf32 | GtTf32.

(** Operand layouts (#411). *)
Record gt_layout := {
  gt_a_transposed:bool;  (* A[k*P + r] rather than A[r*P + k] *)
  gt_b_transposed:bool;  (* B[c*Q + k] rather than B[k*N + c] *)
  gt_b_pitch:nat;        (* Q: the row pitch of a transposed B *)
  gt_batch_rows:nat;     (* RB: rows per batch; 0 when the rows are not batched *)
  gt_batch_stride:nat;   (* SB: B words per batch *)
  gt_a_batched:bool;     (* A[(r/RB)*SA + (r mod RB)*P + k] (#425); transposed: A[k*P + (r/RB)*SA + r mod RB] (#457) *)
  gt_a_batch_stride:nat; (* SA: A words between batches *)
  gt_batch_shift:bool    (* per-batch tile rows: each batch's rows are tiled on their own, its last tile staged from
                            the batch's shifted origin, so [BM] need not divide [RB] (contraction.tf32_mma_gemm only) *)
}.
Definition gt_row_major : gt_layout :=
  {|gt_a_transposed:=false;gt_b_transposed:=false;gt_b_pitch:=0;gt_batch_rows:=0;gt_batch_stride:=0;
    gt_a_batched:=false;gt_a_batch_stride:=0;gt_batch_shift:=false|}.

(** Masked epilogue (#425): the source stores its chain where its own
    triangle predicate holds and the exact word +0 elsewhere. *)
Inductive gt_mask_kind :=
| GtMaskNone    (* the store is the chain *)
| GtMaskUpper   (* [column >= row]: [cmpi uge, column, row] *)
| GtMaskLower.  (* [column <= row]: [cmpi ule, column, row] *)
Definition gt_keepb mask (r c:nat) := match mask with
  | GtMaskNone=>true | GtMaskUpper=>Nat.leb r c | GtMaskLower=>Nat.leb c r end.

Record gt_shape := {
  gt_rows_cap:nat;   (* rows of the A and C views the kernel may stage *)
  gt_columns:nat;    (* N: columns of B and C, and the C row pitch *)
  gt_pitch:nat;      (* P: the A row pitch (the K-row pitch of a transposed A) *)
  gt_arith:gt_arithmetic;
  gt_operands:gt_layout;
  gt_mask:gt_mask_kind
}.

Record gt_tile := {
  gt_bm:nat; gt_bn:nat; gt_bk:nat;   (* block tile and K window *)
  gt_wm:nat; gt_wn:nat;             (* warp tile *)
  gt_lm:nat                         (* lanes along rows; [32 / lm] along columns *)
}.

Definition gt_ln t := 32/gt_lm t.
Definition gt_tm t := gt_wm t/gt_lm t.
Definition gt_tn t := gt_wn t/gt_ln t.
Definition gt_warps_m t := gt_bm t/gt_wm t.
Definition gt_warps_n t := gt_bn t/gt_wn t.
Definition gt_threads t := 32*(gt_warps_m t*gt_warps_n t).
(** Tile rows of one batch when the rows are tiled per batch ([gt_batch_shift]). *)
Definition gt_batch_tiles s t := (gt_batch_rows (gt_operands s)+gt_bm t-1)/gt_bm t.
Definition gt_tiles_m s t :=
  if gt_batch_shift (gt_operands s) then gt_rows_cap s/gt_batch_rows (gt_operands s)*gt_batch_tiles s t
  else (gt_rows_cap s+gt_bm t-1)/gt_bm t.
Definition gt_tiles_n s t := (gt_columns s+gt_bn t-1)/gt_bn t.
Definition gt_grid s t := gt_tiles_m s t*gt_tiles_n s t.

(** A batched tile never crosses a batch: [BM] divides the batch and the row capacity; or, with per-batch tile
    rows, the capacity is whole batches of at least [BM] rows. Only batched rows are tiled per batch. *)
Definition gt_batch_validb s t := match gt_batch_rows (gt_operands s) with
  | O=>negb (gt_batch_shift (gt_operands s))
  | S _=>if gt_batch_shift (gt_operands s)
    then Nat.leb (gt_bm t) (gt_batch_rows (gt_operands s)) && Nat.eqb (gt_rows_cap s mod gt_batch_rows (gt_operands s)) 0
    else Nat.eqb (gt_batch_rows (gt_operands s) mod gt_bm t) 0 && Nat.eqb (gt_rows_cap s mod gt_bm t) 0 end.
(** Accepted geometries. *)
Definition gt_validb s t :=
  (0<?gt_lm t) && (32 mod gt_lm t=?0) && (0<?gt_wm t) && (0<?gt_wn t) &&
  (gt_wm t mod gt_lm t=?0) && (gt_wn t mod gt_ln t=?0) &&
  (0<?gt_tm t) && (gt_tm t mod 4=?0) && (0<?gt_tn t) && (gt_tn t mod 4=?0) &&
  (0<?gt_bm t) && (gt_bm t mod gt_wm t=?0) && (0<?gt_bn t) && (gt_bn t mod gt_wn t=?0) &&
  (0<?gt_bk t) && (gt_bm t<=?gt_rows_cap s) && (gt_bn t<=?gt_columns s) && gt_batch_validb s t.

(** ** The source's FP32 step *)
Definition gt_fma_word a b c := match floating_compute_fma Binary32 NearestEven a b c with Some r=>r | None=>0%Z end.
Definition gt_binary_word operation a b :=
  match floating_compute_binary Binary32 NearestEven operation a b with Some r=>r | None=>0%Z end.
(** The split-TF32 words of a raw FP32 word [w] (#433): [hi w = rna(w)] and
    [lo w = rna(w - hi w)], with the strict FP32 subtraction. *)
Definition gt_split_hi (w:Z) : Z := tf32_rna_word w.
Definition gt_split_lo (w:Z) : Z := tf32_rna_word (gt_binary_word ComputeSubtract w (tf32_rna_word w)).
(** One split step: [lo a * hi b], then [hi a * lo b], then [hi a * hi b], each one FP32 FMA. *)
Definition gt_split_step (a b acc:Z) : Z :=
  gt_fma_word (gt_split_hi a) (gt_split_hi b)
    (gt_fma_word (gt_split_hi a) (gt_split_lo b) (gt_fma_word (gt_split_lo a) (gt_split_hi b) acc)).
(** One single-TF32 step (#581): [rna a * rna b] fused into the carry. *)
Definition gt_tf32_step (a b acc:Z) : Z := gt_fma_word (tf32_rna_word a) (tf32_rna_word b) acc.
(** The split step stays folded under [cbn] and [simpl]: proofs about the
    other arithmetics never expand it. *)
Arguments gt_split_step : simpl never.
Arguments gt_split_hi : simpl never.
Arguments gt_split_lo : simpl never.
Arguments gt_tf32_step : simpl never.
Definition gt_step s (a b acc:Z) : Z := match gt_arith s with
  | GtFma=>gt_fma_word a b acc
  | GtMulAdd=>gt_binary_word ComputeAdd acc (gt_binary_word ComputeMultiply a b)
  | GtSplitTf32=>gt_split_step a b acc
  | GtTf32=>gt_tf32_step a b acc end.

(** ** Operand word indices *)
Definition gt_a_index s r k :=
  if gt_a_transposed (gt_operands s) then
    if gt_a_batched (gt_operands s) then
      k*gt_pitch s+(r/gt_batch_rows (gt_operands s)*gt_a_batch_stride (gt_operands s)+r mod gt_batch_rows (gt_operands s))
    else k*gt_pitch s+r
  else if gt_a_batched (gt_operands s) then
    r/gt_batch_rows (gt_operands s)*gt_a_batch_stride (gt_operands s)+r mod gt_batch_rows (gt_operands s)*gt_pitch s+k
  else r*gt_pitch s+k.
Definition gt_b_inner s k c :=
  if gt_b_transposed (gt_operands s) then c*gt_b_pitch (gt_operands s)+k else k*gt_columns s+c.
Definition gt_b_index s r k c := match gt_batch_rows (gt_operands s) with
  | O=>gt_b_inner s k c
  | S _=>r/gt_batch_rows (gt_operands s)*gt_batch_stride (gt_operands s)+gt_b_inner s k c end.

(** The declared chain of output [(r, c)] over the caller words [A] and [B]. *)
Definition gt_chain s (A B:nat->Z) kact r c : Z :=
  fold_left (fun acc k=>gt_step s (A (gt_a_index s r k)) (B (gt_b_index s r k c)) acc) (seq 0 kact) 0%Z.

(** The declared word of output [(r, c)]: the chain, or +0 where the mask discards it. *)
Definition gt_output s (A B:nat->Z) kact r c : Z :=
  if gt_keepb (gt_mask s) r c then gt_chain s A B kact r c else 0%Z.

(** ** Tiles *)
Definition gt_tile_row s t tile := tile/gt_tiles_n s t.
Definition gt_tile_col s t tile := tile mod gt_tiles_n s t.
(** Per-batch tile rows: tile row [tr] is local tile row [tr mod TPB] of batch [tr / TPB]; its staged origin is
    shifted inside the batch ([min (l*BM) (RB-BM)]) and, for a tile row past the capacity, clamped like the
    unbatched origin (so every staged row lies inside the views for every tile). *)
Definition gt_row0 s t tile :=
  if gt_batch_shift (gt_operands s)
  then gt_tile_row s t tile/gt_batch_tiles s t*gt_batch_rows (gt_operands s)+gt_tile_row s t tile mod gt_batch_tiles s t*gt_bm t
  else gt_tile_row s t tile*gt_bm t.
Definition gt_col0 s t tile := gt_tile_col s t tile*gt_bn t.
Definition gt_row_base s t tile :=
  if gt_batch_shift (gt_operands s)
  then Nat.min (gt_tile_row s t tile/gt_batch_tiles s t*gt_batch_rows (gt_operands s)+
    Nat.min (gt_tile_row s t tile mod gt_batch_tiles s t*gt_bm t) (gt_batch_rows (gt_operands s)-gt_bm t))
    (gt_rows_cap s-gt_bm t)
  else Nat.min (gt_row0 s t tile) (gt_rows_cap s-gt_bm t).
Definition gt_col_base s t tile := Nat.min (gt_col0 s t tile) (gt_columns s-gt_bn t).

(** Register tile of thread [tid]: warp [tid / 32], lane [tid mod 32]. *)
Definition gt_local_row t tid i :=
  (tid/32/gt_warps_n t)*gt_wm t+(i/4)*(gt_lm t*4)+(tid mod 32/gt_ln t)*4+i mod 4.
Definition gt_local_col t tid j :=
  (tid/32 mod gt_warps_n t)*gt_wn t+(j/4)*(gt_ln t*4)+(tid mod 32 mod gt_ln t)*4+j mod 4.

(** ** K windows *)
Definition gt_k_tiles t kact := (kact+gt_bk t-1)/gt_bk t.
Definition gt_k_count t kact kt := Nat.min (gt_bk t) (kact-kt*gt_bk t).
Definition gt_stage_a s t (A:nat->Z) kact tile kt k rho : Z :=
  if kt*gt_bk t+k<?kact then A (gt_a_index s (gt_row_base s t tile+rho) (kt*gt_bk t+k)) else 0%Z.
Definition gt_stage_b s t (B:nat->Z) kact tile kt k gam : Z :=
  if kt*gt_bk t+k<?kact then B (gt_b_index s (gt_row_base s t tile) (kt*gt_bk t+k) (gt_col_base s t tile+gam)) else 0%Z.
(** The register carry of local output [(rho, gam)]: every window in order,
    and inside a window only its live positions in order. *)
Definition gt_window s t A B kact tile rho gam (acc:Z) kt :=
  fold_left (fun acc' k=>gt_step s (gt_stage_a s t A kact tile kt k rho) (gt_stage_b s t B kact tile kt k gam) acc')
    (seq 0 (gt_k_count t kact kt)) acc.
Definition gt_tile_value s t A B kact tile rho gam : Z :=
  fold_left (gt_window s t A B kact tile rho gam) (seq 0 (gt_k_tiles t kact)) 0%Z.

(** ** Zero tiles (#425)
    A tile every owned output of which the mask discards: its owned rows are
    at least [row0] and below [row0+BM], its owned columns at least [col0] and
    below [col0+BN]. Such a tile publishes +0 without staging or steps. *)
Definition gt_zero_tileb s t tile := match gt_mask s with
  | GtMaskNone=>false
  | GtMaskUpper=>gt_col0 s t tile+gt_bn t<=?gt_row0 s t tile
  | GtMaskLower=>gt_row0 s t tile+gt_bm t<=?gt_col0 s t tile end.
(** The word a thread publishes for local output [(rho, gam)] at [(r, c)]. *)
Definition gt_published_word s t A B kact tile rho gam r c : Z :=
  if gt_zero_tileb s t tile then 0%Z
  else if gt_keepb (gt_mask s) r c then gt_tile_value s t A B kact tile rho gam else 0%Z.

(** ** Publication *)
Definition gt_thread_outputs s t A B rows kact tile tid : list (nat*Z) :=
  flat_map (fun i=>flat_map (fun j=>
    let rho:=gt_local_row t tid i in let gam:=gt_local_col t tid j in
    let r:=gt_row_base s t tile+rho in let c:=gt_col_base s t tile+gam in
    if (gt_row0 s t tile<=?r) && (r<?rows) && (gt_col0 s t tile<=?c)
    then [(r*gt_columns s+c,gt_published_word s t A B kact tile rho gam r c)] else [])
  (seq 0 (gt_tn t))) (seq 0 (gt_tm t)).

Record gt_state := {
  gt_done:nat->nat->bool;   (* threads that have published, by tile and thread *)
  gt_log:list (nat*Z)       (* published outputs, latest first *)
}.
Definition gt_initial : gt_state := {|gt_done:=fun _ _=>false;gt_log:=[]|}.
Definition gt_mark (done:nat->nat->bool) tile tid :=
  fun tile' tid'=>if Nat.eqb tile' tile && Nat.eqb tid' tid then true else done tile' tid'.
(** Physical action: thread [tid] of block [tile] publishes its register tile. *)
Inductive gt_machine_step s t A B rows kact : nat*nat -> gt_state -> gt_state -> Prop :=
| GtStep : forall tile tid state,
    tile<gt_grid s t -> tid<gt_threads t -> gt_done state tile tid=false ->
    gt_machine_step s t A B rows kact (tile,tid) state
      {|gt_done:=gt_mark (gt_done state) tile tid;
        gt_log:=rev (gt_thread_outputs s t A B rows kact tile tid)++gt_log state|}.
Inductive gt_run s t A B rows kact : list (nat*nat) -> gt_state -> gt_state -> Prop :=
| GtRunDone : forall state,gt_run s t A B rows kact [] state state
| GtRunStep : forall action actions state middle final,
    gt_machine_step s t A B rows kact action state middle ->
    gt_run s t A B rows kact actions middle final ->
    gt_run s t A B rows kact (action::actions) state final.
Definition gt_finished s t state :=
  forall tile tid,tile<gt_grid s t -> tid<gt_threads t -> gt_done state tile tid=true.
(** Final output words: the latest publication of an index, if any. *)
Fixpoint gt_log_word (log:list (nat*Z)) index : option Z := match log with
  | []=>None
  | (written,word)::older=>if Nat.eqb written index then Some word else gt_log_word older index end.

(** Every active output is published exactly once, with its declared word
    (the chain, masked by the source's predicate), and nothing else is published. *)
Definition gt_outputs_exact s (A B:nat->Z) rows kact (state:gt_state) :=
  NoDup (map fst (gt_log state)) /\
  (forall index word,In (index,word) (gt_log state) -> index<rows*gt_columns s) /\
  (forall r c,r<rows -> c<gt_columns s ->
    gt_log_word (gt_log state) (r*gt_columns s+c)=Some (gt_output s A B kact r c)).
