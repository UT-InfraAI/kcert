(** * Normalized MLIR candidate for the synchronous double-buffered ordered FP32
    tiled GEMM (KCert #1649 Phase 1).

    Instantiates [Kcert.Analyses.staged.SyncDoubleBuffer] for row-major FP32
    GEMM ([gt_row_major] or a batched row-major B ([ots_gemm_ok], #1750),
    [GtFma] or [GtMulAdd], [GtMaskNone]).
    Uses static [WorkgroupSpace] memrefs [id_as] and [id_bs] and emits 4
    consecutive scalar [memref.load]s per 4-element fragment group (which LLVM
    NVPTX vectorizes to [ld.shared.v4.b32] / [LDS.128]). *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith NArith.NArith Arith.PeanoNat Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps FloatingBits FloatingOps FloatingCompute FloatingConversions
  NormalizedTypes NormalizedFloating NormalizedPrimitive NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.machine Require Import Memref LaunchContext OrderedTileGemm OrderedTileConv.
From Kcert.Analyses.staged Require Import SyncDoubleBuffer.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate.
From Kcert.Analyses.plans Require Import OrderedTileGemmPlan.
From Kcert.Forms.ordered_tile_sync Require Import OtsEpGraph.
Import ListNotations.
Open Scope string_scope.
Open Scope list_scope.
Open Scope Z_scope.

(** ** Plan record *)
Record ots_plan := {
  ots_shape : gt_shape;
  ots_tile : gt_tile;
  ots_a_extent : Z;
  ots_b_extent : Z;
  ots_c_extent : Z;
  ots_symbol : string;
  (** The GPU module holding the kernel (the session selector's module). *)
  ots_module : string;
  (** The caller layout: [false] is [(A, B, C, rows, count)] (parameters
      [0 .. 4]); [true] is [(A, B, C, rows, n, count)] (parameters [0 .. 5]),
      whose index parameter [4] (the bench sources' [active_n]) the kernel
      does not read, as the legacy printer does not. *)
  ots_wide : bool;
  (** [None]: a row-major GEMM. [Some cs]: the implicit-GEMM convolution of
      [spec/machine/OrderedTileConv.v] (#1700), with shape
      [oc_gemm_shape cs rows_cap]. [A] is the weight, [B] the input read
      through [oc_im2col], the reduction count is the constant [oc_terms cs],
      and the caller layout is [(input, weight, output, rows)] (parameters
      [0 .. 3]). *)
  ots_late : bool; (** the loop body runs its k-steps after the store and the fetch *)
  ots_conv : option oc_shape;
  (** [Some ep] (with [ots_conv = Some cs]): the convolution publishes the
      scalar epilogue [ep] of [OtsEpGraph] on each accumulator and the word
      [D[r mod oc_out_channels cs]] of the read-only view [D] at its row [r]
      (#1700); the caller layout is [(input, weight, D, output, rows)]. *)
  ots_ep : option ots_ep_plan
}.

(** A checked epilogue ([ote_okb]) over a view of at most [2^62] words. *)
Definition ots_ep_checkb (ep : ots_ep_plan) : bool :=
  ote_okb ep && (0 <=? ote_bias_extent ep) && (ote_bias_extent ep <? 2 ^ 62).

(** The epilogue of a plan, with its convolution: the candidate publishes
    an epilogue only when it is checked. *)
Definition ots_ep_on (plan : ots_plan) : option (ots_ep_plan * oc_shape) :=
  match ots_ep plan, ots_conv plan with
  | Some ep, Some cs => if ots_ep_checkb ep then Some (ep, cs) else None
  | _, _ => None
  end.

Lemma ots_ep_on_some : forall plan ep cs, ots_ep_on plan = Some (ep, cs) ->
  ots_ep plan = Some ep /\ ots_conv plan = Some cs /\ ots_ep_checkb ep = true.
Proof.
  intros plan ep cs On; unfold ots_ep_on in On.
  destruct (ots_ep plan) as [e|]; [|discriminate]; destruct (ots_conv plan) as [c|]; [|discriminate].
  destruct (ots_ep_checkb e) eqn:Ok; [|discriminate]; injection On as <- <-; auto.
Qed.

(** ** Tile geometry helpers (parameterized by [gt_tile] alone) *)
Definition ots_a_group (t : gt_tile) (i : nat) : nat := (i mod (gt_bk t / gt_akw t))%nat.
Definition ots_a_row (t : gt_tile) (i : nat) : nat := (i / (gt_bk t / gt_akw t))%nat.
Definition ots_b_row (t : gt_tile) (j : nat) : nat := (j / gt_b_strips t)%nat.
Definition ots_b_strip (t : gt_tile) (j : nat) : nat := (j mod gt_b_strips t)%nat.
(** ** Transposed [B] (#1750 S2)
    A transposed [B] ([B[c * Q + k]]) is staged K-inner, as [A] is: [AKW]
    threads take [AKW] consecutive [k] of one column, a pass covers
    [NT / AKW] columns, and word [j] of a thread is K group [j mod (BK / AKW)]
    of column pass [j / (BK / AKW)]. Its staged buffer rows are [BN + 4]
    words apart, so that the [AKW] threads of a column store to distinct
    banks; a row-major [B] keeps the pitch [BN] and its text. [bt] is
    [ots_btr plan] below. *)
Definition ots_bp (bt : bool) (t : gt_tile) : nat := if bt then (gt_bn t + 4)%nat else gt_bn t.
Definition ots_b_scratch (bt : bool) (t : gt_tile) : nat := (2 * gt_bk t * ots_bp bt t)%nat.
Definition ots_bt_groups (t : gt_tile) : nat := (gt_bk t / gt_akw t)%nat.
Definition ots_bt_cols (t : gt_tile) : nat := (gt_threads t / gt_akw t)%nat.
(** The [k] and column offsets of word [j] in its thread's pattern. *)
Definition ots_b_koff (bt : bool) (t : gt_tile) (j : nat) : nat :=
  if bt then (j mod ots_bt_groups t * gt_akw t)%nat else (ots_b_row t j * gt_b_rows_per_pass t)%nat.
Definition ots_b_coff (bt : bool) (t : gt_tile) (j : nat) : nat :=
  if bt then (j / ots_bt_groups t * ots_bt_cols t)%nat else (ots_b_strip t j * gt_b_width t)%nat.
(** The linear index of [(k, c)] in a [B] of [N] columns or pitch [Q], and the step of one K tile. *)
Definition ots_b_lin (bt : bool) (N Q k c : nat) : nat := if bt then (c * Q + k)%nat else (k * N + c)%nat.
Definition ots_kstep (bt : bool) (t : gt_tile) (N : nat) : nat := if bt then gt_bk t else (gt_bk t * N)%nat.
(** Whether the plan stages a transposed [B]: a GEMM only. *)
Definition ots_btr (plan : ots_plan) : bool :=
  match ots_conv plan with None => gt_b_transposed (gt_operands (ots_shape plan)) | Some _ => false end.
Definition ots_nl (t : gt_tile) : nat := (gt_a_count t + gt_b_count t)%nat.
Definition ots_na (t : gt_tile) : nat := (gt_tm t * gt_tn t)%nat.

(** ** Collision-free SSA identifier layout
    All identifiers are strictly below [230000] and fall into pairwise-disjoint
    intervals for any valid tile with [TM * TN <= 128], [BK <= 64], [TM <= 32],
    [TN <= 32], and [ACOUNT + BCOUNT <= 1024]. *)

(* Parameters (0..5) *)
Definition id_a : nat := 0%nat.
Definition id_b : nat := 1%nat.
Definition id_c : nat := 2%nat.
Definition id_rows : nat := 3%nat.
(** The operand views: a convolution caller passes the input ([B]) first. *)
Definition ots_view_a (plan : ots_plan) : nat := match ots_conv plan with None => id_a | Some _ => id_b end.
Definition ots_view_b (plan : ots_plan) : nat := match ots_conv plan with None => id_b | Some _ => id_a end.
Lemma ots_views_small : forall plan, (ots_view_a plan < 2 /\ ots_view_b plan < 2)%nat.
Proof. intros plan; unfold ots_view_a, ots_view_b, id_a, id_b; destruct (ots_conv plan); split; repeat constructor. Qed.
(** The unread index parameter of the wide layout. *)
Definition id_spare : nat := 4%nat.
(** The epilogue layout [(input, weight, D, output, rows)]: the read-only
    view [D] is parameter [2] and the output and the row count move to [3]
    and [4], so that the candidate's parameter identities are its positions,
    as the source's are. *)
Definition id_d : nat := 2%nat.
Definition id_c_ep : nat := 3%nat.
Definition id_rows_ep : nat := 4%nat.
(** The output view and the row count the body reads. *)
Definition ots_id_c (plan : ots_plan) : nat := match ots_ep_on plan with Some _ => id_c_ep | None => id_c end.
Definition ots_id_rows (plan : ots_plan) : nat := S (ots_id_c plan).
Lemma ots_id_c_range : forall plan, (2 <= ots_id_c plan <= 3)%nat.
Proof. intros plan; unfold ots_id_c, id_c, id_c_ep; destruct (ots_ep_on plan); split; repeat constructor. Qed.
Lemma ots_id_c_on : forall plan, ots_ep_on plan <> None -> ots_id_c plan = id_c_ep.
Proof. intros plan On; unfold ots_id_c; destruct (ots_ep_on plan); [reflexivity | exfalso; apply On; reflexivity]. Qed.
Lemma ots_id_c_off : forall plan, ots_ep_on plan = None -> ots_id_c plan = id_c.
Proof. intros plan Off; unfold ots_id_c; rewrite Off; reflexivity. Qed.
Lemma ots_id_rows_on : forall plan, ots_ep_on plan <> None -> ots_id_rows plan = id_rows_ep.
Proof. intros plan On; unfold ots_id_rows; rewrite (ots_id_c_on plan On); reflexivity. Qed.
Lemma ots_id_rows_off : forall plan, ots_ep_on plan = None -> ots_id_rows plan = id_rows.
Proof. intros plan Off; unfold ots_id_rows; rewrite (ots_id_c_off plan Off); reflexivity. Qed.
Lemma ots_ep_on_gemm : forall plan, ots_conv plan = None -> ots_ep_on plan = None.
Proof. intros plan Conv; unfold ots_ep_on; rewrite Conv; destruct (ots_ep plan); reflexivity. Qed.
Lemma ots_id_c_lt10 : forall plan, (ots_id_c plan < 10)%nat.
Proof. intros plan; pose proof (ots_id_c_range plan); lia. Qed.
Lemma ots_id_rows_lt10 : forall plan, (ots_id_rows plan < 10)%nat.
Proof. intros plan; unfold ots_id_rows; pose proof (ots_id_c_range plan); lia. Qed.
(** Range facts for [lia] over the plan's output and row identities. *)
Ltac ots_id_facts :=
  repeat match goal with
  | |- context [ots_id_rows ?p] => unfold ots_id_rows
  | H : context [ots_id_rows ?p] |- _ => unfold ots_id_rows in H
  end;
  repeat match goal with
  | |- context [ots_id_c ?p] =>
      lazymatch goal with
      | _ : (2 <= ots_id_c p <= 3)%nat |- _ => fail
      | _ => pose proof (ots_id_c_range p)
      end
  end.
(** The reduction-count parameter: [4] in the five-parameter layout, [5] in
    the wide one. *)
Definition ots_count_param (plan : ots_plan) : nat := if ots_wide plan then 5%nat else 4%nat.
Lemma ots_count_param_small : forall plan, (4 <= ots_count_param plan < 10)%nat.
Proof. intros plan; unfold ots_count_param; destruct (ots_wide plan); split; repeat constructor. Qed.
(** The body's copy of the count ([arith.addi count, 0], the second setup
    instruction), so that every later use names one fixed identity. *)
Definition id_count : nat := 34%nat.

(* Batched GEMM setup (35..39, #1750): [B] words of row [r] start at batch [r / RB], [SB] words apart. *)
Definition id_bin : nat := 35%nat.
Definition id_c_rb : nat := 36%nat.
Definition id_c_sb : nat := 37%nat.
Definition id_bbq : nat := 38%nat.
Definition id_bbat : nat := 39%nat.

(* Transposed B constants (96..97, #1750 S2): the pitch [Q] of [B] and the staged pitch [BP]. *)
Definition id_c_q : nat := 96%nat.
Definition id_c_bp : nat := 97%nat.

(* Workgroup views (10000..10001) *)
Definition id_as : nat := (10 * 1000)%nat.
Definition id_bs : nat := (10 * 1000 + 1)%nat.

(* Barrier static sites *)
Definition site_prologue : N := 9001%N.
Definition site_loop : N := 9002%N.
Definition site_steady : N := 9003%N.

(* Setup constants (10..33) *)
Definition id_zero : nat := 10%nat.
Definition id_one : nat := 11%nat.
Definition id_two : nat := 12%nat.
Definition id_fz : nat := 13%nat.
Definition id_c32 : nat := 14%nat.
Definition id_c4 : nat := 15%nat.
Definition id_c_tiles_n : nat := 16%nat.
Definition id_c_bm : nat := 17%nat.
Definition id_c_bn : nat := 18%nat.
Definition id_c_bk : nat := 19%nat.
Definition id_c_m_sub_bm : nat := 20%nat.
Definition id_c_n_sub_bn : nat := 21%nat.
Definition id_c_warps_n : nat := 22%nat.
Definition id_c_wm : nat := 23%nat.
Definition id_c_wn : nat := 24%nat.
Definition id_c_ln : nat := 25%nat.
Definition id_c_akw : nat := 26%nat.
Definition id_c_bw : nat := 27%nat.
Definition id_c_p : nat := 28%nat.
Definition id_c_n : nat := 29%nat.
Definition id_c_ap : nat := 30%nat.
Definition id_c_bkap : nat := 31%nat.
Definition id_c_bkbn : nat := 32%nat.
Definition id_c_bkn : nat := 33%nat.
(** The constant that holds the staged [B] pitch: [BN] itself when [B] is row-major. *)
Definition ots_id_bp (plan : ots_plan) : nat := if ots_btr plan then id_c_bp else id_c_bn.

(* Thread / tile coordinates (40..77) *)
Definition id_tid : nat := 40%nat.
Definition id_tile : nat := 41%nat.
Definition id_trow : nat := 42%nat.
Definition id_tcol : nat := 43%nat.
Definition id_row0 : nat := 44%nat.
Definition id_col0 : nat := 45%nat.
Definition id_rowb_cmp : nat := 46%nat.
Definition id_rowb : nat := 47%nat.
Definition id_colb_cmp : nat := 48%nat.
Definition id_colb : nat := 49%nat.
Definition id_warp : nat := 50%nat.
Definition id_lane : nat := 51%nat.
Definition id_wq : nat := 52%nat.
Definition id_wr : nat := 53%nat.
Definition id_wm : nat := 54%nat.
Definition id_wn : nat := 55%nat.
Definition id_lm : nat := 56%nat.
Definition id_ln : nat := 57%nat.
Definition id_ak : nat := 58%nat.
Definition id_ar : nat := 59%nat.
Definition id_bn : nat := 60%nat.
Definition id_bk : nat := 61%nat.
Definition id_arow : nat := 62%nat.
Definition id_arowp : nat := 63%nat.
Definition id_aidx : nat := 64%nat.
Definition id_bkn_off : nat := 65%nat.
Definition id_bcol : nat := 66%nat.
Definition id_bidx : nat := 67%nat.
Definition id_asak : nat := 68%nat.
Definition id_as0 : nat := 69%nat.
Definition id_bsbk : nat := 70%nat.
Definition id_bs0 : nat := 71%nat.
Definition id_lm4 : nat := 72%nat.
Definition id_fa0 : nat := 73%nat.
Definition id_ln4 : nat := 74%nat.
Definition id_fb0 : nat := 75%nat.
Definition id_full : nat := 76%nat.
Definition id_rem : nat := 77%nat.

(* Peel split bound [nm = full >= 2 ? full - 2 : 0] (78..80) *)
Definition id_nm_cmp : nat := 78%nat.
Definition id_nm_sub : nat := 79%nat.
Definition id_nm : nat := 80%nat.

(* Convolution setup (81..95) *)
Definition id_c_oc : nat := 81%nat.
Definition id_c_cxb : nat := 82%nat.
Definition id_c_ow : nat := 83%nat.
Definition id_c_dw : nat := 84%nat.
Definition id_c_owh : nat := 85%nat.
Definition id_c_dh : nat := 86%nat.
Definition id_c_kw : nat := 87%nat.
Definition id_c_kdw : nat := 88%nat.
Definition id_c_kwh : nat := 89%nat.
Definition id_c_kdh : nat := 90%nat.
Definition id_c_taps : nat := 91%nat.
Definition id_c_kdd : nat := 92%nat.
Definition id_wrow : nat := 93%nat.
Definition id_batch : nat := 94%nat.
Definition id_cxb : nat := 95%nat.

(* Main loop control & offsets (100..115) *)
Definition id_main_t : nat := 100%nat.
Definition id_m_par : nat := 101%nat.
Definition id_m_ao : nat := 102%nat.
Definition id_m_bo : nat := 103%nat.
Definition id_m_nao : nat := 104%nat.
Definition id_m_nbo : nat := 105%nat.
Definition id_m_next : nat := 106%nat.
Definition id_m_next_ok : nat := 107%nat.
Definition id_m_fa : nat := 108%nat.
Definition id_m_fb : nat := 109%nat.
Definition id_m_next_k : nat := 110%nat.
Definition id_m_next_kn : nat := 111%nat.
Definition id_m_next_aidx : nat := 112%nat.
Definition id_m_next_bidx : nat := 113%nat.
Definition id_m_next_ak : nat := 114%nat.
Definition id_m_next_bk : nat := 115%nat.

(* Tail setup & loop control (120..129) *)
Definition id_t_par : nat := 120%nat.
Definition id_t_ao : nat := 121%nat.
Definition id_t_bo : nat := 122%nat.
Definition id_t_fa : nat := 123%nat.
Definition id_t_fb : nat := 124%nat.
Definition id_tail_k : nat := 125%nat.
Definition id_t_ka : nat := 126%nat.
Definition id_t_kb : nat := 127%nat.
Definition id_t_fka : nat := 128%nat.
Definition id_t_fkb : nat := 129%nat.

(* Epilogue base offsets (130..133) *)
Definition id_e_sr0 : nat := 130%nat.
Definition id_e_srl : nat := 131%nat.
Definition id_e_sc0 : nat := 132%nat.
Definition id_e_scl : nat := 133%nat.

(* Epilogue literals (134..149) *)
Definition id_e_lit (k : nat) : nat := (134 + k)%nat.

(* Indexed ranges above 20000 *)
(* 1. Prologue window 0: [20000 .. 52767], stride 32, 9 IDs per q *)
Definition id_pro0_base (q : nat) : nat := (20 * 1000 + 32 * q)%nat.

(* 2. Prologue window 1: [60000 .. 92767], stride 32, 7 IDs per q *)
Definition id_pro1_base (q : nat) : nat := (60 * 1000 + 32 * q)%nat.
Definition id_pro1_val (q : nat) : nat := (60 * 1000 + 32 * q + 5)%nat.

(* 3. Main loop carry accumulators: [100000 .. 100127] *)
Definition id_main_carry_acc (q : nat) : nat := (100 * 1000 + q)%nat.

(* 4. Main loop carry held: [101000 .. 102023] *)
Definition id_main_carry_held (q : nat) : nat := (101 * 1000 + q)%nat.

(* 5. Main loop result accumulators: [103000 .. 103127] *)
Definition id_main_res_acc (q : nat) : nat := (103 * 1000 + q)%nat.

(* 6. Main loop result held: [104000 .. 105023] *)
Definition id_main_res_held (q : nat) : nat := (104 * 1000 + q)%nat.

(* 6a. Steady-state loop result accumulators: [106000 .. 106127] *)
Definition id_steady_res_acc (q : nat) : nat := (106 * 1000 + q)%nat.

(* 6b. Steady-state loop result held: [107000 .. 108023] *)
Definition id_steady_res_held (q : nat) : nat := (107 * 1000 + q)%nat.

(* 7. Main loop store held: [110000 .. 114095], stride 4, 3 IDs per q *)
Definition id_m_store_base (q : nat) : nat := (110 * 1000 + 4 * q)%nat.

(* 8. Main loop fetch next: [120000 .. 152767], stride 32, 8 IDs per q *)
Definition id_m_fetch_base (q : nat) : nat := (120 * 1000 + 32 * q)%nat.
Definition id_m_fetch_val (q : nat) : nat := (120 * 1000 + 32 * q + 6)%nat.

(* 9. Main loop K-step A fragment loads: [160000 .. 169999] *)
Definition id_m_a_base (k e : nat) : nat := (160 * 1000 + 128 * k + 4 * e)%nat.
Definition id_m_ael (k e : nat) : nat := (160 * 1000 + 128 * k + 4 * e + 2)%nat.

(* 10. Main loop K-step B fragment loads: [170000 .. 179999] *)
Definition id_m_b_base (k e : nat) : nat := (170 * 1000 + 128 * k + 4 * e)%nat.
Definition id_m_bel (k e : nat) : nat := (170 * 1000 + 128 * k + 4 * e + 2)%nat.

(* 11. Main loop K-step accumulators & muls: [180000 .. 199999] *)
Definition id_m_mul (k q : nat) : nat := (180 * 1000 + 256 * k + 2 * q)%nat.
Definition id_m_acc_step (k q : nat) : nat := (180 * 1000 + 256 * k + 2 * q + 1)%nat.

(* 12. Tail loop carry accumulators: [200000 .. 200127] *)
Definition id_tail_carry_acc (q : nat) : nat := (200 * 1000 + q)%nat.

(* 13. Tail loop result accumulators: [201000 .. 201127] *)
Definition id_tail_res_acc (q : nat) : nat := (201 * 1000 + q)%nat.

(* 14. Tail loop A fragment loads: [202000 .. 202127] *)
Definition id_t_a_base (e : nat) : nat := (202 * 1000 + 4 * e)%nat.
Definition id_t_ael (e : nat) : nat := (202 * 1000 + 4 * e + 2)%nat.

(* 15. Tail loop B fragment loads: [203000 .. 203127] *)
Definition id_t_b_base (e : nat) : nat := (203 * 1000 + 4 * e)%nat.
Definition id_t_bel (e : nat) : nat := (203 * 1000 + 4 * e + 2)%nat.

(* 16. Tail loop accumulators & muls: [204000 .. 204255] *)
Definition id_t_mul (q : nat) : nat := (204 * 1000 + 2 * q)%nat.
Definition id_t_acc (q : nat) : nat := (204 * 1000 + 2 * q + 1)%nat.

(* 17. Epilogue row setup: [210000 .. 210255], stride 8, 6 IDs per i *)
Definition id_e_row_base (i : nat) : nat := (210 * 1000 + 8 * i)%nat.

(* 18. Epilogue col setup: [220000 .. 224095], stride 4 per j, 128 per i *)
Definition id_e_col_base (i j : nat) : nat := (220 * 1000 + 128 * i + 4 * j)%nat.

(* 19. Epilogue graph results: [230000 .. 246383], stride 16 per output, 32 outputs per i *)
Definition id_e_ep (i j k : nat) : nat := (230 * 1000 + 16 * (32 * i + j) + k)%nat.

(** ** Normalized memref types *)
Definition ots_a_type (plan : ots_plan) : normalized_type :=
  NormalizedFloatingMemref Binary32 GlobalSpace [Some (ots_a_extent plan)] NormalizedIdentity.
Definition ots_b_type (plan : ots_plan) : normalized_type :=
  NormalizedFloatingMemref Binary32 GlobalSpace [Some (ots_b_extent plan)] NormalizedIdentity.
Definition ots_c_type (plan : ots_plan) : normalized_type :=
  NormalizedFloatingMemref Binary32 GlobalSpace [Some (ots_c_extent plan)] NormalizedIdentity.
Definition ots_as_type (t : gt_tile) : normalized_type :=
  NormalizedFloatingMemref Binary32 WorkgroupSpace [Some (Z.of_nat (gt_a_scratch t))] NormalizedIdentity.
Definition ots_bs_type (bt : bool) (t : gt_tile) : normalized_type :=
  NormalizedFloatingMemref Binary32 WorkgroupSpace [Some (Z.of_nat (ots_b_scratch bt t))] NormalizedIdentity.
Definition ots_d_extent (plan : ots_plan) : Z :=
  match ots_ep_on plan with Some (ep, _) => ote_bias_extent ep | None => 0 end.
Definition ots_d_type (plan : ots_plan) : normalized_type :=
  NormalizedFloatingMemref Binary32 GlobalSpace [Some (ots_d_extent plan)] NormalizedIdentity.

(** The normalized operation of an epilogue graph instruction. *)
Definition ots_ep_binop_name (code : floating_compute_binary_operation) : string :=
  match code with
  | ComputeAdd => "arith.addf" | ComputeSubtract => "arith.subf"
  | ComputeMultiply => "arith.mulf" | ComputeDivide => "arith.divf"
  end.

(** ** Instruction builders for each phase *)
Section Generator.
Variable plan : ots_plan.
Let s := ots_shape plan.
Let t := ots_tile plan.
Let BM := gt_bm t.
Let BN := gt_bn t.
Let BK := gt_bk t.
Let WM := gt_wm t.
Let WN := gt_wn t.
Let LM := gt_lm t.
Let LN := gt_ln t.
Let TM := gt_tm t.
Let TN := gt_tn t.
Let M := gt_rows_cap s.
Let N := gt_columns s.
Let P := gt_pitch s.
Let AP := gt_a_pitch t.
Let AKW := gt_akw t.
Let APR := gt_a_rows_per_pass t.
Let BW := gt_b_width t.
Let BQ := gt_b_rows_per_pass t.
Let ACOUNT := gt_a_count t.
Let NL := ots_nl t.
Let NA := ots_na t.
Let TA := ots_a_type plan.
Let TB := ots_b_type plan.
Let TC := ots_c_type plan.
Let TAS := ots_as_type t.
Let BT := ots_btr plan.
Let BP := ots_bp BT t.
Let Q := gt_b_pitch (gt_operands s).
Let TBS := ots_bs_type BT t.
Let TD := ots_d_type plan.

(** The reduction count: a copy of the caller's, or the constant of a convolution. *)
Definition ots_count_setup : normalized_instruction :=
  match ots_conv plan with
  | None => sb_addi id_count (ots_count_param plan) id_zero
  | Some cs => sb_const_idx id_count (tc_fast_z (oc_terms cs))
  end.

(** The first staged row of [A]. A convolution tile lies inside one batch, so
    its weight rows start at [rowb mod OC] ([oc_tile_weight_row]); the rest is
    the batch base of the input and the constants of the address code. *)
Definition ots_row_setup : list normalized_instruction :=
  match ots_conv plan with
  | None =>
    match gt_batch_rows (gt_operands s) with
    | O => [ sb_addi id_arow id_rowb id_ar ]
    | S _ =>
      (* a batched GEMM (#1750): the tile's [B] batch [rowb / RB] starts [SB] words on *)
      [ sb_const_idx id_c_rb (tc_fast_z (gt_batch_rows (gt_operands s)));
        sb_const_idx id_c_sb (tc_fast_z (gt_batch_stride (gt_operands s)));
        sb_divui id_bbq id_rowb id_c_rb;
        sb_muli id_bbat id_bbq id_c_sb;
        sb_addi id_arow id_rowb id_ar ]
    end
  | Some cs =>
    [ sb_const_idx id_c_oc (tc_fast_z (oc_out_channels cs));
      sb_const_idx id_c_cxb (tc_fast_z (oc_in_channels cs * oc_plane cs));
      sb_const_idx id_c_ow (tc_fast_z (oc_out_w cs));
      sb_const_idx id_c_dw (tc_fast_z (oc_width cs - oc_out_w cs));
      sb_const_idx id_c_owh (tc_fast_z (oc_out_w cs * oc_out_h cs));
      sb_const_idx id_c_dh (tc_fast_z (oc_height cs * oc_width cs - oc_out_h cs * oc_width cs));
      sb_const_idx id_c_kw (tc_fast_z (oc_kernel_w cs));
      sb_const_idx id_c_kdw (tc_fast_z (oc_width cs - oc_kernel_w cs));
      sb_const_idx id_c_kwh (tc_fast_z (oc_kernel_w cs * oc_kernel_h cs));
      sb_const_idx id_c_kdh (tc_fast_z (oc_height cs * oc_width cs - oc_kernel_h cs * oc_width cs));
      sb_const_idx id_c_taps (tc_fast_z (oc_taps cs));
      sb_const_idx id_c_kdd (tc_fast_z (oc_plane cs - oc_kernel_d cs * (oc_height cs * oc_width cs)));
      sb_remui id_wrow id_rowb id_c_oc;
      sb_divui id_batch id_rowb id_c_oc;
      sb_muli id_cxb id_batch id_c_cxb;
      sb_addi id_arow id_wrow id_ar ]
  end.

(** The thread's first staged [k] ([id_bk]) and column ([id_bn]) of [B]:
    [tid / BW] and [tid mod BW] row-major, [tid mod AKW] and [tid / AKW]
    transposed (#1750 S2). *)
Definition ots_b_split_rem : normalized_instruction :=
  if BT then sb_remui id_bk id_tid id_c_akw else sb_remui id_bn id_tid id_c_bw.
Definition ots_b_split_div : normalized_instruction :=
  if BT then sb_divui id_bn id_tid id_c_akw else sb_divui id_bk id_tid id_c_bw.
(** The transposed constants [Q] and [BP]. *)
Definition ots_bt_consts : list normalized_instruction :=
  if BT then [ sb_const_idx id_c_q (tc_fast_z Q); sb_const_idx id_c_bp (Z.of_nat BP) ] else [].
(** The column [bcol = colb + bn] and the scaled term [bkn_off]: [bk * N]
    row-major, [bcol * Q] transposed. *)
Definition ots_b_column_setup : list normalized_instruction :=
  if BT then [ sb_addi id_bcol id_colb id_bn; sb_muli id_bkn_off id_bcol id_c_q ]
  else [ sb_muli id_bkn_off id_bk id_c_n; sb_addi id_bcol id_colb id_bn ].
(** The unscaled term of the first [B] word: [bcol] row-major, [bk] transposed. *)
Definition ots_b_inner_id : nat := if BT then id_bk else id_bcol.

(** The first staged word of [B]: [bk * N + bcol] ([bcol * Q + bk] transposed), plus the batch base [bbat] of a batched GEMM. *)
Definition ots_bidx_setup : list normalized_instruction :=
  match ots_conv plan with
  | None =>
    match gt_batch_rows (gt_operands s) with
    | O => [ sb_addi id_bidx id_bkn_off ots_b_inner_id ]
    | S _ => [ sb_addi id_bin id_bkn_off ots_b_inner_id; sb_addi id_bidx id_bbat id_bin ]
    end
  | Some _ => [ sb_addi id_bidx id_bkn_off id_bcol ]
  end.

(** The address [(b + 1)] of a staged word of [B]. GEMM: the linear index,
    before the guard. Convolution: after the guard, from the term [(b + 3)] and
    the column [bcol + coff] ([oc_input_index_split]). *)
Definition ots_b_linear (b base : nat) (goff : Z) : list normalized_instruction :=
  match ots_conv plan with
  | None => [ sb_const_idx b goff; sb_addi (b + 1)%nat base b ]
  | Some _ => []
  end.
Definition ots_b_term (b : nat) (koff : Z) : list normalized_instruction :=
  match ots_conv plan with
  | None => []
  | Some _ => [ sb_const_idx (b + 2)%nat koff; sb_addi (b + 3)%nat id_m_next_bk (b + 2)%nat ]
  end.
Definition ots_b_gather (b : nat) (coff : Z) : list normalized_instruction :=
  match ots_conv plan with
  | None => []
  | Some _ =>
    [ sb_const_idx (b + 9)%nat coff;
      sb_addi (b + 10)%nat id_bcol (b + 9)%nat;
      sb_divui (b + 11)%nat (b + 10)%nat id_c_ow;
      sb_muli (b + 12)%nat (b + 11)%nat id_c_dw;
      sb_divui (b + 13)%nat (b + 10)%nat id_c_owh;
      sb_muli (b + 14)%nat (b + 13)%nat id_c_dh;
      sb_addi (b + 15)%nat (b + 10)%nat (b + 12)%nat;
      sb_addi (b + 16)%nat (b + 15)%nat (b + 14)%nat;
      sb_addi (b + 17)%nat id_cxb (b + 16)%nat;
      sb_divui (b + 18)%nat (b + 3)%nat id_c_kw;
      sb_muli (b + 19)%nat (b + 18)%nat id_c_kdw;
      sb_divui (b + 20)%nat (b + 3)%nat id_c_kwh;
      sb_muli (b + 21)%nat (b + 20)%nat id_c_kdh;
      sb_divui (b + 22)%nat (b + 3)%nat id_c_taps;
      sb_muli (b + 23)%nat (b + 22)%nat id_c_kdd;
      sb_addi (b + 24)%nat (b + 3)%nat (b + 19)%nat;
      sb_addi (b + 25)%nat (b + 24)%nat (b + 21)%nat;
      sb_addi (b + 26)%nat (b + 25)%nat (b + 23)%nat;
      sb_addi (b + 1)%nat (b + 17)%nat (b + 26)%nat ]
  end.

(** The whole address code around the term and guard code [middle]. *)
Definition ots_b_address (b base : nat) (goff : Z) (middle : list normalized_instruction) (coff : Z) : list normalized_instruction :=
  ots_b_linear b base goff ++ middle ++ ots_b_gather b coff.

Definition ots_setup : list normalized_instruction :=
  [ sb_const_idx id_zero 0;
    ots_count_setup;
    sb_const_idx id_one 1;
    sb_const_idx id_two 2;
    sb_const_f32 id_fz 0;
    sb_const_idx id_c32 32;
    sb_const_idx id_c4 4;
    sb_const_idx id_c_tiles_n (tc_fast_z (gt_tiles_n s t));
    sb_const_idx id_c_bm (Z.of_nat BM);
    sb_const_idx id_c_bn (Z.of_nat BN);
    sb_const_idx id_c_bk (Z.of_nat BK);
    sb_const_idx id_c_m_sub_bm (tc_fast_z (M - BM));
    sb_const_idx id_c_n_sub_bn (tc_fast_z (N - BN));
    sb_const_idx id_c_warps_n (Z.of_nat (gt_warps_n t));
    sb_const_idx id_c_wm (Z.of_nat WM);
    sb_const_idx id_c_wn (Z.of_nat WN);
    sb_const_idx id_c_ln (Z.of_nat LN);
    sb_const_idx id_c_akw (Z.of_nat AKW);
    sb_const_idx id_c_bw (Z.of_nat BW);
    sb_const_idx id_c_p (tc_fast_z P);
    sb_const_idx id_c_n (tc_fast_z N);
    sb_const_idx id_c_ap (Z.of_nat AP);
    sb_const_idx id_c_bkap (Z.of_nat (BK * AP));
    sb_const_idx id_c_bkbn (Z.of_nat (BK * BP));
    sb_const_idx id_c_bkn (tc_fast_z (ots_kstep BT t N)) ] ++
  ots_bt_consts ++
  [ sb_query id_tid "gpu.thread_id";
    sb_query id_tile "gpu.block_id";
    sb_divui id_trow id_tile id_c_tiles_n;
    sb_remui id_tcol id_tile id_c_tiles_n;
    sb_muli id_row0 id_trow id_c_bm;
    sb_muli id_col0 id_tcol id_c_bn ] ++
  sb_minui id_rowb_cmp id_rowb id_row0 id_c_m_sub_bm ++
  sb_minui id_colb_cmp id_colb id_col0 id_c_n_sub_bn ++
  [ sb_divui id_warp id_tid id_c32;
    sb_remui id_lane id_tid id_c32;
    sb_divui id_wq id_warp id_c_warps_n;
    sb_remui id_wr id_warp id_c_warps_n;
    sb_muli id_wm id_wq id_c_wm;
    sb_muli id_wn id_wr id_c_wn;
    sb_divui id_lm id_lane id_c_ln;
    sb_remui id_ln id_lane id_c_ln;
    sb_remui id_ak id_tid id_c_akw;
    sb_divui id_ar id_tid id_c_akw;
    ots_b_split_rem; ots_b_split_div ] ++
  ots_row_setup ++
  [ sb_muli id_arowp id_arow id_c_p;
    sb_addi id_aidx id_arowp id_ak ] ++
  ots_b_column_setup ++
  ots_bidx_setup ++
  [ sb_muli id_asak id_ak id_c_ap;
    sb_addi id_as0 id_asak id_ar;
    sb_muli id_bsbk id_bk (ots_id_bp plan);
    sb_addi id_bs0 id_bsbk id_bn;
    sb_muli id_lm4 id_lm id_c4;
    sb_addi id_fa0 id_wm id_lm4;
    sb_muli id_ln4 id_ln id_c4;
    sb_addi id_fb0 id_wn id_ln4;
    sb_divui id_full id_count id_c_bk;
    sb_remui id_rem id_count id_c_bk ] ++
  sdb_split_bound id_nm_cmp id_nm_sub id_nm id_full id_two id_zero.

(** Prologue window 0: guarded fetch into buffer 0 (offset 0). *)
Definition ots_pro0_item (q : nat) : list normalized_instruction :=
  let b := id_pro0_base q in
  if Nat.ltb q ACOUNT then
    let goff := tc_fast_z (ots_a_row t q * APR * P + ots_a_group t q * AKW) in
    let koff := Z.of_nat (ots_a_group t q * AKW) in
    let soff := Z.of_nat (ots_a_row t q * APR + ots_a_group t q * AKW * AP) in
    [ sb_const_idx b goff;
      sb_addi (b + 1)%nat id_aidx b;
      sb_const_idx (b + 2)%nat koff;
      sb_addi (b + 3)%nat id_ak (b + 2)%nat;
      sb_cmpi (b + 4)%nat ULt (b + 3)%nat id_count;
      sb_if (b + 4)%nat [((b + 5)%nat, sb_f32)]
        (sb_region [] (sb_seq [sb_load (b + 6)%nat (ots_view_a plan) TA (b + 1)%nat] (sb_yield [((b + 6)%nat, sb_f32)])))
        (sb_region [] (sb_yield [(id_fz, sb_f32)]));
      sb_const_idx (b + 7)%nat soff;
      sb_addi (b + 8)%nat id_as0 (b + 7)%nat;
      sb_store (b + 5)%nat id_as TAS (b + 8)%nat ]
  else
    let j := (q - ACOUNT)%nat in
    let goff := tc_fast_z (ots_b_lin BT N Q (ots_b_koff BT t j) (ots_b_coff BT t j)) in
    let koff := Z.of_nat (ots_b_koff BT t j) in
    let soff := Z.of_nat (ots_b_koff BT t j * BP + ots_b_coff BT t j) in
    ots_b_address b id_bidx goff
    [ sb_const_idx (b + 2)%nat koff;
      sb_addi (b + 3)%nat id_bk (b + 2)%nat;
      sb_cmpi (b + 4)%nat ULt (b + 3)%nat id_count ]
    (Z.of_nat (ots_b_coff BT t j)) ++
    [ sb_if (b + 4)%nat [((b + 5)%nat, sb_f32)]
        (sb_region [] (sb_seq [sb_load (b + 6)%nat (ots_view_b plan) TB (b + 1)%nat] (sb_yield [((b + 6)%nat, sb_f32)])))
        (sb_region [] (sb_yield [(id_fz, sb_f32)]));
      sb_const_idx (b + 7)%nat soff;
      sb_addi (b + 8)%nat id_bs0 (b + 7)%nat;
      sb_store (b + 5)%nat id_bs TBS (b + 8)%nat ].

(** Prologue window 1: guarded fetch into register-held [id_pro1_val q]. *)
Definition ots_pro1_item (q : nat) : list normalized_instruction :=
  let b := id_pro1_base q in
  if Nat.ltb q ACOUNT then
    let goff := tc_fast_z (BK + ots_a_row t q * APR * P + ots_a_group t q * AKW) in
    let koff := Z.of_nat (BK + ots_a_group t q * AKW) in
    [ sb_const_idx b goff;
      sb_addi (b + 1)%nat id_aidx b;
      sb_const_idx (b + 2)%nat koff;
      sb_addi (b + 3)%nat id_ak (b + 2)%nat;
      sb_cmpi (b + 4)%nat ULt (b + 3)%nat id_count;
      sb_if (b + 4)%nat [((b + 5)%nat, sb_f32)]
        (sb_region [] (sb_seq [sb_load (b + 6)%nat (ots_view_a plan) TA (b + 1)%nat] (sb_yield [((b + 6)%nat, sb_f32)])))
        (sb_region [] (sb_yield [(id_fz, sb_f32)])) ]
  else
    let j := (q - ACOUNT)%nat in
    let goff := tc_fast_z (ots_kstep BT t N + ots_b_lin BT N Q (ots_b_koff BT t j) (ots_b_coff BT t j)) in
    let koff := Z.of_nat (BK + ots_b_koff BT t j) in
    ots_b_address b id_bidx goff
    [ sb_const_idx (b + 2)%nat koff;
      sb_addi (b + 3)%nat id_bk (b + 2)%nat;
      sb_cmpi (b + 4)%nat ULt (b + 3)%nat id_count ]
    (Z.of_nat (ots_b_coff BT t j)) ++
    [ sb_if (b + 4)%nat [((b + 5)%nat, sb_f32)]
        (sb_region [] (sb_seq [sb_load (b + 6)%nat (ots_view_b plan) TB (b + 1)%nat] (sb_yield [((b + 6)%nat, sb_f32)])))
        (sb_region [] (sb_yield [(id_fz, sb_f32)])) ].

Definition ots_prologue_stage : list normalized_instruction :=
  flat_map ots_pro0_item (seq 0 NL) ++ flat_map ots_pro1_item (seq 0 NL).

(** Scalar FP32 FMA or Mul+Add step. *)
Definition ots_arith_step (id_mul id_acc a b acc_in : nat) : list normalized_instruction :=
  match gt_arith s with
  | GtFma => [sb_fma id_acc a b acc_in]
  | GtMulAdd => [sb_mulf id_mul a b; sb_addf id_acc acc_in id_mul]
  | _ => []
  end.

(** 4 consecutive scalar [memref.load]s per 4-element fragment group. *)
Definition ots_load_a_elem (k fa_id : nat) (base_fn : nat -> nat) (g lane_el : nat) : list normalized_instruction :=
  let e := (4 * g + lane_el)%nat in
  let b := base_fn e in
  let off := Z.of_nat (k * AP + g * LM * 4 + lane_el) in
  [ sb_const_idx b off;
    sb_addi (b + 1)%nat fa_id b;
    sb_load (b + 2)%nat id_as TAS (b + 1)%nat ].

Definition ots_load_b_elem (k fb_id : nat) (base_fn : nat -> nat) (g lane_el : nat) : list normalized_instruction :=
  let e := (4 * g + lane_el)%nat in
  let b := base_fn e in
  let off := Z.of_nat (k * BP + g * LN * 4 + lane_el) in
  [ sb_const_idx b off;
    sb_addi (b + 1)%nat fb_id b;
    sb_load (b + 2)%nat id_bs TBS (b + 1)%nat ].

Definition ots_main_k_step (k : nat) : list normalized_instruction :=
  flat_map (fun g => flat_map (ots_load_a_elem k id_m_fa (id_m_a_base k) g) (seq 0 4)) (seq 0 (TM / 4)) ++
  flat_map (fun g => flat_map (ots_load_b_elem k id_m_fb (id_m_b_base k) g) (seq 0 4)) (seq 0 (TN / 4)) ++
  flat_map (fun q =>
    let acc_in := match k with O => id_main_carry_acc q | S k' => id_m_acc_step k' q end in
    ots_arith_step (id_m_mul k q) (id_m_acc_step k q) (id_m_ael k (q / TN)) (id_m_bel k (q mod TN)) acc_in)
    (seq 0 NA).

Definition ots_main_control : list normalized_instruction :=
  [ sb_remui id_m_par id_main_t id_two;
    sb_muli id_m_ao id_m_par id_c_bkap;
    sb_muli id_m_bo id_m_par id_c_bkbn;
    sb_subi id_m_nao id_c_bkap id_m_ao;
    sb_subi id_m_nbo id_c_bkbn id_m_bo;
    sb_addi id_m_next id_main_t id_two;
    sb_cmpi id_m_next_ok ULe id_m_next id_full;
    sb_addi id_m_fa id_fa0 id_m_ao;
    sb_addi id_m_fb id_fb0 id_m_bo ].

Definition ots_main_compute : list normalized_instruction := ots_main_control ++ flat_map ots_main_k_step (seq 0 BK).

(** The k-steps read the buffer of k-tile [kt]; the store fills the other one.
    They run before the store and the fetch, or with [ots_late] after both. *)
Definition ots_loop_first : list normalized_instruction := if ots_late plan then ots_main_control else ots_main_compute.
Definition ots_loop_last : list normalized_instruction := if ots_late plan then flat_map ots_main_k_step (seq 0 BK) else [].

Definition ots_main_store_item (q : nat) : list normalized_instruction :=
  let b := id_m_store_base q in
  if Nat.ltb q ACOUNT then
    let soff := Z.of_nat (ots_a_row t q * APR + ots_a_group t q * AKW * AP) in
    [ sb_const_idx b soff;
      sb_addi (b + 1)%nat id_as0 b;
      sb_addi (b + 2)%nat (b + 1)%nat id_m_nao;
      sb_store (id_main_carry_held q) id_as TAS (b + 2)%nat ]
  else
    let j := (q - ACOUNT)%nat in
    let soff := Z.of_nat (ots_b_koff BT t j * BP + ots_b_coff BT t j) in
    [ sb_const_idx b soff;
      sb_addi (b + 1)%nat id_bs0 b;
      sb_addi (b + 2)%nat (b + 1)%nat id_m_nbo;
      sb_store (id_main_carry_held q) id_bs TBS (b + 2)%nat ].

Definition ots_main_store_held : list normalized_instruction :=
  flat_map ots_main_store_item (seq 0 NL).

Definition ots_main_fetch_item (q : nat) : list normalized_instruction :=
  let b := id_m_fetch_base q in
  if Nat.ltb q ACOUNT then
    let goff := tc_fast_z (ots_a_row t q * APR * P + ots_a_group t q * AKW) in
    let koff := Z.of_nat (ots_a_group t q * AKW) in
    [ sb_const_idx b goff;
      sb_addi (b + 1)%nat id_m_next_aidx b;
      sb_const_idx (b + 2)%nat koff;
      sb_addi (b + 3)%nat id_m_next_ak (b + 2)%nat;
      sb_cmpi (b + 4)%nat ULt (b + 3)%nat id_count;
      sb_andi (b + 5)%nat id_m_next_ok (b + 4)%nat;
      sb_if (b + 5)%nat [((b + 6)%nat, sb_f32)]
        (sb_region [] (sb_seq [sb_load (b + 7)%nat (ots_view_a plan) TA (b + 1)%nat] (sb_yield [((b + 7)%nat, sb_f32)])))
        (sb_region [] (sb_yield [(id_fz, sb_f32)])) ]
  else
    let j := (q - ACOUNT)%nat in
    let goff := tc_fast_z (ots_b_lin BT N Q (ots_b_koff BT t j) (ots_b_coff BT t j)) in
    let koff := Z.of_nat (ots_b_koff BT t j) in
    ots_b_address b id_m_next_bidx goff
    [ sb_const_idx (b + 2)%nat koff;
      sb_addi (b + 3)%nat id_m_next_bk (b + 2)%nat;
      sb_cmpi (b + 4)%nat ULt (b + 3)%nat id_count;
      sb_andi (b + 5)%nat id_m_next_ok (b + 4)%nat ]
    (Z.of_nat (ots_b_coff BT t j)) ++
    [ sb_if (b + 5)%nat [((b + 6)%nat, sb_f32)]
        (sb_region [] (sb_seq [sb_load (b + 7)%nat (ots_view_b plan) TB (b + 1)%nat] (sb_yield [((b + 7)%nat, sb_f32)])))
        (sb_region [] (sb_yield [(id_fz, sb_f32)])) ].

Definition ots_main_fetch_next : list normalized_instruction :=
  [ sb_muli id_m_next_k id_m_next id_c_bk;
    sb_muli id_m_next_kn id_m_next id_c_bkn;
    sb_addi id_m_next_aidx id_aidx id_m_next_k;
    sb_addi id_m_next_bidx id_bidx id_m_next_kn;
    sb_addi id_m_next_ak id_m_next_k id_ak;
    sb_addi id_m_next_bk id_m_next_k id_bk ] ++
  flat_map ots_main_fetch_item (seq 0 NL).

(** Unguarded fetch word for the steady-state loop: the guarded word's
    [cmpi]/[andi]/[scf.if] is replaced by a plain [memref.load] of the same
    index, bound to the same result identifier [id_m_fetch_val q]. *)
Definition ots_main_fetch_plain_item (q : nat) : list normalized_instruction :=
  let b := id_m_fetch_base q in
  if Nat.ltb q ACOUNT then
    let goff := tc_fast_z (ots_a_row t q * APR * P + ots_a_group t q * AKW) in
    [ sb_const_idx b goff;
      sb_addi (b + 1)%nat id_m_next_aidx b;
      sb_load (b + 6)%nat (ots_view_a plan) TA (b + 1)%nat ]
  else
    let j := (q - ACOUNT)%nat in
    let goff := tc_fast_z (ots_b_lin BT N Q (ots_b_koff BT t j) (ots_b_coff BT t j)) in
    let koff := Z.of_nat (ots_b_koff BT t j) in
    ots_b_address b id_m_next_bidx goff (ots_b_term b koff) (Z.of_nat (ots_b_coff BT t j)) ++
    [ sb_load (b + 6)%nat (ots_view_b plan) TB (b + 1)%nat ].

Definition ots_main_fetch_next_plain : list normalized_instruction :=
  [ sb_muli id_m_next_k id_m_next id_c_bk;
    sb_muli id_m_next_kn id_m_next id_c_bkn;
    sb_addi id_m_next_aidx id_aidx id_m_next_k;
    sb_addi id_m_next_bidx id_bidx id_m_next_kn;
    sb_addi id_m_next_ak id_m_next_k id_ak;
    sb_addi id_m_next_bk id_m_next_k id_bk ] ++
  flat_map ots_main_fetch_plain_item (seq 0 NL).

Definition ots_tail_setup : list normalized_instruction :=
  [ sb_remui id_t_par id_full id_two;
    sb_muli id_t_ao id_t_par id_c_bkap;
    sb_muli id_t_bo id_t_par id_c_bkbn;
    sb_addi id_t_fa id_fa0 id_t_ao;
    sb_addi id_t_fb id_fb0 id_t_bo ].

Definition ots_tail_body : list normalized_instruction :=
  [ sb_muli id_t_ka id_tail_k id_c_ap;
    sb_muli id_t_kb id_tail_k (ots_id_bp plan);
    sb_addi id_t_fka id_t_fa id_t_ka;
    sb_addi id_t_fkb id_t_fb id_t_kb ] ++
  flat_map (fun g => flat_map (ots_load_a_elem 0 id_t_fka id_t_a_base g) (seq 0 4)) (seq 0 (TM / 4)) ++
  flat_map (fun g => flat_map (ots_load_b_elem 0 id_t_fkb id_t_b_base g) (seq 0 4)) (seq 0 (TN / 4)) ++
  flat_map (fun q =>
    ots_arith_step (id_t_mul q) (id_t_acc q) (id_t_ael (q / TN)) (id_t_bel (q mod TN)) (id_tail_carry_acc q))
    (seq 0 NA).

(** The operands of the epilogue graph of output [(i, j)]. *)
Definition ots_ep_arg (i j : nat) (o : ote_operand) : nat :=
  match o with
  | OteAcc => id_tail_res_acc (i * TN + j)
  | OteBias => (id_e_row_base i + 7)%nat
  | OteLit k => id_e_lit k
  | OteTmp k => id_e_ep i j k
  end.

Definition ots_ep_instruction (i j k : nat) (op : ote_op) : normalized_instruction :=
  let res := id_e_ep i j k in
  match op with
  | OteBinary code a b => sb_binop res (ots_ep_binop_name code) sb_f32 (ots_ep_arg i j a) (ots_ep_arg i j b)
  | OteFma a b c => sb_fma res (ots_ep_arg i j a) (ots_ep_arg i j b) (ots_ep_arg i j c)
  | OteCompare predicate a b =>
      sb_op res "arith.cmpf" [(ots_ep_arg i j a, sb_f32); (ots_ep_arg i j b, sb_f32)] [(res, sb_i1)]
        [("predicate", FloatingAttribute (FloatingPredicate predicate))]
  | OteSelect condition a b => sb_select res sb_f32 (id_e_ep i j condition) (ots_ep_arg i j a) (ots_ep_arg i j b)
  end.

Fixpoint ots_ep_code (i j k : nat) (ops : list ote_op) : list normalized_instruction :=
  match ops with
  | [] => []
  | op :: rest => ots_ep_instruction i j k op :: ots_ep_code i j (S k) rest
  end.

(** The published value of output [(i, j)]: its accumulator, or its epilogue's last result. *)
Definition ots_ep_value (i j : nat) : nat :=
  match ots_ep_on plan with
  | None => id_tail_res_acc (i * TN + j)
  | Some (ep, _) => id_e_ep i j (List.length (ote_graph ep) - 1)
  end.

Definition ots_epilogue_publish (i j idx : nat) : list normalized_instruction :=
  match ots_ep_on plan with
  | None => []
  | Some (ep, _) => ots_ep_code i j 0 (ote_graph ep)
  end ++ [ sb_store (ots_ep_value i j) (ots_id_c plan) TC idx ].

Definition ots_epilogue_col (i rb j : nat) : list normalized_instruction :=
  let b := id_e_col_base i j in
  let coff := Z.of_nat ((j / 4) * (LN * 4) + j mod 4) in
  [ sb_const_idx b coff;
    sb_addi (b + 1)%nat id_e_scl b;
    sb_cmpi (b + 2)%nat UGe (b + 1)%nat id_col0;
    sb_if (b + 2)%nat []
      (sb_region []
        (sb_seq
          (sb_addi (b + 3)%nat rb (b + 1)%nat :: ots_epilogue_publish i j (b + 3)%nat)
          (sb_yield [])))
      (sb_region [] (sb_yield [])) ].

(** The view word of an active row [r]: [D[r mod oc_out_channels cs]]. *)
Definition ots_epilogue_row_setup (i : nat) : list normalized_instruction :=
  let b := id_e_row_base i in
  match ots_ep_on plan with
  | None => []
  | Some _ => [ sb_remui (b + 6)%nat (b + 1)%nat id_c_oc; sb_load (b + 7)%nat id_d TD (b + 6)%nat ]
  end.

Definition ots_epilogue_row (i : nat) : list normalized_instruction :=
  let b := id_e_row_base i in
  let roff := Z.of_nat ((i / 4) * (LM * 4) + i mod 4) in
  [ sb_const_idx b roff;
    sb_addi (b + 1)%nat id_e_srl b;
    sb_cmpi (b + 2)%nat UGe (b + 1)%nat id_row0;
    sb_cmpi (b + 3)%nat ULt (b + 1)%nat (ots_id_rows plan);
    sb_andi (b + 4)%nat (b + 2)%nat (b + 3)%nat;
    sb_if (b + 4)%nat []
      (sb_region []
        (sb_seq
          (sb_muli (b + 5)%nat (b + 1)%nat id_c_n ::
           ots_epilogue_row_setup i ++
           flat_map (ots_epilogue_col i (b + 5)%nat) (seq 0 TN))
          (sb_yield [])))
      (sb_region [] (sb_yield [])) ].

(** The epilogue's literals. *)
Definition ots_epilogue_lits : list normalized_instruction :=
  match ots_ep_on plan with
  | None => []
  | Some (ep, _) => map (fun k => sb_const_f32 (id_e_lit k) (nth k (ote_lits ep) 0)) (seq 0 (List.length (ote_lits ep)))
  end.

Definition ots_epilogue : list normalized_instruction :=
  [ sb_addi id_e_sr0 id_rowb id_wm;
    sb_addi id_e_srl id_e_sr0 id_lm4;
    sb_addi id_e_sc0 id_colb id_wn;
    sb_addi id_e_scl id_e_sc0 id_ln4 ] ++
  ots_epilogue_lits ++
  flat_map ots_epilogue_row (seq 0 TM).

Definition ots_sdb_spec : sync_double_buffer_spec :=
  {| sdb_zero := id_zero;
     sdb_one := id_one;
     sdb_full := id_full;
     sdb_rem := id_rem;
     sdb_site_prologue := site_prologue;
     sdb_site_loop := site_loop;
     sdb_site_steady := site_steady;
     sdb_split := id_nm;
     sdb_setup := ots_setup;
     sdb_prologue_stage := ots_prologue_stage;
     sdb_main_iv := id_main_t;
     sdb_main_init_accs := repeat id_fz NA;
     sdb_main_init_held := map id_pro1_val (seq 0 NL);
     sdb_main_carry_accs := map id_main_carry_acc (seq 0 NA);
     sdb_main_carry_held := map id_main_carry_held (seq 0 NL);
     sdb_main_results_accs := map id_main_res_acc (seq 0 NA);
     sdb_main_results_held := map id_main_res_held (seq 0 NL);
     sdb_main_compute := ots_loop_first;
     sdb_main_store_held := ots_main_store_held;
     sdb_main_fetch_next := ots_main_fetch_next ++ ots_loop_last;
     sdb_steady_fetch_next := ots_main_fetch_next_plain ++ ots_loop_last;
     sdb_steady_results_accs := map id_steady_res_acc (seq 0 NA);
     sdb_steady_results_held := map id_steady_res_held (seq 0 NL);
     sdb_main_yield_accs := map (id_m_acc_step (BK - 1)) (seq 0 NA);
     sdb_main_yield_held := map id_m_fetch_val (seq 0 NL);
     sdb_tail_setup := ots_tail_setup;
     sdb_tail_iv := id_tail_k;
     sdb_tail_carry_accs := map id_tail_carry_acc (seq 0 NA);
     sdb_tail_results_accs := map id_tail_res_acc (seq 0 NA);
     sdb_tail_body := ots_tail_body;
     sdb_tail_yield_accs := map id_t_acc (seq 0 NA);
     sdb_epilogue := ots_epilogue |}.

Definition ots_candidate_body : normalized_body :=
  build_sync_double_buffer ots_sdb_spec.

Definition ots_function_parameters : list (nat * normalized_type) :=
  match ots_conv plan with
  | Some _ =>
    match ots_ep_on plan with
    | Some _ => [ (id_a, TB); (id_b, TA); (id_d, TD); (id_c_ep, TC); (id_rows_ep, sb_ix) ]
    | None => [ (id_a, TB); (id_b, TA); (id_c, TC); (id_rows, sb_ix) ]
    end
  | None =>
  if ots_wide plan then [ (id_a, TA); (id_b, TB); (id_c, TC); (id_rows, sb_ix); (id_spare, sb_ix); (5%nat, sb_ix) ]
  else [ (id_a, TA); (id_b, TB); (id_c, TC); (id_rows, sb_ix); (4%nat, sb_ix) ]
  end.

Definition ots_function_workgroup : list (nat * normalized_type) :=
  [ (id_as, TAS); (id_bs, TBS) ].

Definition ots_function_attributes : list (string * declaration_attribute) :=
  [ ("gpu.kernel", UnitDeclaration);
    ("known_block_size", I32DimensionsDeclaration [Z.of_nat (gt_threads t); 1; 1]);
    ("known_grid_size", I32DimensionsDeclaration [Z.of_nat (gt_grid s t); 1; 1]) ].

Definition ots_candidate_function : normalized_function :=
  {| function_operation := "gpu.func";
     function_symbol := ots_symbol plan;
     function_parameters := ots_function_parameters;
     function_returns := [];
     function_workgroup := ots_function_workgroup;
     function_private := [];
     function_attributes := ots_function_attributes;
     function_region_count := 1%nat;
     function_extra_fields := [];
     function_operands := [];
     function_results := [];
     function_body := sb_region (ots_function_parameters ++ ots_function_workgroup) ots_candidate_body |}.

End Generator.

Definition ots_envelope_header (op : string) : normalized_envelope_header :=
  {| envelope_operation := op;
     envelope_region_count := 1%nat;
     envelope_block_count := 1%nat;
     envelope_block_arguments := [];
     envelope_operands := [];
     envelope_results := [];
     envelope_extra_fields := [] |}.

Definition ots_candidate_gpu_module (plan : ots_plan) : normalized_gpu_module :=
  {| gpu_module_header := ots_envelope_header "gpu.module";
     gpu_module_symbol := ots_module plan;
     gpu_module_attributes := [];
     gpu_module_functions := [ots_candidate_function plan] |}.

Definition ots_candidate_module (plan : ots_plan) : normalized_module :=
  {| module_header := ots_envelope_header "builtin.module";
     module_symbol := None;
     module_attributes := [("gpu.container_module", UnitDeclaration)];
     module_items := [GpuModuleItem (ots_candidate_gpu_module plan)] |}.
