(** * Big-Step Operational Semantics for [TileKernelIR].

    Layer 1 ([Kcert.Analyses.tile], 0 TCB). Imports ONLY [Stdlib.*],
    [Kcert.Spec.*], and [Kcert.Analyses.*]. Zero axioms, zero [Admitted],
    zero [Reals] (100% [Closed under the global context]).

    Provides:
    1. 2D tile grid model ([tile_grid], [tile_grid_zero]) and parametric
       hardware operations record ([tile_hw_ops]).
    2. Exact IEEE-754 binary32 hardware instantiation ([tile_hw_exact_ieee])
       over [Kcert.Spec.ir.FloatingCompute], [FloatingUnary],
       [FloatingConversions], and [FloatingOps], together with Trainium and
       TPU BF16 systolic conformance predicates ([tile_hw_trn_conforms],
       [tile_hw_tpu_conforms]) anchored to [TrnTensorEngine] and
       [TpuMxuNumerics].
    3. Execution state ([tile_exec_state]), index/condition/scalar/slice
       evaluators ([eval_tix], [eval_tcond], [eval_tile_scalar],
       [eval_ref_read], [eval_ref_write]), and big-step inductive evaluation
       ([eval_tile_stmt], [eval_tile_stmts], [eval_tile_for_iter]).
    4. Core soundness, equivalence, frame, and exact-policy theorems:
       - [tix_eval_const_sound]
       - [tix_simplify_sound]
       - [eval_tile_stmts_app]
       - [eval_tix_env_agree]
       - [eval_alloc_zero_fold_equiv]
       - [eval_tile_stmts_exact_no_approx] & [eval_tile_exact_ieee_blocks_approx]
       - [tile_for_trip_count_norm] & [eval_tile_for_normalize_equiv]. *)

From Stdlib Require Import ZArith.ZArith Strings.String Lists.List
  Arith.PeanoNat Bool.Bool Lia Floats.SpecFloat.
From Kcert.Spec.ir Require Import
  FloatingBits FloatingMode FloatingCompute FloatingUnary
  FloatingConversions FloatingOps.
From Kcert.Spec.target Require Import
  MmaEnvelope TrnTensorEngine TpuMxuNumerics.
From Kcert.Analyses.tile Require Import
  ScratchpadTileIR TileKernelIR.
Import ListNotations.

(** ** 1. 2D Tile Grids and Hardware Operations Abstraction *)

Definition tile_grid : Type := nat -> nat -> Z.

Definition tile_grid_zero : tile_grid := fun _ _ => 0%Z.

Record tile_hw_ops : Type := mk_tile_hw_ops {
  thw_eval_int : Z -> option Z;
  thw_eval_sci : Z -> Z -> option Z;
  thw_eval_ratio : Z -> Z -> option Z;
  thw_bin_op : tile_bin_op -> Z -> Z -> option Z;
  thw_uop : tile_exact_uop -> Z -> option Z;
  thw_lut_op : tile_lut_op -> option Z -> Z -> option Z;
  thw_act_op : tile_act_kind -> option Z -> option Z -> Z -> option Z;
  thw_red_step : tile_reduce_op -> Z -> Z -> option Z;
  thw_matmul : tile_dtype -> bool -> nat -> nat -> nat ->
               tile_grid -> tile_grid -> tile_grid -> bool -> option tile_grid;
  thw_transpose : bool -> tile_dtype -> nat -> nat -> tile_grid -> option tile_grid;
  thw_bcast_row : nat -> nat -> tile_grid -> tile_grid;
  thw_causal_select : nat -> Z -> Z -> tile_grid -> option tile_grid;
  thw_affine_scan : tile_bin_op -> tile_bin_op -> nat -> nat ->
                    tile_grid -> tile_grid -> tile_grid -> option tile_grid
}.

(** ** 2. Exact IEEE-754 Binary32 Hardware Model & Target Conformance Predicates *)

Definition fp32_exact_eval_int (z : Z) : option Z :=
  if int_fp32_exactb z then
    Some (floating_compute_from_integer Binary32 NearestEven z)
  else None.

Definition fp32_exact_eval_sci (m e : Z) : option Z :=
  if sci_fp32_exactb m e then
    Some (floating_compute_from_integer Binary32 NearestEven (m * Z.pow 10 e)%Z)
  else None.

Definition fp32_exact_eval_ratio (num den : Z) : option Z :=
  if ratio_fp32_exactb num den then
    let g := Z.gcd num den in
    let n0 := Z.div num g in
    let d0 := Z.div den g in
    let '(n, d) := if (d0 <? 0)%Z then ((- n0)%Z, (- d0)%Z) else (n0, d0) in
    let k := Z.log2 d in
    Some (floating_compute_encode Binary32
            (floating_compute_normalize Binary32 (floating_compute_mode NearestEven)
               n (- k)%Z false))
  else None.

Definition fp32_exact_max (x y : Z) : option Z :=
  if floating_raw_validb Binary32 x && floating_raw_validb Binary32 y then
    match floating_compute_decode Binary32 x, floating_compute_decode Binary32 y with
    | S754_nan, _ | _, S754_nan => Some (floating_compute_nan Binary32)
    | _, _ =>
        match floating_compute_compare Binary32 FloatOrderedGreater x y with
        | Some true => Some x
        | Some false => Some y
        | None => None
        end
    end
  else None.

Definition fp32_exact_min (x y : Z) : option Z :=
  if floating_raw_validb Binary32 x && floating_raw_validb Binary32 y then
    match floating_compute_decode Binary32 x, floating_compute_decode Binary32 y with
    | S754_nan, _ | _, S754_nan => Some (floating_compute_nan Binary32)
    | _, _ =>
        match floating_compute_compare Binary32 FloatOrderedLess x y with
        | Some true => Some x
        | Some false => Some y
        | None => None
        end
    end
  else None.

Definition fp32_exact_bin_op (bop : tile_bin_op) (x y : Z) : option Z :=
  match bop with
  | TileBinAdd => floating_compute_binary Binary32 NearestEven ComputeAdd x y
  | TileBinSub => floating_compute_binary Binary32 NearestEven ComputeSubtract x y
  | TileBinMul => floating_compute_binary Binary32 NearestEven ComputeMultiply x y
  | TileBinDiv => None
  | TileBinMax => fp32_exact_max x y
  | TileBinMin => fp32_exact_min x y
  end.

Definition fp32_exact_uop (uop : tile_exact_uop) (x : Z) : option Z :=
  match uop with
  | TileUnaryNeg =>
      if floating_raw_validb Binary32 x then Some (Z.lxor x (Z.shiftl 1 31)) else None
  | TileUnaryAbs =>
      if floating_raw_validb Binary32 x then Some (Z.land x (Z.shiftl 1 31 - 1)) else None
  | TileUnarySquare =>
      floating_compute_binary Binary32 NearestEven ComputeMultiply x x
  | TileUnaryCopy => Some x
  | TileUnaryCast TileF32 =>
      floating_compute_format_sat Binary32 Binary32 NearestEven false x
  | TileUnarySqrt | TileUnaryCast TileBF16 | TileUnaryCast TileF8E4M3 => None
  end.

(** Reference IEEE-754 binary32 square root via [FloatingUnary] (not enabled
    in [tile_hw_exact_ieee] because hardware sqrt on Trainium/TPU is approximate). *)
Definition fp32_ieee_sqrt_ref (x : Z) : option Z :=
  floating_compute_unary Binary32 NearestEven ComputeSqrt x.

Definition fp32_exact_act_op (act : tile_act_kind)
    (scale_opt bias_opt : option Z) (x : Z) : option Z :=
  match act, scale_opt, bias_opt with
  | TactCopy, None, None => Some x
  | TactCopy, Some sc, None =>
      floating_compute_binary Binary32 NearestEven ComputeMultiply x sc
  | TactSquare, None, None =>
      floating_compute_binary Binary32 NearestEven ComputeMultiply x x
  | _, _, _ => None
  end.

Definition fp32_exact_red_step (rop : tile_reduce_op) (acc x : Z) : option Z :=
  match rop with
  | TileRedAdd => floating_compute_binary Binary32 NearestEven ComputeAdd acc x
  | TileRedMax => fp32_exact_max acc x
  end.

Definition tile_bcast_row_exact (p f : nat) (g : tile_grid) : tile_grid :=
  fun r c => if (r <? p)%nat && (c <? f)%nat then g 0%nat c else 0%Z.

Definition tile_hw_exact_ieee : tile_hw_ops := {|
  thw_eval_int := fp32_exact_eval_int;
  thw_eval_sci := fp32_exact_eval_sci;
  thw_eval_ratio := fp32_exact_eval_ratio;
  thw_bin_op := fp32_exact_bin_op;
  thw_uop := fp32_exact_uop;
  thw_lut_op := fun _ _ _ => None;
  thw_act_op := fp32_exact_act_op;
  thw_red_step := fp32_exact_red_step;
  thw_matmul := fun _ _ _ _ _ _ _ _ _ => None;
  thw_transpose := fun bit_exact _ _ _ g =>
    if bit_exact then Some (fun r c => g c r) else None;
  thw_bcast_row := tile_bcast_row_exact;
  thw_causal_select := fun _ _ _ _ => None;
  thw_affine_scan := fun _ _ _ _ _ _ _ => None
|}.

Lemma tile_bcast_row_exact_spec : forall p f g r c,
  (r < p)%nat ->
  (c < f)%nat ->
  tile_bcast_row_exact p f g r c = g 0%nat c.
Proof.
  intros p f g r c Hr Hc. unfold tile_bcast_row_exact.
  apply Nat.ltb_lt in Hr. apply Nat.ltb_lt in Hc.
  rewrite Hr, Hc. reflexivity.
Qed.

Lemma fp32_exact_eval_int_zero :
  fp32_exact_eval_int 0%Z = Some 0%Z.
Proof. vm_compute. reflexivity. Qed.

Lemma fp32_exact_eval_sci_invalid : forall m e,
  sci_fp32_exactb m e = false ->
  fp32_exact_eval_sci m e = None.
Proof.
  intros m e H. unfold fp32_exact_eval_sci. rewrite H. reflexivity.
Qed.

Lemma fp32_exact_eval_sci_zero : forall e,
  sci_fp32_exactb 0%Z e = true ->
  fp32_exact_eval_sci 0%Z e = Some 0%Z.
Proof.
  intros e H. unfold fp32_exact_eval_sci. rewrite H, Z.mul_0_l.
  vm_compute. reflexivity.
Qed.

Lemma tile_hw_exact_ieee_laws :
  thw_eval_int tile_hw_exact_ieee 0%Z = Some 0%Z /\
  (forall e, sci_fp32_exactb 0%Z e = true ->
     thw_eval_sci tile_hw_exact_ieee 0%Z e = Some 0%Z) /\
  (forall m e, sci_fp32_exactb m e = false ->
     thw_eval_sci tile_hw_exact_ieee m e = None) /\
  (forall x, thw_act_op tile_hw_exact_ieee TactCopy None None x = Some x) /\
  (forall sc x,
     thw_act_op tile_hw_exact_ieee TactCopy (Some sc) None x =
     thw_bin_op tile_hw_exact_ieee TileBinMul x sc) /\
  (forall x,
     thw_act_op tile_hw_exact_ieee TactSquare None None x =
     thw_uop tile_hw_exact_ieee TileUnarySquare x) /\
  (forall x,
     thw_act_op tile_hw_exact_ieee TactSqrt None None x =
     thw_uop tile_hw_exact_ieee TileUnarySqrt x) /\
  (forall x, thw_uop tile_hw_exact_ieee TileUnaryCopy x = Some x) /\
  (forall x,
     thw_bin_op tile_hw_exact_ieee TileBinMul x x =
     thw_uop tile_hw_exact_ieee TileUnarySquare x) /\
  (forall act sc x,
     act <> TactCopy -> act <> TactSquare ->
     thw_act_op tile_hw_exact_ieee act sc None x = None).
Proof.
  repeat split; try reflexivity.
  - exact fp32_exact_eval_sci_zero.
  - exact fp32_exact_eval_sci_invalid.
  - intros act sc x Hnc Hns. destruct act; try contradiction; reflexivity.
Qed.

(** Conformance predicate linking a Trainium hardware ops model to
    [TrnTensorEngine.trn_nc_matmul_bf16_conformance]. *)
Definition tile_hw_trn_conforms
    (params : mma_envelope_parameters) (hw : tile_hw_ops) : Prop :=
  exists (native_overwrite : list Z -> list Z -> Z -> Prop)
         (native_accum : mma_dot -> Z -> Prop),
    trn_nc_matmul_bf16_conformance params native_overwrite native_accum /\
    (forall m k n lhs rhs acc out,
       thw_matmul hw TileBF16 false m k n lhs rhs acc false = Some out ->
       forall i j, (i < m)%nat -> (j < n)%nat ->
         native_overwrite
           (mma_left (trn_systolic_mma_dot k lhs rhs (acc i j) i j))
           (mma_right (trn_systolic_mma_dot k lhs rhs (acc i j) i j))
           (out i j)) /\
    (forall m k n lhs rhs acc out,
       thw_matmul hw TileBF16 false m k n lhs rhs acc true = Some out ->
       forall i j, (i < m)%nat -> (j < n)%nat ->
         native_accum (trn_systolic_mma_dot k lhs rhs (acc i j) i j) (out i j)).

(** Conformance predicate linking a TPU hardware ops model to
    [TpuMxuNumerics.tpu_mxu_bf16_conformance]. *)
Definition tile_hw_tpu_conforms
    (params : mma_envelope_parameters) (hw : tile_hw_ops) : Prop :=
  exists (native_overwrite : list Z -> list Z -> Z -> Prop)
         (native_accum : mma_dot -> Z -> Prop),
    tpu_mxu_bf16_conformance params native_overwrite native_accum /\
    (forall m k n lhs rhs acc out,
       thw_matmul hw TileBF16 false m k n lhs rhs acc false = Some out ->
       forall i j, (i < m)%nat -> (j < n)%nat ->
         native_overwrite
           (mma_left (tpu_mxu_mma_dot k (fun p => lhs i p) (fun p => rhs p j) (acc i j)))
           (mma_right (tpu_mxu_mma_dot k (fun p => lhs i p) (fun p => rhs p j) (acc i j)))
           (out i j)) /\
    (forall m k n lhs rhs acc out,
       thw_matmul hw TileBF16 false m k n lhs rhs acc true = Some out ->
       forall i j, (i < m)%nat -> (j < n)%nat ->
         native_accum
           (tpu_mxu_mma_dot k (fun p => lhs i p) (fun p => rhs p j) (acc i j))
           (out i j)).

(** ** 3. Execution State and Functional Update Helpers *)

Record tile_exec_state : Type := mk_tile_exec_state {
  tes_env : string -> option Z;
  tes_pid : nat -> Z;
  tes_hbm : string -> tile_grid;
  tes_sbuf : string -> tile_grid;
  tes_psum : string -> tile_grid;
  tes_sbuf_dt : string -> tile_dtype;
  tes_hbm_row_stride : string -> list nat
}.

Definition env_set (env : string -> option Z) (v : string) (z : Z)
    : string -> option Z :=
  fun x => if String.eqb x v then Some z else env x.

Definition grid_map_set (m : string -> tile_grid) (nm : string) (g : tile_grid)
    : string -> tile_grid :=
  fun x => if String.eqb x nm then g else m x.

Definition sbuf_dt_set (m : string -> tile_dtype) (nm : string) (dt : tile_dtype)
    : string -> tile_dtype :=
  fun x => if String.eqb x nm then dt else m x.

Definition state_env_set (st : tile_exec_state) (v : string) (z : Z) : tile_exec_state :=
  {| tes_env := env_set (tes_env st) v z;
     tes_pid := tes_pid st;
     tes_hbm := tes_hbm st;
     tes_sbuf := tes_sbuf st;
     tes_psum := tes_psum st;
     tes_sbuf_dt := tes_sbuf_dt st;
     tes_hbm_row_stride := tes_hbm_row_stride st |}.

Definition sbuf_set (st : tile_exec_state) (nm : string) (g : tile_grid) : tile_exec_state :=
  {| tes_env := tes_env st;
     tes_pid := tes_pid st;
     tes_hbm := tes_hbm st;
     tes_sbuf := grid_map_set (tes_sbuf st) nm g;
     tes_psum := tes_psum st;
     tes_sbuf_dt := tes_sbuf_dt st;
     tes_hbm_row_stride := tes_hbm_row_stride st |}.

Definition sbuf_alloc_state (st : tile_exec_state) (nm : string) (dt : tile_dtype)
    (zeroed : bool) : tile_exec_state :=
  {| tes_env := tes_env st;
     tes_pid := tes_pid st;
     tes_hbm := tes_hbm st;
     tes_sbuf := if zeroed then grid_map_set (tes_sbuf st) nm tile_grid_zero else tes_sbuf st;
     tes_psum := tes_psum st;
     tes_sbuf_dt := sbuf_dt_set (tes_sbuf_dt st) nm dt;
     tes_hbm_row_stride := tes_hbm_row_stride st |}.

Definition psum_set (st : tile_exec_state) (nm : string) (g : tile_grid) : tile_exec_state :=
  {| tes_env := tes_env st;
     tes_pid := tes_pid st;
     tes_hbm := tes_hbm st;
     tes_sbuf := tes_sbuf st;
     tes_psum := grid_map_set (tes_psum st) nm g;
     tes_sbuf_dt := tes_sbuf_dt st;
     tes_hbm_row_stride := tes_hbm_row_stride st |}.

Definition hbm_set (st : tile_exec_state) (nm : string) (g : tile_grid) : tile_exec_state :=
  {| tes_env := tes_env st;
     tes_pid := tes_pid st;
     tes_hbm := grid_map_set (tes_hbm st) nm g;
     tes_sbuf := tes_sbuf st;
     tes_psum := tes_psum st;
     tes_sbuf_dt := tes_sbuf_dt st;
     tes_hbm_row_stride := tes_hbm_row_stride st |}.

(** Pointwise agreement between two execution states on all memories, SBUF dtypes,
    HBM row strides, program IDs, and all index variables except possibly [skip_v]. *)
Definition tile_state_agree_except (skip_v : string) (s1 s2 : tile_exec_state) : Prop :=
  (forall v, v <> skip_v -> tes_env s1 v = tes_env s2 v) /\
  (forall ax, tes_pid s1 ax = tes_pid s2 ax) /\
  (forall nm r c, tes_hbm s1 nm r c = tes_hbm s2 nm r c) /\
  (forall nm r c, tes_sbuf s1 nm r c = tes_sbuf s2 nm r c) /\
  (forall nm r c, tes_psum s1 nm r c = tes_psum s2 nm r c) /\
  (forall nm, tes_sbuf_dt s1 nm = tes_sbuf_dt s2 nm) /\
  (forall nm, tes_hbm_row_stride s1 nm = tes_hbm_row_stride s2 nm).

(** ** 4. Index, Condition, Slice, Reference, and Scalar Evaluators *)

Fixpoint eval_tix (env : string -> option Z) (pid : nat -> Z) (e : tix_expr) : option Z :=
  match e with
  | TixConst z => Some z
  | TixVar v => env v
  | TixAdd a b =>
      match eval_tix env pid a, eval_tix env pid b with
      | Some x, Some y => Some (x + y)%Z
      | _, _ => None
      end
  | TixSub a b =>
      match eval_tix env pid a, eval_tix env pid b with
      | Some x, Some y => Some (x - y)%Z
      | _, _ => None
      end
  | TixMul a b =>
      match eval_tix env pid a, eval_tix env pid b with
      | Some x, Some y => Some (x * y)%Z
      | _, _ => None
      end
  | TixFloorDiv a b =>
      match eval_tix env pid a, eval_tix env pid b with
      | Some x, Some y => if Z.eqb y 0%Z then None else Some (Z.div x y)
      | _, _ => None
      end
  | TixMin a b =>
      match eval_tix env pid a, eval_tix env pid b with
      | Some x, Some y => Some (Z.min x y)
      | _, _ => None
      end
  | TixProgramId ax => Some (pid ax)
  end.

Definition eval_tcmp (op : tile_cmp_op) (x y : Z) : bool :=
  match op with
  | TcmpLt => (x <? y)%Z
  | TcmpLe => (x <=? y)%Z
  | TcmpEq => (x =? y)%Z
  | TcmpNe => negb (x =? y)%Z
  | TcmpGt => (y <? x)%Z
  | TcmpGe => (y <=? x)%Z
  end.

Fixpoint eval_tcond (env : string -> option Z) (pid : nat -> Z) (c : tile_cond) : option bool :=
  match c with
  | TcondCmp op l r =>
      match eval_tix env pid l, eval_tix env pid r with
      | Some x, Some y => Some (eval_tcmp op x y)
      | _, _ => None
      end
  | TcondAnd a b =>
      match eval_tcond env pid a, eval_tcond env pid b with
      | Some x, Some y => Some (x && y)
      | _, _ => None
      end
  | TcondOr a b =>
      match eval_tcond env pid a, eval_tcond env pid b with
      | Some x, Some y => Some (x || y)
      | _, _ => None
      end
  end.

Definition eval_slice_axis (env : string -> option Z) (pid : nat -> Z)
    (s : tile_slice) : option (nat * nat) :=
  match s with
  | TisIndex e =>
      match eval_tix env pid e with
      | Some z => if (0 <=? z)%Z then Some (Z.to_nat z, 1%nat) else None
      | None => None
      end
  | TisRange lo hi =>
      match eval_tix env pid lo, eval_tix env pid hi with
      | Some l, Some h =>
          if (0 <=? l)%Z && (l <=? h)%Z then Some (Z.to_nat l, Z.to_nat (h - l))
          else None
      | _, _ => None
      end
  end.

Fixpoint eval_slices_all (env : string -> option Z) (pid : nat -> Z)
    (ss : list tile_slice) : option (list (nat * nat)) :=
  match ss with
  | [] => Some []
  | s :: rest =>
      match eval_slice_axis env pid s, eval_slices_all env pid rest with
      | Some ax, Some axs => Some (ax :: axs)
      | _, _ => None
      end
  end.

(** Flatten N-D evaluated axis slices [(off, len)] into a 2D window
    [(r0, c0, rl_opt, cl_opt)] over [tile_grid], given optional leading
    dimension strides [r_strides] (for 3D [[B; M; N]] buffers, [[M]];
    for 4D [[B; H; M; N]] buffers, [[H; M]]; [[]] falls back to slice-local
    strides) and optional inner-free stride [f_stride] ([0] falls back to
    [Nat.max 1 (c0 + cl)]):
    - 0D: full grid [(0, 0, None, None)]
    - 1D: row slice [(r0, 0, Some rl, None)]
    - 2D: [(r0, c0, Some rl, Some cl)]
    - 3D leading-batch slice [[(b0, 1); (r0, rl); (c0, cl)]] with [[m]] ([m > 0]):
      [r_off = b0 * m + r0] with [Some rl, Some cl]
    - 3D strip slice [[(r0, rl); (mid, 1); (c0, cl)]] (e.g. [(128, 2, 128)] FP8/ping-pong):
      [c_off = mid * stride + c0] with full column width [Some cl]
    - 4D leading-batch/head slice [[(b0, 1); (h0, 1); (r0, rl); (c0, cl)]]
      with [[h_dim; m_dim]] ([h_dim > 0, m_dim > 0]):
      [r_off = (b0 * h_dim + h0) * m_dim + r0] with [Some rl, Some cl] (injective
      on all in-bounds 4D coordinates [(b, h, r, c)]). *)
Definition slices_2d_window_strided (r_strides : list nat) (f_stride : nat) (axs : list (nat * nat))
    : nat * nat * option nat * option nat :=
  match axs with
  | [] => (0%nat, 0%nat, None, None)
  | [(r0, rl)] => (r0, 0%nat, Some rl, None)
  | [(r0, rl); (c0, cl)] => (r0, c0, Some rl, Some cl)
  | [(r0, rl); (mid, ml); (c0, cl)] =>
      match r_strides with
      | [r_stride] =>
          if Nat.eqb rl 1%nat && negb (Nat.eqb r_stride 0%nat) then
            ((r0 * r_stride + mid)%nat, c0, Some ml, Some cl)
          else if Nat.eqb ml 1%nat then
            let stride := if Nat.eqb f_stride 0%nat then Nat.max 1%nat (c0 + cl) else f_stride in
            (r0, (mid * stride + c0)%nat, Some rl, Some cl)
          else if Nat.eqb rl 1%nat then
            ((r0 * Nat.max 1%nat (mid + ml) + mid)%nat, c0, Some ml, Some cl)
          else
            let stride := if Nat.eqb f_stride 0%nat then Nat.max 1%nat (c0 + cl) else f_stride in
            (r0, (mid * stride + c0)%nat, Some rl, Some (ml * cl)%nat)
      | _ =>
          if Nat.eqb ml 1%nat then
            let stride := if Nat.eqb f_stride 0%nat then Nat.max 1%nat (c0 + cl) else f_stride in
            (r0, (mid * stride + c0)%nat, Some rl, Some cl)
          else if Nat.eqb rl 1%nat then
            ((r0 * Nat.max 1%nat (mid + ml) + mid)%nat, c0, Some ml, Some cl)
          else
            let stride := if Nat.eqb f_stride 0%nat then Nat.max 1%nat (c0 + cl) else f_stride in
            (r0, (mid * stride + c0)%nat, Some rl, Some (ml * cl)%nat)
      end
  | [(b0, bl); (h0, hl); (r0, rl); (c0, cl)] =>
      match r_strides with
      | [h_dim; m_dim] =>
          if Nat.eqb bl 1%nat && Nat.eqb hl 1%nat &&
             negb (Nat.eqb h_dim 0%nat) && negb (Nat.eqb m_dim 0%nat) then
            (((b0 * h_dim + h0) * m_dim + r0)%nat, c0, Some rl, Some cl)
          else
            let stride := if Nat.eqb f_stride 0%nat then Nat.max 1%nat (r0 + rl) else f_stride in
            let c_base := (h0 * stride + r0)%nat in
            let c_off := (c_base * Nat.max 1%nat cl + c0)%nat in
            (b0, c_off, Some bl, Some (if Nat.eqb hl 1%nat then rl else (hl * rl)%nat))
      | _ =>
          let stride := if Nat.eqb f_stride 0%nat then Nat.max 1%nat (r0 + rl) else f_stride in
          let c_base := (h0 * stride + r0)%nat in
          let c_off := (c_base * Nat.max 1%nat cl + c0)%nat in
          (b0, c_off, Some bl, Some (if Nat.eqb hl 1%nat then rl else (hl * rl)%nat))
      end
  | (r0, rl) :: (mid, ml) :: (c0, cl) :: rest =>
      let stride := if Nat.eqb f_stride 0%nat then Nat.max 1%nat (c0 + cl) else f_stride in
      let c_base := (mid * stride + c0)%nat in
      let c_off := fold_left (fun acc p => (acc * Nat.max 1%nat (snd p) + fst p)%nat) rest c_base in
      (r0, c_off, Some rl, Some (if Nat.eqb ml 1%nat then cl else (ml * cl)%nat))
  end.

Definition slices_2d_window (axs : list (nat * nat))
    : nat * nat * option nat * option nat :=
  slices_2d_window_strided [] 0%nat axs.

Lemma slices_2d_window_strided_strip3d : forall f_stride r0 rl mid c0 cl,
  (0 < f_stride)%nat ->
  slices_2d_window_strided [] f_stride [(r0, rl); (mid, 1%nat); (c0, cl)] =
  (r0, (mid * f_stride + c0)%nat, Some rl, Some cl).
Proof.
  intros f_stride r0 rl mid c0 cl Hpos.
  destruct f_stride as [|fs]; [lia|].
  reflexivity.
Qed.

Lemma slices_2d_window_strided_batch3d : forall r_stride f_stride b0 r0 rl c0 cl,
  (0 < r_stride)%nat ->
  slices_2d_window_strided [r_stride] f_stride [(b0, 1%nat); (r0, rl); (c0, cl)] =
  ((b0 * r_stride + r0)%nat, c0, Some rl, Some cl).
Proof.
  intros r_stride f_stride b0 r0 rl c0 cl Hpos.
  destruct r_stride as [|rs]; [lia | reflexivity].
Qed.

Lemma slices_2d_window_strided_batch3d_injective :
  forall (m_dim b1 r1 c1 b2 r2 c2 : nat),
    (r1 < m_dim)%nat -> (r2 < m_dim)%nat ->
    (b1 * m_dim + r1 = b2 * m_dim + r2)%nat ->
    c1 = c2 ->
    b1 = b2 /\ r1 = r2 /\ c1 = c2.
Proof.
  intros m_dim b1 r1 c1 b2 r2 c2 Hr1 Hr2 Hrow Hcol.
  assert (Hb : b1 = b2) by nia.
  subst b2. repeat split; lia.
Qed.

Lemma slices_2d_window_strided_batch4d : forall h_dim m_dim f_stride b0 h0 r0 rl c0 cl,
  (0 < h_dim)%nat -> (0 < m_dim)%nat ->
  slices_2d_window_strided [h_dim; m_dim] f_stride
    [(b0, 1%nat); (h0, 1%nat); (r0, rl); (c0, cl)] =
  (((b0 * h_dim + h0) * m_dim + r0)%nat, c0, Some rl, Some cl).
Proof.
  intros h_dim m_dim f_stride b0 h0 r0 rl c0 cl Hh Hm.
  destruct h_dim as [|hd]; [lia|].
  destruct m_dim as [|md]; [lia|].
  reflexivity.
Qed.

Lemma slices_2d_window_strided_batch4d_injective :
  forall (h_dim m_dim b1 h1 r1 c1 b2 h2 r2 c2 : nat),
    (h1 < h_dim)%nat -> (h2 < h_dim)%nat ->
    (r1 < m_dim)%nat -> (r2 < m_dim)%nat ->
    ((b1 * h_dim + h1) * m_dim + r1 = (b2 * h_dim + h2) * m_dim + r2)%nat ->
    c1 = c2 ->
    b1 = b2 /\ h1 = h2 /\ r1 = r2 /\ c1 = c2.
Proof.
  intros h_dim m_dim b1 h1 r1 c1 b2 h2 r2 c2 Hh1 Hh2 Hr1 Hr2 Hrow Hcol.
  assert (Hbh : (b1 * h_dim + h1 = b2 * h_dim + h2)%nat) by nia.
  assert (Hr : r1 = r2) by lia.
  assert (Hb : b1 = b2) by nia.
  subst b2 r2. repeat split; lia.
Qed.

Lemma slices_2d_window_strip3d : forall r0 rl mid c0 cl,
  slices_2d_window [(r0, rl); (mid, 1%nat); (c0, cl)] =
  (r0, (mid * Nat.max 1%nat (c0 + cl) + c0)%nat, Some rl, Some cl).
Proof.
  intros r0 rl mid c0 cl. reflexivity.
Qed.

Definition hbm_decl_row_stride (d : tile_hbm_decl) : list nat :=
  match thd_static_shape d with
  | [_ ; m ; _] => [m]
  | [_ ; h ; m ; _] => [h; m]
  | _ => []
  end.

Fixpoint hbm_row_strides_of_decls (decls : list tile_hbm_decl) (nm : string) : list nat :=
  match decls with
  | [] => []
  | d :: rest =>
      if String.eqb (thd_name d) nm then hbm_decl_row_stride d
      else hbm_row_strides_of_decls rest nm
  end.

Definition ref_row_stride (st : tile_exec_state) (b : tile_buf_ref) : list nat :=
  match b with
  | TbrHbm _ nm => tes_hbm_row_stride st nm
  | _ => []
  end.

Definition tile_ref_name (r : tile_ref) : string :=
  match tr_id r with
  | TbrHbm _ nm | TbrTile _ nm | TbrAccum _ nm | TbrScalarParam _ nm => nm
  end.

Definition drain_cast_val (hw : tile_hw_ops) (dst_dt : tile_dtype) (v : Z) : option Z :=
  match dst_dt with
  | TileF32 => Some v
  | _ => thw_uop hw (TileUnaryCast dst_dt) v
  end.

Definition read_buf_grid (st : tile_exec_state) (b : tile_buf_ref) : tile_grid :=
  match b with
  | TbrHbm _ nm => tes_hbm st nm
  | TbrTile _ nm => tes_sbuf st nm
  | TbrAccum _ nm => tes_psum st nm
  | TbrScalarParam _ nm => tes_hbm st nm
  end.

Definition eval_ref_read (st : tile_exec_state) (r : tile_ref) : option tile_grid :=
  match eval_slices_all (tes_env st) (tes_pid st) (tr_slices r) with
  | None => None
  | Some axs =>
      let g := read_buf_grid st (tr_id r) in
      let '(r0, c0, rl_opt, cl_opt) :=
        slices_2d_window_strided (ref_row_stride st (tr_id r)) 0%nat axs in
      Some (fun i j =>
        let in_r := match rl_opt with Some rl => (i <? rl)%nat | None => true end in
        let in_c := match cl_opt with Some cl => (j <? cl)%nat | None => true end in
        if in_r && in_c then g (r0 + i)%nat (c0 + j)%nat else 0%Z)
  end.

Definition eval_ref_write (st : tile_exec_state) (r : tile_ref)
    (dims_opt : option (nat * nat)) (src : tile_grid) : option tile_exec_state :=
  match eval_slices_all (tes_env st) (tes_pid st) (tr_slices r) with
  | None => None
  | Some axs =>
      let '(r0, c0, rl_opt, cl_opt) :=
        slices_2d_window_strided (ref_row_stride st (tr_id r)) 0%nat axs in
      let r_lim := match rl_opt, dims_opt with
                   | Some rl, _ => Some rl
                   | None, Some (p, _) => Some p
                   | None, None => None
                   end in
      let c_lim := match cl_opt, dims_opt with
                   | Some cl, _ => Some cl
                   | None, Some (_, f) => Some f
                   | None, None => None
                   end in
      let write_grid (old : tile_grid) : tile_grid :=
        fun i j =>
          let in_r := (r0 <=? i)%nat &&
                      match r_lim with Some rl => (i <? r0 + rl)%nat | None => true end in
          let in_c := (c0 <=? j)%nat &&
                      match c_lim with Some cl => (j <? c0 + cl)%nat | None => true end in
          if in_r && in_c then src (i - r0)%nat (j - c0)%nat else old i j in
      match tr_id r with
      | TbrHbm _ nm => Some (hbm_set st nm (write_grid (tes_hbm st nm)))
      | TbrTile _ nm => Some (sbuf_set st nm (write_grid (tes_sbuf st nm)))
      | TbrAccum _ nm => Some (psum_set st nm (write_grid (tes_psum st nm)))
      | TbrScalarParam _ _ => None
      end
  end.

Definition eval_tile_scalar (hw : tile_hw_ops) (st : tile_exec_state) (sc : tile_scalar)
    : option Z :=
  match sc with
  | TscInt z => thw_eval_int hw z
  | TscSci m e => thw_eval_sci hw m e
  | TscRatio n d => thw_eval_ratio hw n d
  | TscRef r =>
      match eval_ref_read st r with
      | Some g => Some (g 0%nat 0%nat)
      | None => None
      end
  end.

Definition eval_tile_scalar_opt (hw : tile_hw_ops) (st : tile_exec_state)
    (o : option tile_scalar) : option (option Z) :=
  match o with
  | None => Some None
  | Some sc =>
      match eval_tile_scalar hw st sc with
      | Some v => Some (Some v)
      | None => None
      end
  end.

Definition eval_tile_scalar_row (hw : tile_hw_ops) (st : tile_exec_state) (sc : tile_scalar)
    : option (nat -> Z) :=
  match sc with
  | TscRef r =>
      match tr_id r, eval_ref_read st r with
      | TbrTile _ _, Some g => Some (fun row => g row 0%nat)
      | _, Some g => Some (fun _ => g 0%nat 0%nat)
      | _, None => None
      end
  | _ =>
      match eval_tile_scalar hw st sc with
      | Some v => Some (fun _ => v)
      | None => None
      end
  end.

Definition eval_tile_scalar_row_opt (hw : tile_hw_ops) (st : tile_exec_state)
    (o : option tile_scalar) : option (nat -> option Z) :=
  match o with
  | None => Some (fun _ => None)
  | Some sc =>
      match eval_tile_scalar_row hw st sc with
      | Some f => Some (fun r => Some (f r))
      | None => None
      end
  end.

Definition eval_acc_mode (env : string -> option Z) (am : tile_acc_mode) : option bool :=
  match am with
  | TamOverwrite => Some false
  | TamAccum => Some true
  | TamOnLoopIv iv =>
      match env iv with
      | Some z => Some (negb (Z.eqb z 0%Z))
      | None => None
      end
  end.

Fixpoint eval_reduce_fold (step : Z -> Z -> option Z) (acc : Z) (xs : list Z) : option Z :=
  match xs with
  | [] => Some acc
  | x :: rest =>
      match step acc x with
      | Some acc' => eval_reduce_fold step acc' rest
      | None => None
      end
  end.

Definition eval_reduce_list (step : Z -> Z -> option Z) (xs : list Z) : option Z :=
  match xs with
  | [] => None
  | x0 :: rest => eval_reduce_fold step x0 rest
  end.

Definition grid_pointwise_ok (dims_opt : option (nat * nat))
    (fn : nat -> nat -> option Z) (g_out : tile_grid) : Prop :=
  match dims_opt with
  | Some (p, f) =>
      forall r c, (r < p)%nat -> (c < f)%nat -> fn r c = Some (g_out r c)
  | None =>
      forall r c, fn r c = Some (g_out r c)
  end.

Definition tile_for_trip_count (l h s : Z) : nat :=
  if (h <=? l)%Z then 0%nat else Z.to_nat ((h - l + s - 1) / s).

(** ** 5. Big-Step Operational Semantics Relations *)

Inductive eval_tile_stmt (hw : tile_hw_ops)
    : tile_exec_state -> tile_stmt -> tile_exec_state -> Prop :=
| EvalAllocTileFalse : forall st tid nm p f dt,
    eval_tile_stmt hw st (TsAllocTile tid nm p f dt false)
      (sbuf_alloc_state st nm dt false)
| EvalAllocTileTrue : forall st tid nm p f dt,
    eval_tile_stmt hw st (TsAllocTile tid nm p f dt true)
      (sbuf_alloc_state st nm dt true)
| EvalZeroTile : forall st tid nm,
    eval_tile_stmt hw st (TsZeroTile tid nm)
      (sbuf_set st nm tile_grid_zero)
| EvalFreeTile : forall st tid,
    eval_tile_stmt hw st (TsFreeTile tid) st
| EvalAllocAccum : forall st bank nm p f,
    eval_tile_stmt hw st (TsAllocAccum bank nm p f) st
| EvalLet : forall st iv expr z,
    eval_tix (tes_env st) (tes_pid st) expr = Some z ->
    eval_tile_stmt hw st (TsLet iv expr) (state_env_set st iv z)
| EvalFor : forall st iv lo hi step kind body l h s st',
    eval_tix (tes_env st) (tes_pid st) lo = Some l ->
    eval_tix (tes_env st) (tes_pid st) hi = Some h ->
    eval_tix (tes_env st) (tes_pid st) step = Some s ->
    (0 < s)%Z ->
    eval_tile_for_iter hw iv l s 0%nat (tile_for_trip_count l h s) body st st' ->
    eval_tile_stmt hw st (TsFor iv lo hi step kind body) st'
| EvalIfTrue : forall st cond tb eb st',
    eval_tcond (tes_env st) (tes_pid st) cond = Some true ->
    eval_tile_stmts hw st tb st' ->
    eval_tile_stmt hw st (TsIf cond tb eb) st'
| EvalIfFalse : forall st cond tb eb st',
    eval_tcond (tes_env st) (tes_pid st) cond = Some false ->
    eval_tile_stmts hw st eb st' ->
    eval_tile_stmt hw st (TsIf cond tb eb) st'
| EvalHbmLoadNoPad : forall st dst src p f g_src st',
    eval_ref_read st src = Some g_src ->
    eval_ref_write st dst (Some (p, Nat.max 1%nat f)) g_src = Some st' ->
    eval_tile_stmt hw st (TsHbmLoad dst src p f false) st'
| EvalHbmLoadZeroPad : forall st dst src p f g_src st',
    eval_ref_read st src = Some g_src ->
    eval_ref_write st dst None
      (fun r c => if (r <? p)%nat && (c <? Nat.max 1%nat f)%nat then g_src r c else 0%Z) = Some st' ->
    eval_tile_stmt hw st (TsHbmLoad dst src p f true) st'
| EvalHbmStore : forall st dst src p f g_src st',
    eval_ref_read st src = Some g_src ->
    eval_ref_write st dst (Some (p, Nat.max 1%nat f)) g_src = Some st' ->
    eval_tile_stmt hw st (TsHbmStore dst src p f) st'
| EvalContraction : forall st bank acc_ref lhs rhs m k n in_dt am dr
                           is_acc g_lhs g_rhs g_acc g_out st',
    eval_acc_mode (tes_env st) am = Some is_acc ->
    eval_ref_read st lhs = Some g_lhs ->
    eval_ref_read st rhs = Some g_rhs ->
    eval_ref_read st acc_ref = Some g_acc ->
    thw_matmul hw in_dt dr m k n g_lhs g_rhs g_acc is_acc = Some g_out ->
    eval_ref_write st acc_ref (Some (m, n)) g_out = Some st' ->
    eval_tile_stmt hw st (TsContraction bank acc_ref lhs rhs m k n in_dt am dr) st'
| EvalAccumDrainNoScale : forall st dst bank acc_name m n use_se g_out st',
    grid_pointwise_ok (Some (m, n))
      (fun r c => drain_cast_val hw (tes_sbuf_dt st (tile_ref_name dst))
                    (tes_psum st acc_name r c)) g_out ->
    eval_ref_write st dst (Some (m, n)) g_out = Some st' ->
    eval_tile_stmt hw st (TsAccumDrain dst bank acc_name m n None use_se) st'
| EvalAccumDrainScaled : forall st dst bank acc_name m n sc use_se s_val g_out st',
    eval_tile_scalar hw st sc = Some s_val ->
    grid_pointwise_ok (Some (m, n))
      (fun r c =>
         match thw_bin_op hw TileBinMul (tes_psum st acc_name r c) s_val with
         | Some scaled => drain_cast_val hw (tes_sbuf_dt st (tile_ref_name dst)) scaled
         | None => None
         end) g_out ->
    eval_ref_write st dst (Some (m, n)) g_out = Some st' ->
    eval_tile_stmt hw st (TsAccumDrain dst bank acc_name m n (Some sc) use_se) st'
| EvalTranspose : forall st tb tn dst src rows cols dt be g_src g_out st',
    eval_ref_read st src = Some g_src ->
    thw_transpose hw be dt rows cols g_src = Some g_out ->
    eval_ref_write st dst (Some (cols, rows)) g_out = Some st' ->
    eval_tile_stmt hw st (TsTranspose tb tn dst src rows cols dt be) st'
| EvalRowReduceAxis1 : forall st dst src rop p f g_src g_out st',
    eval_ref_read st src = Some g_src ->
    grid_pointwise_ok (Some (p, 1%nat))
      (fun r _ => eval_reduce_list (thw_red_step hw rop)
                    (map (fun j => g_src r j) (seq 0 f))) g_out ->
    eval_ref_write st dst (Some (p, 1%nat)) g_out = Some st' ->
    eval_tile_stmt hw st (TsRowReduce dst src rop 1%nat p f) st'
| EvalRowReduceAxis0 : forall st dst src rop p f g_src g_out st',
    eval_ref_read st src = Some g_src ->
    grid_pointwise_ok (Some (1%nat, f))
      (fun _ c => eval_reduce_list (thw_red_step hw rop)
                    (map (fun i => g_src i c) (seq 0 p))) g_out ->
    eval_ref_write st dst (Some (1%nat, f)) g_out = Some st' ->
    eval_tile_stmt hw st (TsRowReduce dst src rop 0%nat p f) st'
| EvalBroadcastRow : forall st dst src p f dt g_src st',
    eval_ref_read st src = Some g_src ->
    eval_ref_write st dst (Some (p, f)) (thw_bcast_row hw p f g_src) = Some st' ->
    eval_tile_stmt hw st (TsBroadcastRow dst src p f dt) st'
| EvalElemBinary : forall st dst lhs rhs bop dims g_l g_r g_out st',
    eval_ref_read st lhs = Some g_l ->
    eval_ref_read st rhs = Some g_r ->
    grid_pointwise_ok dims (fun r c => thw_bin_op hw bop (g_l r c) (g_r r c)) g_out ->
    eval_ref_write st dst dims g_out = Some st' ->
    eval_tile_stmt hw st (TsElemBinary dst lhs rhs bop dims) st'
| EvalElemScalar1 : forall st dst src op0 c0 use_se dims g_src s0 g_out st',
    eval_ref_read st src = Some g_src ->
    eval_tile_scalar_row hw st c0 = Some s0 ->
    grid_pointwise_ok dims (fun r c => thw_bin_op hw op0 (g_src r c) (s0 r)) g_out ->
    eval_ref_write st dst dims g_out = Some st' ->
    eval_tile_stmt hw st (TsElemScalar dst src op0 c0 None use_se dims) st'
| EvalElemScalar2 : forall st dst src op0 c0 op1 c1 use_se dims g_src s0 s1 g_out st',
    eval_ref_read st src = Some g_src ->
    eval_tile_scalar_row hw st c0 = Some s0 ->
    eval_tile_scalar_row hw st c1 = Some s1 ->
    grid_pointwise_ok dims
      (fun r c =>
         match thw_bin_op hw op0 (g_src r c) (s0 r) with
         | Some mid => thw_bin_op hw op1 mid (s1 r)
         | None => None
         end) g_out ->
    eval_ref_write st dst dims g_out = Some st' ->
    eval_tile_stmt hw st (TsElemScalar dst src op0 c0 (Some (op1, c1)) use_se dims) st'
| EvalFillScalar : forall st dst c0 dims v st',
    eval_tile_scalar hw st c0 = Some v ->
    eval_ref_write st dst dims (fun _ _ => v) = Some st' ->
    eval_tile_stmt hw st (TsFillScalar dst c0 dims) st'
| EvalElemLut : forall st dst src lop sc_opt dom_opt ve dims g_src sc_fn g_out st',
    eval_ref_read st src = Some g_src ->
    eval_tile_scalar_row_opt hw st sc_opt = Some sc_fn ->
    grid_pointwise_ok dims (fun r c => thw_lut_op hw lop (sc_fn r) (g_src r c)) g_out ->
    eval_ref_write st dst dims g_out = Some st' ->
    eval_tile_stmt hw st (TsElemLut dst src lop sc_opt dom_opt ve dims) st'
| EvalElemUnaryExact : forall st dst src uop use_se dims g_src g_out st',
    eval_ref_read st src = Some g_src ->
    grid_pointwise_ok dims (fun r c => thw_uop hw uop (g_src r c)) g_out ->
    eval_ref_write st dst dims g_out = Some st' ->
    eval_tile_stmt hw st (TsElemUnaryExact dst src uop use_se dims) st'
| EvalActReduce : forall st dst src act bias_opt rop red_dst p f
                         g_src g_bias_opt g_act g_red st1 st',
    eval_ref_read st src = Some g_src ->
    (match bias_opt, g_bias_opt with
     | None, None => True
     | Some b, Some gb => eval_ref_read st b = Some gb
     | _, _ => False
     end) ->
    grid_pointwise_ok (Some (p, f))
      (fun r c => thw_act_op hw act None (option_map (fun b => b r c) g_bias_opt) (g_src r c)) g_act ->
    eval_ref_write st dst (Some (p, f)) g_act = Some st1 ->
    grid_pointwise_ok (Some (p, 1%nat))
      (fun r _ => eval_reduce_list (thw_red_step hw rop)
                    (map (fun j => g_act r j) (seq 0 f))) g_red ->
    eval_ref_write st1 red_dst (Some (p, 1%nat)) g_red = Some st' ->
    eval_tile_stmt hw st (TsActReduce dst src act bias_opt rop red_dst p f) st'
| EvalCausalMask : forall st dst src w off_e fv_sc g_src off fv g_out st',
    eval_ref_read st src = Some g_src ->
    eval_tix (tes_env st) (tes_pid st) off_e = Some off ->
    eval_tile_scalar hw st fv_sc = Some fv ->
    thw_causal_select hw w off fv g_src = Some g_out ->
    eval_ref_write st dst None g_out = Some st' ->
    eval_tile_stmt hw st (TsCausalMask dst src w off_e fv_sc) st'
| EvalAffineScan : forall st dst a_ref b_ref init_ref op0 op1 p f
                          g_a g_b g_i g_out st',
    eval_ref_read st a_ref = Some g_a ->
    eval_ref_read st b_ref = Some g_b ->
    eval_ref_read st init_ref = Some g_i ->
    thw_affine_scan hw op0 op1 p f g_a g_b g_i = Some g_out ->
    eval_ref_write st dst (Some (p, f)) g_out = Some st' ->
    eval_tile_stmt hw st (TsAffineScan dst a_ref b_ref init_ref op0 op1 p f) st'
| EvalCoreBarrier : forall st tid_opt,
    eval_tile_stmt hw st (TsCoreBarrier tid_opt) st

with eval_tile_stmts (hw : tile_hw_ops)
    : tile_exec_state -> list tile_stmt -> tile_exec_state -> Prop :=
| EvalStmtsNil : forall st,
    eval_tile_stmts hw st [] st
| EvalStmtsCons : forall st s rest st1 st2,
    eval_tile_stmt hw st s st1 ->
    eval_tile_stmts hw st1 rest st2 ->
    eval_tile_stmts hw st (s :: rest) st2

with eval_tile_for_iter (hw : tile_hw_ops)
    : string -> Z -> Z -> nat -> nat -> list tile_stmt -> tile_exec_state -> tile_exec_state -> Prop :=
| EvalForDone : forall iv l s k body st,
    eval_tile_for_iter hw iv l s k 0%nat body st st
| EvalForStep : forall iv l s k rem body st st1 st2,
    eval_tile_stmts hw (state_env_set st iv (l + Z.of_nat k * s)%Z) body st1 ->
    eval_tile_for_iter hw iv l s (S k) rem body st1 st2 ->
    eval_tile_for_iter hw iv l s k (S rem) body st st2.

Scheme eval_tile_stmt_ind_mut := Induction for eval_tile_stmt Sort Prop
  with eval_tile_stmts_ind_mut := Induction for eval_tile_stmts Sort Prop
  with eval_tile_for_ind_mut := Induction for eval_tile_for_iter Sort Prop.

Combined Scheme eval_tile_mut_ind from
  eval_tile_stmt_ind_mut, eval_tile_stmts_ind_mut, eval_tile_for_ind_mut.

(** ** 6. Core Soundness & Equivalence Theorems *)

Theorem tix_eval_const_sound : forall env pid e z,
  tix_eval_const e = Some z ->
  eval_tix env pid e = Some z.
Proof.
  intros env pid e.
  induction e; intros res H; cbn in H |- *; try discriminate; try exact H;
    destruct (tix_eval_const e1) as [x|] eqn:E1; try discriminate;
    destruct (tix_eval_const e2) as [y|] eqn:E2; try discriminate;
    rewrite (IHe1 x eq_refl), (IHe2 y eq_refl); exact H.
Qed.

Theorem tix_simplify_sound : forall env pid e v,
  eval_tix env pid e = Some v ->
  eval_tix env pid (tix_simplify e) = Some v.
Proof.
  intros env pid e.
  induction e; intros res H; cbn [tix_simplify eval_tix] in *; try exact H.
  - (* TixAdd *)
    destruct (eval_tix env pid e1) as [x|] eqn:E1; [|discriminate].
    destruct (eval_tix env pid e2) as [y|] eqn:E2; [|discriminate].
    injection H as <-.
    specialize (IHe1 x eq_refl). specialize (IHe2 y eq_refl).
    destruct (tix_simplify e1) as [z1| | | | | | |];
    destruct (tix_simplify e2) as [z2| | | | | | |];
      try (destruct z1 as [|[p1|p1|]|p1]);
      try (destruct z2 as [|[p2|p2|]|p2]);
      cbn [eval_tix] in *;
      try (injection IHe1 as <-); try (injection IHe2 as <-);
      try rewrite IHe1; try rewrite IHe2; f_equal; lia.
  - (* TixSub *)
    destruct (eval_tix env pid e1) as [x|] eqn:E1; [|discriminate].
    destruct (eval_tix env pid e2) as [y|] eqn:E2; [|discriminate].
    injection H as <-.
    specialize (IHe1 x eq_refl). specialize (IHe2 y eq_refl).
    destruct (tix_simplify e1) as [z1| | | | | | |];
    destruct (tix_simplify e2) as [z2| | | | | | |];
      try (destruct z2 as [|[p2|p2|]|p2]);
      cbn [eval_tix] in *;
      try (injection IHe1 as <-); try (injection IHe2 as <-);
      try rewrite IHe1; try rewrite IHe2; f_equal; lia.
  - (* TixMul *)
    destruct (eval_tix env pid e1) as [x|] eqn:E1; [|discriminate].
    destruct (eval_tix env pid e2) as [y|] eqn:E2; [|discriminate].
    injection H as <-.
    specialize (IHe1 x eq_refl). specialize (IHe2 y eq_refl).
    destruct (tix_simplify e1) as [z1| | | | | | |];
    destruct (tix_simplify e2) as [z2| | | | | | |];
      try (destruct z1 as [|[p1|p1|]|p1]);
      try (destruct z2 as [|[p2|p2|]|p2]);
      cbn [eval_tix] in *;
      try (injection IHe1 as <-); try (injection IHe2 as <-);
      try rewrite IHe1; try rewrite IHe2; f_equal; lia.
  - (* TixFloorDiv *)
    destruct (eval_tix env pid e1) as [x|] eqn:E1; [|discriminate].
    destruct (eval_tix env pid e2) as [y|] eqn:E2; [|discriminate].
    destruct (Z.eqb y 0%Z) eqn:Hy0; [discriminate|].
    injection H as <-.
    specialize (IHe1 x eq_refl). specialize (IHe2 y eq_refl).
    destruct (tix_simplify e1) as [z1| | | | | | |];
    destruct (tix_simplify e2) as [z2| | | | | | |];
      try (destruct z2 as [|[p2|p2|]|p2]);
      cbn [eval_tix] in *;
      try (injection IHe1 as <-); try (injection IHe2 as <-);
      try rewrite IHe1; try rewrite IHe2;
      try rewrite Hy0;
      try (rewrite Z.div_1_r; reflexivity);
      reflexivity.
  - (* TixMin *)
    destruct (eval_tix env pid e1) as [x|] eqn:E1; [|discriminate].
    destruct (eval_tix env pid e2) as [y|] eqn:E2; [|discriminate].
    injection H as <-.
    specialize (IHe1 x eq_refl). specialize (IHe2 y eq_refl).
    destruct (tix_simplify e1) as [z1| | | | | | |];
    destruct (tix_simplify e2) as [z2| | | | | | |];
      cbn [eval_tix] in *;
      try (injection IHe1 as <-); try (injection IHe2 as <-);
      try rewrite IHe1; try rewrite IHe2; reflexivity.
Qed.

Theorem eval_tile_stmts_app : forall hw st s1 s2 st'',
  eval_tile_stmts hw st (s1 ++ s2) st'' <->
  exists st', eval_tile_stmts hw st s1 st' /\ eval_tile_stmts hw st' s2 st''.
Proof.
  intros hw st s1 s2 st''. split.
  - revert st. induction s1 as [|a rest IH]; intros st Hev; cbn in Hev.
    + exists st. split; [constructor | exact Hev].
    + inversion Hev; subst.
      destruct (IH st1 H4) as [st' [Hr Hs2]].
      exists st'. split; [econstructor; eassumption | exact Hs2].
  - intros [st' [H1 H2]].
    induction H1 as [st0 | st0 a rest st1 st2 Ha Hrest IH]; cbn; [exact H2|].
    econstructor; [exact Ha | apply IH; exact H2].
Qed.

Theorem eval_tix_env_agree : forall env1 env2 pid e,
  (forall v, tix_has_var v e = true -> env1 v = env2 v) ->
  eval_tix env1 pid e = eval_tix env2 pid e.
Proof.
  intros env1 env2 pid e.
  induction e; cbn; intro Hag; try reflexivity.
  - apply Hag. apply String.eqb_refl.
  - rewrite (IHe1 (fun v Hv => Hag v (orb_true_intro _ _ (or_introl Hv)))),
            (IHe2 (fun v Hv => Hag v (orb_true_intro _ _ (or_intror Hv)))).
    reflexivity.
  - rewrite (IHe1 (fun v Hv => Hag v (orb_true_intro _ _ (or_introl Hv)))),
            (IHe2 (fun v Hv => Hag v (orb_true_intro _ _ (or_intror Hv)))).
    reflexivity.
  - rewrite (IHe1 (fun v Hv => Hag v (orb_true_intro _ _ (or_introl Hv)))),
            (IHe2 (fun v Hv => Hag v (orb_true_intro _ _ (or_intror Hv)))).
    reflexivity.
  - rewrite (IHe1 (fun v Hv => Hag v (orb_true_intro _ _ (or_introl Hv)))),
            (IHe2 (fun v Hv => Hag v (orb_true_intro _ _ (or_intror Hv)))).
    reflexivity.
  - rewrite (IHe1 (fun v Hv => Hag v (orb_true_intro _ _ (or_introl Hv)))),
            (IHe2 (fun v Hv => Hag v (orb_true_intro _ _ (or_intror Hv)))).
    reflexivity.
Qed.

Theorem eval_alloc_zero_fold_equiv : forall hw st tid nm p f dt st',
  eval_tile_stmts hw st [TsAllocTile tid nm p f dt false; TsZeroTile tid nm] st' <->
  eval_tile_stmts hw st [TsAllocTile tid nm p f dt true] st'.
Proof.
  intros hw st tid nm p f dt st'. split; intro H.
  - inversion H as [|? ? ? st1 ? H1 Hrest]; subst.
    inversion H1; subst.
    inversion Hrest as [|? ? ? st2 ? H2 Hnil]; subst.
    inversion H2; subst.
    inversion Hnil; subst.
    econstructor; [constructor | constructor].
  - inversion H as [|? ? ? st1 ? H1 Hnil]; subst.
    inversion H1; subst.
    inversion Hnil; subst.
    econstructor; [constructor | econstructor; [constructor | constructor]].
Qed.

Theorem eval_tile_stmts_exact_no_approx : forall stmts st,
  tile_stmts_policy_okb TilePolicyExact stmts = true ->
  tile_stmt_in_stmts st stmts ->
  (forall b a l r m k n dt am dr, st <> TsContraction b a l r m k n dt am dr) /\
  (forall d s lop sc dom ve dims, st <> TsElemLut d s lop sc dom ve dims) /\
  (forall d s act bo rop rd p f, st <> TsActReduce d s act bo rop rd p f) /\
  (forall d s w off fv, st <> TsCausalMask d s w off fv) /\
  (forall d a b init o0 o1 p f, st <> TsAffineScan d a b init o0 o1 p f) /\
  (forall tb tn d s r c dt be, st = TsTranspose tb tn d s r c dt be -> be = true).
Proof.
  intros stmts st Hok Hin.
  pose proof (tile_stmts_policy_exact_sound stmts st Hok Hin) as Hsafe.
  repeat split.
  - intros b a l r m k n dt am dr Heq. subst st. exact Hsafe.
  - intros d s lop sc dom ve dims Heq. subst st. exact Hsafe.
  - intros d s act bo rop rd p f Heq. subst st. exact Hsafe.
  - intros d s w off fv Heq. subst st. exact Hsafe.
  - intros d a b init o0 o1 p f Heq. subst st. exact Hsafe.
  - intros tb tn d s r c dt be Heq. subst st. exact Hsafe.
Qed.

Theorem eval_tile_exact_ieee_blocks_approx : forall st st',
  (forall b a l r m k n dt am dr,
     ~ eval_tile_stmt tile_hw_exact_ieee st (TsContraction b a l r m k n dt am dr) st') /\
  (forall d s lop sc dom ve p f,
     (0 < p)%nat -> (0 < f)%nat ->
     ~ eval_tile_stmt tile_hw_exact_ieee st (TsElemLut d s lop sc dom ve (Some (p, f))) st') /\
  (forall d s act bo rop rd p f,
     (0 < p)%nat -> (0 < f)%nat ->
     ((act <> TactCopy /\ act <> TactSquare) \/ bo <> None) ->
     ~ eval_tile_stmt tile_hw_exact_ieee st (TsActReduce d s act bo rop rd p f) st') /\
  (forall d s w off fv,
     ~ eval_tile_stmt tile_hw_exact_ieee st (TsCausalMask d s w off fv) st') /\
  (forall d a b init o0 o1 p f,
     ~ eval_tile_stmt tile_hw_exact_ieee st (TsAffineScan d a b init o0 o1 p f) st') /\
  (forall tb tn d s r c dt,
     ~ eval_tile_stmt tile_hw_exact_ieee st (TsTranspose tb tn d s r c dt false) st').
Proof.
  intros st st'. repeat split.
  - intros b a l r m k n dt am dr H. inversion H; subst. discriminate.
  - intros d s lop sc dom ve p f Hp Hf H.
    inversion H; subst.
    match goal with
    | Hpw : grid_pointwise_ok _ _ _ |- _ =>
        specialize (Hpw 0%nat 0%nat Hp Hf); cbn in Hpw; discriminate
    end.
  - intros d s act bo rop rd p f Hp Hf Happrox H.
    inversion H; subst.
    match goal with
    | Hpw : grid_pointwise_ok (Some (p, f)) (fun r c => thw_act_op _ _ None _ _) _ |- _ =>
        specialize (Hpw 0%nat 0%nat Hp Hf); cbn in Hpw;
        destruct Happrox as [[Hnc Hns] | Hbo];
        [ destruct act; cbn in Hpw; try discriminate; try contradiction
        | destruct bo as [b|], g_bias_opt as [gb|]; try contradiction;
          destruct act; cbn in Hpw; discriminate ]
    end.
  - intros d s w off fv H. inversion H; subst. discriminate.
  - intros d a b init o0 o1 p f H. inversion H; subst. discriminate.
  - intros tb tn d s r c dt H. inversion H; subst. discriminate.
Qed.

Theorem eval_tile_scalar_exact_ieee_zero : forall st sc,
  tile_scalar_is_zero sc = true ->
  eval_tile_scalar tile_hw_exact_ieee st sc = Some 0%Z.
Proof.
  intros st [z | m e | n d | r] H; cbn in H |- *; try discriminate.
  - destruct z; try discriminate. exact fp32_exact_eval_int_zero.
  - destruct m; try discriminate. apply fp32_exact_eval_sci_zero. exact H.
Qed.

Theorem eval_hbm_load_1d_copies_col0 : forall hw st dst_tid dst_nm src_bid src_nm p,
  exists st',
    eval_tile_stmt hw st
      (TsHbmLoad (tile_var_ref dst_tid dst_nm) (hbm_var_ref src_bid src_nm) p 0%nat false) st' /\
    forall r, (r < p)%nat -> tes_sbuf st' dst_nm r 0%nat = tes_hbm st src_nm r 0%nat.
Proof.
  intros hw st dst_tid dst_nm src_bid src_nm p.
  eexists. split.
  - eapply EvalHbmLoadNoPad; [reflexivity | reflexivity].
  - intros r Hr. cbn -[Nat.ltb Nat.sub]. unfold grid_map_set. rewrite String.eqb_refl.
    apply Nat.ltb_lt in Hr. rewrite Hr. cbn -[Nat.sub].
    rewrite Nat.sub_0_r. reflexivity.
Qed.

(** ** 7. Loop Normalization Equivalence ([TsFor] <-> 0-Based Unit-Step Loop) *)

Local Lemma eval_tix_pid_agree : forall env pid1 pid2 e,
  (forall ax, pid1 ax = pid2 ax) ->
  eval_tix env pid1 e = eval_tix env pid2 e.
Proof.
  intros env pid1 pid2 e Hpid.
  induction e; cbn; try reflexivity; try (rewrite IHe1, IHe2; reflexivity).
  rewrite Hpid. reflexivity.
Qed.

Local Lemma eval_tix_agree_except : forall skip_v env1 env2 pid1 pid2 e,
  tix_has_var skip_v e = false ->
  (forall v, v <> skip_v -> env1 v = env2 v) ->
  (forall ax, pid1 ax = pid2 ax) ->
  eval_tix env1 pid1 e = eval_tix env2 pid2 e.
Proof.
  intros skip_v env1 env2 pid1 pid2 e Hno Henv Hpid.
  rewrite (eval_tix_pid_agree env1 pid1 pid2 e Hpid).
  apply eval_tix_env_agree. intros v Hv.
  apply Henv. intro Heq. subst v. congruence.
Qed.

Local Lemma eval_tcond_agree_except : forall skip_v env1 env2 pid1 pid2 c,
  tile_cond_mentions_var skip_v c = false ->
  (forall v, v <> skip_v -> env1 v = env2 v) ->
  (forall ax, pid1 ax = pid2 ax) ->
  eval_tcond env1 pid1 c = eval_tcond env2 pid2 c.
Proof.
  intros skip_v env1 env2 pid1 pid2 c.
  induction c; cbn; intros Hno Henv Hpid;
    apply Bool.orb_false_iff in Hno as [H1 H2].
  - rewrite (eval_tix_agree_except skip_v env1 env2 pid1 pid2 lhs H1 Henv Hpid),
            (eval_tix_agree_except skip_v env1 env2 pid1 pid2 rhs H2 Henv Hpid).
    reflexivity.
  - rewrite (IHc1 H1 Henv Hpid), (IHc2 H2 Henv Hpid). reflexivity.
  - rewrite (IHc1 H1 Henv Hpid), (IHc2 H2 Henv Hpid). reflexivity.
Qed.

Local Lemma eval_slices_all_agree_except : forall skip_v env1 env2 pid1 pid2 ss,
  existsb (tile_slice_mentions_var skip_v) ss = false ->
  (forall v, v <> skip_v -> env1 v = env2 v) ->
  (forall ax, pid1 ax = pid2 ax) ->
  eval_slices_all env1 pid1 ss = eval_slices_all env2 pid2 ss.
Proof.
  intros skip_v env1 env2 pid1 pid2 ss.
  induction ss as [|s rest IH]; cbn; intros Hno Henv Hpid; [reflexivity|].
  apply Bool.orb_false_iff in Hno as [Hs Hr].
  rewrite (IH Hr Henv Hpid).
  destruct s as [e | lo hi]; cbn in Hs |- *.
  - rewrite (eval_tix_agree_except skip_v env1 env2 pid1 pid2 e Hs Henv Hpid).
    reflexivity.
  - apply Bool.orb_false_iff in Hs as [Hlo Hhi].
    rewrite (eval_tix_agree_except skip_v env1 env2 pid1 pid2 lo Hlo Henv Hpid),
            (eval_tix_agree_except skip_v env1 env2 pid1 pid2 hi Hhi Henv Hpid).
    reflexivity.
Qed.

Local Lemma eval_ref_read_agree_except : forall skip_v s1 s2 r g1,
  tile_ref_mentions_var skip_v r = false ->
  tile_state_agree_except skip_v s1 s2 ->
  eval_ref_read s1 r = Some g1 ->
  exists g2, eval_ref_read s2 r = Some g2 /\ forall i j, g1 i j = g2 i j.
Proof.
  intros skip_v s1 s2 r g1 Hno [Henv [Hpid [Hhbm [Hsbuf [Hpsum [Hdt Hstr]]]]]] Hr1.
  unfold eval_ref_read in *.
  rewrite <- (eval_slices_all_agree_except skip_v (tes_env s1) (tes_env s2)
                (tes_pid s1) (tes_pid s2) (tr_slices r) Hno Henv Hpid).
  destruct (eval_slices_all (tes_env s1) (tes_pid s1) (tr_slices r)) as [axs|]; [|discriminate].
  assert (Hrs : ref_row_stride s1 (tr_id r) = ref_row_stride s2 (tr_id r))
    by (destruct (tr_id r); cbn; auto).
  rewrite <- Hrs.
  destruct (slices_2d_window_strided (ref_row_stride s1 (tr_id r)) 0%nat axs) as [[[r0 c0] rl_opt] cl_opt].
  injection Hr1 as <-.
  eexists. split; [reflexivity|].
  intros i j. cbv beta zeta.
  match goal with
  | |- (if ?b then _ else _) = (if ?b then _ else _) => destruct b; [|reflexivity]
  end.
  destruct (tr_id r); cbn; auto.
Qed.

Local Lemma eval_ref_write_agree_except : forall skip_v s1 s2 r dims g1 g2 s1',
  tile_ref_mentions_var skip_v r = false ->
  tile_state_agree_except skip_v s1 s2 ->
  (forall i j, g1 i j = g2 i j) ->
  eval_ref_write s1 r dims g1 = Some s1' ->
  exists s2', eval_ref_write s2 r dims g2 = Some s2' /\
              tile_state_agree_except skip_v s1' s2' /\
              tes_env s2' skip_v = tes_env s2 skip_v.
Proof.
  intros skip_v s1 s2 r dims g1 g2 s1' Hno [Henv [Hpid [Hhbm [Hsbuf [Hpsum [Hdt Hstr]]]]]] Hg Hw1.
  unfold eval_ref_write in *.
  rewrite <- (eval_slices_all_agree_except skip_v (tes_env s1) (tes_env s2)
                (tes_pid s1) (tes_pid s2) (tr_slices r) Hno Henv Hpid).
  destruct (eval_slices_all (tes_env s1) (tes_pid s1) (tr_slices r)) as [axs|]; [|discriminate].
  assert (Hrs : ref_row_stride s1 (tr_id r) = ref_row_stride s2 (tr_id r))
    by (destruct (tr_id r); cbn; auto).
  rewrite <- Hrs.
  destruct (slices_2d_window_strided (ref_row_stride s1 (tr_id r)) 0%nat axs) as [[[r0 c0] rl_opt] cl_opt].
  destruct (tr_id r) as [bid nm | tid nm | bank nm | pid nm]; [| | |discriminate];
    injection Hw1 as <-; eexists;
    (split; [reflexivity |
      split; [repeat split; cbn; auto; intros nm' i j; unfold grid_map_set;
              destruct (String.eqb nm' nm); auto; cbv beta zeta;
              match goal with
              | |- (if ?b then _ else _) = (if ?b then _ else _) => destruct b; auto
              end | reflexivity]]).
Qed.

Local Lemma eval_tile_scalar_agree_except : forall hw skip_v s1 s2 sc,
  tile_scalar_mentions_var skip_v sc = false ->
  tile_state_agree_except skip_v s1 s2 ->
  eval_tile_scalar hw s1 sc = eval_tile_scalar hw s2 sc.
Proof.
  intros hw skip_v s1 s2 sc Hno Hag.
  destruct sc; cbn in *; try reflexivity.
  destruct (eval_ref_read s1 ref) as [g1|] eqn:Hr1.
  - destruct (eval_ref_read_agree_except skip_v s1 s2 ref g1 Hno Hag Hr1) as [g2 [Hr2 Hg]].
    rewrite Hr2, Hg. reflexivity.
  - destruct (eval_ref_read s2 ref) as [g2|] eqn:Hr2; [|reflexivity].
    assert (Hag_sym : tile_state_agree_except skip_v s2 s1).
    { destruct Hag as [H1 [H2 [H3 [H4 [H5 [H6 H7]]]]]]. repeat split; intros; symmetry; auto. }
    destruct (eval_ref_read_agree_except skip_v s2 s1 ref g2 Hno Hag_sym Hr2) as [g1 [Hr1' _]].
    congruence.
Qed.

Local Lemma eval_tile_scalar_row_agree_except : forall hw skip_v s1 s2 sc f1,
  tile_scalar_mentions_var skip_v sc = false ->
  tile_state_agree_except skip_v s1 s2 ->
  eval_tile_scalar_row hw s1 sc = Some f1 ->
  exists f2, eval_tile_scalar_row hw s2 sc = Some f2 /\ forall row, f1 row = f2 row.
Proof.
  intros hw skip_v s1 s2 sc f1 Hno Hag H1.
  destruct sc; cbn in Hno, H1 |- *;
    try (destruct (thw_eval_int hw z) eqn:E || destruct (thw_eval_sci hw mantissa exp10) eqn:E ||
         destruct (thw_eval_ratio hw num den) eqn:E; [|discriminate];
         injection H1 as <-; eexists; split; [reflexivity | intro; reflexivity]).
  destruct (eval_ref_read s1 ref) as [g1|] eqn:Hr1; [|destruct (tr_id ref); discriminate].
  destruct (eval_ref_read_agree_except skip_v s1 s2 ref g1 Hno Hag Hr1) as [g2 [Hr2 Hg]].
  rewrite Hr2.
  destruct (tr_id ref); injection H1 as <-; eexists; (split; [reflexivity | intro; apply Hg]).
Qed.

(** A hardware model is extensional if its grid-level primitives respect
    pointwise equality of input [tile_grid]s (holds trivially for
    [tile_hw_exact_ieee] and all concrete hardware implementations). *)
Definition tile_hw_extensional (hw : tile_hw_ops) : Prop :=
  (forall dt dr m k n l1 l2 r1 r2 a1 a2 acc o1,
     (forall i j, l1 i j = l2 i j) ->
     (forall i j, r1 i j = r2 i j) ->
     (forall i j, a1 i j = a2 i j) ->
     thw_matmul hw dt dr m k n l1 r1 a1 acc = Some o1 ->
     exists o2, thw_matmul hw dt dr m k n l2 r2 a2 acc = Some o2 /\
                forall i j, o1 i j = o2 i j) /\
  (forall be dt rows cols g1 g2 o1,
     (forall i j, g1 i j = g2 i j) ->
     thw_transpose hw be dt rows cols g1 = Some o1 ->
     exists o2, thw_transpose hw be dt rows cols g2 = Some o2 /\
                forall i j, o1 i j = o2 i j) /\
  (forall p f g1 g2 i j,
     (forall r c, g1 r c = g2 r c) ->
     thw_bcast_row hw p f g1 i j = thw_bcast_row hw p f g2 i j) /\
  (forall w off fv g1 g2 o1,
     (forall i j, g1 i j = g2 i j) ->
     thw_causal_select hw w off fv g1 = Some o1 ->
     exists o2, thw_causal_select hw w off fv g2 = Some o2 /\
                forall i j, o1 i j = o2 i j) /\
  (forall o0 o1 p f a1 a2 b1 b2 i1 i2 out1,
     (forall r c, a1 r c = a2 r c) ->
     (forall r c, b1 r c = b2 r c) ->
     (forall r c, i1 r c = i2 r c) ->
     thw_affine_scan hw o0 o1 p f a1 b1 i1 = Some out1 ->
     exists out2, thw_affine_scan hw o0 o1 p f a2 b2 i2 = Some out2 /\
                  forall r c, out1 r c = out2 r c).

Lemma tile_hw_exact_ieee_extensional : tile_hw_extensional tile_hw_exact_ieee.
Proof.
  repeat split; cbn; try discriminate.
  - intros be dt rows cols g1 g2 o1 Hg Ht.
    destruct be; [|discriminate]. injection Ht as <-.
    eexists. split; [reflexivity | intros i j; apply Hg].
  - intros p f g1 g2 i j Hg. unfold tile_bcast_row_exact.
    destruct ((i <? p)%nat && (j <? f)%nat); [apply Hg | reflexivity].
Qed.

Local Lemma state_env_set_agree_except : forall skip_v s1 s2 iv z,
  iv <> skip_v ->
  tile_state_agree_except skip_v s1 s2 ->
  tile_state_agree_except skip_v (state_env_set s1 iv z) (state_env_set s2 iv z).
Proof.
  intros skip_v s1 s2 iv z Hne [Henv [Hpid [Hhbm [Hsbuf [Hpsum [Hdt Hstr]]]]]].
  repeat split; cbn; auto.
  intros v Hv. unfold env_set. destruct (String.eqb v iv); [reflexivity | apply Henv; exact Hv].
Qed.

Local Lemma eval_tile_mut_agree_except : forall hw skip_v,
  tile_hw_extensional hw ->
  (forall s1 st s1', eval_tile_stmt hw s1 st s1' ->
     tile_stmt_mentions_var skip_v st = false ->
     forall s2, tile_state_agree_except skip_v s1 s2 ->
     exists s2', eval_tile_stmt hw s2 st s2' /\
                 tile_state_agree_except skip_v s1' s2' /\
                 tes_env s2' skip_v = tes_env s2 skip_v) /\
  (forall s1 ss s1', eval_tile_stmts hw s1 ss s1' ->
     tile_stmts_mentions_var skip_v ss = false ->
     forall s2, tile_state_agree_except skip_v s1 s2 ->
     exists s2', eval_tile_stmts hw s2 ss s2' /\
                 tile_state_agree_except skip_v s1' s2' /\
                 tes_env s2' skip_v = tes_env s2 skip_v) /\
  (forall iv l s k rem body s1 s1', eval_tile_for_iter hw iv l s k rem body s1 s1' ->
     iv <> skip_v ->
     tile_stmts_mentions_var skip_v body = false ->
     forall s2, tile_state_agree_except skip_v s1 s2 ->
     exists s2', eval_tile_for_iter hw iv l s k rem body s2 s2' /\
                 tile_state_agree_except skip_v s1' s2' /\
                 tes_env s2' skip_v = tes_env s2 skip_v).
Proof.
  intros hw skip_v [Hext_mm [Hext_tr [Hext_bc [Hext_cm Hext_as]]]].
  apply (eval_tile_mut_ind hw
    (fun s1 st s1' _ =>
       tile_stmt_mentions_var skip_v st = false ->
       forall s2, tile_state_agree_except skip_v s1 s2 ->
       exists s2', eval_tile_stmt hw s2 st s2' /\
                   tile_state_agree_except skip_v s1' s2' /\
                   tes_env s2' skip_v = tes_env s2 skip_v)
    (fun s1 ss s1' _ =>
       tile_stmts_mentions_var skip_v ss = false ->
       forall s2, tile_state_agree_except skip_v s1 s2 ->
       exists s2', eval_tile_stmts hw s2 ss s2' /\
                   tile_state_agree_except skip_v s1' s2' /\
                   tes_env s2' skip_v = tes_env s2 skip_v)
    (fun iv l s k rem body s1 s1' _ =>
       iv <> skip_v ->
       tile_stmts_mentions_var skip_v body = false ->
       forall s2, tile_state_agree_except skip_v s1 s2 ->
       exists s2', eval_tile_for_iter hw iv l s k rem body s2 s2' /\
                   tile_state_agree_except skip_v s1' s2' /\
                   tes_env s2' skip_v = tes_env s2 skip_v)).
  - (* EvalAllocTileFalse *)
    intros st tid nm p f dt _ s2 [H1 [H2 [H3 [H4 [H5 [H6 H7]]]]]].
    exists (sbuf_alloc_state s2 nm dt false). split; [constructor|].
    repeat split; cbn; auto.
    intro nm'. unfold sbuf_dt_set. destruct (String.eqb nm' nm); auto.
  - (* EvalAllocTileTrue *)
    intros st tid nm p f dt _ s2 [H1 [H2 [H3 [H4 [H5 [H6 H7]]]]]].
    exists (sbuf_alloc_state s2 nm dt true). split; [constructor|].
    repeat split; cbn; auto.
    + intros nm' r c. unfold grid_map_set. destruct (String.eqb nm' nm); auto.
    + intro nm'. unfold sbuf_dt_set. destruct (String.eqb nm' nm); auto.
  - (* EvalZeroTile *)
    intros st tid nm _ s2 [H1 [H2 [H3 [H4 [H5 [H6 H7]]]]]].
    exists (sbuf_set s2 nm tile_grid_zero). split; [constructor|].
    repeat split; cbn; auto.
    intros nm' r c. unfold grid_map_set. destruct (String.eqb nm' nm); auto.
  - (* EvalFreeTile *)
    intros st tid _ s2 Hag.
    exists s2. split; [constructor | split; [exact Hag | reflexivity]].
  - (* EvalAllocAccum *)
    intros st bank nm p f _ s2 Hag.
    exists s2. split; [constructor | split; [exact Hag | reflexivity]].
  - (* EvalLet *)
    intros st iv expr z He Hno s2 Hag.
    cbn in Hno. apply Bool.orb_false_iff in Hno as [Hiv He_no].
    apply String.eqb_neq in Hiv.
    destruct Hag as [Henv [Hpid [Hhbm [Hsbuf [Hpsum [Hdt Hstr]]]]]].
    assert (He2 : eval_tix (tes_env s2) (tes_pid s2) expr = Some z).
    { rewrite <- (eval_tix_agree_except skip_v _ _ _ _ expr He_no Henv Hpid). exact He. }
    exists (state_env_set s2 iv z). split; [constructor; exact He2|].
    split; [apply state_env_set_agree_except; [exact Hiv | repeat split; assumption]|].
    cbn. unfold env_set. destruct (String.eqb_spec skip_v iv); [congruence | reflexivity].
  - (* EvalFor *)
    intros st iv lo hi step kind body l h s st' Hlo Hhi Hstep Hs Hiter IH Hno s2 Hag.
    cbn in Hno. repeat rewrite Bool.orb_false_iff in Hno.
    destruct Hno as [[[[Hiv Hlo_no] Hhi_no] Hstep_no] Hbody_no].
    apply String.eqb_neq in Hiv.
    assert (Hbody_no' : tile_stmts_mentions_var skip_v body = false).
    { clear -Hbody_no. unfold tile_stmts_mentions_var.
      induction body as [|a r IHb]; cbn in *; [reflexivity|].
      apply Bool.orb_false_iff in Hbody_no as [H1 H2].
      rewrite H1, (IHb H2). reflexivity. }
    destruct Hag as [Henv [Hpid [Hhbm [Hsbuf [Hpsum [Hdt Hstr]]]]]].
    assert (Hlo2 : eval_tix (tes_env s2) (tes_pid s2) lo = Some l)
      by (rewrite <- (eval_tix_agree_except skip_v _ _ _ _ lo Hlo_no Henv Hpid); exact Hlo).
    assert (Hhi2 : eval_tix (tes_env s2) (tes_pid s2) hi = Some h)
      by (rewrite <- (eval_tix_agree_except skip_v _ _ _ _ hi Hhi_no Henv Hpid); exact Hhi).
    assert (Hstep2 : eval_tix (tes_env s2) (tes_pid s2) step = Some s)
      by (rewrite <- (eval_tix_agree_except skip_v _ _ _ _ step Hstep_no Henv Hpid); exact Hstep).
    destruct (IH Hiv Hbody_no' s2 (conj Henv (conj Hpid (conj Hhbm (conj Hsbuf (conj Hpsum (conj Hdt Hstr)))))))
      as [s2' [Hiter2 [Hag' Hkeep]]].
    exists s2'. split; [econstructor; eassumption | split; assumption].
  - (* EvalIfTrue *)
    intros st cond tb eb st' Hc Htb IH Hno s2 Hag.
    cbn in Hno. repeat rewrite Bool.orb_false_iff in Hno.
    destruct Hno as [[Hc_no Htb_no] _].
    assert (Htb_no' : tile_stmts_mentions_var skip_v tb = false).
    { clear -Htb_no. unfold tile_stmts_mentions_var.
      induction tb as [|a r IHb]; cbn in *; [reflexivity|].
      apply Bool.orb_false_iff in Htb_no as [H1 H2]. rewrite H1, (IHb H2). reflexivity. }
    destruct Hag as [Henv [Hpid [Hhbm [Hsbuf [Hpsum [Hdt Hstr]]]]]].
    assert (Hc2 : eval_tcond (tes_env s2) (tes_pid s2) cond = Some true)
      by (rewrite <- (eval_tcond_agree_except skip_v _ _ _ _ cond Hc_no Henv Hpid); exact Hc).
    destruct (IH Htb_no' s2 (conj Henv (conj Hpid (conj Hhbm (conj Hsbuf (conj Hpsum (conj Hdt Hstr)))))))
      as [s2' [Htb2 [Hag' Hkeep]]].
    exists s2'. split; [apply EvalIfTrue; assumption | split; assumption].
  - (* EvalIfFalse *)
    intros st cond tb eb st' Hc Heb IH Hno s2 Hag.
    cbn in Hno. repeat rewrite Bool.orb_false_iff in Hno.
    destruct Hno as [[Hc_no _] Heb_no].
    assert (Heb_no' : tile_stmts_mentions_var skip_v eb = false).
    { clear -Heb_no. unfold tile_stmts_mentions_var.
      induction eb as [|a r IHb]; cbn in *; [reflexivity|].
      apply Bool.orb_false_iff in Heb_no as [H1 H2]. rewrite H1, (IHb H2). reflexivity. }
    destruct Hag as [Henv [Hpid [Hhbm [Hsbuf [Hpsum [Hdt Hstr]]]]]].
    assert (Hc2 : eval_tcond (tes_env s2) (tes_pid s2) cond = Some false)
      by (rewrite <- (eval_tcond_agree_except skip_v _ _ _ _ cond Hc_no Henv Hpid); exact Hc).
    destruct (IH Heb_no' s2 (conj Henv (conj Hpid (conj Hhbm (conj Hsbuf (conj Hpsum (conj Hdt Hstr)))))))
      as [s2' [Heb2 [Hag' Hkeep]]].
    exists s2'. split; [apply EvalIfFalse; assumption | split; assumption].
  - (* EvalHbmLoadNoPad *)
    intros st dst src p f g_src st' Hr Hw Hno s2 Hag.
    cbn in Hno. apply Bool.orb_false_iff in Hno as [Hdst Hsrc].
    destruct (eval_ref_read_agree_except skip_v st s2 src g_src Hsrc Hag Hr) as [g2 [Hr2 Hg]].
    destruct (eval_ref_write_agree_except skip_v st s2 dst (Some (p, Nat.max 1%nat f)) g_src g2 st' Hdst Hag Hg Hw)
      as [s2' [Hw2 [Hag' Hkeep]]].
    exists s2'. split; [eapply EvalHbmLoadNoPad; eassumption | split; assumption].
  - (* EvalHbmLoadZeroPad *)
    intros st dst src p f g_src st' Hr Hw Hno s2 Hag.
    cbn in Hno. apply Bool.orb_false_iff in Hno as [Hdst Hsrc].
    destruct (eval_ref_read_agree_except skip_v st s2 src g_src Hsrc Hag Hr) as [g2 [Hr2 Hg]].
    assert (Hpad : forall i j,
      (if (i <? p)%nat && (j <? Nat.max 1%nat f)%nat then g_src i j else 0%Z) =
      (if (i <? p)%nat && (j <? Nat.max 1%nat f)%nat then g2 i j else 0%Z))
      by (intros i j; destruct ((i <? p)%nat && (j <? Nat.max 1%nat f)%nat); auto).
    destruct (eval_ref_write_agree_except skip_v st s2 dst None _ _ st' Hdst Hag Hpad Hw)
      as [s2' [Hw2 [Hag' Hkeep]]].
    exists s2'. split; [eapply EvalHbmLoadZeroPad; eassumption | split; assumption].
  - (* EvalHbmStore *)
    intros st dst src p f g_src st' Hr Hw Hno s2 Hag.
    cbn in Hno. apply Bool.orb_false_iff in Hno as [Hdst Hsrc].
    destruct (eval_ref_read_agree_except skip_v st s2 src g_src Hsrc Hag Hr) as [g2 [Hr2 Hg]].
    destruct (eval_ref_write_agree_except skip_v st s2 dst (Some (p, Nat.max 1%nat f)) g_src g2 st' Hdst Hag Hg Hw)
      as [s2' [Hw2 [Hag' Hkeep]]].
    exists s2'. split; [eapply EvalHbmStore; eassumption | split; assumption].
  - (* EvalContraction *)
    intros st bank acc_ref lhs rhs m k n in_dt am dr is_acc g_lhs g_rhs g_acc g_out st'
           Ham Hl Hr Ha Hmm Hw Hno s2 Hag.
    cbn in Hno. repeat rewrite Bool.orb_false_iff in Hno.
    destruct Hno as [[[Hacc_no Hlhs_no] Hrhs_no] Ham_no].
    assert (Ham2 : eval_acc_mode (tes_env s2) am = Some is_acc).
    { destruct am; cbn in *; try exact Ham.
      apply String.eqb_neq in Ham_no.
      destruct Hag as [Henv _]. rewrite <- (Henv iv Ham_no). exact Ham. }
    destruct (eval_ref_read_agree_except skip_v st s2 lhs g_lhs Hlhs_no Hag Hl) as [gl2 [Hl2 Hgl]].
    destruct (eval_ref_read_agree_except skip_v st s2 rhs g_rhs Hrhs_no Hag Hr) as [gr2 [Hr2 Hgr]].
    destruct (eval_ref_read_agree_except skip_v st s2 acc_ref g_acc Hacc_no Hag Ha) as [ga2 [Ha2 Hga]].
    destruct (Hext_mm in_dt dr m k n g_lhs gl2 g_rhs gr2 g_acc ga2 is_acc g_out Hgl Hgr Hga Hmm)
      as [go2 [Hmm2 Hgo]].
    destruct (eval_ref_write_agree_except skip_v st s2 acc_ref (Some (m, n)) g_out go2 st' Hacc_no Hag Hgo Hw)
      as [s2' [Hw2 [Hag' Hkeep]]].
    exists s2'. split; [eapply EvalContraction; eassumption | split; assumption].
  - (* EvalAccumDrainNoScale *)
    intros st dst bank acc_name m n use_se g_out st' Hpw Hw Hno s2 Hag.
    cbn in Hno. rewrite Bool.orb_false_r in Hno.
    assert (Hpw2 : grid_pointwise_ok (Some (m, n))
              (fun r c => drain_cast_val hw (tes_sbuf_dt s2 (tile_ref_name dst))
                            (tes_psum s2 acc_name r c)) g_out).
    { intros r c Hr Hc. destruct Hag as [_ [_ [_ [_ [Hps [Hdt _]]]]]].
      rewrite <- (Hps acc_name r c), <- (Hdt (tile_ref_name dst)). exact (Hpw r c Hr Hc). }
    destruct (eval_ref_write_agree_except skip_v st s2 dst (Some (m, n)) g_out g_out st' Hno Hag (fun _ _ => eq_refl) Hw)
      as [s2' [Hw2 [Hag' Hkeep]]].
    exists s2'. split; [eapply EvalAccumDrainNoScale; eassumption | split; assumption].
  - (* EvalAccumDrainScaled *)
    intros st dst bank acc_name m n sc use_se s_val g_out st' Hsc Hpw Hw Hno s2 Hag.
    cbn in Hno. apply Bool.orb_false_iff in Hno as [Hdst Hsc_no].
    assert (Hsc2 : eval_tile_scalar hw s2 sc = Some s_val)
      by (rewrite <- (eval_tile_scalar_agree_except hw skip_v st s2 sc Hsc_no Hag); exact Hsc).
    assert (Hpw2 : grid_pointwise_ok (Some (m, n))
              (fun r c =>
                 match thw_bin_op hw TileBinMul (tes_psum s2 acc_name r c) s_val with
                 | Some scaled => drain_cast_val hw (tes_sbuf_dt s2 (tile_ref_name dst)) scaled
                 | None => None
                 end) g_out).
    { intros r c Hr Hc. destruct Hag as [_ [_ [_ [_ [Hps [Hdt _]]]]]].
      rewrite <- (Hps acc_name r c), <- (Hdt (tile_ref_name dst)). exact (Hpw r c Hr Hc). }
    destruct (eval_ref_write_agree_except skip_v st s2 dst (Some (m, n)) g_out g_out st' Hdst Hag (fun _ _ => eq_refl) Hw)
      as [s2' [Hw2 [Hag' Hkeep]]].
    exists s2'. split; [eapply EvalAccumDrainScaled; eassumption | split; assumption].
  - (* EvalTranspose *)
    intros st tb tn dst src rows cols dt be g_src g_out st' Hr Htr Hw Hno s2 Hag.
    cbn in Hno. apply Bool.orb_false_iff in Hno as [Hdst Hsrc].
    destruct (eval_ref_read_agree_except skip_v st s2 src g_src Hsrc Hag Hr) as [g2 [Hr2 Hg]].
    destruct (Hext_tr be dt rows cols g_src g2 g_out Hg Htr) as [go2 [Htr2 Hgo]].
    destruct (eval_ref_write_agree_except skip_v st s2 dst (Some (cols, rows)) g_out go2 st' Hdst Hag Hgo Hw)
      as [s2' [Hw2 [Hag' Hkeep]]].
    exists s2'. split; [eapply EvalTranspose; eassumption | split; assumption].
  - (* EvalRowReduceAxis1 *)
    intros st dst src rop p f g_src g_out st' Hr Hpw Hw Hno s2 Hag.
    cbn in Hno. apply Bool.orb_false_iff in Hno as [Hdst Hsrc].
    destruct (eval_ref_read_agree_except skip_v st s2 src g_src Hsrc Hag Hr) as [g2 [Hr2 Hg]].
    assert (Hpw2 : grid_pointwise_ok (Some (p, 1%nat))
              (fun r _ => eval_reduce_list (thw_red_step hw rop) (map (fun j => g2 r j) (seq 0 f))) g_out).
    { intros r c Hpr Hfc.
      replace (map (fun j => g2 r j) (seq 0 f)) with (map (fun j => g_src r j) (seq 0 f))
        by (apply map_ext; intro j; apply Hg).
      exact (Hpw r c Hpr Hfc). }
    destruct (eval_ref_write_agree_except skip_v st s2 dst (Some (p, 1%nat)) g_out g_out st' Hdst Hag (fun _ _ => eq_refl) Hw)
      as [s2' [Hw2 [Hag' Hkeep]]].
    exists s2'. split; [eapply EvalRowReduceAxis1; eassumption | split; assumption].
  - (* EvalRowReduceAxis0 *)
    intros st dst src rop p f g_src g_out st' Hr Hpw Hw Hno s2 Hag.
    cbn in Hno. apply Bool.orb_false_iff in Hno as [Hdst Hsrc].
    destruct (eval_ref_read_agree_except skip_v st s2 src g_src Hsrc Hag Hr) as [g2 [Hr2 Hg]].
    assert (Hpw2 : grid_pointwise_ok (Some (1%nat, f))
              (fun _ c => eval_reduce_list (thw_red_step hw rop) (map (fun i => g2 i c) (seq 0 p))) g_out).
    { intros r c Hpr Hfc.
      replace (map (fun i => g2 i c) (seq 0 p)) with (map (fun i => g_src i c) (seq 0 p))
        by (apply map_ext; intro i; apply Hg).
      exact (Hpw r c Hpr Hfc). }
    destruct (eval_ref_write_agree_except skip_v st s2 dst (Some (1%nat, f)) g_out g_out st' Hdst Hag (fun _ _ => eq_refl) Hw)
      as [s2' [Hw2 [Hag' Hkeep]]].
    exists s2'. split; [eapply EvalRowReduceAxis0; eassumption | split; assumption].
  - (* EvalBroadcastRow *)
    intros st dst src p f dt g_src st' Hr Hw Hno s2 Hag.
    cbn in Hno. apply Bool.orb_false_iff in Hno as [Hdst Hsrc].
    destruct (eval_ref_read_agree_except skip_v st s2 src g_src Hsrc Hag Hr) as [g2 [Hr2 Hg]].
    destruct (eval_ref_write_agree_except skip_v st s2 dst (Some (p, f)) _ _ st' Hdst Hag
                (fun i j => Hext_bc p f g_src g2 i j Hg) Hw)
      as [s2' [Hw2 [Hag' Hkeep]]].
    exists s2'. split; [eapply EvalBroadcastRow; eassumption | split; assumption].
  - (* EvalElemBinary *)
    intros st dst lhs rhs bop dims g_l g_r g_out st' Hl Hr Hpw Hw Hno s2 Hag.
    cbn in Hno. repeat rewrite Bool.orb_false_iff in Hno.
    destruct Hno as [[Hdst Hlhs] Hrhs].
    destruct (eval_ref_read_agree_except skip_v st s2 lhs g_l Hlhs Hag Hl) as [gl2 [Hl2 Hgl]].
    destruct (eval_ref_read_agree_except skip_v st s2 rhs g_r Hrhs Hag Hr) as [gr2 [Hr2 Hgr]].
    assert (Hpw2 : grid_pointwise_ok dims (fun r c => thw_bin_op hw bop (gl2 r c) (gr2 r c)) g_out).
    { destruct dims as [[p f]|]; cbn in Hpw |- *; intros r c; rewrite <- Hgl, <- Hgr; apply Hpw. }
    destruct (eval_ref_write_agree_except skip_v st s2 dst dims g_out g_out st' Hdst Hag (fun _ _ => eq_refl) Hw)
      as [s2' [Hw2 [Hag' Hkeep]]].
    exists s2'. split; [eapply EvalElemBinary; eassumption | split; assumption].
  - (* EvalElemScalar1 *)
    intros st dst src op0 c0 use_se dims g_src s0 g_out st' Hr Hs0 Hpw Hw Hno s2 Hag.
    cbn in Hno. rewrite Bool.orb_false_r in Hno. repeat rewrite Bool.orb_false_iff in Hno.
    destruct Hno as [[Hdst Hsrc] Hc0].
    destruct (eval_ref_read_agree_except skip_v st s2 src g_src Hsrc Hag Hr) as [g2 [Hr2 Hg]].
    destruct (eval_tile_scalar_row_agree_except hw skip_v st s2 c0 s0 Hc0 Hag Hs0) as [s0' [Hs0' Hfs0]].
    assert (Hpw2 : grid_pointwise_ok dims (fun r c => thw_bin_op hw op0 (g2 r c) (s0' r)) g_out).
    { destruct dims as [[p f]|]; cbn in Hpw |- *; intros r c; rewrite <- Hg, <- Hfs0; apply Hpw. }
    destruct (eval_ref_write_agree_except skip_v st s2 dst dims g_out g_out st' Hdst Hag (fun _ _ => eq_refl) Hw)
      as [s2' [Hw2 [Hag' Hkeep]]].
    exists s2'. split; [eapply EvalElemScalar1; eassumption | split; assumption].
  - (* EvalElemScalar2 *)
    intros st dst src op0 c0 op1 c1 use_se dims g_src s0 s1 g_out st' Hr Hs0 Hs1 Hpw Hw Hno s2 Hag.
    cbn in Hno. repeat rewrite Bool.orb_false_iff in Hno.
    destruct Hno as [[[Hdst Hsrc] Hc0] Hc1].
    destruct (eval_ref_read_agree_except skip_v st s2 src g_src Hsrc Hag Hr) as [g2 [Hr2 Hg]].
    destruct (eval_tile_scalar_row_agree_except hw skip_v st s2 c0 s0 Hc0 Hag Hs0) as [s0' [Hs0' Hfs0]].
    destruct (eval_tile_scalar_row_agree_except hw skip_v st s2 c1 s1 Hc1 Hag Hs1) as [s1' [Hs1' Hfs1]].
    assert (Hpw2 : grid_pointwise_ok dims
              (fun r c => match thw_bin_op hw op0 (g2 r c) (s0' r) with
                          | Some mid => thw_bin_op hw op1 mid (s1' r) | None => None end) g_out).
    { destruct dims as [[p f]|]; cbn in Hpw |- *; intros r c;
        rewrite <- Hg, <- Hfs0, <- Hfs1; apply Hpw. }
    destruct (eval_ref_write_agree_except skip_v st s2 dst dims g_out g_out st' Hdst Hag (fun _ _ => eq_refl) Hw)
      as [s2' [Hw2 [Hag' Hkeep]]].
    exists s2'. split; [eapply EvalElemScalar2; eassumption | split; assumption].
  - (* EvalFillScalar *)
    intros st dst c0 dims v st' Hc Hw Hno s2 Hag.
    cbn in Hno. apply Bool.orb_false_iff in Hno as [Hdst Hc0].
    assert (Hc2 : eval_tile_scalar hw s2 c0 = Some v)
      by (rewrite <- (eval_tile_scalar_agree_except hw skip_v st s2 c0 Hc0 Hag); exact Hc).
    destruct (eval_ref_write_agree_except skip_v st s2 dst dims _ _ st' Hdst Hag (fun _ _ => eq_refl) Hw)
      as [s2' [Hw2 [Hag' Hkeep]]].
    exists s2'. split; [eapply EvalFillScalar; eassumption | split; assumption].
  - (* EvalElemLut *)
    intros st dst src lop sc_opt dom_opt ve dims g_src sc_fn g_out st' Hr Hsc Hpw Hw Hno s2 Hag.
    cbn in Hno. repeat rewrite Bool.orb_false_iff in Hno.
    destruct Hno as [[[Hdst Hsrc] Hsc_no] _].
    destruct (eval_ref_read_agree_except skip_v st s2 src g_src Hsrc Hag Hr) as [g2 [Hr2 Hg]].
    assert (Hsc2 : exists sc_fn2, eval_tile_scalar_row_opt hw s2 sc_opt = Some sc_fn2 /\
                                  forall r, sc_fn r = sc_fn2 r).
    { destruct sc_opt as [sc|]; cbn in *.
      - destruct (eval_tile_scalar_row hw st sc) as [f1|] eqn:Ef1; [|discriminate].
        injection Hsc as <-.
        destruct (eval_tile_scalar_row_agree_except hw skip_v st s2 sc f1 Hsc_no Hag Ef1)
          as [f2 [Ef2 Hfeq]].
        rewrite Ef2. eexists; split; [reflexivity | intro r; rewrite Hfeq; reflexivity].
      - injection Hsc as <-. eexists; split; [reflexivity | intro; reflexivity]. }
    destruct Hsc2 as [sc_fn2 [Hsc2 Hfeq]].
    assert (Hpw2 : grid_pointwise_ok dims (fun r c => thw_lut_op hw lop (sc_fn2 r) (g2 r c)) g_out).
    { destruct dims as [[p f]|]; cbn in Hpw |- *; intros r c; rewrite <- Hg, <- Hfeq; apply Hpw. }
    destruct (eval_ref_write_agree_except skip_v st s2 dst dims g_out g_out st' Hdst Hag (fun _ _ => eq_refl) Hw)
      as [s2' [Hw2 [Hag' Hkeep]]].
    exists s2'. split; [eapply EvalElemLut; eassumption | split; assumption].
  - (* EvalElemUnaryExact *)
    intros st dst src uop use_se dims g_src g_out st' Hr Hpw Hw Hno s2 Hag.
    cbn in Hno. apply Bool.orb_false_iff in Hno as [Hdst Hsrc].
    destruct (eval_ref_read_agree_except skip_v st s2 src g_src Hsrc Hag Hr) as [g2 [Hr2 Hg]].
    assert (Hpw2 : grid_pointwise_ok dims (fun r c => thw_uop hw uop (g2 r c)) g_out).
    { destruct dims as [[p f]|]; cbn in Hpw |- *; intros r c; rewrite <- Hg; apply Hpw. }
    destruct (eval_ref_write_agree_except skip_v st s2 dst dims g_out g_out st' Hdst Hag (fun _ _ => eq_refl) Hw)
      as [s2' [Hw2 [Hag' Hkeep]]].
    exists s2'. split; [eapply EvalElemUnaryExact; eassumption | split; assumption].
  - (* EvalActReduce *)
    intros st dst src act bias_opt rop red_dst p f g_src g_bias_opt g_act g_red st1 st'
           Hr Hbias Hpw1 Hw1 Hpw2 Hw2 Hno s2 Hag.
    cbn in Hno. repeat rewrite Bool.orb_false_iff in Hno.
    destruct Hno as [[[Hdst Hsrc] Hred] Hbias_no].
    destruct (eval_ref_read_agree_except skip_v st s2 src g_src Hsrc Hag Hr) as [g2 [Hr2 Hg]].
    assert (Hb2 : exists gb2_opt,
      (match bias_opt, gb2_opt with
       | None, None => True
       | Some b, Some gb => eval_ref_read s2 b = Some gb
       | _, _ => False
       end) /\
      forall r c, option_map (fun b => b r c) g_bias_opt = option_map (fun b => b r c) gb2_opt).
    { destruct bias_opt as [b|], g_bias_opt as [gb|]; try contradiction.
      - destruct (eval_ref_read_agree_except skip_v st s2 b gb Hbias_no Hag Hbias) as [gb2 [Hrb Hgb]].
        exists (Some gb2). split; [exact Hrb | intros r c; cbn; f_equal; apply Hgb].
      - exists None. split; [exact I | intros; reflexivity]. }
    destruct Hb2 as [gb2_opt [Hbias2 Hgb_eq]].
    assert (Hpw1' : grid_pointwise_ok (Some (p, f))
      (fun r c => thw_act_op hw act None (option_map (fun b => b r c) gb2_opt) (g2 r c)) g_act).
    { intros r c Hpr Hfc. rewrite <- Hgb_eq, <- Hg. exact (Hpw1 r c Hpr Hfc). }
    destruct (eval_ref_write_agree_except skip_v st s2 dst (Some (p, f)) g_act g_act st1 Hdst Hag (fun _ _ => eq_refl) Hw1)
      as [s2_1 [Hw1' [Hag1 Hkeep1]]].
    destruct (eval_ref_write_agree_except skip_v st1 s2_1 red_dst (Some (p, 1%nat)) g_red g_red st' Hred Hag1 (fun _ _ => eq_refl) Hw2)
      as [s2' [Hw2' [Hag2 Hkeep2]]].
    exists s2'. split; [eapply EvalActReduce; eassumption | split; [exact Hag2 | congruence]].
  - (* EvalCausalMask *)
    intros st dst src w off_e fv_sc g_src off fv g_out st' Hr Hoff Hfv Hcm Hw Hno s2 Hag.
    cbn in Hno. repeat rewrite Bool.orb_false_iff in Hno.
    destruct Hno as [[[Hdst Hsrc] Hoff_no] Hfv_no].
    destruct (eval_ref_read_agree_except skip_v st s2 src g_src Hsrc Hag Hr) as [g2 [Hr2 Hg]].
    assert (Hoff2 : eval_tix (tes_env s2) (tes_pid s2) off_e = Some off)
      by (destruct Hag as [He [Hp _]]; rewrite <- (eval_tix_agree_except skip_v _ _ _ _ off_e Hoff_no He Hp); exact Hoff).
    assert (Hfv2 : eval_tile_scalar hw s2 fv_sc = Some fv)
      by (rewrite <- (eval_tile_scalar_agree_except hw skip_v st s2 fv_sc Hfv_no Hag); exact Hfv).
    destruct (Hext_cm w off fv g_src g2 g_out Hg Hcm) as [go2 [Hcm2 Hgo]].
    destruct (eval_ref_write_agree_except skip_v st s2 dst None g_out go2 st' Hdst Hag Hgo Hw)
      as [s2' [Hw2 [Hag' Hkeep]]].
    exists s2'. split; [eapply EvalCausalMask; eassumption | split; assumption].
  - (* EvalAffineScan *)
    intros st dst a_ref b_ref init_ref op0 op1 p f g_a g_b g_i g_out st' Ha Hb Hi Has Hw Hno s2 Hag.
    cbn in Hno. repeat rewrite Bool.orb_false_iff in Hno.
    destruct Hno as [[[Hdst Ha_no] Hb_no] Hi_no].
    destruct (eval_ref_read_agree_except skip_v st s2 a_ref g_a Ha_no Hag Ha) as [ga2 [Ha2 Hga]].
    destruct (eval_ref_read_agree_except skip_v st s2 b_ref g_b Hb_no Hag Hb) as [gb2 [Hb2 Hgb]].
    destruct (eval_ref_read_agree_except skip_v st s2 init_ref g_i Hi_no Hag Hi) as [gi2 [Hi2 Hgi]].
    destruct (Hext_as op0 op1 p f g_a ga2 g_b gb2 g_i gi2 g_out Hga Hgb Hgi Has) as [go2 [Has2 Hgo]].
    destruct (eval_ref_write_agree_except skip_v st s2 dst (Some (p, f)) g_out go2 st' Hdst Hag Hgo Hw)
      as [s2' [Hw2 [Hag' Hkeep]]].
    exists s2'. split; [eapply EvalAffineScan; eassumption | split; assumption].
  - (* EvalCoreBarrier *)
    intros st tid_opt _ s2 Hag.
    exists s2. split; [constructor | split; [exact Hag | reflexivity]].
  - (* EvalStmtsNil *)
    intros st _ s2 Hag. exists s2. split; [constructor | split; [exact Hag | reflexivity]].
  - (* EvalStmtsCons *)
    intros st s rest st1 st2 Hs IHs Hrest IHr Hno s2 Hag.
    cbn in Hno. apply Bool.orb_false_iff in Hno as [Hs_no Hr_no].
    destruct (IHs Hs_no s2 Hag) as [s2_1 [Hs2 [Hag1 Hkeep1]]].
    destruct (IHr Hr_no s2_1 Hag1) as [s2_2 [Hr2 [Hag2 Hkeep2]]].
    exists s2_2. split; [econstructor; eassumption | split; [exact Hag2 | congruence]].
  - (* EvalForDone *)
    intros iv l s k body st _ _ s2 Hag.
    exists s2. split; [constructor | split; [exact Hag | reflexivity]].
  - (* EvalForStep *)
    intros iv l s k rem body st st1 st2 Hbody IHb Hrest IHr Hiv Hno s2 Hag.
    destruct (IHb Hno (state_env_set s2 iv (l + Z.of_nat k * s)%Z)
                (state_env_set_agree_except skip_v st s2 iv _ Hiv Hag))
      as [s2_1 [Hb2 [Hag1 Hkeep1]]].
    destruct (IHr Hiv Hno s2_1 Hag1) as [s2_2 [Hr2 [Hag2 Hkeep2]]].
    exists s2_2. split; [econstructor; eassumption|].
    split; [exact Hag2|].
    rewrite Hkeep2, Hkeep1. cbn. unfold env_set.
    destruct (String.eqb_spec skip_v iv); [congruence | reflexivity].
Qed.

(** Syntactic check whether [st] writes (binds) index variable [v] via [TsLet] or [TsFor]. *)
Fixpoint tile_stmt_binds_var (v : string) (st : tile_stmt) {struct st} : bool :=
  let fix any (xs : list tile_stmt) {struct xs} : bool :=
    match xs with
    | [] => false
    | s :: rest => tile_stmt_binds_var v s || any rest
    end in
  match st with
  | TsLet iv _ => String.eqb iv v
  | TsFor iv _ _ _ _ body => String.eqb iv v || any body
  | TsIf _ tb eb => any tb || any eb
  | _ => false
  end.

Definition tile_stmts_binds_var (v : string) (stmts : list tile_stmt) : bool :=
  existsb (tile_stmt_binds_var v) stmts.

Local Lemma eval_ref_write_preserves_env_pid : forall st r dims g st',
  eval_ref_write st r dims g = Some st' ->
  tes_env st' = tes_env st /\ tes_pid st' = tes_pid st.
Proof.
  intros st r dims g st' Hw.
  unfold eval_ref_write in Hw.
  destruct (eval_slices_all (tes_env st) (tes_pid st) (tr_slices r)) as [axs|]; [|discriminate].
  destruct (slices_2d_window_strided (ref_row_stride st (tr_id r)) 0%nat axs) as [[[? ?] ?] ?].
  destruct (tr_id r); try discriminate; injection Hw as <-; split; reflexivity.
Qed.

Local Lemma eval_tile_mut_preserves_unbound_var : forall hw v,
  (forall s1 st s1', eval_tile_stmt hw s1 st s1' ->
     tile_stmt_binds_var v st = false -> tes_env s1' v = tes_env s1 v) /\
  (forall s1 ss s1', eval_tile_stmts hw s1 ss s1' ->
     tile_stmts_binds_var v ss = false -> tes_env s1' v = tes_env s1 v) /\
  (forall iv l s k rem body s1 s1', eval_tile_for_iter hw iv l s k rem body s1 s1' ->
     iv <> v -> tile_stmts_binds_var v body = false -> tes_env s1' v = tes_env s1 v).
Proof.
  intros hw v.
  assert (Hfix : forall l,
    (fix any (xs : list tile_stmt) : bool :=
       match xs with [] => false | s :: r => tile_stmt_binds_var v s || any r end) l =
    tile_stmts_binds_var v l).
  { induction l as [|a r IH]; cbn; [reflexivity | rewrite IH; reflexivity]. }
  apply (eval_tile_mut_ind hw
    (fun s1 st s1' _ => tile_stmt_binds_var v st = false -> tes_env s1' v = tes_env s1 v)
    (fun s1 ss s1' _ => tile_stmts_binds_var v ss = false -> tes_env s1' v = tes_env s1 v)
    (fun iv l s k rem body s1 s1' _ =>
       iv <> v -> tile_stmts_binds_var v body = false -> tes_env s1' v = tes_env s1 v));
    intros; cbn in *; try reflexivity;
    try (repeat match goal with
         | Hw : eval_ref_write _ _ _ _ = Some _ |- _ =>
             destruct (eval_ref_write_preserves_env_pid _ _ _ _ _ Hw) as [Henv_eq _];
             rewrite Henv_eq; clear Hw Henv_eq
         end; reflexivity).
  - (* EvalLet *)
    match goal with
    | Heq : String.eqb ?iv v = false |- _ =>
        apply String.eqb_neq in Heq; unfold env_set;
        destruct (String.eqb_spec v iv); [congruence | reflexivity]
    end.
  - (* EvalFor *)
    rewrite Hfix in *.
    match goal with
    | Hno : (_ || _)%bool = false,
      IH : _ -> _ -> tes_env _ v = tes_env _ v |- _ =>
        apply Bool.orb_false_iff in Hno as [Hiv Hb];
        apply String.eqb_neq in Hiv; exact (IH Hiv Hb)
    end.
  - (* EvalIfTrue *)
    rewrite !Hfix in *.
    match goal with
    | Hno : (_ || _)%bool = false,
      IH : _ -> tes_env _ v = tes_env _ v |- _ =>
        apply Bool.orb_false_iff in Hno as [Htb _]; exact (IH Htb)
    end.
  - (* EvalIfFalse *)
    rewrite !Hfix in *.
    match goal with
    | Hno : (_ || _)%bool = false,
      IH : _ -> tes_env _ v = tes_env _ v |- _ =>
        apply Bool.orb_false_iff in Hno as [_ Heb]; exact (IH Heb)
    end.
  - (* EvalStmtsCons *)
    match goal with
    | Hno : (_ || _)%bool = false,
      IH1 : tile_stmt_binds_var v _ = false -> tes_env ?st1 v = tes_env ?st0 v,
      IH2 : tile_stmts_binds_var v _ = false -> tes_env ?st2 v = tes_env ?st1 v |- _ =>
        apply Bool.orb_false_iff in Hno as [H1 H2];
        rewrite (IH2 H2), (IH1 H1); reflexivity
    end.
  - (* EvalForStep *)
    match goal with
    | Hiv : ?iv <> v, Hno : tile_stmts_binds_var v _ = false,
      IH1 : tile_stmts_binds_var v _ = false -> tes_env ?st1 v = _,
      IH2 : ?iv <> v -> tile_stmts_binds_var v _ = false -> tes_env ?st2 v = tes_env ?st1 v |- _ =>
        rewrite (IH2 Hiv Hno), (IH1 Hno); unfold env_set;
        destruct (String.eqb_spec v iv); [congruence | reflexivity]
    end.
Qed.

Local Lemma eval_tile_stmts_preserves_pid : forall hw s1 ss s2,
  eval_tile_stmts hw s1 ss s2 ->
  forall ax, tes_pid s2 ax = tes_pid s1 ax.
Proof.
  intros hw s1 ss s2 Hev.
  assert (Hall :
    (forall a st b, eval_tile_stmt hw a st b -> forall ax, tes_pid b ax = tes_pid a ax) /\
    (forall a l b, eval_tile_stmts hw a l b -> forall ax, tes_pid b ax = tes_pid a ax) /\
    (forall iv l s k rem body a b, eval_tile_for_iter hw iv l s k rem body a b ->
       forall ax, tes_pid b ax = tes_pid a ax)).
  { apply eval_tile_mut_ind; intros; try reflexivity;
      try (repeat match goal with
           | Hw : eval_ref_write _ _ _ _ = Some _ |- _ =>
               destruct (eval_ref_write_preserves_env_pid _ _ _ _ _ Hw) as [_ Hpid_eq];
               rewrite Hpid_eq; clear Hw Hpid_eq
           end; reflexivity);
      repeat match goal with
      | IH : forall ax, tes_pid ?b ax = tes_pid ?a ax |- context [tes_pid ?b _] =>
          rewrite IH; clear IH
      end; reflexivity. }
  exact (proj1 (proj2 Hall) s1 ss s2 Hev).
Qed.

Theorem tile_for_trip_count_norm : forall l h s : Z,
  (0 < s)%Z ->
  tile_for_trip_count 0%Z ((h - l + s - 1) / s)%Z 1%Z = tile_for_trip_count l h s.
Proof.
  intros l h s Hs.
  unfold tile_for_trip_count.
  destruct (h <=? l)%Z eqn:Hle.
  - apply Z.leb_le in Hle.
    assert (Hq : ((h - l + s - 1) / s <= 0)%Z).
    { assert (Hlt : ((h - l + s - 1) / s < 1)%Z)
        by (apply Z.div_lt_upper_bound; lia).
      lia. }
    destruct (((h - l + s - 1) / s <=? 0)%Z) eqn:Hqle; [reflexivity|].
    apply Z.leb_gt in Hqle. lia.
  - apply Z.leb_gt in Hle.
    assert (Hq : (1 <= (h - l + s - 1) / s)%Z)
      by (apply Z.div_le_lower_bound; lia).
    destruct (((h - l + s - 1) / s <=? 0)%Z) eqn:Hqle.
    + apply Z.leb_le in Hqle. lia.
    + f_equal. rewrite Z.div_1_r. lia.
Qed.

(** Loop normalization soundness: lowering [TsFor iv lo hi step kind body] into a
    0-based unit-step loop [TsFor iv_i 0 trip 1 kind (TsLet iv (lo + iv_i * step) :: body)]
    (the exact pattern emitted for [NsFor iv_i trip (NsLetIndex iv ... :: body)])
    produces an execution state that agrees on all HBM/SBUF/PSUM memories, program IDs,
    and all index variables other than the fresh counter [iv_i]. *)
Theorem eval_tile_for_normalize_equiv :
  forall hw iv iv_i lo hi step kind body st st1,
    tile_hw_extensional hw ->
    iv <> iv_i ->
    tix_has_var iv_i lo = false ->
    tix_has_var iv_i hi = false ->
    tix_has_var iv_i step = false ->
    tile_stmts_mentions_var iv_i body = false ->
    (forall v, (tix_has_var v lo = true \/ tix_has_var v step = true) ->
       v <> iv /\ tile_stmts_binds_var v body = false) ->
    eval_tile_stmt hw st (TsFor iv lo hi step kind body) st1 ->
    let trip_expr :=
      TixFloorDiv (TixAdd (TixSub hi lo) (TixSub step (TixConst 1%Z))) step in
    let iv_expr := TixAdd lo (TixMul (TixVar iv_i) step) in
    exists st2,
      eval_tile_stmt hw st
        (TsFor iv_i (TixConst 0%Z) trip_expr (TixConst 1%Z) kind
           (TsLet iv iv_expr :: body)) st2 /\
      tile_state_agree_except iv_i st1 st2.
Proof.
  intros hw iv iv_i lo hi step kind body st st1
         Hext Hneq Hlo_i Hhi_i Hstep_i Hbody_i Hinv Hev trip_expr iv_expr.
  inversion Hev as [| | | | | | ? ? ? ? ? ? ? l h s ? Hlo Hhi Hstep Hs Hiter | | | | | | | | | | | | | | | | | | | | | |]; subst.
  assert (Htrip_ev : eval_tix (tes_env st) (tes_pid st) trip_expr = Some ((h - l + s - 1) / s)%Z).
  { subst trip_expr. cbn. rewrite Hhi, Hlo, Hstep.
    destruct (Z.eqb_spec s 0%Z); [lia | f_equal; f_equal; lia]. }
  assert (Hloop :
    forall rem k s_orig s_orig' s_norm,
      eval_tile_for_iter hw iv l s k rem body s_orig s_orig' ->
      tile_state_agree_except iv_i s_orig s_norm ->
      eval_tix (tes_env s_orig) (tes_pid s_orig) lo = Some l ->
      eval_tix (tes_env s_orig) (tes_pid s_orig) step = Some s ->
      exists s_norm',
        eval_tile_for_iter hw iv_i 0%Z 1%Z k rem (TsLet iv iv_expr :: body) s_norm s_norm' /\
        tile_state_agree_except iv_i s_orig' s_norm').
  { induction rem as [|rem' IH]; intros k' s0 s0_fin s_norm Hrun Hag Hlo0 Hstep0.
    - inversion Hrun; subst. exists s_norm. split; [constructor | exact Hag].
    - inversion Hrun as [| ? ? ? ? ? ? ? s0_1 ? Hbody_run Hrest]; subst.
      set (s_norm_k := state_env_set s_norm iv_i (0 + Z.of_nat k' * 1)%Z).
      assert (Hag_k : tile_state_agree_except iv_i s0 s_norm_k).
      { destruct Hag as [H1 [H2 [H3 [H4 [H5 [H6 H7]]]]]].
        repeat split; cbn; auto.
        intros v Hv. unfold env_set. destruct (String.eqb_spec v iv_i); [congruence | auto]. }
      assert (Hiv_ev : eval_tix (tes_env s_norm_k) (tes_pid s_norm_k) iv_expr =
                       Some (l + Z.of_nat k' * s)%Z).
      { subst iv_expr. cbn [eval_tix].
        destruct Hag_k as [Henv_k [Hpid_k _]].
        rewrite <- (eval_tix_agree_except iv_i _ _ _ _ lo Hlo_i Henv_k Hpid_k), Hlo0.
        rewrite <- (eval_tix_agree_except iv_i _ _ _ _ step Hstep_i Henv_k Hpid_k), Hstep0.
        unfold s_norm_k. cbn. unfold env_set. rewrite String.eqb_refl.
        f_equal. lia. }
      set (s_norm_iv := state_env_set s_norm_k iv (l + Z.of_nat k' * s)%Z).
      assert (Hlet : eval_tile_stmt hw s_norm_k (TsLet iv iv_expr) s_norm_iv)
        by (apply EvalLet; exact Hiv_ev).
      assert (Hag_iv : tile_state_agree_except iv_i
                (state_env_set s0 iv (l + Z.of_nat k' * s)%Z) s_norm_iv)
        by (apply state_env_set_agree_except; [exact Hneq | exact Hag_k]).
      destruct (proj1 (proj2 (eval_tile_mut_agree_except hw iv_i Hext))
                  _ _ _ Hbody_run Hbody_i s_norm_iv Hag_iv)
        as [s_norm_1 [Hb_norm [Hag1 _]]].
      assert (Hlo1 : eval_tix (tes_env s0_1) (tes_pid s0_1) lo = Some l).
      { rewrite (eval_tix_pid_agree _ _ (tes_pid s0) lo
                   (eval_tile_stmts_preserves_pid hw _ _ _ Hbody_run)).
        rewrite <- Hlo0. apply eval_tix_env_agree. intros v Hv.
        destruct (Hinv v (or_introl Hv)) as [Hv_ne Hv_unb].
        rewrite (proj1 (proj2 (eval_tile_mut_preserves_unbound_var hw v))
                   _ _ _ Hbody_run Hv_unb).
        cbn. unfold env_set. destruct (String.eqb_spec v iv); [congruence | reflexivity]. }
      assert (Hstep1 : eval_tix (tes_env s0_1) (tes_pid s0_1) step = Some s).
      { rewrite (eval_tix_pid_agree _ _ (tes_pid s0) step
                   (eval_tile_stmts_preserves_pid hw _ _ _ Hbody_run)).
        rewrite <- Hstep0. apply eval_tix_env_agree. intros v Hv.
        destruct (Hinv v (or_intror Hv)) as [Hv_ne Hv_unb].
        rewrite (proj1 (proj2 (eval_tile_mut_preserves_unbound_var hw v))
                   _ _ _ Hbody_run Hv_unb).
        cbn. unfold env_set. destruct (String.eqb_spec v iv); [congruence | reflexivity]. }
      destruct (IH (S k') s0_1 s0_fin s_norm_1 Hrest Hag1 Hlo1 Hstep1) as [s_norm_2 [Hrest_norm Hag2]].
      exists s_norm_2. split; [|exact Hag2].
      eapply EvalForStep; [econstructor; eassumption | exact Hrest_norm]. }
  assert (Hag0 : tile_state_agree_except iv_i st st)
    by (repeat split; intros; reflexivity).
  destruct (Hloop (tile_for_trip_count l h s) 0%nat st st1 st Hiter Hag0 Hlo Hstep)
    as [st2 [Hiter2 Hag_fin]].
  exists st2. split; [|exact Hag_fin].
  eapply EvalFor; [reflexivity | exact Htrip_ev | reflexivity | lia|].
  rewrite tile_for_trip_count_norm by exact Hs. exact Hiter2.
Qed.
