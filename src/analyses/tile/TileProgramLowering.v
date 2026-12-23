(** * Canonical Target-Capability-Parameterized Lowering to [TileProgramIR].

    Layer 1 ([Kcert.Analyses.tile], 0 TCB). Imports ONLY [Stdlib.*],
    [Kcert.Spec.*], and [Kcert.Analyses.*]. Zero axioms, zero [Admitted],
    zero [Reals] (100% [Closed under the global context]).

    Lowers verified [TileSourceBinders] single-stage and multi-stage [@pipeline]
    slices into canonical, budget-parameterized [TileProgramIR.tile_program]s
    parameterized by [tile_target_caps] (AWS Trainium [nc_v2]/[nc_v3] and
    Google TPU [tpu_v5e]/[tpu_v6e]):
    - Every emitted [tile_program] passes [TileProgramAlloc.allocate_tile_program]
      on its own (before optimization passes) with globally unique tile IDs,
      scoped [TsAllocTile]/[TsFreeTile] pairs on Trainium, top-level-only
      [TsAllocTile]s on TPU, and zero adjacent [TsAllocTile ... false; TsZeroTile]
      sequences.
    - Exposes canonical [TsFor] ([TlkParallel]/[TlkReduce]/[TlkSequential]),
      [TsHbmLoad], [TsTranspose], [TsContraction (... TamOnLoopIv "ki")],
      [TsAccumDrain], [TsElem*], [TsRowReduce], [TsCausalMask], and
      [TsAffineScan] structure for generic [TileOptPasses] optimization.
    - Covers all 4 single stages ([BoundContraction], [BoundRowReduce],
      [BoundElementwiseDag], [BoundAffineScan]) and all 5 multi-stage fusion
      families ([FspPreNormContraction], [FspPostContractionRowReduce],
      [FspSiblingGatedContraction], [FspSharedAccumSum] 3-stage & 4-stage LoRA,
      [FspOnlineAttention]).
    - Proves closed dead-intermediate and target-arch soundness theorems
      ([lower_bound_slice_to_tile_program_discarded_dead],
       [lower_bound_slice_to_tile_program_arch],
       [lower_bound_slice_for_arch_sound],
       [lower_bound_slice_for_arch_rejects_cuda]). *)

From Stdlib Require Import ZArith.ZArith Strings.String Strings.Ascii
  Lists.List Arith.PeanoNat Bool.Bool Lia.
From Kcert.Spec.ir Require Import FloatingBits FloatingValue ScalarOps.
From Kcert.Spec.target Require Import TrnScratchpad TpuScratchpad.
From Kcert.Analyses.tile Require Import
  ScratchpadTileIR TileSchedulePasses TileScalarDag TileSourceBinders
  TileStageLowering TileStageFusion TileProgramIR.
Import ListNotations.
Open Scope string_scope.
Open Scope list_scope.

(** ** 1. Pure Decimal Formatting, Naming & Buffer Utilities *)

Definition tile_digit_ascii (d : Z) : ascii :=
  ascii_of_nat (48%nat + Z.to_nat d).

Fixpoint tile_z_digits_aux (fuel : nat) (n : Z) (acc : string) : string :=
  match fuel with
  | 0%nat => acc
  | S fuel' =>
      if (n <=? 0)%Z then acc
      else
        let q := (n / 10)%Z in
        let r := (n mod 10)%Z in
        tile_z_digits_aux fuel' q (String (tile_digit_ascii r) acc)
  end.

Definition tile_nat_to_string (n : nat) : string :=
  match n with
  | 0%nat => "0"
  | _ =>
      let z := Z.of_nat n in
      let fuel := match z with Zpos p => S (Pos.size_nat p) | _ => 1%nat end in
      tile_z_digits_aux fuel z EmptyString
  end.

Definition buf_var (bid : nat) : string :=
  String.append "buf_" (tile_nat_to_string bid).

Definition scalar_param_var (pos : nat) : string :=
  String.append "sp_" (tile_nat_to_string pos).

Definition tmp_var (idx : nat) : string :=
  String.append "tmp_" (tile_nat_to_string idx).

Definition load_var (idx : nat) : string :=
  String.append "ld_" (tile_nat_to_string idx).

Definition memo_var (idx : nat) : string :=
  String.append "memo_" (tile_nat_to_string idx).

Definition stage_buf (st : bound_pipeline_stage) (p : nat) : option nat :=
  lookup_arg_buf (bps_arg_bufs st) p.

Definition stage_buf_opt (st : bound_pipeline_stage) (po : option nat)
    : option (option nat) :=
  match po with
  | None => Some None
  | Some p =>
      match stage_buf st p with
      | Some b => Some (Some b)
      | None => None
      end
  end.

Definition dead_intermediates_okb (inter live_after : list nat) : bool :=
  forallb (fun b => negb (nat_inb b live_after)) inter.

Fixpoint nat_insert_sorted (x : nat) (xs : list nat) : list nat :=
  match xs with
  | [] => [x]
  | y :: rest =>
      if Nat.eqb x y then y :: rest
      else if Nat.ltb x y then x :: y :: rest
      else y :: nat_insert_sorted x rest
  end.

Fixpoint nat_sort_dedup (xs : list nat) : list nat :=
  match xs with
  | [] => []
  | x :: rest => nat_insert_sorted x (nat_sort_dedup rest)
  end.

Definition order_bufs_by_stage (st : bound_pipeline_stage) (bs : list nat)
    : list nat :=
  let ordered := filter (fun b => nat_inb b bs) (map snd (bps_arg_bufs st)) in
  let extras := filter (fun b => negb (nat_inb b ordered)) bs in
  ordered ++ nat_sort_dedup extras.

Definition ceil_div_z (a b : Z) : Z :=
  ((a + b - 1) / b)%Z.

Definition ceil_div_nat (a b : nat) : nat :=
  Nat.div (a + b - 1) b.

Definition pad_up_z (a b : Z) : Z :=
  (ceil_div_z a b * b)%Z.

Definition floating_to_tile_dtype (caps : tile_target_caps) (f : floating_format)
    : tile_dtype :=
  if ttc_uses_static_tail_peel caps then
    match f with
    | BFloat16 => TileBF16
    | _ => TileF32
    end
  else
    match f with
    | BFloat16 => TileBF16
    | Float8E4M3FN | Float8E5M2 => TileF8E4M3
    | Binary32 | Binary16 => TileF32
    end.

Definition tile_dtype_is_bf16b (dt : tile_dtype) : bool :=
  match dt with
  | TileBF16 => true
  | _ => false
  end.

(** ** 2. Exact IEEE-754 FP32 Bit Decoding to [tile_scalar] *)

Section Fp32ScalarDecode.
Local Open Scope Z_scope.

Definition fp32_bits_to_trn_scalar (raw : Z) : option tile_scalar :=
  let sign := Z.testbit raw 31 in
  let exp  := Z.land (Z.shiftr raw 23) 255 in
  let frac := Z.land raw 8388607 in
  if (exp =? 0) && (frac =? 0) then
    Some (TscInt 0)
  else if exp =? 255 then
    if frac =? 0 then
      Some (TscSci (if sign then -1 else 1) 30)
    else None
  else if exp =? 0 then
    let sfrac := if sign then -frac else frac in
    Some (TscRatio sfrac (Z.shiftl 1 149))
  else
    let sig := Z.shiftl 1 23 + frac in
    let ssig := if sign then -sig else sig in
    if 150 <=? exp then
      Some (TscInt (Z.shiftl ssig (exp - 150)))
    else
      Some (TscRatio ssig (Z.shiftl 1 (150 - exp))).

Definition fp32_bits_to_tpu_scalar (raw : Z) : option tile_scalar :=
  if raw =? fp32_pos_zero then Some (TscInt 0)
  else if raw =? fp32_neg_zero then Some (TscInt 0)
  else if raw =? fp32_pos_one then Some (TscInt 1)
  else if raw =? fp32_neg_one then Some (TscInt (-1))
  else
    let sign := Z.testbit raw 31 in
    let exp  := Z.land (Z.shiftr raw 23) 255 in
    let frac := Z.land raw 8388607 in
    if exp =? 255 then
      if frac =? 0 then Some (TscSci (if sign then -1 else 1) 30)
      else None
    else if (exp =? 0) && (frac =? 0) then
      Some (TscInt 0)
    else
      let e2  := if exp =? 0 then -149 else exp - 150 in
      let sig := if exp =? 0 then frac else Z.shiftl 1 23 + frac in
      if 0 <=? e2 then
        let v := Z.shiftl sig e2 in
        Some (TscInt (if sign then -v else v))
      else
        let e10 := ((e2 + 23) * 30103) / 100000 - 9 in
        let p10 := -e10 in
        let p2  := e2 + p10 in
        let num0 := if 0 <=? p10 then sig * Z.pow 5 p10 else sig in
        let den0 := if 0 <=? p10 then 1 else Z.pow 5 (-p10) in
        let num  := if 0 <=? p2 then Z.shiftl num0 p2 else num0 in
        let den  := if 0 <=? p2 then den0 else Z.shiftl den0 (-p2) in
        let m    := (num + den / 2) / den in
        Some (TscSci (if sign then -m else m) e10).

Definition fp32_bits_to_tile_scalar (caps : tile_target_caps) (raw : Z)
    : option tile_scalar :=
  if ttc_uses_static_tail_peel caps then fp32_bits_to_tpu_scalar raw
  else fp32_bits_to_trn_scalar raw.

Definition ratio_to_tpu_scalar (num den : Z) : tile_scalar :=
  let scale12 : Z := 1000000000000 in
  let neg := xorb (num <? 0) (den <? 0) in
  let anum := Z.abs num in
  let aden := Z.abs den in
  let mag : Z := (anum * scale12 + aden / 2) / aden in
  let scaled : Z := if neg then -mag else mag in
  TscSci scaled (-12).

Definition tpu_safe_pos_domain_lo (eps_sc : tile_scalar) : tile_scalar :=
  match eps_sc with
  | TscInt z => if 0 <? z then TscSci (z * 5) (-1) else TscSci 1 (-12)
  | TscSci m e => if 0 <? m then TscSci (m * 5) (e - 1) else TscSci 1 (-12)
  | _ => TscSci 5 (-7)
  end.

End Fp32ScalarDecode.

(** ** 3. Unique-TID Tile Builder & Slice Helpers *)

Record tp_builder : Type := mk_tpb {
  tpb_next_tid : nat;
  tpb_allocs_rev : list tile_stmt;
  tpb_frees_rev : list tile_stmt
}.

Definition tpb_init : tp_builder := mk_tpb 0%nat [] [].

Definition tpb_fork (st : tp_builder) : tp_builder :=
  mk_tpb (tpb_next_tid st) [] [].

Definition tpb_alloc (st : tp_builder) (name : string) (p_dim : nat)
    (f_dims : list nat) (dt : tile_dtype) (zeroed : bool)
    : nat * tp_builder :=
  let tid := tpb_next_tid st in
  (tid, mk_tpb (S tid)
          (TsAllocTile tid name p_dim f_dims dt zeroed :: tpb_allocs_rev st)
          (TsFreeTile tid :: tpb_frees_rev st)).

Definition tpb_alloc_2d (st : tp_builder) (name : string) (p_dim f_dim : nat)
    (dt : tile_dtype) (zeroed : bool) : nat * tp_builder :=
  tpb_alloc st name p_dim [f_dim] dt zeroed.

Fixpoint tpb_alloc_temps_aux (st : tp_builder) (idx count p_dim f_dim : nat)
    (zeroed : bool) : list (nat * string) * tp_builder :=
  match count with
  | 0%nat => ([], st)
  | S c' =>
      let v := tmp_var idx in
      let '(tid, st1) := tpb_alloc_2d st v p_dim f_dim TileF32 zeroed in
      let '(rest, st2) := tpb_alloc_temps_aux st1 (S idx) c' p_dim f_dim zeroed in
      ((tid, v) :: rest, st2)
  end.

Fixpoint tpb_alloc_memos_aux (st : tp_builder) (idx count p_dim f_dim : nat)
    : list (nat * string) * tp_builder :=
  match count with
  | 0%nat => ([], st)
  | S c' =>
      let mv := memo_var idx in
      let '(tid, st1) := tpb_alloc_2d st mv p_dim f_dim TileF32 false in
      let '(rest, st2) := tpb_alloc_memos_aux st1 (S idx) c' p_dim f_dim in
      ((tid, mv) :: rest, st2)
  end.

Definition tpb_finish (st : tp_builder) (pre body : list tile_stmt) : list tile_stmt :=
  rev (tpb_allocs_rev st) ++ pre ++ body ++ tpb_frees_rev st.

Definition tile_ref2 (tid : nat) (name : string) (r0 r1 c0 c1 : tix_expr) : tile_ref :=
  mk_tile_ref (TbrTile tid name) [TisRange r0 r1; TisRange c0 c1].

Definition tile_ref3_mid (tid : nat) (name : string)
    (r0 r1 mid c0 c1 : tix_expr) : tile_ref :=
  mk_tile_ref (TbrTile tid name) [TisRange r0 r1; TisIndex mid; TisRange c0 c1].

Definition hbm_ref_pref (bid : nat) (name : string) (pref : list tile_slice)
    (r0 r1 c0 c1 : tix_expr) : tile_ref :=
  mk_tile_ref (TbrHbm bid name) (pref ++ [TisRange r0 r1; TisRange c0 c1]).

Definition hbm_ref2 (bid : nat) (name : string) (r0 r1 c0 c1 : tix_expr) : tile_ref :=
  mk_tile_ref (TbrHbm bid name) [TisRange r0 r1; TisRange c0 c1].

Definition hbm_idx2 (bid : nat) (name : string) (r c : tix_expr) : tile_ref :=
  mk_tile_ref (TbrHbm bid name) [TisIndex r; TisIndex c].

Definition mk_hbm_decl_static (bid : nat) (name : string) (sh : list nat)
    (dt : tile_dtype) (is_out shared : bool) : tile_hbm_decl :=
  mk_tile_hbm_decl bid name (map (fun d => TixConst (Z.of_nat d)) sh) sh dt is_out shared.

Definition trn_tile_load_2d (tid : nat) (sbuf_v : string) (hbm_id : nat) (hbm_v : string)
    (tile_p tile_f : nat) (r0 r_cur c0 c_cur : tix_expr)
    (batch_prefix : list tile_slice) : tile_stmt :=
  let tp_z := Z.of_nat tile_p in
  let tf_z := Z.of_nat tile_f in
  let s_slice := tile_ref2 tid sbuf_v (TixConst 0%Z) r_cur (TixConst 0%Z) c_cur in
  let h_slice := hbm_ref_pref hbm_id hbm_v batch_prefix r0 (TixAdd r0 r_cur) c0 (TixAdd c0 c_cur) in
  let h_full := hbm_ref_pref hbm_id hbm_v batch_prefix r0 (TixAdd r0 (TixConst tp_z))
                  c0 (TixAdd c0 (TixConst tf_z)) in
  TsIf
    (TcondOr (TcondCmp TcmpLt r_cur (TixConst tp_z))
             (TcondCmp TcmpLt c_cur (TixConst tf_z)))
    [TsZeroTile tid sbuf_v; TsHbmLoad s_slice h_slice tile_p tile_f false]
    [TsHbmLoad (tile_var_ref tid sbuf_v) h_full tile_p tile_f false].

Definition trn_tile_load_row1 (tid : nat) (sbuf_v : string) (hbm_id : nat) (hbm_v : string)
    (tile_f : nat) (row_idx c0 c_cur : tix_expr) : tile_stmt :=
  let tf_z := Z.of_nat tile_f in
  let s_slice := tile_ref2 tid sbuf_v (TixConst 0%Z) (TixConst 1%Z) (TixConst 0%Z) c_cur in
  let h_slice := hbm_ref2 hbm_id hbm_v row_idx (TixAdd row_idx (TixConst 1%Z)) c0 (TixAdd c0 c_cur) in
  let h_full := hbm_ref2 hbm_id hbm_v row_idx (TixAdd row_idx (TixConst 1%Z))
                  c0 (TixAdd c0 (TixConst tf_z)) in
  TsIf
    (TcondCmp TcmpLt c_cur (TixConst tf_z))
    [TsZeroTile tid sbuf_v; TsHbmLoad s_slice h_slice 1%nat tile_f false]
    [TsHbmLoad (tile_var_ref tid sbuf_v) h_full 1%nat tile_f false].

Definition trn_tile_load_col1 (tid : nat) (sbuf_v : string) (hbm_id : nat) (hbm_v : string)
    (tile_p : nat) (r0 r_cur col_idx : tix_expr) : tile_stmt :=
  let tp_z := Z.of_nat tile_p in
  let s_slice := tile_ref2 tid sbuf_v (TixConst 0%Z) r_cur (TixConst 0%Z) (TixConst 1%Z) in
  let h_slice := hbm_ref2 hbm_id hbm_v r0 (TixAdd r0 r_cur) col_idx (TixAdd col_idx (TixConst 1%Z)) in
  let h_full := hbm_ref2 hbm_id hbm_v r0 (TixAdd r0 (TixConst tp_z))
                  col_idx (TixAdd col_idx (TixConst 1%Z)) in
  TsIf
    (TcondCmp TcmpLt r_cur (TixConst tp_z))
    [TsZeroTile tid sbuf_v; TsHbmLoad s_slice h_slice tile_p 1%nat false]
    [TsHbmLoad (tile_var_ref tid sbuf_v) h_full tile_p 1%nat false].

Definition trn_fill_slice_const (r : tile_ref) (sv : tile_scalar) : tile_stmt :=
  TsFillScalar r sv None.

(** ** 4. Generic Scalar DAG Load Classification, CSE & Expression Compilers *)

Inductive dag_load_kind : Type :=
| DlkFull
| DlkSplitLo
| DlkSplitHi
| DlkRowBcast
| DlkColBcast.

Definition dag_load_kind_eqb (a b : dag_load_kind) : bool :=
  match a, b with
  | DlkFull, DlkFull | DlkSplitLo, DlkSplitLo | DlkSplitHi, DlkSplitHi
  | DlkRowBcast, DlkRowBcast | DlkColBcast, DlkColBcast => true
  | _, _ => false
  end.

Record dag_load_key : Type := mk_dag_load_key {
  dlk_buf : nat;
  dlk_fmt : floating_format;
  dlk_kind : dag_load_kind
}.

Definition dag_load_key_eqb (a b : dag_load_key) : bool :=
  Nat.eqb (dlk_buf a) (dlk_buf b) && dag_load_kind_eqb (dlk_kind a) (dlk_kind b).

Fixpoint dedup_load_keys (xs : list dag_load_key) : list dag_load_key :=
  match xs with
  | [] => []
  | k :: rest =>
      if existsb (dag_load_key_eqb k) rest then dedup_load_keys rest
      else k :: dedup_load_keys rest
  end.

Definition classify_load_index
    (is_2d split_half : bool) (n_dim : Z) (idx : index_expr) : dag_load_kind :=
  match index_expr_to_affine idx with
  | None => DlkFull
  | Some (c, terms) =>
      if negb is_2d then DlkFull
      else if split_half then
        match terms with
        | [(_, k1); (_, k2)] =>
            if Z.eqb c n_dim && (Z.eqb k1 (2 * n_dim)%Z || Z.eqb k2 (2 * n_dim)%Z) then DlkSplitHi
            else if Z.eqb c 0%Z && (Z.eqb k1 (2 * n_dim)%Z || Z.eqb k2 (2 * n_dim)%Z) then DlkSplitLo
            else DlkFull
        | [(_, _)] => DlkRowBcast
        | _ => DlkFull
        end
      else
        match terms with
        | [(_, _)] => DlkRowBcast
        | _ => DlkFull
        end
  end.

Fixpoint collect_expr_loads_raw (clf : index_expr -> dag_load_kind) (e : bound_scalar_expr)
    : list dag_load_key :=
  match e with
  | SEConstF _ _ | SEParamFloat _ _ | SECarry _ => []
  | SELoad b fmt idx => [mk_dag_load_key b fmt (clf idx)]
  | SEConvert _ _ _ x | SEUnary _ x => collect_expr_loads_raw clf x
  | SEBinary _ a b => collect_expr_loads_raw clf a ++ collect_expr_loads_raw clf b
  | SEFma a b c =>
      collect_expr_loads_raw clf a ++ collect_expr_loads_raw clf b ++ collect_expr_loads_raw clf c
  | SESelect _ y n => collect_expr_loads_raw clf y ++ collect_expr_loads_raw clf n
  end.

Fixpoint collect_expr_param_floats_raw (e : bound_scalar_expr) : list nat :=
  match e with
  | SEParamFloat p _ => [p]
  | SEConstF _ _ | SECarry _ | SELoad _ _ _ => []
  | SEConvert _ _ _ x | SEUnary _ x => collect_expr_param_floats_raw x
  | SEBinary _ a b => collect_expr_param_floats_raw a ++ collect_expr_param_floats_raw b
  | SEFma a b c =>
      collect_expr_param_floats_raw a ++ collect_expr_param_floats_raw b ++
      collect_expr_param_floats_raw c
  | SESelect _ y n => collect_expr_param_floats_raw y ++ collect_expr_param_floats_raw n
  end.

Fixpoint expr_temp_need (e : bound_scalar_expr) : nat :=
  match e with
  | SEConstF _ _ | SEParamFloat _ _ | SECarry _ | SELoad _ _ _ => 1%nat
  | SEConvert _ _ _ x => expr_temp_need x
  | SEUnary UnaryAbs x | SEUnary UnarySilu x => Nat.max 2%nat (expr_temp_need x)
  | SEUnary _ x => expr_temp_need x
  | SEBinary _ a b => Nat.max (expr_temp_need a) (S (expr_temp_need b))
  | SEFma a b c =>
      Nat.max (expr_temp_need a) (Nat.max (S (expr_temp_need b)) (S (expr_temp_need c)))
  | SESelect _ y n => Nat.max (expr_temp_need y) (S (expr_temp_need n))
  end.

Fixpoint expr_may_zero_fill (clf : index_expr -> dag_load_kind) (e : bound_scalar_expr) : bool :=
  match e with
  | SEConstF _ _ | SEParamFloat _ _ => true
  | SECarry _ => false
  | SELoad _ _ idx => dag_load_kind_eqb (clf idx) DlkColBcast
  | SEConvert _ _ _ x | SEUnary _ x => expr_may_zero_fill clf x
  | SEBinary _ a b => expr_may_zero_fill clf a || expr_may_zero_fill clf b
  | SEFma a b c =>
      expr_may_zero_fill clf a || expr_may_zero_fill clf b || expr_may_zero_fill clf c
  | SESelect _ y n => expr_may_zero_fill clf y || expr_may_zero_fill clf n
  end.

Definition unwrap_cast_expr (e : bound_scalar_expr) : bound_scalar_expr :=
  match e with
  | SEConvert _ _ _ x => x
  | _ => e
  end.

Definition expr_is_trivial_carry (cid : nat) (e : bound_scalar_expr) : bool :=
  match unwrap_cast_expr e with
  | SECarry c => Nat.eqb c cid
  | _ => false
  end.

Definition extract_epilogue_scale (dot_id : nat) (e : bound_scalar_expr) : option Z :=
  let e0 := unwrap_cast_expr e in
  let inner :=
    match e0 with
    | SESelect _ yes _ => unwrap_cast_expr yes
    | _ => e0
    end in
  match inner with
  | SEBinary BinMul (SECarry c) (SEConstF Binary32 s)
  | SEBinary BinMul (SEConstF Binary32 s) (SECarry c) =>
      if Nat.eqb c dot_id then Some s else None
  | _ => None
  end.

Fixpoint expr_contains_sub (needle hay : bound_scalar_expr) : bool :=
  if bound_scalar_expr_eqb needle hay then true
  else
    match hay with
    | SEConstF _ _ | SEParamFloat _ _ | SECarry _ | SELoad _ _ _ => false
    | SEConvert _ _ _ x | SEUnary _ x => expr_contains_sub needle x
    | SEBinary _ a b => expr_contains_sub needle a || expr_contains_sub needle b
    | SEFma a b c =>
        expr_contains_sub needle a || expr_contains_sub needle b || expr_contains_sub needle c
    | SESelect _ y n => expr_contains_sub needle y || expr_contains_sub needle n
    end.

Definition store_core_expr (bs : bound_ew_store) : bound_scalar_expr :=
  unwrap_cast_expr (bsd_expr (bes_expr bs)).

Definition store_is_shared_subexpr (all_stores : list bound_ew_store)
    (bs : bound_ew_store) : bool :=
  let core := store_core_expr bs in
  existsb (fun other =>
    let o_full := bsd_expr (bes_expr other) in
    negb (bound_scalar_expr_eqb core (store_core_expr other)) &&
    expr_contains_sub core o_full) all_stores.

(** *** 4.1 Trainium DAG Load Allocation & Expression Compiler *)

Record trn_loaded_buf : Type := mk_tlb {
  tlb_key : dag_load_key;
  tlb_tid : nat;
  tlb_var : string;
  tlb_row_opt : option (nat * string)
}.

Fixpoint trn_alloc_dag_loads (tb : tp_builder) (idx tile_p tile_f : nat)
    (keys : list dag_load_key) : list trn_loaded_buf * tp_builder :=
  match keys with
  | [] => ([], tb)
  | k :: rest =>
      match dlk_kind k with
      | DlkRowBcast =>
          let rv := String.append "rb_" (tile_nat_to_string idx) in
          let bv := load_var idx in
          let '(rid, tb1) := tpb_alloc_2d tb rv 1%nat tile_f TileF32 false in
          let '(bid, tb2) := tpb_alloc_2d tb1 bv 128%nat tile_f TileF32 false in
          let '(more, tb3) := trn_alloc_dag_loads tb2 (S idx) tile_p tile_f rest in
          (mk_tlb k bid bv (Some (rid, rv)) :: more, tb3)
      | DlkColBcast =>
          let cv := load_var idx in
          let '(cid, tb1) := tpb_alloc_2d tb cv tile_p 1%nat TileF32 false in
          let '(more, tb2) := trn_alloc_dag_loads tb1 (S idx) tile_p tile_f rest in
          (mk_tlb k cid cv None :: more, tb2)
      | _ =>
          let lv := load_var idx in
          let '(lid, tb1) := tpb_alloc_2d tb lv tile_p tile_f TileF32 false in
          let '(more, tb2) := trn_alloc_dag_loads tb1 (S idx) tile_p tile_f rest in
          (mk_tlb k lid lv None :: more, tb2)
      end
  end.

Definition trn_emit_dag_load_stmts (st : bound_pipeline_stage)
    (tile_p tile_f : nat) (half_d : Z)
    (r0 r_cur c0 c_cur col_idx_for_colbcast row_idx_for_rowbcast : tix_expr)
    (batch_prefix : list tile_slice)
    (lbs : list trn_loaded_buf) : option (list tile_stmt) :=
  let emit_one lb :=
    match stage_buf st (dlk_buf (tlb_key lb)) with
    | None => None
    | Some hbm_id =>
        let hv := buf_var hbm_id in
        match dlk_kind (tlb_key lb), tlb_row_opt lb with
        | DlkFull, _ | DlkSplitLo, _ =>
            Some [trn_tile_load_2d (tlb_tid lb) (tlb_var lb) hbm_id hv
                    tile_p tile_f r0 r_cur c0 c_cur batch_prefix]
        | DlkSplitHi, _ =>
            Some [trn_tile_load_2d (tlb_tid lb) (tlb_var lb) hbm_id hv
                    tile_p tile_f r0 r_cur (TixAdd (TixConst half_d) c0) c_cur batch_prefix]
        | DlkRowBcast, Some (rid, rv) =>
            Some [trn_tile_load_row1 rid rv hbm_id hv tile_f row_idx_for_rowbcast c0 c_cur;
                  TsBroadcastRow (tile_var_ref (tlb_tid lb) (tlb_var lb))
                    (tile_var_ref rid rv) 128%nat tile_f TileF32]
        | DlkColBcast, _ =>
            Some [trn_tile_load_col1 (tlb_tid lb) (tlb_var lb) hbm_id hv
                    tile_p r0 r_cur col_idx_for_colbcast]
        | _, _ => None
        end
    end in
  option_map (@List.concat tile_stmt) (map_option emit_one lbs).

Fixpoint trn_alloc_col_blk_loads (tb : tp_builder) (idx tile_d s_blk : nat)
    (keys : list dag_load_key) : list (dag_load_key * (nat * string)) * tp_builder :=
  match keys with
  | [] => ([], tb)
  | k :: rest =>
      let av := String.append "a_blk_" (tile_nat_to_string idx) in
      let '(aid, tb1) := tpb_alloc_2d tb av tile_d s_blk TileF32 false in
      let '(more, tb2) := trn_alloc_col_blk_loads tb1 (S idx) tile_d s_blk rest in
      ((k, (aid, av)) :: more, tb2)
  end.

Definition trn_emit_col_blk_loads (st : bound_pipeline_stage)
    (tile_d s_blk : nat) (d0 d_cur sg0 sg_cur : tix_expr)
    (cbs : list (dag_load_key * (nat * string))) : option (list tile_stmt) :=
  map_option
    (fun p =>
      let '(k, (aid, av)) := p in
      match stage_buf st (dlk_buf k) with
      | Some hbm_id =>
          Some (trn_tile_load_2d aid av hbm_id (buf_var hbm_id) tile_d s_blk d0 d_cur sg0 sg_cur [])
      | None => None
      end) cbs.

Record trn_dag_env : Type := mk_trn_dag_env {
  tde_clf : index_expr -> dag_load_kind;
  tde_loads : list (dag_load_key * (nat * string));
  tde_col_refs : list (dag_load_key * tile_ref);
  tde_carries : list (nat * (nat * string));
  tde_temps : list (nat * string);
  tde_memo : list (bound_scalar_expr * (nat * string))
}.

Definition tde_lookup_load (env : trn_dag_env) (k : dag_load_key) : option (nat * string) :=
  option_map snd (find (fun p => dag_load_key_eqb (fst p) k) (tde_loads env)).

Definition tde_lookup_col_ref (env : trn_dag_env) (k : dag_load_key) : option tile_ref :=
  match find (fun p => dag_load_key_eqb (fst p) k) (tde_col_refs env) with
  | Some (_, r) => Some r
  | None => option_map (fun p => tile_var_ref (fst p) (snd p)) (tde_lookup_load env k)
  end.

Definition tde_lookup_carry (env : trn_dag_env) (cid : nat) : option (nat * string) :=
  env_find (tde_carries env) cid.

Definition tde_lookup_memo (env : trn_dag_env) (e : bound_scalar_expr)
    : option (nat * string) :=
  option_map snd (find (fun p => bound_scalar_expr_eqb (fst p) e) (tde_memo env)).

Definition tde_temp (env : trn_dag_env) (slot : nat) : option (nat * string) :=
  nth_error (tde_temps env) slot.

Definition trn_expr_as_scalar (env : trn_dag_env) (e : bound_scalar_expr)
    : option tile_scalar :=
  match unwrap_cast_expr e with
  | SEConstF Binary32 raw => fp32_bits_to_trn_scalar raw
  | SEParamFloat p _ => Some (TscRef (scalar_param_ref p (scalar_param_var p)))
  | SELoad b fmt idx =>
      let k := mk_dag_load_key b fmt (tde_clf env idx) in
      match dlk_kind k with
      | DlkColBcast => option_map TscRef (tde_lookup_col_ref env k)
      | _ => None
      end
  | _ => None
  end.

Definition trn_expr_as_direct_tile (env : trn_dag_env) (e : bound_scalar_expr)
    : option (nat * string) :=
  match tde_lookup_memo env e with
  | Some mp => Some mp
  | None =>
      let e0 := unwrap_cast_expr e in
      match tde_lookup_memo env e0 with
      | Some mp => Some mp
      | None =>
          match e0 with
          | SECarry cid => tde_lookup_carry env cid
          | SELoad b fmt idx =>
              let k := mk_dag_load_key b fmt (tde_clf env idx) in
              match dlk_kind k with
              | DlkColBcast => None
              | _ => tde_lookup_load env k
              end
          | _ => None
          end
      end
  end.

Definition trn_bin_op (op : bound_binary_op) : option tile_bin_op :=
  match op with
  | BinAdd => Some TileBinAdd
  | BinSub => Some TileBinSub
  | BinMul => Some TileBinMul
  | BinMax => Some TileBinMax
  | BinMin => Some TileBinMin
  | BinDiv => None
  end.

Fixpoint compile_expr_trn (env : trn_dag_env) (slot : nat) (e : bound_scalar_expr)
    : option (list tile_stmt) :=
  match tde_temp env slot with
  | None => None
  | Some (dst_id, dst_v) =>
      let dst := tile_var_ref dst_id dst_v in
      match tde_lookup_memo env e with
      | Some (mid, mv) =>
          Some [TsElemUnaryExact dst (tile_var_ref mid mv) TileUnaryCopy false None]
      | None =>
          match e with
          | SEConstF Binary32 raw =>
              match fp32_bits_to_trn_scalar raw with
              | Some sv =>
                  if Z.eqb raw fp32_pos_zero || Z.eqb raw fp32_neg_zero then
                    Some [TsZeroTile dst_id dst_v]
                  else
                    Some [TsZeroTile dst_id dst_v;
                          TsElemScalar dst dst TileBinAdd sv None false None]
              | None => None
              end
          | SEConstF _ _ => None
          | SEParamFloat p _ =>
              Some [TsZeroTile dst_id dst_v;
                    TsElemScalar dst dst TileBinAdd
                      (TscRef (scalar_param_ref p (scalar_param_var p))) None false None]
          | SECarry cid =>
              match tde_lookup_carry env cid with
              | Some (cid_t, cv) =>
                  Some [TsElemUnaryExact dst (tile_var_ref cid_t cv) TileUnaryCopy false None]
              | None => None
              end
          | SELoad b fmt idx =>
              let k := mk_dag_load_key b fmt (tde_clf env idx) in
              match dlk_kind k with
              | DlkColBcast =>
                  match tde_lookup_col_ref env k with
                  | Some r =>
                      Some [TsZeroTile dst_id dst_v;
                            TsElemScalar dst dst TileBinAdd (TscRef r) None false None]
                  | None => None
                  end
              | _ =>
                  match tde_lookup_load env k with
                  | Some (lid, lv) =>
                      Some [TsElemUnaryExact dst (tile_var_ref lid lv) TileUnaryCopy false None]
                  | None => None
                  end
              end
          | SEConvert _ _ _ x => compile_expr_trn env slot x
          | SEUnary op x =>
              match compile_expr_trn env slot x with
              | None => None
              | Some sx =>
                  match op with
                  | UnaryNeg =>
                      Some (sx ++ [TsElemScalar dst dst TileBinMul (TscInt (-1)%Z) None false None])
                  | UnaryAbs =>
                      match tde_temp env (S slot) with
                      | Some (tid, tv) =>
                          let tr := tile_var_ref tid tv in
                          Some (sx ++ [TsElemScalar tr dst TileBinMul (TscInt (-1)%Z) None false None;
                                       TsElemBinary dst dst tr TileBinMax None])
                      | None => None
                      end
                  | UnarySqrt =>
                      Some (sx ++ [TsElemUnaryExact dst dst TileUnarySqrt true None])
                  | UnaryRsqrt =>
                      Some (sx ++ [TsElemLut dst dst TileLutRsqrt None None false None])
                  | UnaryExp =>
                      Some (sx ++ [TsElemLut dst dst TileLutExp None None false None])
                  | UnaryExpScaled s_bits =>
                      match fp32_bits_to_trn_scalar s_bits with
                      | Some sv =>
                          (* Emit unfused mul + exp so TileOptPasses fuses when tss_fuse_exp_scale = true. *)
                          Some (sx ++ [TsElemScalar dst dst TileBinMul sv None false None;
                                       TsElemLut dst dst TileLutExp None None false None])
                      | None => None
                      end
                  | UnaryTanh =>
                      Some (sx ++ [TsElemLut dst dst TileLutTanh None None false None])
                  | UnaryRecip =>
                      Some (sx ++ [TsElemLut dst dst TileLutRecip None None true None])
                  | UnarySilu =>
                      Some (sx ++ [TsElemLut dst dst TileLutSilu None None false None])
                  | UnaryLog | UnaryLog1p | UnaryErf => None
                  end
              end
          | SEBinary BinDiv a b =>
              match tde_temp env (S slot),
                    compile_expr_trn env slot a,
                    compile_expr_trn env (S slot) b with
              | Some (bid, bv), Some sa, Some sb =>
                  let br := tile_var_ref bid bv in
                  Some (sa ++ sb ++ [TsElemLut br br TileLutRecip None None true None;
                                     TsElemBinary dst dst br TileBinMul None])
              | _, _, _ => None
              end
          | SEBinary op a b =>
              match trn_bin_op op with
              | None => None
              | Some bop =>
                  match trn_expr_as_scalar env b with
                  | Some sv =>
                      match compile_expr_trn env slot a with
                      | Some sa => Some (sa ++ [TsElemScalar dst dst bop sv None false None])
                      | None => None
                      end
                  | None =>
                      let comm := bound_bin_commutativeb op in
                      match if comm then trn_expr_as_scalar env a else None with
                      | Some sv =>
                          match compile_expr_trn env slot b with
                          | Some sb => Some (sb ++ [TsElemScalar dst dst bop sv None false None])
                          | None => None
                          end
                      | None =>
                          match op, trn_expr_as_scalar env a with
                          | BinSub, Some sv =>
                              match compile_expr_trn env slot b with
                              | Some sb =>
                                  Some (sb ++ [TsElemScalar dst dst TileBinMul (TscInt (-1)%Z)
                                                 (Some (TileBinAdd, sv)) false None])
                              | None => None
                              end
                          | _, _ =>
                              match trn_expr_as_direct_tile env b with
                              | Some (bid, bv) =>
                                  match compile_expr_trn env slot a with
                                  | Some sa =>
                                      Some (sa ++ [TsElemBinary dst dst (tile_var_ref bid bv) bop None])
                                  | None => None
                                  end
                              | None =>
                                  match tde_temp env (S slot),
                                        compile_expr_trn env slot a,
                                        compile_expr_trn env (S slot) b with
                                  | Some (bid, bv), Some sa, Some sb =>
                                      Some (sa ++ sb ++
                                            [TsElemBinary dst dst (tile_var_ref bid bv) bop None])
                                  | _, _, _ => None
                                  end
                              end
                          end
                      end
                  end
              end
          | SEFma a b c =>
              match tde_temp env (S slot),
                    compile_expr_trn env slot a,
                    compile_expr_trn env (S slot) b,
                    compile_expr_trn env (S slot) c with
              | Some (tid, tv), Some sa, Some sb, Some sc =>
                  let tr := tile_var_ref tid tv in
                  Some (sa ++ sb ++ [TsElemBinary dst dst tr TileBinMul None] ++
                        sc ++ [TsElemBinary dst dst tr TileBinAdd None])
              | _, _, _, _ => None
              end
          | SESelect _ _ _ => None
          end
      end
  end.

(** *** 4.2 TPU DAG Load Allocation & Expression Compiler *)

Record tpu_loaded_buf : Type := mk_tpu_lb {
  tpulb_key : dag_load_key;
  tpulb_tid : nat;
  tpulb_var : string;
  tpulb_dt : tile_dtype
}.

Fixpoint tpu_alloc_dag_loads (caps : tile_target_caps) (tb : tp_builder)
    (idx rows cols : nat) (keys : list dag_load_key)
    : list tpu_loaded_buf * tp_builder :=
  match keys with
  | [] => ([], tb)
  | k :: rest =>
      let dt := floating_to_tile_dtype caps (dlk_fmt k) in
      let r_dim := match dlk_kind k with DlkRowBcast => 1%nat | _ => rows end in
      let lv := load_var idx in
      let '(lid, tb1) := tpb_alloc_2d tb lv r_dim cols dt false in
      let '(more, tb2) := tpu_alloc_dag_loads caps tb1 (S idx) rows cols rest in
      (mk_tpu_lb k lid lv dt :: more, tb2)
  end.

Record tpu_dag_env : Type := mk_tpu_dag_env {
  mde_clf : index_expr -> dag_load_kind;
  mde_loads : list (dag_load_key * (nat * string));
  mde_carries : list (nat * (nat * string));
  mde_temps : list (nat * string);
  mde_dims : option (nat * nat)
}.

Definition mde_lookup_load (env : tpu_dag_env) (k : dag_load_key) : option (nat * string) :=
  option_map snd (find (fun p => dag_load_key_eqb (fst p) k) (mde_loads env)).

Definition mde_lookup_carry (env : tpu_dag_env) (cid : nat) : option (nat * string) :=
  env_find (mde_carries env) cid.

Definition mde_temp (env : tpu_dag_env) (slot : nat) : option (nat * string) :=
  nth_error (mde_temps env) slot.

Fixpoint compile_expr_tpu (env : tpu_dag_env) (slot : nat) (e : bound_scalar_expr)
    : option (list tile_stmt) :=
  match mde_temp env slot with
  | None => None
  | Some (dst_id, dst_v) =>
      let dst := tile_var_ref dst_id dst_v in
      let dims := mde_dims env in
      match e with
      | SEConstF Binary32 raw =>
          match fp32_bits_to_tpu_scalar raw with
          | Some sc => Some [TsFillScalar dst sc dims]
          | None => None
          end
      | SEConstF _ _ => None
      | SEParamFloat _ _ => None
      | SECarry cid =>
          match mde_lookup_carry env cid with
          | Some (cid_b, cv) =>
              Some [TsElemUnaryExact dst (tile_var_ref cid_b cv) TileUnaryCopy false dims]
          | None => None
          end
      | SELoad b fmt idx =>
          let k := mk_dag_load_key b fmt (mde_clf env idx) in
          match mde_lookup_load env k with
          | Some (lid, lv) =>
              Some [TsElemUnaryExact dst (tile_var_ref lid lv) TileUnaryCopy false dims]
          | None => None
          end
      | SEConvert _ _ _ x => compile_expr_tpu env slot x
      | SEUnary op x =>
          match compile_expr_tpu env slot x with
          | None => None
          | Some sx =>
              match op with
              | UnaryNeg => Some (sx ++ [TsElemUnaryExact dst dst TileUnaryNeg false dims])
              | UnaryAbs => Some (sx ++ [TsElemUnaryExact dst dst TileUnaryAbs false dims])
              | UnarySqrt => Some (sx ++ [TsElemUnaryExact dst dst TileUnarySqrt false dims])
              | UnaryRsqrt => Some (sx ++ [TsElemLut dst dst TileLutRsqrt None None false dims])
              | UnaryExp => Some (sx ++ [TsElemLut dst dst TileLutExp None None false dims])
              | UnaryExpScaled s_bits =>
                  match fp32_bits_to_tpu_scalar s_bits with
                  | Some sc =>
                      Some (sx ++ [TsElemScalar dst dst TileBinMul sc None false dims;
                                   TsElemLut dst dst TileLutExp None None false dims])
                  | None => None
                  end
              | UnaryTanh => Some (sx ++ [TsElemLut dst dst TileLutTanh None None false dims])
              | UnaryRecip => Some (sx ++ [TsElemLut dst dst TileLutRecip None None false dims])
              | UnarySilu =>
                  match mde_temp env (S slot) with
                  | Some (tid, tv) =>
                      let tr := tile_var_ref tid tv in
                      Some (sx ++ [TsElemUnaryExact tr dst TileUnaryNeg false dims;
                                   TsElemLut tr tr TileLutExp None None false dims;
                                   TsElemScalar tr tr TileBinAdd (TscInt 1%Z) None false dims;
                                   TsElemBinary dst dst tr TileBinDiv dims])
                  | None => None
                  end
              | UnaryLog | UnaryLog1p | UnaryErf => None
              end
          end
      | SEBinary op a b =>
          let bop := bound_bin_to_tile_bin op in
          match unwrap_cast_expr b with
          | SEConstF Binary32 raw =>
              match fp32_bits_to_tpu_scalar raw, compile_expr_tpu env slot a with
              | Some sc, Some sa =>
                  Some (sa ++ [TsElemScalar dst dst bop sc None false dims])
              | _, _ => None
              end
          | _ =>
              match mde_temp env (S slot),
                    compile_expr_tpu env slot a,
                    compile_expr_tpu env (S slot) b with
              | Some (bid, bv), Some sa, Some sb =>
                  Some (sa ++ sb ++ [TsElemBinary dst dst (tile_var_ref bid bv) bop dims])
              | _, _, _ => None
              end
          end
      | SEFma a b c =>
          match mde_temp env (S slot),
                compile_expr_tpu env slot a,
                compile_expr_tpu env (S slot) b,
                compile_expr_tpu env (S slot) c with
          | Some (tid, tv), Some sa, Some sb, Some sc =>
              let tr := tile_var_ref tid tv in
              Some (sa ++ sb ++ [TsElemBinary dst dst tr TileBinMul dims] ++
                    sc ++ [TsElemBinary dst dst tr TileBinAdd dims])
          | _, _, _, _ => None
          end
      | SESelect _ _ _ => None
      end
  end.

(** ** 5. Trainium Single-Stage Lowerers *)

Definition trn_clamped_tile_k (k : Z) : nat :=
  if (0 <? k)%Z && (k <? 128)%Z && (k mod 32 =? 0)%Z then Z.to_nat k
  else 128%nat.

(** *** 5.1 Trainium FP8 Double-Row Contraction ([nc_v3] only) *)

Definition lower_trn_fp8_double_row_contraction
    (caps : tile_target_caps) (sched : tile_schedule_spec)
    (sym : string) (st : bound_pipeline_stage) (c : bound_contraction)
    : option tile_program :=
  if negb (String.eqb (ttc_arch caps) "nc_v3") then None
  else
  match stage_buf st (bc_lhs_buf c), stage_buf st (bc_rhs_buf c), stage_buf st (bc_out_buf c) with
  | Some lb, Some rb, Some ob =>
      let m := bc_m c in let n := bc_n c in let k := bc_k c in
      let m_nat := Z.to_nat m in let n_nat := Z.to_nat n in let k_nat := Z.to_nat k in
      let tile_n : nat := if (n <=? 128)%Z then 128%nat else 512%nat in
      let tile_n_z := Z.of_nat tile_n in
      let out_dt := floating_to_tile_dtype caps (bc_out_dtype c) in
      let lhs_t := bc_lhs_transposed c in
      let lv := buf_var lb in let rv := buf_var rb in
      let m0 := TixVar "m0" in let m_cur := TixVar "m_cur" in
      let n0 := TixVar "n0" in let n_cur := TixVar "n_cur" in
      let k0 := TixVar "k0" in let k_lo := TixVar "k_lo" in let k_hi := TixVar "k_hi" in
      let b_ki0 := tpb_init in
      let '(id_at, b_ki1) := tpb_alloc b_ki0 "a_t" 128%nat [2%nat; 128%nat] TileF8E4M3 false in
      let '(id_b,  b_ki2) := tpb_alloc b_ki1 "b_tile" 128%nat [2%nat; tile_n] TileF8E4M3 false in
      let '(id_ar_lo, b_ki3) :=
        if lhs_t then (0%nat, b_ki2)
        else tpb_alloc_2d b_ki2 "a_raw_lo" 128%nat 128%nat TileF8E4M3 false in
      let '(id_ar_hi, b_ki4) :=
        if lhs_t then (0%nat, b_ki3)
        else tpb_alloc_2d b_ki3 "a_raw_hi" 128%nat 128%nat TileF8E4M3 false in
      let '(id_at_tmp, b_ki5) :=
        if lhs_t then (0%nat, b_ki4)
        else tpb_alloc_2d b_ki4 "a_t_tmp" 128%nat 128%nat TileF8E4M3 false in
      let b_dr0 := tpb_fork b_ki5 in
      let '(id_c, b_dr1) := tpb_alloc_2d b_dr0 "c_sbuf" 128%nat tile_n out_dt false in
      let load_a_lo :=
        if lhs_t then
          [TsHbmLoad (tile_ref3_mid id_at "a_t" (TixConst 0%Z) k_lo (TixConst 0%Z) (TixConst 0%Z) m_cur)
                     (hbm_ref2 lb lv k0 (TixAdd k0 k_lo) m0 (TixAdd m0 m_cur)) 128%nat 128%nat false]
        else
          [TsHbmLoad (tile_ref2 id_ar_lo "a_raw_lo" (TixConst 0%Z) m_cur (TixConst 0%Z) k_lo)
                     (hbm_ref2 lb lv m0 (TixAdd m0 m_cur) k0 (TixAdd k0 k_lo)) 128%nat 128%nat false;
           TsTranspose 7%Z "t_psum" (tile_var_ref id_at_tmp "a_t_tmp")
             (tile_var_ref id_ar_lo "a_raw_lo") 128%nat 128%nat TileF8E4M3 false;
           TsElemUnaryExact
             (tile_ref3_mid id_at "a_t" (TixConst 0%Z) (TixConst 128%Z) (TixConst 0%Z) (TixConst 0%Z) (TixConst 128%Z))
             (tile_var_ref id_at_tmp "a_t_tmp") TileUnaryCopy false None] in
      let load_a_hi :=
        if lhs_t then
          [TsHbmLoad (tile_ref3_mid id_at "a_t" (TixConst 0%Z) k_hi (TixConst 1%Z) (TixConst 0%Z) m_cur)
                     (hbm_ref2 lb lv (TixAdd k0 (TixConst 128%Z)) (TixAdd (TixAdd k0 (TixConst 128%Z)) k_hi)
                               m0 (TixAdd m0 m_cur)) 128%nat 128%nat false]
        else
          [TsHbmLoad (tile_ref2 id_ar_hi "a_raw_hi" (TixConst 0%Z) m_cur (TixConst 0%Z) k_hi)
                     (hbm_ref2 lb lv m0 (TixAdd m0 m_cur)
                               (TixAdd k0 (TixConst 128%Z)) (TixAdd (TixAdd k0 (TixConst 128%Z)) k_hi))
                     128%nat 128%nat false;
           TsTranspose 7%Z "t_psum" (tile_var_ref id_at_tmp "a_t_tmp")
             (tile_var_ref id_ar_hi "a_raw_hi") 128%nat 128%nat TileF8E4M3 false;
           TsElemUnaryExact
             (tile_ref3_mid id_at "a_t" (TixConst 0%Z) (TixConst 128%Z) (TixConst 1%Z) (TixConst 0%Z) (TixConst 128%Z))
             (tile_var_ref id_at_tmp "a_t_tmp") TileUnaryCopy false None] in
      let maybe_zero_fp8 :=
        TsIf (TcondOr (TcondCmp TcmpLt m_cur (TixConst 128%Z))
                (TcondOr (TcondCmp TcmpLt n_cur (TixConst tile_n_z))
                         (TcondCmp TcmpLt (TixVar "k_rem") (TixConst 256%Z))))
             ([TsZeroTile id_at "a_t"; TsZeroTile id_b "b_tile"] ++
              (if lhs_t then [] else [TsZeroTile id_ar_lo "a_raw_lo"; TsZeroTile id_ar_hi "a_raw_hi"]))
             [] in
      let k_body := [
        TsLet "k0" (TixMul (TixVar "ki") (TixConst 256%Z));
        TsLet "k_rem" (TixSub (TixConst k) k0);
        TsLet "k_lo" (TixMin (TixConst 128%Z) (TixVar "k_rem"));
        maybe_zero_fp8
      ] ++ load_a_lo ++ [
        TsHbmLoad (tile_ref3_mid id_b "b_tile" (TixConst 0%Z) k_lo (TixConst 0%Z) (TixConst 0%Z) n_cur)
                  (hbm_ref2 rb rv k0 (TixAdd k0 k_lo) n0 (TixAdd n0 n_cur)) 128%nat tile_n false;
        TsIf (TcondCmp TcmpGt (TixVar "k_rem") (TixConst 128%Z))
          ([TsLet "k_hi" (TixMin (TixConst 128%Z) (TixSub (TixVar "k_rem") (TixConst 128%Z)))] ++
           load_a_hi ++
           [TsHbmLoad (tile_ref3_mid id_b "b_tile" (TixConst 0%Z) k_hi (TixConst 1%Z) (TixConst 0%Z) n_cur)
                      (hbm_ref2 rb rv (TixAdd k0 (TixConst 128%Z)) (TixAdd (TixAdd k0 (TixConst 128%Z)) k_hi)
                                n0 (TixAdd n0 n_cur)) 128%nat tile_n false])
          [];
        TsContraction 0%Z (accum_var_ref 0%Z "c_psum")
          (tile_var_ref id_at "a_t") (tile_var_ref id_b "b_tile")
          128%nat 128%nat tile_n TileF8E4M3 (TamOnLoopIv "ki") true
      ] in
      let pre_accum :=
        TsAllocAccum 0%Z "c_psum" 128%nat tile_n ::
        (if lhs_t then [] else [TsAllocAccum 7%Z "t_psum" 128%nat 128%nat]) in
      let body := pre_accum ++ [
        TsFor "mi" (TixConst 0%Z) (TixConst (ceil_div_z m 128%Z)) (TixConst 1%Z) TlkParallel [
          TsLet "m0" (TixMul (TixVar "mi") (TixConst 128%Z));
          TsLet "m_cur" (TixMin (TixConst 128%Z) (TixSub (TixConst m) m0));
          TsFor "ni" (TixConst 0%Z) (TixConst (ceil_div_z n tile_n_z)) (TixConst 1%Z) TlkParallel ([
            TsLet "n0" (TixMul (TixVar "ni") (TixConst tile_n_z));
            TsLet "n_cur" (TixMin (TixConst tile_n_z) (TixSub (TixConst n) n0))
          ] ++ tpb_finish b_ki5 [] [
            TsFor "ki" (TixConst 0%Z) (TixConst (ceil_div_z k 256%Z)) (TixConst 1%Z) TlkReduce k_body
          ] ++ tpb_finish b_dr1 [] [
            TsAccumDrain (tile_var_ref id_c "c_sbuf") 0%Z "c_psum" 128%nat tile_n None false;
            TsHbmStore (hbm_ref2 ob "out_hbm" m0 (TixAdd m0 m_cur) n0 (TixAdd n0 n_cur))
                       (tile_ref2 id_c "c_sbuf" (TixConst 0%Z) m_cur (TixConst 0%Z) n_cur)
                       128%nat tile_n
          ])
        ]
      ] in
      let a_sh := if lhs_t then [k_nat; m_nat] else [m_nat; k_nat] in
      let hbm_decls := [
        mk_hbm_decl_static lb lv a_sh TileF8E4M3 false false;
        mk_hbm_decl_static rb rv [k_nat; n_nat] TileF8E4M3 false false;
        mk_hbm_decl_static ob "out_hbm" [m_nat; n_nat] out_dt true true
      ] in
      Some (mk_tile_program sym (ttc_arch caps) hbm_decls [lv; rv] ["out_hbm"]
              (nat_dedup [lb; rb; ob]) [ob] [] 1%Z (tss_sbuf_ssa_unpin sched) body)
  | _, _, _ => None
  end.

(** *** 5.2 Trainium Dual-Engine Single-Tile ([N = 128]) Contraction *)

Definition lower_trn_dual_engine_contraction
    (caps : tile_target_caps) (sched : tile_schedule_spec) (split : Z)
    (sym : string) (st : bound_pipeline_stage) (c : bound_contraction)
    : option tile_program :=
  match stage_buf st (bc_lhs_buf c), stage_buf st (bc_rhs_buf c), stage_buf st (bc_out_buf c) with
  | Some lb, Some rb, Some ob =>
      let m := bc_m c in let n := bc_n c in let k := bc_k c in
      let m_nat := Z.to_nat m in let n_nat := Z.to_nat n in let k_nat := Z.to_nat k in
      let tile_k : nat := trn_clamped_tile_k k in
      let tile_k_z := Z.of_nat tile_k in
      let out_dt := floating_to_tile_dtype caps (bc_out_dtype c) in
      let lv := buf_var lb in let rv := buf_var rb in
      let b0 : Z := 0%Z in
      let b1 : Z :=
        if (1 <=? split)%Z && (split <=? 4)%Z then 4%Z
        else if (5 <=? split)%Z && (split <=? 7)%Z then split
        else 4%Z in
      let t_bank : Z := if Z.eqb b1 7%Z then 6%Z else 7%Z in
      let b_k0 := tpb_init in
      let '(id_ar, b_k1) := tpb_alloc_2d b_k0 "a_raw" 128%nat tile_k TileBF16 false in
      let '(id_at, b_k2) := tpb_alloc_2d b_k1 "a_t" tile_k 128%nat TileBF16 false in
      let '(id_b0, b_k3) := tpb_alloc_2d b_k2 "b_0" tile_k 64%nat TileBF16 false in
      let '(id_b1, b_k4) := tpb_alloc_2d b_k3 "b_1" tile_k 64%nat TileBF16 false in
      let b_d0 := tpb_fork b_k4 in
      let '(id_c0, b_d1) := tpb_alloc_2d b_d0 "c_sbuf_0" 128%nat 64%nat out_dt false in
      let '(id_c1, b_d2) := tpb_alloc_2d b_d1 "c_sbuf_1" 128%nat 64%nat out_dt false in
      let m0 := TixVar "m0" in let m_cur := TixVar "m_cur" in
      let n0 := TixVar "n0" in let n1 := TixVar "n1" in
      let k0 := TixVar "k0" in let k_cur := TixVar "k_cur" in
      let k_body := [
        TsLet "k0" (TixMul (TixVar "ki") (TixConst tile_k_z));
        TsLet "k_cur" (TixMin (TixConst tile_k_z) (TixSub (TixConst k) k0));
        trn_tile_load_2d id_ar "a_raw" lb lv 128%nat tile_k m0 m_cur k0 k_cur [];
        TsTranspose t_bank "t_psum" (tile_var_ref id_at "a_t") (tile_var_ref id_ar "a_raw")
          128%nat tile_k TileBF16 false;
        trn_tile_load_2d id_b0 "b_0" rb rv tile_k 64%nat k0 k_cur n0 (TixConst 64%Z) [];
        trn_tile_load_2d id_b1 "b_1" rb rv tile_k 64%nat k0 k_cur n1 (TixConst 64%Z) [];
        TsContraction b0 (accum_var_ref b0 "c_psum_0")
          (tile_var_ref id_at "a_t") (tile_var_ref id_b0 "b_0")
          128%nat tile_k 64%nat TileBF16 (TamOnLoopIv "ki") false;
        TsContraction b1 (accum_var_ref b1 "c_psum_1")
          (tile_var_ref id_at "a_t") (tile_var_ref id_b1 "b_1")
          128%nat tile_k 64%nat TileBF16 (TamOnLoopIv "ki") false
      ] in
      let body := [
        TsAllocAccum b0 "c_psum_0" 128%nat 64%nat;
        TsAllocAccum b1 "c_psum_1" 128%nat 64%nat;
        TsAllocAccum t_bank "t_psum" tile_k 128%nat;
        TsFor "mi" (TixConst 0%Z) (TixConst (ceil_div_z m 128%Z)) (TixConst 1%Z) TlkParallel [
          TsLet "m0" (TixMul (TixVar "mi") (TixConst 128%Z));
          TsLet "m_cur" (TixMin (TixConst 128%Z) (TixSub (TixConst m) m0));
          TsFor "ni" (TixConst 0%Z) (TixConst (n / 128)%Z) (TixConst 1%Z) TlkParallel ([
            TsLet "n0" (TixMul (TixVar "ni") (TixConst 128%Z));
            TsLet "n1" (TixAdd n0 (TixConst 64%Z))
          ] ++ tpb_finish b_k4 [] [
            TsFor "ki" (TixConst 0%Z) (TixConst (ceil_div_z k tile_k_z)) (TixConst 1%Z) TlkReduce k_body
          ] ++ tpb_finish b_d2 [] [
            TsAccumDrain (tile_var_ref id_c0 "c_sbuf_0") b0 "c_psum_0" 128%nat 64%nat None false;
            TsAccumDrain (tile_var_ref id_c1 "c_sbuf_1") b1 "c_psum_1" 128%nat 64%nat None true;
            TsHbmStore (hbm_ref2 ob "out_hbm" m0 (TixAdd m0 m_cur) n0 (TixAdd n0 (TixConst 64%Z)))
                       (tile_ref2 id_c0 "c_sbuf_0" (TixConst 0%Z) m_cur (TixConst 0%Z) (TixConst 64%Z))
                       128%nat 64%nat;
            TsHbmStore (hbm_ref2 ob "out_hbm" m0 (TixAdd m0 m_cur) n1 (TixAdd n1 (TixConst 64%Z)))
                       (tile_ref2 id_c1 "c_sbuf_1" (TixConst 0%Z) m_cur (TixConst 0%Z) (TixConst 64%Z))
                       128%nat 64%nat
          ])
        ]
      ] in
      let hbm_decls := [
        mk_hbm_decl_static lb lv [m_nat; k_nat] (floating_to_tile_dtype caps (bc_lhs_dtype c)) false false;
        mk_hbm_decl_static rb rv [k_nat; n_nat] (floating_to_tile_dtype caps (bc_rhs_dtype c)) false false;
        mk_hbm_decl_static ob "out_hbm" [m_nat; n_nat] out_dt true true
      ] in
      Some (mk_tile_program sym (ttc_arch caps) hbm_decls [lv; rv] ["out_hbm"]
              (nat_dedup [lb; rb; ob]) [ob] [] 1%Z (tss_sbuf_ssa_unpin sched) body)
  | _, _, _ => None
  end.

(** *** 5.3 Canonical Trainium Contraction (GEMM / Transpose / BMM / GQA / LNC=2 / Epilogue) *)

Definition lower_trn_contraction_canonical
    (caps : tile_target_caps) (sched : tile_schedule_spec)
    (sym : string) (st : bound_pipeline_stage) (c : bound_contraction)
    : option tile_program :=
  let m := bc_m c in let n := bc_n c in let k := bc_k c in
  let bsz := bc_batch c in let nqh := bc_n_q_heads c in let nkvh := bc_n_kv_heads c in
  let trivial_epi := expr_is_trivial_carry (bc_dot_id c) (bsd_expr (bc_epilogue c)) in
  match stage_buf st (bc_lhs_buf c), stage_buf st (bc_rhs_buf c), stage_buf st (bc_out_buf c) with
  | Some lb, Some rb, Some ob =>
      let lnc_mode := tss_spmd_lnc2 sched && (bsz =? 1)%Z && (nqh =? 1)%Z in
      if lnc_mode && negb (String.eqb (ttc_arch caps) "nc_v3") then None
      else
      let tile_n : nat :=
        if bc_rhs_transposed c then 128%nat
        else if (n <=? 128)%Z then 128%nat else 512%nat in
      let tile_n_z := Z.of_nat tile_n in
      let tile_k : nat := trn_clamped_tile_k k in
      let tile_k_z := Z.of_nat tile_k in
      let out_dt := floating_to_tile_dtype caps (bc_out_dtype c) in
      let lhs_t := bc_lhs_transposed c in
      let rhs_t := bc_rhs_transposed c in
      let needs_t := negb lhs_t || rhs_t in
      let epi_expr := bsd_expr (bc_epilogue c) in
      let epi_clf := classify_load_index true false n in
      let epi_loads :=
        if trivial_epi then [] else dedup_load_keys (collect_expr_loads_raw epi_clf epi_expr) in
      let epi_s_params :=
        if trivial_epi then [] else nat_sort_dedup (collect_expr_param_floats_raw epi_expr) in
      let n_temps := if trivial_epi then 0%nat else Nat.max 2%nat (expr_temp_need epi_expr) in
      match map_option (fun lk => stage_buf st (dlk_buf lk)) epi_loads with
      | None => None
      | Some extra_ids =>
          let lv := buf_var lb in let rv := buf_var rb in
          let all_in_ids := nat_dedup (lb :: rb :: extra_ids) in
          let b_nat := Z.to_nat bsz in let nqh_nat := Z.to_nat nqh in
          let nkvh_nat := Z.to_nat nkvh in
          let m_nat := Z.to_nat m in let n_nat := Z.to_nat n in let k_nat := Z.to_nat k in
          let out_dims :=
            if (1 <? bsz)%Z && (1 <? nqh)%Z then [b_nat; nqh_nat; m_nat; n_nat]
            else if (1 <? bsz)%Z then [b_nat; m_nat; n_nat]
            else if (1 <? nqh)%Z then [nqh_nat; m_nat; n_nat]
            else [m_nat; n_nat] in
          let lhs_dims :=
            let mk := if lhs_t then [k_nat; m_nat] else [m_nat; k_nat] in
            if (1 <? bsz)%Z && (1 <? nqh)%Z then b_nat :: nqh_nat :: mk
            else if (1 <? bsz)%Z then b_nat :: mk
            else if (1 <? nqh)%Z then nqh_nat :: mk
            else mk in
          let rhs_dims :=
            let kn := if rhs_t then [n_nat; k_nat] else [k_nat; n_nat] in
            if (1 <? bsz)%Z && (1 <? nqh)%Z then b_nat :: nkvh_nat :: kn
            else if (1 <? bsz)%Z then b_nat :: kn
            else if (1 <? nqh)%Z then nkvh_nat :: kn
            else kn in
          let lhs_pref :=
            if (1 <? bsz)%Z && (1 <? nqh)%Z then [TisIndex (TixVar "bi"); TisIndex (TixVar "qh")]
            else if (1 <? bsz)%Z then [TisIndex (TixVar "bi")]
            else if (1 <? nqh)%Z then [TisIndex (TixVar "qh")]
            else [] in
          let rhs_pref :=
            if (1 <? bsz)%Z && (1 <? nqh)%Z then [TisIndex (TixVar "bi"); TisIndex (TixVar "kvh")]
            else if (1 <? bsz)%Z then [TisIndex (TixVar "bi")]
            else if (1 <? nqh)%Z then [TisIndex (TixVar "kvh")]
            else [] in
          let b_top0 := tpb_init in
          let '(id_bar, b_top1) :=
            if lnc_mode then tpb_alloc_2d b_top0 "barrier_sbuf" 128%nat 1%nat TileF32 false
            else (0%nat, b_top0) in
          let b_k0 := tpb_fork b_top1 in
          let '(id_ar, b_k1) :=
            if lhs_t then (0%nat, b_k0)
            else tpb_alloc_2d b_k0 "a_raw" 128%nat tile_k TileBF16 false in
          let '(id_at, b_k2) := tpb_alloc_2d b_k1 "a_t" tile_k 128%nat TileBF16 false in
          let '(id_br, b_k3) :=
            if rhs_t then tpb_alloc_2d b_k2 "b_raw" 128%nat tile_k TileBF16 false
            else (0%nat, b_k2) in
          let '(id_bt, b_k4) := tpb_alloc_2d b_k3 "b_tile" tile_k tile_n TileBF16 false in
          let b_e0 := tpb_fork b_k4 in
          let c_dt := if trivial_epi then out_dt else TileF32 in
          let '(id_c,  b_e1) := tpb_alloc_2d b_e0 "c_sbuf" 128%nat tile_n c_dt false in
          let '(lbs,   b_e2) := trn_alloc_dag_loads b_e1 0%nat 128%nat tile_n epi_loads in
          let '(tmps,  b_e3) := tpb_alloc_temps_aux b_e2 0%nat n_temps 128%nat tile_n false in
          let need_cast := negb trivial_epi && tile_dtype_is_bf16b out_dt in
          let '(id_co, b_e4) :=
            if need_cast then tpb_alloc_2d b_e3 "c_out_bf" 128%nat tile_n TileBF16 false
            else (0%nat, b_e3) in
          let m0 := TixVar "m0" in let m_cur := TixVar "m_cur" in
          let n0 := TixVar "n0" in let n_cur := TixVar "n_cur" in
          let k0 := TixVar "k0" in let k_cur := TixVar "k_cur" in
          let load_a :=
            if lhs_t then
              [trn_tile_load_2d id_at "a_t" lb lv tile_k 128%nat k0 k_cur m0 m_cur lhs_pref]
            else
              [trn_tile_load_2d id_ar "a_raw" lb lv 128%nat tile_k m0 m_cur k0 k_cur lhs_pref;
               TsTranspose 7%Z "t_psum" (tile_var_ref id_at "a_t")
                 (tile_var_ref id_ar "a_raw") 128%nat tile_k TileBF16 false] in
          let load_b :=
            if rhs_t then
              [trn_tile_load_2d id_br "b_raw" rb rv 128%nat tile_k n0 n_cur k0 k_cur rhs_pref;
               TsTranspose 7%Z "t_psum" (tile_var_ref id_bt "b_tile")
                 (tile_var_ref id_br "b_raw") 128%nat tile_k TileBF16 false]
            else
              [trn_tile_load_2d id_bt "b_tile" rb rv tile_k tile_n k0 k_cur n0 n_cur rhs_pref] in
          let k_body := [
            TsLet "k0" (TixMul (TixVar "ki") (TixConst tile_k_z));
            TsLet "k_cur" (TixMin (TixConst tile_k_z) (TixSub (TixConst k) k0))
          ] ++ load_a ++ load_b ++ [
            TsContraction 0%Z (accum_var_ref 0%Z "c_psum")
              (tile_var_ref id_at "a_t") (tile_var_ref id_bt "b_tile")
              128%nat tile_k tile_n TileBF16 (TamOnLoopIv "ki") false
          ] in
          let epi_opt :=
            if trivial_epi then Some (id_c, "c_sbuf", [])
            else
              match trn_emit_dag_load_stmts st 128%nat tile_n 0%Z m0 m_cur n0 n_cur
                      (TixConst 0%Z) (TixConst 0%Z) lhs_pref lbs with
              | None => None
              | Some ld_stmts =>
                  let denv := mk_trn_dag_env epi_clf
                                (map (fun lb => (tlb_key lb, (tlb_tid lb, tlb_var lb))) lbs)
                                [] [(bc_dot_id c, (id_c, "c_sbuf"))] tmps [] in
                  match compile_expr_trn denv 0%nat epi_expr, tmps with
                  | Some estmts, (t0_id, t0_v) :: _ =>
                      Some (t0_id, t0_v, ld_stmts ++ estmts)
                  | _, _ => None
                  end
              end in
          match epi_opt with
          | None => None
          | Some (res_id, res_v, epi_stmts) =>
              let store_stmts :=
                if need_cast then
                  [TsElemUnaryExact
                     (tile_ref2 id_co "c_out_bf" (TixConst 0%Z) m_cur (TixConst 0%Z) n_cur)
                     (tile_ref2 res_id res_v (TixConst 0%Z) m_cur (TixConst 0%Z) n_cur)
                     (TileUnaryCast TileBF16) false None;
                   TsHbmStore (hbm_ref_pref ob "out_hbm" lhs_pref m0 (TixAdd m0 m_cur) n0 (TixAdd n0 n_cur))
                              (tile_ref2 id_co "c_out_bf" (TixConst 0%Z) m_cur (TixConst 0%Z) n_cur)
                              128%nat tile_n]
                else
                  [TsHbmStore (hbm_ref_pref ob "out_hbm" lhs_pref m0 (TixAdd m0 m_cur) n0 (TixAdd n0 n_cur))
                              (tile_ref2 res_id res_v (TixConst 0%Z) m_cur (TixConst 0%Z) n_cur)
                              128%nat tile_n] in
              let n_loop :=
                TsFor "ni" (TixConst 0%Z) (TixConst (ceil_div_z n tile_n_z)) (TixConst 1%Z) TlkParallel ([
                  TsLet "n0" (TixMul (TixVar "ni") (TixConst tile_n_z));
                  TsLet "n_cur" (TixMin (TixConst tile_n_z) (TixSub (TixConst n) n0))
                ] ++ tpb_finish b_k4 [] [
                  TsFor "ki" (TixConst 0%Z) (TixConst (ceil_div_z k tile_k_z)) (TixConst 1%Z) TlkReduce k_body
                ] ++ tpb_finish b_e4 [] ([
                  TsAccumDrain (tile_var_ref id_c "c_sbuf") 0%Z "c_psum" 128%nat tile_n None false
                ] ++ epi_stmts ++ store_stmts)) in
              let m_loop :=
                if lnc_mode then
                  let m_half := (m / 2)%Z in
                  [TsLet "cid" (TixProgramId 0%nat);
                   TsIf (TcondCmp TcmpEq (TixVar "cid") (TixConst 0%Z))
                     [TsLet "m_start" (TixConst 0%Z); TsLet "m_slice" (TixConst m_half)]
                     [TsLet "m_start" (TixConst m_half); TsLet "m_slice" (TixConst (m - m_half)%Z)];
                   TsLet "m_tiles" (TixFloorDiv (TixAdd (TixVar "m_slice") (TixConst 127%Z)) (TixConst 128%Z));
                   TsFor "mi" (TixConst 0%Z) (TixVar "m_tiles") (TixConst 1%Z) TlkParallel [
                     TsLet "m0" (TixAdd (TixVar "m_start") (TixMul (TixVar "mi") (TixConst 128%Z)));
                     TsLet "m_cur" (TixMin (TixConst 128%Z)
                                      (TixSub (TixAdd (TixVar "m_start") (TixVar "m_slice")) m0));
                     n_loop
                   ];
                   TsCoreBarrier (Some (id_bar, "barrier_sbuf"))]
                else
                  [TsFor "mi" (TixConst 0%Z) (TixConst (ceil_div_z m 128%Z)) (TixConst 1%Z) TlkParallel [
                     TsLet "m0" (TixMul (TixVar "mi") (TixConst 128%Z));
                     TsLet "m_cur" (TixMin (TixConst 128%Z) (TixSub (TixConst m) m0));
                     n_loop
                   ]] in
              let wrapped :=
                let with_qh :=
                  if (1 <? nqh)%Z then
                    [TsFor "qh" (TixConst 0%Z) (TixConst nqh) (TixConst 1%Z) TlkParallel
                       (TsLet "kvh" (TixFloorDiv (TixVar "qh") (TixConst (bc_group_ratio c))) :: m_loop)]
                  else m_loop in
                if (1 <? bsz)%Z then
                  [TsFor "bi" (TixConst 0%Z) (TixConst bsz) (TixConst 1%Z) TlkParallel with_qh]
                else with_qh in
              let psums :=
                TsAllocAccum 0%Z "c_psum" 128%nat tile_n ::
                (if needs_t then [TsAllocAccum 7%Z "t_psum" tile_k 128%nat] else []) in
              let extra_decls :=
                flat_map (fun lb =>
                  match stage_buf st (dlk_buf (tlb_key lb)) with
                  | Some hid =>
                      let sh := match dlk_kind (tlb_key lb) with
                                | DlkRowBcast => [1%nat; n_nat]
                                | _ => out_dims end in
                      [mk_hbm_decl_static hid (buf_var hid) sh
                         (floating_to_tile_dtype caps (dlk_fmt (tlb_key lb))) false false]
                  | None => []
                  end) lbs in
              let hbm_decls :=
                [mk_hbm_decl_static lb lv lhs_dims (floating_to_tile_dtype caps (bc_lhs_dtype c)) false false;
                 mk_hbm_decl_static rb rv rhs_dims (floating_to_tile_dtype caps (bc_rhs_dtype c)) false false] ++
                extra_decls ++
                [mk_hbm_decl_static ob "out_hbm" out_dims out_dt true true] in
              let params := map buf_var all_in_ids ++ map scalar_param_var epi_s_params in
              Some (mk_tile_program sym (ttc_arch caps) hbm_decls params ["out_hbm"]
                      (nat_dedup (all_in_ids ++ [ob])) [ob] []
                      (if lnc_mode then 2%Z else 1%Z) (tss_sbuf_ssa_unpin sched)
                      (tpb_finish b_top1 psums wrapped))
          end
      end
  | _, _, _ => None
  end.

Definition lower_trn_contraction
    (caps : tile_target_caps) (sched : tile_schedule_spec)
    (sym : string) (st : bound_pipeline_stage) (c : bound_contraction)
    : option tile_program :=
  if negb (contraction_dims_posb c) then None
  else
  let trivial_epi := expr_is_trivial_carry (bc_dot_id c) (bsd_expr (bc_epilogue c)) in
  let is_fp8 :=
    tss_fp8_double_row sched ||
    (floating_format_eqb (bc_lhs_dtype c) Float8E4M3FN &&
     floating_format_eqb (bc_rhs_dtype c) Float8E4M3FN) in
  if is_fp8 && (bc_batch c =? 1)%Z && (bc_n_q_heads c =? 1)%Z &&
     negb (bc_rhs_transposed c) && trivial_epi then
    lower_trn_fp8_double_row_contraction caps sched sym st c
  else
  match tss_dual_engine_split sched with
  | Some sp =>
      if (bc_batch c =? 1)%Z && (bc_n_q_heads c =? 1)%Z &&
         negb (bc_lhs_transposed c) && negb (bc_rhs_transposed c) &&
         negb (tss_spmd_lnc2 sched) && trivial_epi && (bc_n c =? 128)%Z then
        lower_trn_dual_engine_contraction caps sched sp sym st c
      else
        lower_trn_contraction_canonical caps sched sym st c
  | None =>
      lower_trn_contraction_canonical caps sched sym st c
  end.


(** *** 5.4 Trainium RowReduce Lowerers (RMSNorm & Online Softmax) *)

Definition lower_trn_row_norm
    (caps : tile_target_caps) (sched : tile_schedule_spec)
    (sym : string) (st : bound_pipeline_stage) (r : bound_row_reduce)
    : option tile_program :=
  if negb (row_reduce_dims_posb r) then None
  else
  match stage_buf st (brr_input_buf r),
        stage_buf_opt st (brr_residual_buf r),
        stage_buf_opt st (brr_weight_buf r),
        stage_buf st (brr_out_buf r),
        stage_buf_opt st (brr_residual_out_buf r) with
  | Some ib, Some rb_opt, Some wb_opt, Some ob, Some rob_opt =>
      let m := brr_m r in let n := brr_n r in
      let m_nat := Z.to_nat m in let n_nat := Z.to_nat n in
      let out_dt := floating_to_tile_dtype caps (brr_out_dtype r) in
      let in_dt := floating_to_tile_dtype caps (brr_input_dtype r) in
      let eps_sv :=
        match brr_eps_bits r with
        | Some bits =>
            match fp32_bits_to_trn_scalar bits with
            | Some sv => sv
            | None => TscSci 1%Z (-6)%Z
            end
        | None => TscSci 1%Z (-6)%Z
        end in
      let inv_n_sv := TscRatio 1%Z n in
      let in_ids :=
        nat_dedup (ib :: (match rb_opt with Some b => [b] | None => [] end) ++
                         (match wb_opt with Some w => [w] | None => [] end)) in
      let out_ids := ob :: match rob_opt with Some ro => [ro] | None => [] end in
      let params := map buf_var in_ids in
      let iv := buf_var ib in
      let hbm_decls :=
        [mk_hbm_decl_static ib iv [m_nat; n_nat] in_dt false false] ++
        (match rb_opt with
         | Some rb =>
             if Nat.eqb rb ib then []
             else [mk_hbm_decl_static rb (buf_var rb) [m_nat; n_nat] in_dt false false]
         | None => []
         end) ++
        (match wb_opt with
         | Some wb => [mk_hbm_decl_static wb (buf_var wb) [1%nat; n_nat] in_dt false false]
         | None => []
         end) ++
        [mk_hbm_decl_static ob "out_hbm" [m_nat; n_nat] out_dt true true] ++
        (match rob_opt with
         | Some rob => [mk_hbm_decl_static rob "res_out_hbm" [m_nat; n_nat] in_dt true true]
         | None => []
         end) in
      let ret_vars :=
        "out_hbm" :: match rob_opt with Some _ => ["res_out_hbm"] | None => [] end in
      let fast_full_row : bool :=
        (match rob_opt with None => true | Some _ => false end) &&
        (m mod 128 =? 0)%Z && (128 <=? n)%Z && (n <=? 4096)%Z && (n mod 128 =? 0)%Z in
      if fast_full_row then
        let b_w0 := tpb_init in
        let '(id_wb, b_wb, hoist_w_stmts) :=
          match wb_opt with
          | Some wb =>
              let '(id_ws, bw1) := tpb_alloc_2d b_w0 "w_s" 1%nat n_nat in_dt false in
              let b_wb0 := tpb_fork bw1 in
              let '(id_wb, b_wb1) := tpb_alloc_2d b_wb0 "w_b" 128%nat n_nat in_dt false in
              (id_wb, b_wb1,
               tpb_finish bw1 [] [
                 TsHbmLoad (tile_var_ref id_ws "w_s")
                           (hbm_ref2 wb (buf_var wb) (TixConst 0%Z) (TixConst 1%Z) (TixConst 0%Z) (TixConst n))
                           1%nat n_nat false;
                 TsBroadcastRow (tile_var_ref id_wb "w_b") (tile_var_ref id_ws "w_s") 128%nat n_nat in_dt
               ])
          | None => (0%nat, b_w0, [])
          end in
        let b_m0 := tpb_fork b_wb in
        let '(id_x,   b_m1) := tpb_alloc_2d b_m0 "x_sbuf" 128%nat n_nat in_dt false in
        let '(id_res, b_m2) :=
          match rb_opt with
          | Some _ => tpb_alloc_2d b_m1 "res_sbuf" 128%nat n_nat in_dt false
          | None => (0%nat, b_m1)
          end in
        let '(id_sq,  b_m3) := tpb_alloc_2d b_m2 "sq_sbuf" 128%nat n_nat in_dt false in
        let '(id_ss,  b_m4) := tpb_alloc_2d b_m3 "s_sum" 128%nat 1%nat TileF32 false in
        let '(id_inv, b_m5) := tpb_alloc_2d b_m4 "inv_rms" 128%nat 1%nat TileF32 false in
        let '(id_y,   b_m6) := tpb_alloc_2d b_m5 "y_sbuf" 128%nat n_nat out_dt false in
        let m0 := TixVar "m0" in
        let load_x_fast :=
          match rb_opt with
          | None =>
              [TsHbmLoad (tile_var_ref id_x "x_sbuf")
                         (hbm_ref2 ib iv m0 (TixAdd m0 (TixConst 128%Z)) (TixConst 0%Z) (TixConst n))
                         128%nat n_nat false]
          | Some rb =>
              [TsHbmLoad (tile_var_ref id_x "x_sbuf")
                         (hbm_ref2 ib iv m0 (TixAdd m0 (TixConst 128%Z)) (TixConst 0%Z) (TixConst n))
                         128%nat n_nat false;
               TsHbmLoad (tile_var_ref id_res "res_sbuf")
                         (hbm_ref2 rb (buf_var rb) m0 (TixAdd m0 (TixConst 128%Z)) (TixConst 0%Z) (TixConst n))
                         128%nat n_nat false;
               TsElemBinary (tile_var_ref id_x "x_sbuf")
                 (tile_var_ref id_x "x_sbuf") (tile_var_ref id_res "res_sbuf") TileBinAdd None]
          end in
        let scale_y_fast :=
          match wb_opt with
          | Some _ =>
              [TsElemScalar (tile_var_ref id_y "y_sbuf") (tile_var_ref id_x "x_sbuf")
                 TileBinMul (TscRef (tile_var_ref id_inv "inv_rms")) None false None;
               TsElemBinary (tile_var_ref id_y "y_sbuf")
                 (tile_var_ref id_y "y_sbuf") (tile_var_ref id_wb "w_b") TileBinMul None]
          | None =>
              [TsElemScalar (tile_var_ref id_y "y_sbuf") (tile_var_ref id_x "x_sbuf")
                 TileBinMul (TscRef (tile_var_ref id_inv "inv_rms")) None false None]
          end in
        let mi_body :=
          tpb_finish b_m6 []
            (TsLet "m0" (TixMul (TixVar "mi") (TixConst 128%Z)) ::
             load_x_fast ++ [
               (* Unfused sq + reduce so TileOptPasses.pass_peephole_fuse fuses into TsActReduce TactSquare. *)
               TsElemBinary (tile_var_ref id_sq "sq_sbuf")
                 (tile_var_ref id_x "x_sbuf") (tile_var_ref id_x "x_sbuf") TileBinMul None;
               TsRowReduce (tile_var_ref id_ss "s_sum") (tile_var_ref id_sq "sq_sbuf")
                 TileRedAdd 1%nat 128%nat n_nat;
               TsElemScalar (tile_var_ref id_ss "s_sum") (tile_var_ref id_ss "s_sum")
                 TileBinMul inv_n_sv (Some (TileBinAdd, eps_sv)) false None;
               TsElemLut (tile_var_ref id_inv "inv_rms") (tile_var_ref id_ss "s_sum")
                 TileLutRsqrt None None false None
             ] ++ scale_y_fast ++ [
               TsHbmStore (hbm_ref2 ob "out_hbm" m0 (TixAdd m0 (TixConst 128%Z)) (TixConst 0%Z) (TixConst n))
                          (tile_var_ref id_y "y_sbuf") 128%nat n_nat
             ]) in
        let body :=
          tpb_finish b_wb hoist_w_stmts [
            TsFor "mi" (TixConst 0%Z) (TixConst (m / 128)%Z) (TixConst 1%Z) TlkParallel mi_body
          ] in
        Some (mk_tile_program sym (ttc_arch caps) hbm_decls params ret_vars
                (nat_dedup (in_ids ++ out_ids)) out_ids [] 1%Z (tss_sbuf_ssa_unpin sched) body)
      else
        let tile_n : nat := if (n <=? 128)%Z then 128%nat else 512%nat in
        let tile_n_z := Z.of_nat tile_n in
        let b_m0 := tpb_init in
        let '(id_ts,  b_m1) := tpb_alloc_2d b_m0 "tot_sum" 128%nat 1%nat TileF32 true in
        let '(id_rms, b_m2) := tpb_alloc_2d b_m1 "rms_sbuf" 128%nat 1%nat TileF32 false in
        let '(id_inv, b_m3) := tpb_alloc_2d b_m2 "inv_rms" 128%nat 1%nat TileF32 false in
        let b_p10 := tpb_fork b_m3 in
        let '(id_x1,  b_p11) := tpb_alloc_2d b_p10 "x_sbuf" 128%nat tile_n TileF32 false in
        let '(id_r1,  b_p12) :=
          match rb_opt with
          | Some _ => tpb_alloc_2d b_p11 "res_sbuf" 128%nat tile_n TileF32 false
          | None => (0%nat, b_p11)
          end in
        let '(id_sq,  b_p13) := tpb_alloc_2d b_p12 "sq_sbuf" 128%nat tile_n TileF32 false in
        let '(id_ps,  b_p14) := tpb_alloc_2d b_p13 "part_sum" 128%nat 1%nat TileF32 false in
        let b_p20 := tpb_fork b_p14 in
        let '(id_x2,  b_p21) := tpb_alloc_2d b_p20 "x_sbuf_2" 128%nat tile_n TileF32 false in
        let '(id_r2,  b_p22) :=
          match rb_opt with
          | Some _ => tpb_alloc_2d b_p21 "res_sbuf_2" 128%nat tile_n TileF32 false
          | None => (0%nat, b_p21)
          end in
        let '(id_g,   b_p23) :=
          match wb_opt with
          | Some _ => tpb_alloc_2d b_p22 "g_sbuf" 1%nat tile_n TileF32 false
          | None => (0%nat, b_p22)
          end in
        let '(id_gb,  b_p24) :=
          match wb_opt with
          | Some _ => tpb_alloc_2d b_p23 "g_bcast" 128%nat tile_n TileF32 false
          | None => (0%nat, b_p23)
          end in
        let '(id_y,   b_p25) := tpb_alloc_2d b_p24 "y_sbuf" 128%nat tile_n TileF32 false in
        let need_bf := tile_dtype_is_bf16b out_dt in
        let '(id_ybf, b_p26) :=
          if need_bf then tpb_alloc_2d b_p25 "y_bf" 128%nat tile_n TileBF16 false
          else (0%nat, b_p25) in
        let need_res_bf :=
          match rob_opt with
          | Some _ => tile_dtype_is_bf16b in_dt
          | None => false
          end in
        let '(id_rbf, b_p27) :=
          if need_res_bf then tpb_alloc_2d b_p26 "res_bf" 128%nat tile_n TileBF16 false
          else (0%nat, b_p26) in
        let m0 := TixVar "m0" in let m_cur := TixVar "m_cur" in
        let n0 := TixVar "n0" in let n_cur := TixVar "n_cur" in
        let load_and_add (idx_x : nat) (vx : string) (idx_r : nat) (vr : string) :=
          match rb_opt with
          | None =>
              [trn_tile_load_2d idx_x vx ib iv 128%nat tile_n m0 m_cur n0 n_cur []]
          | Some rb =>
              [trn_tile_load_2d idx_x vx ib iv 128%nat tile_n m0 m_cur n0 n_cur [];
               trn_tile_load_2d idx_r vr rb (buf_var rb) 128%nat tile_n m0 m_cur n0 n_cur [];
               TsElemBinary (tile_var_ref idx_x vx)
                 (tile_var_ref idx_x vx) (tile_var_ref idx_r vr) TileBinAdd None]
          end in
        let apply_w :=
          match wb_opt with
          | None => []
          | Some wb =>
              [trn_tile_load_row1 id_g "g_sbuf" wb (buf_var wb) tile_n (TixConst 0%Z) n0 n_cur;
               TsBroadcastRow (tile_var_ref id_gb "g_bcast") (tile_var_ref id_g "g_sbuf") 128%nat tile_n TileF32;
               TsElemBinary
                 (tile_ref2 id_y "y_sbuf" (TixConst 0%Z) m_cur (TixConst 0%Z) n_cur)
                 (tile_ref2 id_y "y_sbuf" (TixConst 0%Z) m_cur (TixConst 0%Z) n_cur)
                 (tile_ref2 id_gb "g_bcast" (TixConst 0%Z) m_cur (TixConst 0%Z) n_cur)
                 TileBinMul None]
          end in
        let store_res_out :=
          match rob_opt with
          | Some rob =>
              if need_res_bf then
                [TsElemUnaryExact
                   (tile_ref2 id_rbf "res_bf" (TixConst 0%Z) m_cur (TixConst 0%Z) n_cur)
                   (tile_ref2 id_x2 "x_sbuf_2" (TixConst 0%Z) m_cur (TixConst 0%Z) n_cur)
                   (TileUnaryCast TileBF16) false None;
                 TsHbmStore (hbm_ref2 rob "res_out_hbm" m0 (TixAdd m0 m_cur) n0 (TixAdd n0 n_cur))
                            (tile_ref2 id_rbf "res_bf" (TixConst 0%Z) m_cur (TixConst 0%Z) n_cur)
                            128%nat tile_n]
              else
                [TsHbmStore (hbm_ref2 rob "res_out_hbm" m0 (TixAdd m0 m_cur) n0 (TixAdd n0 n_cur))
                            (tile_ref2 id_x2 "x_sbuf_2" (TixConst 0%Z) m_cur (TixConst 0%Z) n_cur)
                            128%nat tile_n]
          | None => []
          end in
        let store_y :=
          if need_bf then
            [TsElemUnaryExact
               (tile_ref2 id_ybf "y_bf" (TixConst 0%Z) m_cur (TixConst 0%Z) n_cur)
               (tile_ref2 id_y "y_sbuf" (TixConst 0%Z) m_cur (TixConst 0%Z) n_cur)
               (TileUnaryCast TileBF16) false None;
             TsHbmStore (hbm_ref2 ob "out_hbm" m0 (TixAdd m0 m_cur) n0 (TixAdd n0 n_cur))
                        (tile_ref2 id_ybf "y_bf" (TixConst 0%Z) m_cur (TixConst 0%Z) n_cur)
                        128%nat tile_n]
          else
            [TsHbmStore (hbm_ref2 ob "out_hbm" m0 (TixAdd m0 m_cur) n0 (TixAdd n0 n_cur))
                        (tile_ref2 id_y "y_sbuf" (TixConst 0%Z) m_cur (TixConst 0%Z) n_cur)
                        128%nat tile_n] in
        let body := [
          TsFor "mi" (TixConst 0%Z) (TixConst (ceil_div_z m 128%Z)) (TixConst 1%Z) TlkParallel
            (tpb_finish b_m3 [] ([
              TsLet "m0" (TixMul (TixVar "mi") (TixConst 128%Z));
              TsLet "m_cur" (TixMin (TixConst 128%Z) (TixSub (TixConst m) m0))
            ] ++ tpb_finish b_p14 [] [
              TsFor "ni" (TixConst 0%Z) (TixConst (ceil_div_z n tile_n_z)) (TixConst 1%Z) TlkSequential ([
                TsLet "n0" (TixMul (TixVar "ni") (TixConst tile_n_z));
                TsLet "n_cur" (TixMin (TixConst tile_n_z) (TixSub (TixConst n) n0))
              ] ++ load_and_add id_x1 "x_sbuf" id_r1 "res_sbuf" ++ [
                TsElemBinary (tile_var_ref id_sq "sq_sbuf")
                  (tile_var_ref id_x1 "x_sbuf") (tile_var_ref id_x1 "x_sbuf") TileBinMul None;
                TsRowReduce (tile_var_ref id_ps "part_sum") (tile_var_ref id_sq "sq_sbuf")
                  TileRedAdd 1%nat 128%nat tile_n;
                TsElemBinary (tile_var_ref id_ts "tot_sum")
                  (tile_var_ref id_ts "tot_sum") (tile_var_ref id_ps "part_sum") TileBinAdd None
              ])
            ] ++ [
              TsElemScalar (tile_var_ref id_rms "rms_sbuf") (tile_var_ref id_ts "tot_sum")
                TileBinMul inv_n_sv (Some (TileBinAdd, eps_sv)) false None;
              TsElemLut (tile_var_ref id_inv "inv_rms") (tile_var_ref id_rms "rms_sbuf")
                TileLutRsqrt None None false None
            ] ++ tpb_finish b_p27 [] [
              TsFor "ni" (TixConst 0%Z) (TixConst (ceil_div_z n tile_n_z)) (TixConst 1%Z) TlkParallel ([
                TsLet "n0" (TixMul (TixVar "ni") (TixConst tile_n_z));
                TsLet "n_cur" (TixMin (TixConst tile_n_z) (TixSub (TixConst n) n0))
              ] ++ load_and_add id_x2 "x_sbuf_2" id_r2 "res_sbuf_2" ++ store_res_out ++ [
                TsElemScalar (tile_var_ref id_y "y_sbuf") (tile_var_ref id_x2 "x_sbuf_2")
                  TileBinMul (TscRef (tile_var_ref id_inv "inv_rms")) None false None
              ] ++ apply_w ++ store_y)
            ]))
        ] in
        Some (mk_tile_program sym (ttc_arch caps) hbm_decls params ret_vars
                (nat_dedup (in_ids ++ out_ids)) out_ids [] 1%Z (tss_sbuf_ssa_unpin sched) body)
  | _, _, _, _, _ => None
  end.

Definition lower_trn_row_softmax
    (caps : tile_target_caps) (sched : tile_schedule_spec)
    (sym : string) (st : bound_pipeline_stage) (r : bound_row_reduce)
    : option tile_program :=
  if negb (row_reduce_dims_posb r) then None
  else
  match stage_buf st (brr_input_buf r), stage_buf st (brr_out_buf r) with
  | Some ib, Some ob =>
      let m := brr_m r in let n := brr_n r in
      let m_nat := Z.to_nat m in let n_nat := Z.to_nat n in
      let in_dt := floating_to_tile_dtype caps (brr_input_dtype r) in
      let out_dt := floating_to_tile_dtype caps (brr_out_dtype r) in
      let need_bf := tile_dtype_is_bf16b out_dt in
      let scale_opt :=
        match brr_scale_bits r with
        | Some bits => fp32_bits_to_trn_scalar bits
        | None => None
        end in
      let neg_big := TscSci (-1)%Z 30%Z in
      let iv := buf_var ib in
      let hbm_decls := [
        mk_hbm_decl_static ib iv [m_nat; n_nat] in_dt false false;
        mk_hbm_decl_static ob "out_hbm" [m_nat; n_nat] out_dt true true
      ] in
      let fast_full_row : bool :=
        (m mod 128 =? 0)%Z && (128 <=? n)%Z && (n <=? 2048)%Z && (n mod 128 =? 0)%Z in
      if fast_full_row then
        let b_m0 := tpb_init in
        let '(id_x,    b_m1) := tpb_alloc_2d b_m0 "x_sbuf" 128%nat n_nat TileF32 false in
        let '(id_m,    b_m2) := tpb_alloc_2d b_m1 "m_tile" 128%nat 1%nat TileF32 false in
        let '(id_sh,   b_m3) := tpb_alloc_2d b_m2 "shifted" 128%nat n_nat TileF32 false in
        let '(id_exp,  b_m4) := tpb_alloc_2d b_m3 "exp_sbuf" 128%nat n_nat TileF32 false in
        let '(id_l,    b_m5) := tpb_alloc_2d b_m4 "l_tile" 128%nat 1%nat TileF32 false in
        let '(id_invl, b_m6) := tpb_alloc_2d b_m5 "inv_l" 128%nat 1%nat TileF32 false in
        let '(id_obf,  b_m7) :=
          if need_bf then tpb_alloc_2d b_m6 "out_bf" 128%nat n_nat TileBF16 false
          else (0%nat, b_m6) in
        let m0 := TixVar "m0" in
        let maybe_scale :=
          match scale_opt with
          | Some sv => [TsElemScalar (tile_var_ref id_x "x_sbuf") (tile_var_ref id_x "x_sbuf")
                          TileBinMul sv None false None]
          | None => []
          end in
        let store_y :=
          if need_bf then
            [TsElemUnaryExact (tile_var_ref id_obf "out_bf") (tile_var_ref id_exp "exp_sbuf")
               (TileUnaryCast TileBF16) false None;
             TsHbmStore (hbm_ref2 ob "out_hbm" m0 (TixAdd m0 (TixConst 128%Z)) (TixConst 0%Z) (TixConst n))
                        (tile_var_ref id_obf "out_bf") 128%nat n_nat]
          else
            [TsHbmStore (hbm_ref2 ob "out_hbm" m0 (TixAdd m0 (TixConst 128%Z)) (TixConst 0%Z) (TixConst n))
                        (tile_var_ref id_exp "exp_sbuf") 128%nat n_nat] in
        let body := [
          TsFor "mi" (TixConst 0%Z) (TixConst (m / 128)%Z) (TixConst 1%Z) TlkParallel
            (tpb_finish b_m7 [] ([
              TsLet "m0" (TixMul (TixVar "mi") (TixConst 128%Z));
              TsHbmLoad (tile_var_ref id_x "x_sbuf")
                        (hbm_ref2 ib iv m0 (TixAdd m0 (TixConst 128%Z)) (TixConst 0%Z) (TixConst n))
                        128%nat n_nat false
            ] ++ maybe_scale ++ [
              TsRowReduce (tile_var_ref id_m "m_tile") (tile_var_ref id_x "x_sbuf")
                TileRedMax 1%nat 128%nat n_nat;
              (* Unfused sub + exp + sum so TileOptPasses.pass_peephole_fuse fuses into TsActReduce TactExp. *)
              TsElemScalar (tile_var_ref id_sh "shifted") (tile_var_ref id_x "x_sbuf")
                TileBinSub (TscRef (tile_var_ref id_m "m_tile")) None false None;
              TsElemLut (tile_var_ref id_exp "exp_sbuf") (tile_var_ref id_sh "shifted")
                TileLutExp None None false None;
              TsRowReduce (tile_var_ref id_l "l_tile") (tile_var_ref id_exp "exp_sbuf")
                TileRedAdd 1%nat 128%nat n_nat;
              TsElemLut (tile_var_ref id_invl "inv_l") (tile_var_ref id_l "l_tile")
                TileLutRecip None None true None;
              TsElemScalar (tile_var_ref id_exp "exp_sbuf") (tile_var_ref id_exp "exp_sbuf")
                TileBinMul (TscRef (tile_var_ref id_invl "inv_l")) None false None
            ] ++ store_y))
        ] in
        Some (mk_tile_program sym (ttc_arch caps) hbm_decls [iv] ["out_hbm"]
                (nat_dedup [ib; ob]) [ob] [] 1%Z (tss_sbuf_ssa_unpin sched) body)
      else
        let tile_n : nat := 128%nat in
        let tile_n_z := 128%Z in
        let b_m0 := tpb_init in
        let '(id_mrun, b_m1) := tpb_alloc_2d b_m0 "m_run" 128%nat 1%nat TileF32 true in
        let '(id_lr,   b_m2) := tpb_alloc_2d b_m1 "l_run" 128%nat 1%nat TileF32 true in
        let '(id_invl, b_m3) := tpb_alloc_2d b_m2 "inv_l" 128%nat 1%nat TileF32 false in
        let b_p10 := tpb_fork b_m3 in
        let '(id_x1,   b_p11) := tpb_alloc_2d b_p10 "x_sbuf" 128%nat tile_n TileF32 false in
        let '(id_sh1,  b_p12) := tpb_alloc_2d b_p11 "shifted" 128%nat tile_n TileF32 false in
        let '(id_exp1, b_p13) := tpb_alloc_2d b_p12 "exp_sbuf" 128%nat tile_n TileF32 false in
        let '(id_mcur, b_p14) := tpb_alloc_2d b_p13 "m_cur_buf" 128%nat 1%nat TileF32 false in
        let '(id_mnew, b_p15) := tpb_alloc_2d b_p14 "m_new" 128%nat 1%nat TileF32 false in
        let '(id_mdif, b_p16) := tpb_alloc_2d b_p15 "m_diff" 128%nat 1%nat TileF32 false in
        let '(id_alp,  b_p17) := tpb_alloc_2d b_p16 "alpha" 128%nat 1%nat TileF32 false in
        let '(id_lt,   b_p18) := tpb_alloc_2d b_p17 "l_tile" 128%nat 1%nat TileF32 false in
        let b_p20 := tpb_fork b_p18 in
        let '(id_x2,   b_p21) := tpb_alloc_2d b_p20 "x_sbuf_2" 128%nat tile_n TileF32 false in
        let '(id_sh2,  b_p22) := tpb_alloc_2d b_p21 "shifted_2" 128%nat tile_n TileF32 false in
        let '(id_exp2, b_p23) := tpb_alloc_2d b_p22 "exp_sbuf_2" 128%nat tile_n TileF32 false in
        let '(id_obf,  b_p24) :=
          if need_bf then tpb_alloc_2d b_p23 "out_bf" 128%nat tile_n TileBF16 false
          else (0%nat, b_p23) in
        let m0 := TixVar "m0" in let m_cur := TixVar "m_cur" in
        let n0 := TixVar "n0" in let n_cur := TixVar "n_cur" in
        let load_x_neg_big (idx_x : nat) (vx : string) :=
          let maybe_sc :=
            match scale_opt with
            | Some sv =>
                [TsElemScalar
                   (tile_ref2 idx_x vx (TixConst 0%Z) m_cur (TixConst 0%Z) n_cur)
                   (tile_ref2 idx_x vx (TixConst 0%Z) m_cur (TixConst 0%Z) n_cur)
                   TileBinMul sv None false None]
            | None => []
            end in
          TsIf
            (TcondOr (TcondCmp TcmpLt m_cur (TixConst 128%Z))
                     (TcondCmp TcmpLt n_cur (TixConst tile_n_z)))
            [TsZeroTile idx_x vx;
             TsElemScalar (tile_var_ref idx_x vx) (tile_var_ref idx_x vx)
               TileBinAdd neg_big None false None;
             TsHbmLoad (tile_ref2 idx_x vx (TixConst 0%Z) m_cur (TixConst 0%Z) n_cur)
                       (hbm_ref2 ib iv m0 (TixAdd m0 m_cur) n0 (TixAdd n0 n_cur))
                       128%nat tile_n false]
            [TsHbmLoad (tile_var_ref idx_x vx)
                       (hbm_ref2 ib iv m0 (TixAdd m0 (TixConst 128%Z)) n0 (TixAdd n0 (TixConst tile_n_z)))
                       128%nat tile_n false]
          :: maybe_sc in
        let store_y :=
          if need_bf then
            [TsElemUnaryExact
               (tile_ref2 id_obf "out_bf" (TixConst 0%Z) m_cur (TixConst 0%Z) n_cur)
               (tile_ref2 id_exp2 "exp_sbuf_2" (TixConst 0%Z) m_cur (TixConst 0%Z) n_cur)
               (TileUnaryCast TileBF16) false None;
             TsHbmStore (hbm_ref2 ob "out_hbm" m0 (TixAdd m0 m_cur) n0 (TixAdd n0 n_cur))
                        (tile_ref2 id_obf "out_bf" (TixConst 0%Z) m_cur (TixConst 0%Z) n_cur)
                        128%nat tile_n]
          else
            [TsHbmStore (hbm_ref2 ob "out_hbm" m0 (TixAdd m0 m_cur) n0 (TixAdd n0 n_cur))
                        (tile_ref2 id_exp2 "exp_sbuf_2" (TixConst 0%Z) m_cur (TixConst 0%Z) n_cur)
                        128%nat tile_n] in
        let body := [
          TsFor "mi" (TixConst 0%Z) (TixConst (ceil_div_z m 128%Z)) (TixConst 1%Z) TlkParallel
            (tpb_finish b_m3 [] ([
              TsLet "m0" (TixMul (TixVar "mi") (TixConst 128%Z));
              TsLet "m_cur" (TixMin (TixConst 128%Z) (TixSub (TixConst m) m0));
              TsElemScalar (tile_var_ref id_mrun "m_run") (tile_var_ref id_mrun "m_run")
                TileBinAdd neg_big None false None
            ] ++ tpb_finish b_p18 [] [
              TsFor "ni" (TixConst 0%Z) (TixConst (ceil_div_z n tile_n_z)) (TixConst 1%Z) TlkSequential ([
                TsLet "n0" (TixMul (TixVar "ni") (TixConst tile_n_z));
                TsLet "n_cur" (TixMin (TixConst tile_n_z) (TixSub (TixConst n) n0))
              ] ++ load_x_neg_big id_x1 "x_sbuf" ++ [
                TsRowReduce (tile_var_ref id_mcur "m_cur_buf") (tile_var_ref id_x1 "x_sbuf")
                  TileRedMax 1%nat 128%nat tile_n;
                TsElemBinary (tile_var_ref id_mnew "m_new")
                  (tile_var_ref id_mrun "m_run") (tile_var_ref id_mcur "m_cur_buf") TileBinMax None;
                TsElemBinary (tile_var_ref id_mdif "m_diff")
                  (tile_var_ref id_mrun "m_run") (tile_var_ref id_mnew "m_new") TileBinSub None;
                TsElemLut (tile_var_ref id_alp "alpha") (tile_var_ref id_mdif "m_diff")
                  TileLutExp None None false None;
                TsElemScalar (tile_var_ref id_sh1 "shifted") (tile_var_ref id_x1 "x_sbuf")
                  TileBinSub (TscRef (tile_var_ref id_mnew "m_new")) None false None;
                TsElemLut (tile_var_ref id_exp1 "exp_sbuf") (tile_var_ref id_sh1 "shifted")
                  TileLutExp None None false None;
                TsRowReduce
                  (tile_ref2 id_lt "l_tile" (TixConst 0%Z) m_cur (TixConst 0%Z) (TixConst 1%Z))
                  (tile_ref2 id_exp1 "exp_sbuf" (TixConst 0%Z) m_cur (TixConst 0%Z) n_cur)
                  TileRedAdd 1%nat 128%nat tile_n;
                TsElemBinary (tile_var_ref id_lr "l_run")
                  (tile_var_ref id_lr "l_run") (tile_var_ref id_alp "alpha") TileBinMul None;
                TsElemBinary
                  (tile_ref2 id_lr "l_run" (TixConst 0%Z) m_cur (TixConst 0%Z) (TixConst 1%Z))
                  (tile_ref2 id_lr "l_run" (TixConst 0%Z) m_cur (TixConst 0%Z) (TixConst 1%Z))
                  (tile_ref2 id_lt "l_tile" (TixConst 0%Z) m_cur (TixConst 0%Z) (TixConst 1%Z))
                  TileBinAdd None;
                TsElemUnaryExact (tile_var_ref id_mrun "m_run") (tile_var_ref id_mnew "m_new")
                  TileUnaryCopy false None
              ])
            ] ++ [
              TsElemLut
                (tile_ref2 id_invl "inv_l" (TixConst 0%Z) m_cur (TixConst 0%Z) (TixConst 1%Z))
                (tile_ref2 id_lr "l_run" (TixConst 0%Z) m_cur (TixConst 0%Z) (TixConst 1%Z))
                TileLutRecip None None true None
            ] ++ tpb_finish b_p24 [] [
              TsFor "ni" (TixConst 0%Z) (TixConst (ceil_div_z n tile_n_z)) (TixConst 1%Z) TlkParallel ([
                TsLet "n0" (TixMul (TixVar "ni") (TixConst tile_n_z));
                TsLet "n_cur" (TixMin (TixConst tile_n_z) (TixSub (TixConst n) n0))
              ] ++ load_x_neg_big id_x2 "x_sbuf_2" ++ [
                TsElemScalar (tile_var_ref id_sh2 "shifted_2") (tile_var_ref id_x2 "x_sbuf_2")
                  TileBinSub (TscRef (tile_var_ref id_mrun "m_run")) None false None;
                TsElemLut (tile_var_ref id_exp2 "exp_sbuf_2") (tile_var_ref id_sh2 "shifted_2")
                  TileLutExp None None false None;
                TsElemScalar
                  (tile_ref2 id_exp2 "exp_sbuf_2" (TixConst 0%Z) m_cur (TixConst 0%Z) n_cur)
                  (tile_ref2 id_exp2 "exp_sbuf_2" (TixConst 0%Z) m_cur (TixConst 0%Z) n_cur)
                  TileBinMul
                  (TscRef (tile_ref2 id_invl "inv_l" (TixConst 0%Z) m_cur (TixConst 0%Z) (TixConst 1%Z)))
                  None false None
              ] ++ store_y)
            ]))
        ] in
        Some (mk_tile_program sym (ttc_arch caps) hbm_decls [iv] ["out_hbm"]
                (nat_dedup [ib; ob]) [ob] [] 1%Z (tss_sbuf_ssa_unpin sched) body)
  | _, _ => None
  end.

Definition lower_trn_row_reduce
    (caps : tile_target_caps) (sched : tile_schedule_spec)
    (sym : string) (st : bound_pipeline_stage) (r : bound_row_reduce)
    : option tile_program :=
  match brr_kind r with
  | RowSoftmax => lower_trn_row_softmax caps sched sym st r
  | RowNormSumSq | RowNormSum => lower_trn_row_norm caps sched sym st r
  end.

(** *** 5.5 Trainium [pack_128] RoPE & Generic Elementwise DAG Lowerer *)

Definition match_rope_packed_args (e : bound_elementwise_dag)
    : option (nat * nat * nat * nat * floating_format * floating_format * floating_format * floating_format) :=
  if negb (bed_is_2d e && bed_split_half e) then None
  else
    let clf := classify_load_index true true (bed_n e) in
    match bed_stores e with
    | [s1; s2] =>
        match bes_addr s1, bes_addr s2 with
        | EwAddrSplitLo _, EwAddrSplitHi _ =>
            if Nat.eqb (bes_out_buf s1) (bes_out_buf s2) then
              match unwrap_cast_expr (bsd_expr (bes_expr s1)),
                    unwrap_cast_expr (bsd_expr (bes_expr s2)) with
              | SEBinary BinSub (SEBinary BinMul e_xlo1 e_cos1) (SEBinary BinMul e_xhi1 e_sin1),
                SEBinary BinAdd (SEBinary BinMul e_xlo2 e_sin2) (SEBinary BinMul e_xhi2 e_cos2) =>
                  match unwrap_cast_expr e_xlo1, unwrap_cast_expr e_xhi1,
                        unwrap_cast_expr e_cos1, unwrap_cast_expr e_sin1 with
                  | SELoad bx fx ilo, SELoad bx2 _ ihi, SELoad bc fc icos, SELoad bs fs isin =>
                      if Nat.eqb bx bx2 &&
                         dag_load_kind_eqb (clf ilo) DlkSplitLo &&
                         dag_load_kind_eqb (clf ihi) DlkSplitHi &&
                         dag_load_kind_eqb (clf icos) DlkFull &&
                         dag_load_kind_eqb (clf isin) DlkFull &&
                         bound_scalar_expr_eqb e_xlo1 e_xlo2 &&
                         bound_scalar_expr_eqb e_xhi1 e_xhi2 &&
                         bound_scalar_expr_eqb e_cos1 e_cos2 &&
                         bound_scalar_expr_eqb e_sin1 e_sin2
                      then Some (bx, bc, bs, bes_out_buf s1, fx, fc, fs, bes_out_dtype s1)
                      else None
                  | _, _, _, _ => None
                  end
              | _, _ => None
              end
            else None
        | _, _ => None
        end
    | _ => None
    end.

Definition lower_trn_rope_packed128
    (caps : tile_target_caps) (sched : tile_schedule_spec) (sym : string)
    (st : bound_pipeline_stage) (m half_d : Z) (px pc ps po : nat)
    (x_fmt c_fmt s_fmt out_fmt : floating_format)
    : option tile_program :=
  match stage_buf st px, stage_buf st pc, stage_buf st ps, stage_buf st po with
  | Some bx, Some bc, Some bs, Some bo =>
      let m_nat := Z.to_nat m in
      let hd_nat := Z.to_nat half_d in
      let x_dt := floating_to_tile_dtype caps x_fmt in
      let c_dt := floating_to_tile_dtype caps c_fmt in
      let s_dt := floating_to_tile_dtype caps s_fmt in
      let out_dt := floating_to_tile_dtype caps out_fmt in
      let vx := buf_var bx in let vc := buf_var bc in let vs := buf_var bs in
      let hbm_decls := [
        mk_hbm_decl_static bx vx [m_nat; (2 * hd_nat)%nat] x_dt false false;
        mk_hbm_decl_static bc vc [m_nat; hd_nat] c_dt false false;
        mk_hbm_decl_static bs vs [m_nat; hd_nat] s_dt false false;
        mk_hbm_decl_static bo "out_hbm" [m_nat; (2 * hd_nat)%nat] out_dt true true
      ] in
      if (m <=? 64)%Z then
        (* Small-M (<= 64) 2x64 partition-packing path: packs lo/hi halves across partitions 0..63 & 64..127. *)
        let tile_h : nat := clamped_tile_dim hd_nat 256%nat in
        let tile_h_z := Z.of_nat tile_h in
        let need_bf := tile_dtype_is_bf16b out_dt in
        let b0 := tpb_init in
        let '(id_xp, b1) := tpb_alloc_2d b0 "x_pack" 128%nat tile_h TileF32 false in
        let '(id_xs, b2) := tpb_alloc_2d b1 "x_swap" 128%nat tile_h TileF32 false in
        let '(id_cp, b3) := tpb_alloc_2d b2 "cos_pack" 128%nat tile_h TileF32 false in
        let '(id_sp, b4) := tpb_alloc_2d b3 "sin_pack" 128%nat tile_h TileF32 false in
        let '(id_t1, b5) := tpb_alloc_2d b4 "t1_pack" 128%nat tile_h TileF32 false in
        let '(id_t2, b6) := tpb_alloc_2d b5 "t2_pack" 128%nat tile_h TileF32 false in
        let '(id_yp, b7) := tpb_alloc_2d b6 "y_pack" 128%nat tile_h TileF32 false in
        let '(id_yb, b8) :=
          if need_bf then tpb_alloc_2d b7 "y_bf" 128%nat tile_h TileBF16 false
          else (0%nat, b7) in
        let m0 := TixVar "m0" in let m_cur := TixVar "m_cur" in
        let h0 := TixVar "h0" in let h_cur := TixVar "h_cur" in
        let m_hi_lo := TixConst 64%Z in
        let m_hi_hi := TixAdd (TixConst 64%Z) m_cur in
        let h_hi0 := TixAdd (TixConst half_d) h0 in
        let h_hi1 := TixAdd h_hi0 h_cur in
        let store_stmts :=
          if need_bf then
            [TsElemUnaryExact (tile_var_ref id_yb "y_bf") (tile_var_ref id_yp "y_pack")
               (TileUnaryCast TileBF16) false None;
             TsHbmStore (hbm_ref2 bo "out_hbm" m0 (TixAdd m0 m_cur) h0 (TixAdd h0 h_cur))
                        (tile_ref2 id_yb "y_bf" (TixConst 0%Z) m_cur (TixConst 0%Z) h_cur)
                        64%nat tile_h;
             TsHbmStore (hbm_ref2 bo "out_hbm" m0 (TixAdd m0 m_cur) h_hi0 h_hi1)
                        (tile_ref2 id_yb "y_bf" m_hi_lo m_hi_hi (TixConst 0%Z) h_cur)
                        64%nat tile_h]
          else
            [TsHbmStore (hbm_ref2 bo "out_hbm" m0 (TixAdd m0 m_cur) h0 (TixAdd h0 h_cur))
                        (tile_ref2 id_yp "y_pack" (TixConst 0%Z) m_cur (TixConst 0%Z) h_cur)
                        64%nat tile_h;
             TsHbmStore (hbm_ref2 bo "out_hbm" m0 (TixAdd m0 m_cur) h_hi0 h_hi1)
                        (tile_ref2 id_yp "y_pack" m_hi_lo m_hi_hi (TixConst 0%Z) h_cur)
                        64%nat tile_h] in
        let body := [
          TsFor "mi" (TixConst 0%Z) (TixConst (ceil_div_z m 64%Z)) (TixConst 1%Z) TlkParallel ([
            TsLet "m0" (TixMul (TixVar "mi") (TixConst 64%Z));
            TsLet "m_cur" (TixMin (TixConst 64%Z) (TixSub (TixConst m) m0))
          ] ++ tpb_finish b8 [] [
            TsFor "hi" (TixConst 0%Z) (TixConst (ceil_div_z half_d tile_h_z)) (TixConst 1%Z) TlkParallel ([
              TsLet "h0" (TixMul (TixVar "hi") (TixConst tile_h_z));
              TsLet "h_cur" (TixMin (TixConst tile_h_z) (TixSub (TixConst half_d) h0));
              TsIf (TcondOr (TcondCmp TcmpLt m_cur (TixConst 64%Z))
                            (TcondCmp TcmpLt h_cur (TixConst tile_h_z)))
                   [TsZeroTile id_xp "x_pack"; TsZeroTile id_xs "x_swap";
                    TsZeroTile id_cp "cos_pack"; TsZeroTile id_sp "sin_pack"]
                   [];
              TsHbmLoad (tile_ref2 id_xp "x_pack" (TixConst 0%Z) m_cur (TixConst 0%Z) h_cur)
                        (hbm_ref2 bx vx m0 (TixAdd m0 m_cur) h0 (TixAdd h0 h_cur))
                        64%nat tile_h false;
              TsHbmLoad (tile_ref2 id_xp "x_pack" m_hi_lo m_hi_hi (TixConst 0%Z) h_cur)
                        (hbm_ref2 bx vx m0 (TixAdd m0 m_cur) h_hi0 h_hi1)
                        64%nat tile_h false;
              TsHbmLoad (tile_ref2 id_xs "x_swap" (TixConst 0%Z) m_cur (TixConst 0%Z) h_cur)
                        (hbm_ref2 bx vx m0 (TixAdd m0 m_cur) h_hi0 h_hi1)
                        64%nat tile_h false;
              TsElemScalar (tile_ref2 id_xs "x_swap" (TixConst 0%Z) m_cur (TixConst 0%Z) h_cur)
                           (tile_ref2 id_xs "x_swap" (TixConst 0%Z) m_cur (TixConst 0%Z) h_cur)
                           TileBinMul (TscInt (-1)%Z) None false None;
              TsHbmLoad (tile_ref2 id_xs "x_swap" m_hi_lo m_hi_hi (TixConst 0%Z) h_cur)
                        (hbm_ref2 bx vx m0 (TixAdd m0 m_cur) h0 (TixAdd h0 h_cur))
                        64%nat tile_h false;
              TsHbmLoad (tile_ref2 id_cp "cos_pack" (TixConst 0%Z) m_cur (TixConst 0%Z) h_cur)
                        (hbm_ref2 bc vc m0 (TixAdd m0 m_cur) h0 (TixAdd h0 h_cur))
                        64%nat tile_h false;
              TsHbmLoad (tile_ref2 id_cp "cos_pack" m_hi_lo m_hi_hi (TixConst 0%Z) h_cur)
                        (hbm_ref2 bc vc m0 (TixAdd m0 m_cur) h0 (TixAdd h0 h_cur))
                        64%nat tile_h false;
              TsHbmLoad (tile_ref2 id_sp "sin_pack" (TixConst 0%Z) m_cur (TixConst 0%Z) h_cur)
                        (hbm_ref2 bs vs m0 (TixAdd m0 m_cur) h0 (TixAdd h0 h_cur))
                        64%nat tile_h false;
              TsHbmLoad (tile_ref2 id_sp "sin_pack" m_hi_lo m_hi_hi (TixConst 0%Z) h_cur)
                        (hbm_ref2 bs vs m0 (TixAdd m0 m_cur) h0 (TixAdd h0 h_cur))
                        64%nat tile_h false;
              TsElemBinary (tile_var_ref id_t1 "t1_pack")
                (tile_var_ref id_xp "x_pack") (tile_var_ref id_cp "cos_pack") TileBinMul None;
              TsElemBinary (tile_var_ref id_t2 "t2_pack")
                (tile_var_ref id_xs "x_swap") (tile_var_ref id_sp "sin_pack") TileBinMul None;
              TsElemBinary (tile_var_ref id_yp "y_pack")
                (tile_var_ref id_t1 "t1_pack") (tile_var_ref id_t2 "t2_pack") TileBinAdd None
            ] ++ store_stmts)
          ])
        ] in
        Some (mk_tile_program sym (ttc_arch caps) hbm_decls [vx; vc; vs] ["out_hbm"]
                (nat_dedup [bx; bc; bs; bo]) [bo] [] 1%Z (tss_sbuf_ssa_unpin sched) body)
      else
        (* Full 128-partition single-read RoPE path (M > 64): zero HBM read amplification. *)
        let can_contig_slice : bool :=
          (half_d <=? 256)%Z &&
          ((half_d * tile_dtype_bytes x_dt) mod 64 =? 0)%Z &&
          ((half_d * tile_dtype_bytes out_dt) mod 64 =? 0)%Z in
        let m0 := TixVar "m0" in let m_cur := TixVar "m_cur" in
        if can_contig_slice then
          let full_d_nat := (2 * hd_nat)%nat in
          let full_d_z := (2 * half_d)%Z in
          let b0 := tpb_init in
          let '(id_xf, b1) := tpb_alloc_2d b0 "x_full" 128%nat full_d_nat x_dt false in
          let '(id_cs, b2) := tpb_alloc_2d b1 "cos_s" 128%nat hd_nat c_dt false in
          let '(id_ss, b3) := tpb_alloc_2d b2 "sin_s" 128%nat hd_nat s_dt false in
          let '(id_t1, b4) := tpb_alloc_2d b3 "t1_sbuf" 128%nat hd_nat TileF32 false in
          let '(id_t2, b5) := tpb_alloc_2d b4 "t2_sbuf" 128%nat hd_nat TileF32 false in
          let '(id_yf, b6) := tpb_alloc_2d b5 "y_full" 128%nat full_d_nat out_dt false in
          let x_lo := tile_ref2 id_xf "x_full" (TixConst 0%Z) (TixConst 128%Z)
                        (TixConst 0%Z) (TixConst half_d) in
          let x_hi := tile_ref2 id_xf "x_full" (TixConst 0%Z) (TixConst 128%Z)
                        (TixConst half_d) (TixConst full_d_z) in
          let y_lo := tile_ref2 id_yf "y_full" (TixConst 0%Z) (TixConst 128%Z)
                        (TixConst 0%Z) (TixConst half_d) in
          let y_hi := tile_ref2 id_yf "y_full" (TixConst 0%Z) (TixConst 128%Z)
                        (TixConst half_d) (TixConst full_d_z) in
          let body := [
            TsFor "mi" (TixConst 0%Z) (TixConst (ceil_div_z m 128%Z)) (TixConst 1%Z) TlkParallel
              (tpb_finish b6 [] [
                TsLet "m0" (TixMul (TixVar "mi") (TixConst 128%Z));
                TsLet "m_cur" (TixMin (TixConst 128%Z) (TixSub (TixConst m) m0));
                trn_tile_load_2d id_xf "x_full" bx vx 128%nat full_d_nat m0 m_cur
                  (TixConst 0%Z) (TixConst full_d_z) [];
                trn_tile_load_2d id_cs "cos_s" bc vc 128%nat hd_nat m0 m_cur
                  (TixConst 0%Z) (TixConst half_d) [];
                trn_tile_load_2d id_ss "sin_s" bs vs 128%nat hd_nat m0 m_cur
                  (TixConst 0%Z) (TixConst half_d) [];
                TsElemBinary (tile_var_ref id_t1 "t1_sbuf")
                  x_lo (tile_var_ref id_cs "cos_s") TileBinMul None;
                TsElemBinary (tile_var_ref id_t2 "t2_sbuf")
                  x_hi (tile_var_ref id_ss "sin_s") TileBinMul None;
                TsElemBinary y_lo
                  (tile_var_ref id_t1 "t1_sbuf") (tile_var_ref id_t2 "t2_sbuf") TileBinSub None;
                TsElemBinary (tile_var_ref id_t1 "t1_sbuf")
                  x_lo (tile_var_ref id_ss "sin_s") TileBinMul None;
                TsElemBinary (tile_var_ref id_t2 "t2_sbuf")
                  x_hi (tile_var_ref id_cs "cos_s") TileBinMul None;
                TsElemBinary y_hi
                  (tile_var_ref id_t1 "t1_sbuf") (tile_var_ref id_t2 "t2_sbuf") TileBinAdd None;
                TsHbmStore (hbm_ref2 bo "out_hbm" m0 (TixAdd m0 m_cur)
                                     (TixConst 0%Z) (TixConst full_d_z))
                           (tile_ref2 id_yf "y_full" (TixConst 0%Z) m_cur
                                      (TixConst 0%Z) (TixConst full_d_z))
                           128%nat full_d_nat
              ])
          ] in
          Some (mk_tile_program sym (ttc_arch caps) hbm_decls [vx; vc; vs] ["out_hbm"]
                  (nat_dedup [bx; bc; bs; bo]) [bo] [] 1%Z (tss_sbuf_ssa_unpin sched) body)
        else
          let tile_h : nat := clamped_tile_dim hd_nat 256%nat in
          let tile_h_z := Z.of_nat tile_h in
          let b0 := tpb_init in
          let '(id_xl, b1) := tpb_alloc_2d b0 "x_lo" 128%nat tile_h x_dt false in
          let '(id_xh, b2) := tpb_alloc_2d b1 "x_hi" 128%nat tile_h x_dt false in
          let '(id_cs, b3) := tpb_alloc_2d b2 "cos_s" 128%nat tile_h c_dt false in
          let '(id_ss, b4) := tpb_alloc_2d b3 "sin_s" 128%nat tile_h s_dt false in
          let '(id_t1, b5) := tpb_alloc_2d b4 "t1_sbuf" 128%nat tile_h TileF32 false in
          let '(id_t2, b6) := tpb_alloc_2d b5 "t2_sbuf" 128%nat tile_h TileF32 false in
          let '(id_yl, b7) := tpb_alloc_2d b6 "y_lo" 128%nat tile_h out_dt false in
          let '(id_yh, b8) := tpb_alloc_2d b7 "y_hi" 128%nat tile_h out_dt false in
          let h0 := TixVar "h0" in let h_cur := TixVar "h_cur" in
          let h_hi0 := TixAdd (TixConst half_d) h0 in
          let body := [
            TsFor "mi" (TixConst 0%Z) (TixConst (ceil_div_z m 128%Z)) (TixConst 1%Z) TlkParallel [
              TsLet "m0" (TixMul (TixVar "mi") (TixConst 128%Z));
              TsLet "m_cur" (TixMin (TixConst 128%Z) (TixSub (TixConst m) m0));
              TsFor "hi" (TixConst 0%Z) (TixConst (ceil_div_z half_d tile_h_z)) (TixConst 1%Z) TlkParallel
                (tpb_finish b8 [] [
                  TsLet "h0" (TixMul (TixVar "hi") (TixConst tile_h_z));
                  TsLet "h_cur" (TixMin (TixConst tile_h_z) (TixSub (TixConst half_d) h0));
                  trn_tile_load_2d id_xl "x_lo" bx vx 128%nat tile_h m0 m_cur h0 h_cur [];
                  trn_tile_load_2d id_xh "x_hi" bx vx 128%nat tile_h m0 m_cur h_hi0 h_cur [];
                  trn_tile_load_2d id_cs "cos_s" bc vc 128%nat tile_h m0 m_cur h0 h_cur [];
                  trn_tile_load_2d id_ss "sin_s" bs vs 128%nat tile_h m0 m_cur h0 h_cur [];
                  TsElemBinary (tile_var_ref id_t1 "t1_sbuf")
                    (tile_var_ref id_xl "x_lo") (tile_var_ref id_cs "cos_s") TileBinMul None;
                  TsElemBinary (tile_var_ref id_t2 "t2_sbuf")
                    (tile_var_ref id_xh "x_hi") (tile_var_ref id_ss "sin_s") TileBinMul None;
                  TsElemBinary (tile_var_ref id_yl "y_lo")
                    (tile_var_ref id_t1 "t1_sbuf") (tile_var_ref id_t2 "t2_sbuf") TileBinSub None;
                  TsElemBinary (tile_var_ref id_t1 "t1_sbuf")
                    (tile_var_ref id_xl "x_lo") (tile_var_ref id_ss "sin_s") TileBinMul None;
                  TsElemBinary (tile_var_ref id_t2 "t2_sbuf")
                    (tile_var_ref id_xh "x_hi") (tile_var_ref id_cs "cos_s") TileBinMul None;
                  TsElemBinary (tile_var_ref id_yh "y_hi")
                    (tile_var_ref id_t1 "t1_sbuf") (tile_var_ref id_t2 "t2_sbuf") TileBinAdd None;
                  TsHbmStore (hbm_ref2 bo "out_hbm" m0 (TixAdd m0 m_cur) h0 (TixAdd h0 h_cur))
                             (tile_ref2 id_yl "y_lo" (TixConst 0%Z) m_cur (TixConst 0%Z) h_cur)
                             128%nat tile_h;
                  TsHbmStore (hbm_ref2 bo "out_hbm" m0 (TixAdd m0 m_cur) h_hi0 (TixAdd h_hi0 h_cur))
                             (tile_ref2 id_yh "y_hi" (TixConst 0%Z) m_cur (TixConst 0%Z) h_cur)
                             128%nat tile_h
                ])
            ]
          ] in
          Some (mk_tile_program sym (ttc_arch caps) hbm_decls [vx; vc; vs] ["out_hbm"]
                  (nat_dedup [bx; bc; bs; bo]) [bo] [] 1%Z (tss_sbuf_ssa_unpin sched) body)
  | _, _, _, _ => None
  end.

Definition trn_bf16_safe_lut_op (op : bound_unary_op) : option tile_lut_op :=
  match op with
  | UnarySilu => Some TileLutSilu
  | UnaryExp => Some TileLutExp
  | UnaryTanh => Some TileLutTanh
  | _ => None
  end.

Definition match_pure_bf16_lut_ew (caps : tile_target_caps) (e : bound_elementwise_dag)
    : option (nat * nat * tile_lut_op) :=
  if bed_split_half e then None
  else
    let clf := classify_load_index (bed_is_2d e) false (bed_n e) in
    match bed_stores e with
    | [bs] =>
        match bes_addr bs with
        | EwAddrSplitLo _ | EwAddrSplitHi _ => None
        | _ =>
            if tile_dtype_is_bf16b (floating_to_tile_dtype caps (bes_out_dtype bs)) then
              match unwrap_cast_expr (bsd_expr (bes_expr bs)) with
              | SEUnary uop x =>
                  match trn_bf16_safe_lut_op uop, unwrap_cast_expr x with
                  | Some lop, SELoad bp in_fmt idx =>
                      if tile_dtype_is_bf16b (floating_to_tile_dtype caps in_fmt) &&
                         dag_load_kind_eqb (clf idx) DlkFull
                      then Some (bp, bes_out_buf bs, lop)
                      else None
                  | _, _ => None
                  end
              | _ => None
              end
            else None
        end
    | _ => None
    end.

Definition lower_trn_elementwise
    (caps : tile_target_caps) (sched : tile_schedule_spec)
    (sym : string) (st : bound_pipeline_stage) (e : bound_elementwise_dag)
    : option tile_program :=
  if negb (ew_dims_posb e) then None
  else
  match if tss_pack_128 sched || (64 <? bed_m e)%Z then match_rope_packed_args e else None with
  | Some (px, pc, ps, po, fx, fc, fs, odt) =>
      lower_trn_rope_packed128 caps sched sym st (bed_m e) (bed_n e) px pc ps po fx fc fs odt
  | None =>
      match match_pure_bf16_lut_ew caps e with
      | Some (bp, op, lop) =>
          match stage_buf st bp, stage_buf st op with
          | Some in_b, Some out_b =>
              let m := bed_m e in let n := bed_n e in
              let m_nat := Z.to_nat m in let n_nat := Z.to_nat n in
              let is_2d := bed_is_2d e in
              let tile_p : nat := if negb is_2d then 1%nat else 128%nat in
              let fits_full_bf16 : bool :=
                (0 <? n)%Z && (n <=? 4608)%Z &&
                (4 * n <=? ttc_scratchpad_bytes caps / 4)%Z &&
                ((n mod 32 =? 0)%Z || (n <=? 2048)%Z) in
              let tile_f : nat :=
                if fits_full_bf16 then n_nat
                else if (n <=? 128)%Z then 128%nat
                else if (1152 <=? n)%Z && (n mod 1152 =? 0)%Z then 1152%nat
                else if (1024 <=? n)%Z && (n mod 1024 =? 0)%Z then 1024%nat
                else 512%nat in
              let tile_p_z := Z.of_nat tile_p in
              let tile_f_z := Z.of_nat tile_f in
              let b0 := tpb_init in
              let '(id_ld,  b1) := tpb_alloc_2d b0 "ld_0" tile_p tile_f TileBF16 false in
              let '(id_obf, b2) := tpb_alloc_2d b1 "out_bf" tile_p tile_f TileBF16 false in
              let m0 := TixVar "m0" in let m_cur := TixVar "m_cur" in
              let n0 := TixVar "n0" in let n_cur := TixVar "n_cur" in
              let ni_loop :=
                TsFor "ni" (TixConst 0%Z) (TixConst (ceil_div_z n tile_f_z)) (TixConst 1%Z) TlkParallel
                  (tpb_finish b2 [] [
                    TsLet "n0" (TixMul (TixVar "ni") (TixConst tile_f_z));
                    TsLet "n_cur" (TixMin (TixConst tile_f_z) (TixSub (TixConst n) n0));
                    trn_tile_load_2d id_ld "ld_0" in_b (buf_var in_b) tile_p tile_f m0 m_cur n0 n_cur [];
                    TsElemLut (tile_var_ref id_obf "out_bf") (tile_var_ref id_ld "ld_0")
                      lop None None false None;
                    TsHbmStore (hbm_ref2 out_b "out_hbm" m0 (TixAdd m0 m_cur) n0 (TixAdd n0 n_cur))
                               (tile_ref2 id_obf "out_bf" (TixConst 0%Z) m_cur (TixConst 0%Z) n_cur)
                               tile_p tile_f
                  ]) in
              let body := [
                TsFor "mi" (TixConst 0%Z) (TixConst (ceil_div_z m tile_p_z)) (TixConst 1%Z) TlkParallel [
                  TsLet "m0" (TixMul (TixVar "mi") (TixConst tile_p_z));
                  TsLet "m_cur" (TixMin (TixConst tile_p_z) (TixSub (TixConst m) m0));
                  ni_loop
                ]
              ] in
              let hbm_decls := [
                mk_hbm_decl_static in_b (buf_var in_b) [m_nat; n_nat] TileBF16 false false;
                mk_hbm_decl_static out_b "out_hbm" [m_nat; n_nat] TileBF16 true true
              ] in
              Some (mk_tile_program sym (ttc_arch caps) hbm_decls [buf_var in_b] ["out_hbm"]
                      (nat_dedup [in_b; out_b]) [out_b] [] 1%Z
                      (tss_sbuf_ssa_unpin sched) body)
          | _, _ => None
          end
      | None =>
      let m := bed_m e in let n := bed_n e in
      let m_nat := Z.to_nat m in let n_nat := Z.to_nat n in
      let is_2d := bed_is_2d e in let split_h := bed_split_half e in
      let tile_p : nat := if negb is_2d then 1%nat else 128%nat in
      let tile_f : nat :=
        if split_h then clamped_tile_dim n_nat 256%nat
        else if (n <=? 128)%Z then 128%nat
        else if (1152 <=? n)%Z && (n mod 1152 =? 0)%Z then 1152%nat
        else if (1024 <=? n)%Z && (n mod 1024 =? 0)%Z then 1024%nat
        else 512%nat in
      let tile_p_z := Z.of_nat tile_p in
      let tile_f_z := Z.of_nat tile_f in
      let clf := classify_load_index is_2d split_h n in
      let all_stores := bed_stores e in
      let all_exprs := map (fun s => bsd_expr (bes_expr s)) all_stores in
      let load_keys := dedup_load_keys (flat_map (collect_expr_loads_raw clf) all_exprs) in
      let s_params := nat_sort_dedup (flat_map collect_expr_param_floats_raw all_exprs) in
      let n_temps := fold_left Nat.max (map expr_temp_need all_exprs) 2%nat in
      match map_option (fun s => stage_buf st (bes_out_buf s)) all_stores,
            map_option (fun lk => stage_buf st (dlk_buf lk)) load_keys with
      | Some raw_out_ids, Some raw_in_ids =>
          let out_ids := order_bufs_by_stage st raw_out_ids in
          let in_ids := order_bufs_by_stage st raw_in_ids in
          let multi_out := Nat.ltb 1%nat (length out_ids) in
          match out_ids, all_stores with
          | _ :: _, st0 :: _ =>
              let out_hbm_for (bid : nat) :=
                if multi_out then String.append "out_hbm_" (tile_nat_to_string bid)
                else "out_hbm" in
              let shared_stores := filter (store_is_shared_subexpr all_stores) all_stores in
              let leaf_stores := filter (fun bs => negb (store_is_shared_subexpr all_stores bs)) all_stores in
              let any_bf16 :=
                existsb (fun s => tile_dtype_is_bf16b (floating_to_tile_dtype caps (bes_out_dtype s)))
                        all_stores in
              let b0 := tpb_init in
              let '(lbs,       b1) := trn_alloc_dag_loads b0 0%nat tile_p tile_f load_keys in
              let '(tmps,      b2) := tpb_alloc_temps_aux b1 0%nat n_temps tile_p tile_f false in
              let '(memo_pair, b3) := tpb_alloc_memos_aux b2 0%nat (length shared_stores) tile_p tile_f in
              let '(id_obf,    b4) :=
                if any_bf16 then tpb_alloc_2d b3 "out_bf" tile_p tile_f TileBF16 false
                else (0%nat, b3) in
              let base_denv :=
                mk_trn_dag_env clf
                  (map (fun lb => (tlb_key lb, (tlb_tid lb, tlb_var lb))) lbs)
                  [] [] tmps [] in
              let m0 := TixVar "m0" in let m_cur := TixVar "m_cur" in
              let n0 := TixVar "n0" in let n_cur := TixVar "n_cur" in
              match trn_emit_dag_load_stmts st tile_p tile_f n m0 m_cur n0 n_cur
                      (TixConst 0%Z) (TixConst 0%Z) [] lbs, tmps with
              | Some ld_stmts, (t0_id, t0_v) :: _ =>
                  let emit_store_from (src_id : nat) (src_v : string)
                      (bs : bound_ew_store) (bid : nat) (hv : string) : list tile_stmt :=
                    let c_lo := match bes_addr bs with
                                | EwAddrSplitHi h => TixAdd (TixConst h) n0
                                | _ => n0 end in
                    let c_hi := TixAdd c_lo n_cur in
                    let odt := floating_to_tile_dtype caps (bes_out_dtype bs) in
                    if tile_dtype_is_bf16b odt then
                      [TsElemUnaryExact
                         (tile_ref2 id_obf "out_bf" (TixConst 0%Z) m_cur (TixConst 0%Z) n_cur)
                         (tile_ref2 src_id src_v (TixConst 0%Z) m_cur (TixConst 0%Z) n_cur)
                         (TileUnaryCast TileBF16) false None;
                       TsHbmStore (hbm_ref2 bid hv m0 (TixAdd m0 m_cur) c_lo c_hi)
                                  (tile_ref2 id_obf "out_bf" (TixConst 0%Z) m_cur (TixConst 0%Z) n_cur)
                                  tile_p tile_f]
                    else
                      [TsHbmStore (hbm_ref2 bid hv m0 (TixAdd m0 m_cur) c_lo c_hi)
                                  (tile_ref2 src_id src_v (TixConst 0%Z) m_cur (TixConst 0%Z) n_cur)
                                  tile_p tile_f] in
                  let fix compile_shared
                      (cur_env : trn_dag_env) (pairs : list (bound_ew_store * (nat * string)))
                      : option (trn_dag_env * list tile_stmt) :=
                    match pairs with
                    | [] => Some (cur_env, [])
                    | (bs, (mid, mv)) :: rest =>
                        let core_e := store_core_expr bs in
                        match stage_buf st (bes_out_buf bs),
                              compile_expr_trn cur_env 0%nat core_e with
                        | Some bid, Some eval_stmts =>
                            let hv := out_hbm_for bid in
                            let next_env :=
                              mk_trn_dag_env (tde_clf cur_env) (tde_loads cur_env)
                                (tde_col_refs cur_env) (tde_carries cur_env) (tde_temps cur_env)
                                ((core_e, (mid, mv)) :: tde_memo cur_env) in
                            match compile_shared next_env rest with
                            | Some (fin_env, more_stmts) =>
                                Some (fin_env,
                                      eval_stmts ++
                                      [TsElemUnaryExact (tile_var_ref mid mv) (tile_var_ref t0_id t0_v)
                                         TileUnaryCopy false None] ++
                                      emit_store_from mid mv bs bid hv ++ more_stmts)
                            | None => None
                            end
                        | _, _ => None
                        end
                    end in
                  match compile_shared base_denv (combine shared_stores memo_pair) with
                  | None => None
                  | Some (memo_denv, shared_stmts) =>
                      let compile_leaf (bs : bound_ew_store) : option (list tile_stmt) :=
                        match stage_buf st (bes_out_buf bs),
                              compile_expr_trn memo_denv 0%nat (bsd_expr (bes_expr bs)) with
                        | Some bid, Some eval_stmts =>
                            Some (eval_stmts ++ emit_store_from t0_id t0_v bs bid (out_hbm_for bid))
                        | _, _ => None
                        end in
                      match map_option compile_leaf leaf_stores with
                      | None => None
                      | Some leaf_blocks =>
                          let out_cols_nat := if split_h then (2 * n_nat)%nat else n_nat in
                          let out_dt0 := floating_to_tile_dtype caps (bes_out_dtype st0) in
                          let lookup_out_dt (bid : nat) : tile_dtype :=
                            let fix find_dt (xs : list bound_ew_store) : tile_dtype :=
                              match xs with
                              | [] => out_dt0
                              | s :: rest =>
                                  match stage_buf st (bes_out_buf s) with
                                  | Some b =>
                                      if Nat.eqb b bid then floating_to_tile_dtype caps (bes_out_dtype s)
                                      else find_dt rest
                                  | None => find_dt rest
                                  end
                              end in
                            find_dt all_stores in
                          let lookup_in_decl (bid : nat) : tile_hbm_decl :=
                            let fix find_lk (ks : list dag_load_key) : tile_hbm_decl :=
                              match ks with
                              | [] => mk_hbm_decl_static bid (buf_var bid) [m_nat; n_nat] TileF32 false false
                              | lk :: rest =>
                                  match stage_buf st (dlk_buf lk) with
                                  | Some b =>
                                      if Nat.eqb b bid then
                                        let sh :=
                                          match dlk_kind lk with
                                          | DlkSplitLo | DlkSplitHi => [m_nat; (2 * n_nat)%nat]
                                          | DlkRowBcast => [1%nat; n_nat]
                                          | DlkColBcast => [m_nat; 1%nat]
                                          | DlkFull => [m_nat; n_nat]
                                          end in
                                        mk_hbm_decl_static bid (buf_var bid) sh
                                          (floating_to_tile_dtype caps (dlk_fmt lk)) false false
                                      else find_lk rest
                                  | None => find_lk rest
                                  end
                              end in
                            find_lk load_keys in
                          let hbm_decls :=
                            map lookup_in_decl in_ids ++
                            map (fun bid =>
                                   mk_hbm_decl_static bid (out_hbm_for bid) [m_nat; out_cols_nat]
                                     (lookup_out_dt bid) true true)
                                out_ids in
                          let ni_loop :=
                            TsFor "ni" (TixConst 0%Z) (TixConst (ceil_div_z n tile_f_z)) (TixConst 1%Z) TlkParallel
                              (tpb_finish b4 [] ([
                                TsLet "n0" (TixMul (TixVar "ni") (TixConst tile_f_z));
                                TsLet "n_cur" (TixMin (TixConst tile_f_z) (TixSub (TixConst n) n0))
                              ] ++ ld_stmts ++ shared_stmts ++ List.concat leaf_blocks)) in
                          let body := [
                            TsFor "mi" (TixConst 0%Z) (TixConst (ceil_div_z m tile_p_z)) (TixConst 1%Z) TlkParallel [
                              TsLet "m0" (TixMul (TixVar "mi") (TixConst tile_p_z));
                              TsLet "m_cur" (TixMin (TixConst tile_p_z) (TixSub (TixConst m) m0));
                              ni_loop
                            ]
                          ] in
                          let params := map buf_var in_ids ++ map scalar_param_var s_params in
                          let ret_vars := map out_hbm_for out_ids in
                          Some (mk_tile_program sym (ttc_arch caps) hbm_decls params ret_vars
                                  (nat_dedup (in_ids ++ out_ids)) out_ids [] 1%Z
                                  (tss_sbuf_ssa_unpin sched) body)
                      end
                  end
              | _, _ => None
              end
          | _, _ => None
          end
      | _, _ => None
      end
      end
  end.

(** *** 5.6 Trainium Affine Scan Lowerer (Canonical [(di, sg, li, si_loc)] Mamba Selective Scan) *)

Fixpoint subst_scan_state_expr (carry_id scan_res_id : nat) (e : bound_scalar_expr)
    : bound_scalar_expr :=
  match extract_affine_raw carry_id e with
  | Some _ => SECarry scan_res_id
  | None =>
      match e with
      | SEConstF f r => SEConstF f r
      | SEParamFloat p f => SEParamFloat p f
      | SECarry id => if Nat.eqb id carry_id then SECarry scan_res_id else SECarry id
      | SELoad b f i => SELoad b f i
      | SEConvert s d sat x => SEConvert s d sat (subst_scan_state_expr carry_id scan_res_id x)
      | SEUnary op x => SEUnary op (subst_scan_state_expr carry_id scan_res_id x)
      | SEBinary op a b =>
          SEBinary op (subst_scan_state_expr carry_id scan_res_id a)
                      (subst_scan_state_expr carry_id scan_res_id b)
      | SEFma a b c =>
          SEFma (subst_scan_state_expr carry_id scan_res_id a)
                (subst_scan_state_expr carry_id scan_res_id b)
                (subst_scan_state_expr carry_id scan_res_id c)
      | SESelect k y n =>
          SESelect k (subst_scan_state_expr carry_id scan_res_id y)
                     (subst_scan_state_expr carry_id scan_res_id n)
      end
  end.

Definition extract_scan_y_contrib (out_buf : nat) (e : bound_scalar_expr) : bound_scalar_expr :=
  let inner := unwrap_cast_expr e in
  match inner with
  | SEBinary BinAdd lhs rhs =>
      match unwrap_cast_expr lhs with
      | SELoad b _ _ => if Nat.eqb b out_buf then rhs else inner
      | _ =>
          match unwrap_cast_expr rhs with
          | SELoad b _ _ => if Nat.eqb b out_buf then lhs else inner
          | _ => inner
          end
      end
  | _ => inner
  end.

Fixpoint find_var_with_coeff (target : Z) (ts : list (index_atom * Z)) : option nat :=
  match ts with
  | [] => None
  | (AtomVar v, k) :: rest => if Z.eqb k target then Some v else find_var_with_coeff target rest
  | _ :: rest => find_var_with_coeff target rest
  end.

Fixpoint find_d_var_in_expr (s_dim : Z) (e : bound_scalar_expr) : option nat :=
  match e with
  | SELoad _ _ idx =>
      match index_expr_to_affine idx with
      | Some (_, ts) => find_var_with_coeff s_dim ts
      | None => None
      end
  | SEConvert _ _ _ x | SEUnary _ x => find_d_var_in_expr s_dim x
  | SEBinary _ a b =>
      match find_d_var_in_expr s_dim a with
      | Some v => Some v
      | None => find_d_var_in_expr s_dim b
      end
  | SEFma a b c =>
      match find_d_var_in_expr s_dim a with
      | Some v => Some v
      | None =>
          match find_d_var_in_expr s_dim b with
          | Some v => Some v
          | None => find_d_var_in_expr s_dim c
          end
      end
  | _ => None
  end.

Definition classify_scan_load_smart (s_dim l_dim : Z) (d_var_opt : option nat)
    (idx : index_expr) : dag_load_kind :=
  match index_expr_to_affine idx with
  | None => DlkFull
  | Some (_, ts) =>
      if negb (Z.eqb s_dim 1%Z) then
        match find_var_with_coeff s_dim ts with
        | Some _ => DlkColBcast
        | None =>
            match d_var_opt, find_var_with_coeff l_dim ts with
            | Some dv, Some v => if Nat.eqb v dv then DlkFull else DlkRowBcast
            | _, _ => DlkFull
            end
        end
      else DlkFull
  end.

Definition lower_trn_affine_scan
    (caps : tile_target_caps) (sched : tile_schedule_spec)
    (sym : string) (st : bound_pipeline_stage) (sc : bound_affine_scan)
    : option tile_program :=
  match stage_buf st (bas_out_buf sc) with
  | None => None
  | Some ob =>
      let bsz := bas_batch sc in let d_dim := bas_d sc in
      let l_dim := bas_seq_len sc in let s_dim := bas_state_dim sc in
      if negb ((bsz =? 1)%Z && (0 <? d_dim)%Z && (0 <? l_dim)%Z && (0 <? s_dim)%Z) then None
      else
      let d_nat := Z.to_nat d_dim in let l_nat := Z.to_nat l_dim in let s_nat := Z.to_nat s_dim in
      let tile_d : nat := 128%nat in
      let tile_l : nat :=
        if (l_dim <=? 128)%Z then 128%nat
        else if (2048 <=? l_dim)%Z && (l_dim mod 2048 =? 0)%Z &&
                (7 * 2048 * 4 <=? ttc_scratchpad_bytes caps / 2)%Z then 2048%nat
        else if (1024 <=? l_dim)%Z && (l_dim mod 1024 =? 0)%Z &&
                (7 * 1024 * 4 <=? ttc_scratchpad_bytes caps / 2)%Z then 1024%nat
        else 512%nat in
      let tile_l_z := Z.of_nat tile_l in
      let single_l_tile : bool := (l_dim <=? tile_l_z)%Z in
      let out_dt := floating_to_tile_dtype caps (bas_out_dtype sc) in
      let need_bf := tile_dtype_is_bf16b out_dt in
      let a_e := bsd_expr (bas_a_expr sc) in
      let b_e := bsd_expr (bas_b_expr sc) in
      let scan_res_id : nat := 4096%nat in
      let y_sub := subst_scan_state_expr (bas_carry_id sc) scan_res_id (bsd_expr (bas_y_expr sc)) in
      let y_contrib :=
        if bas_accumulates_out sc then extract_scan_y_contrib (bas_out_buf sc) y_sub
        else unwrap_cast_expr y_sub in
      let d_var_opt :=
        match find_d_var_in_expr s_dim a_e with
        | Some v => Some v
        | None =>
            match find_d_var_in_expr s_dim b_e with
            | Some v => Some v
            | None => find_d_var_in_expr s_dim y_contrib
            end
        end in
      let clf := classify_scan_load_smart s_dim l_dim d_var_opt in
      let load_keys := dedup_load_keys
        (collect_expr_loads_raw clf a_e ++ collect_expr_loads_raw clf b_e ++
         collect_expr_loads_raw clf y_contrib) in
      let s_params := nat_sort_dedup
        (collect_expr_param_floats_raw a_e ++ collect_expr_param_floats_raw b_e ++
         collect_expr_param_floats_raw y_contrib) in
      let n_temps := Nat.max 2%nat (Nat.max (expr_temp_need a_e)
                                    (Nat.max (expr_temp_need b_e) (expr_temp_need y_contrib))) in
      match map_option (fun lk => stage_buf st (dlk_buf lk)) load_keys with
      | None => None
      | Some raw_in_ids =>
          let in_ids := order_bufs_by_stage st raw_in_ids in
          let lookup_in_decl (bid : nat) : tile_hbm_decl :=
            let fix find_lk (ks : list dag_load_key) : tile_hbm_decl :=
              match ks with
              | [] => mk_hbm_decl_static bid (buf_var bid) [d_nat; l_nat] TileF32 false false
              | lk :: rest =>
                  match stage_buf st (dlk_buf lk) with
                  | Some b =>
                      if Nat.eqb b bid then
                        let sh :=
                          match dlk_kind lk with
                          | DlkColBcast => [d_nat; s_nat]
                          | DlkRowBcast => [s_nat; l_nat]
                          | _ => [d_nat; l_nat]
                          end in
                        mk_hbm_decl_static bid (buf_var bid) sh
                          (floating_to_tile_dtype caps (dlk_fmt lk)) false false
                      else find_lk rest
                  | None => find_lk rest
                  end
              end in
            find_lk load_keys in
          let hbm_decls :=
            map lookup_in_decl in_ids ++
            [mk_hbm_decl_static ob "out_hbm" [d_nat; l_nat] out_dt true true] in
          let params := map buf_var in_ids ++ map scalar_param_var s_params in
          let init_const_nonzero_opt :=
            match bas_init_const sc with
            | Some raw =>
                if Z.eqb raw fp32_pos_zero || Z.eqb raw fp32_neg_zero then None
                else fp32_bits_to_trn_scalar raw
            | None => None
            end in
          let d0 := TixVar "d0" in let d_cur := TixVar "d_cur" in
          let l0 := TixVar "l0" in let l_cur := TixVar "l_cur" in
          let si := TixVar "si" in
          if bas_accumulates_out sc then
            (* Canonical (di, sg, li, si_loc) order: hoists DlkColBcast (A) once per (di, sg) and
               eliminates carry_all copies when single_l_tile = true (n_l_tiles = 1). *)
            let s_blk_nat : nat := Nat.max 1%nat (Nat.min s_nat 16%nat) in
            let s_blk_z := Z.of_nat s_blk_nat in
            let n_sg_z := ceil_div_z s_dim s_blk_z in
            let full_keys := filter (fun k => dag_load_kind_eqb (dlk_kind k) DlkFull) load_keys in
            let col_keys := filter (fun k => dag_load_kind_eqb (dlk_kind k) DlkColBcast) load_keys in
            let row_keys := filter (fun k => negb (dag_load_kind_eqb (dlk_kind k) DlkFull) &&
                                             negb (dag_load_kind_eqb (dlk_kind k) DlkColBcast)) load_keys in
            let b_di0 := tpb_init in
            let '(id_call, id_cone_di, b_di1) :=
              if single_l_tile then
                let '(ic, b1) := tpb_alloc_2d b_di0 "carry_sbuf" tile_d 1%nat TileF32 true in
                (0%nat, ic, b1)
              else
                let '(ica, b1) := tpb_alloc_2d b_di0 "carry_all" tile_d s_blk_nat TileF32 true in
                (ica, 0%nat, b1) in
            let b_sg0 := tpb_fork b_di1 in
            let '(lbs_col, b_sg1) := trn_alloc_col_blk_loads b_sg0 0%nat tile_d s_blk_nat col_keys in
            let b_li0 := tpb_fork b_sg1 in
            let '(id_acc,  b_li1) := tpb_alloc_2d b_li0 "acc_sbuf" tile_d tile_l TileF32 true in
            let '(id_obf,  b_li2) :=
              if need_bf then tpb_alloc_2d b_li1 "out_bf" tile_d tile_l TileBF16 false
              else (0%nat, b_li1) in
            let b_fl0 := tpb_fork b_li2 in
            let '(lbs_full, b_fl1) := trn_alloc_dag_loads b_fl0 0%nat tile_d tile_l full_keys in
            let b_st0 := tpb_fork b_fl1 in
            let '(lbs_row, b_st1) :=
              trn_alloc_dag_loads b_st0 (length full_keys) tile_d tile_l row_keys in
            let '(id_da,   b_st2) := tpb_alloc_2d b_st1 "dA_sbuf" tile_d tile_l TileF32 false in
            let '(id_db,   b_st3) := tpb_alloc_2d b_st2 "dB_sbuf" tile_d tile_l TileF32 false in
            let '(id_scan, b_st4) := tpb_alloc_2d b_st3 "scan_sbuf" tile_d tile_l TileF32 false in
            let '(id_cone, b_st5) :=
              if single_l_tile then (id_cone_di, b_st4)
              else tpb_alloc_2d b_st4 "carry_sbuf" tile_d 1%nat TileF32 false in
            let '(tmps,    b_st6) :=
              tpb_alloc_temps_aux b_st5 0%nat n_temps tile_d tile_l false in
            let all_lbs := lbs_full ++ lbs_row in
            let si_loc := TixVar "si_loc" in
            let col_refs :=
              map (fun p =>
                     let '(k, (aid, av)) := p in
                     (k, tile_ref2 aid av (TixConst 0%Z) (TixConst 128%Z)
                                   si_loc (TixAdd si_loc (TixConst 1%Z))))
                  lbs_col in
            let denv :=
              mk_trn_dag_env clf
                (map (fun lb => (tlb_key lb, (tlb_tid lb, tlb_var lb))) all_lbs)
                col_refs
                [(scan_res_id, (id_scan, "scan_sbuf"))] tmps [] in
            match trn_emit_col_blk_loads st tile_d s_blk_nat d0 d_cur (TixVar "sg0") (TixVar "sg_cur") lbs_col,
                  trn_emit_dag_load_stmts st tile_d tile_l 0%Z d0 d_cur l0 l_cur si si [] lbs_full,
                  trn_emit_dag_load_stmts st tile_d tile_l 0%Z d0 d_cur l0 l_cur si si [] lbs_row,
                  compile_expr_trn denv 0%nat a_e,
                  compile_expr_trn denv 0%nat b_e,
                  compile_expr_trn denv 0%nat y_contrib,
                  tmps with
            | Some ld_col, Some ld_full, Some ld_row, Some a_stmts, Some b_stmts, Some y_stmts, (t0_id, t0_v) :: _ =>
                let init_single_carry :=
                  if single_l_tile then
                    match init_const_nonzero_opt with
                    | Some sv =>
                        [TsElemScalar (tile_var_ref id_cone "carry_sbuf") (tile_var_ref id_cone "carry_sbuf")
                           TileBinAdd sv None false None]
                    | None => []
                    end
                  else [] in
                let init_carry_all :=
                  if single_l_tile then []
                  else
                    match init_const_nonzero_opt with
                    | Some sv =>
                        [TsFillScalar (tile_var_ref id_call "carry_all") sv None]
                    | None =>
                        if (1 <? n_sg_z)%Z then
                          [TsIf (TcondCmp TcmpGt (TixVar "sg") (TixConst 0%Z))
                             [TsZeroTile id_call "carry_all"] []]
                        else []
                    end in
                let load_prev_acc :=
                  if (1 <? n_sg_z)%Z then
                    let rmw :=
                      if need_bf then
                        [trn_tile_load_2d id_obf "out_bf" ob "out_hbm" tile_d tile_l d0 d_cur l0 l_cur [];
                         TsElemUnaryExact
                           (tile_ref2 id_acc "acc_sbuf" (TixConst 0%Z) d_cur (TixConst 0%Z) l_cur)
                           (tile_ref2 id_obf "out_bf" (TixConst 0%Z) d_cur (TixConst 0%Z) l_cur)
                           (TileUnaryCast TileF32) false None]
                      else
                        [trn_tile_load_2d id_acc "acc_sbuf" ob "out_hbm" tile_d tile_l d0 d_cur l0 l_cur []] in
                    [TsIf (TcondCmp TcmpGt (TixVar "sg") (TixConst 0%Z)) rmw []]
                  else [] in
                let store_acc :=
                  if need_bf then
                    [TsElemUnaryExact
                       (tile_ref2 id_obf "out_bf" (TixConst 0%Z) d_cur (TixConst 0%Z) l_cur)
                       (tile_ref2 id_acc "acc_sbuf" (TixConst 0%Z) d_cur (TixConst 0%Z) l_cur)
                       (TileUnaryCast TileBF16) false None;
                     TsHbmStore (hbm_ref2 ob "out_hbm" d0 (TixAdd d0 d_cur) l0 (TixAdd l0 l_cur))
                                (tile_ref2 id_obf "out_bf" (TixConst 0%Z) d_cur (TixConst 0%Z) l_cur)
                                tile_d tile_l]
                  else
                    [TsHbmStore (hbm_ref2 ob "out_hbm" d0 (TixAdd d0 d_cur) l0 (TixAdd l0 l_cur))
                                (tile_ref2 id_acc "acc_sbuf" (TixConst 0%Z) d_cur (TixConst 0%Z) l_cur)
                                tile_d tile_l] in
                let scan_stmts :=
                  if single_l_tile then
                    [TsAffineScan (tile_var_ref id_scan "scan_sbuf")
                       (tile_var_ref id_da "dA_sbuf") (tile_var_ref id_db "dB_sbuf")
                       (tile_var_ref id_cone "carry_sbuf") TileBinMul TileBinAdd tile_d tile_l]
                  else
                    [TsElemUnaryExact (tile_var_ref id_cone "carry_sbuf")
                       (tile_ref2 id_call "carry_all" (TixConst 0%Z) (TixConst 128%Z)
                                  si_loc (TixAdd si_loc (TixConst 1%Z)))
                       TileUnaryCopy false None;
                     TsAffineScan (tile_var_ref id_scan "scan_sbuf")
                       (tile_var_ref id_da "dA_sbuf") (tile_var_ref id_db "dB_sbuf")
                       (tile_var_ref id_cone "carry_sbuf") TileBinMul TileBinAdd tile_d tile_l;
                     TsElemUnaryExact
                       (tile_ref2 id_call "carry_all" (TixConst 0%Z) (TixConst 128%Z)
                                  si_loc (TixAdd si_loc (TixConst 1%Z)))
                       (tile_ref2 id_scan "scan_sbuf" (TixConst 0%Z) (TixConst 128%Z)
                                  (TixSub l_cur (TixConst 1%Z)) l_cur)
                       TileUnaryCopy false None] in
                let si_body :=
                  [TsLet "si" (TixAdd (TixVar "sg0") si_loc)] ++
                  ld_row ++ a_stmts ++ [
                    TsElemUnaryExact (tile_var_ref id_da "dA_sbuf") (tile_var_ref t0_id t0_v)
                      TileUnaryCopy false None
                  ] ++ b_stmts ++ [
                    TsElemUnaryExact (tile_var_ref id_db "dB_sbuf") (tile_var_ref t0_id t0_v)
                      TileUnaryCopy false None
                  ] ++ scan_stmts ++ y_stmts ++ [
                    TsElemBinary (tile_var_ref id_acc "acc_sbuf")
                      (tile_var_ref id_acc "acc_sbuf") (tile_var_ref t0_id t0_v) TileBinAdd None
                  ] in
                let li_body :=
                  tpb_finish b_li2 [] ([
                    TsLet "l0" (TixMul (TixVar "li") (TixConst tile_l_z));
                    TsLet "l_cur" (TixMin (TixConst tile_l_z) (TixSub (TixConst l_dim) l0))
                  ] ++ load_prev_acc ++ tpb_finish b_fl1 [] (
                    ld_full ++ tpb_finish b_st6 [] [
                      TsFor "si_loc" (TixConst 0%Z) (TixVar "sg_cur") (TixConst 1%Z) TlkSequential si_body
                    ]
                  ) ++ store_acc) in
                let body := [
                  TsFor "di" (TixConst 0%Z) (TixConst (ceil_div_z d_dim 128%Z)) (TixConst 1%Z) TlkParallel
                    (tpb_finish b_di1 [] ([
                      TsLet "d0" (TixMul (TixVar "di") (TixConst 128%Z));
                      TsLet "d_cur" (TixMin (TixConst 128%Z) (TixSub (TixConst d_dim) d0))
                    ] ++ init_single_carry ++ [
                      TsFor "sg" (TixConst 0%Z) (TixConst n_sg_z) (TixConst 1%Z) TlkSequential
                        (tpb_finish b_sg1 [] ([
                          TsLet "sg0" (TixMul (TixVar "sg") (TixConst s_blk_z));
                          TsLet "sg_cur" (TixMin (TixConst s_blk_z) (TixSub (TixConst s_dim) (TixVar "sg0")))
                        ] ++ ld_col ++ init_carry_all ++ [
                          TsFor "li" (TixConst 0%Z) (TixConst (ceil_div_z l_dim tile_l_z))
                            (TixConst 1%Z) TlkSequential li_body
                        ]))
                    ]))
                ] in
                Some (mk_tile_program sym (ttc_arch caps) hbm_decls params ["out_hbm"]
                        (nat_dedup (in_ids ++ [ob])) [ob] [] 1%Z (tss_sbuf_ssa_unpin sched) body)
            | _, _, _, _, _, _, _ => None
            end
          else
            (* Non-accumulating scan: canonical (di, si, li) order. *)
            let b_si0 := tpb_init in
            let '(id_car,  b_si1) := tpb_alloc_2d b_si0 "carry_sbuf" tile_d 1%nat TileF32 true in
            let b_li0 := tpb_fork b_si1 in
            let '(lbs,     b_li1) := trn_alloc_dag_loads b_li0 0%nat tile_d tile_l load_keys in
            let '(id_da,   b_li2) := tpb_alloc_2d b_li1 "dA_sbuf" tile_d tile_l TileF32 false in
            let '(id_db,   b_li3) := tpb_alloc_2d b_li2 "dB_sbuf" tile_d tile_l TileF32 false in
            let '(id_scan, b_li4) := tpb_alloc_2d b_li3 "scan_sbuf" tile_d tile_l TileF32 false in
            let '(id_obf,  b_li5) :=
              if need_bf then tpb_alloc_2d b_li4 "out_bf" tile_d tile_l TileBF16 false
              else (0%nat, b_li4) in
            let '(tmps,    b_li6) :=
              tpb_alloc_temps_aux b_li5 0%nat n_temps tile_d tile_l false in
            let denv :=
              mk_trn_dag_env clf
                (map (fun lb => (tlb_key lb, (tlb_tid lb, tlb_var lb))) lbs)
                [] [(scan_res_id, (id_scan, "scan_sbuf"))] tmps [] in
            match trn_emit_dag_load_stmts st tile_d tile_l 0%Z d0 d_cur l0 l_cur si si [] lbs,
                  compile_expr_trn denv 0%nat a_e,
                  compile_expr_trn denv 0%nat b_e,
                  compile_expr_trn denv 0%nat y_contrib,
                  tmps with
            | Some ld_stmts, Some a_stmts, Some b_stmts, Some y_stmts, (t0_id, t0_v) :: _ =>
                let init_carry :=
                  match init_const_nonzero_opt with
                  | Some sv =>
                      [TsElemScalar (tile_var_ref id_car "carry_sbuf") (tile_var_ref id_car "carry_sbuf")
                         TileBinAdd sv None false None]
                  | None => []
                  end in
                let store_y :=
                  if need_bf then
                    [TsElemUnaryExact
                       (tile_ref2 id_obf "out_bf" (TixConst 0%Z) d_cur (TixConst 0%Z) l_cur)
                       (tile_ref2 t0_id t0_v (TixConst 0%Z) d_cur (TixConst 0%Z) l_cur)
                       (TileUnaryCast TileBF16) false None;
                     TsHbmStore (hbm_ref2 ob "out_hbm" d0 (TixAdd d0 d_cur) l0 (TixAdd l0 l_cur))
                                (tile_ref2 id_obf "out_bf" (TixConst 0%Z) d_cur (TixConst 0%Z) l_cur)
                                tile_d tile_l]
                  else
                    [TsHbmStore (hbm_ref2 ob "out_hbm" d0 (TixAdd d0 d_cur) l0 (TixAdd l0 l_cur))
                                (tile_ref2 t0_id t0_v (TixConst 0%Z) d_cur (TixConst 0%Z) l_cur)
                                tile_d tile_l] in
                let carry_update :=
                  if single_l_tile then []
                  else
                    [TsElemUnaryExact (tile_var_ref id_car "carry_sbuf")
                       (tile_ref2 id_scan "scan_sbuf" (TixConst 0%Z) (TixConst 128%Z)
                                  (TixSub l_cur (TixConst 1%Z)) l_cur)
                       TileUnaryCopy false None] in
                let l_loop :=
                  TsFor "li" (TixConst 0%Z) (TixConst (ceil_div_z l_dim tile_l_z)) (TixConst 1%Z) TlkSequential ([
                    TsLet "l0" (TixMul (TixVar "li") (TixConst tile_l_z));
                    TsLet "l_cur" (TixMin (TixConst tile_l_z) (TixSub (TixConst l_dim) l0))
                  ] ++ ld_stmts ++ a_stmts ++ [
                    TsElemUnaryExact (tile_var_ref id_da "dA_sbuf") (tile_var_ref t0_id t0_v)
                      TileUnaryCopy false None
                  ] ++ b_stmts ++ [
                    TsElemUnaryExact (tile_var_ref id_db "dB_sbuf") (tile_var_ref t0_id t0_v)
                      TileUnaryCopy false None;
                    TsAffineScan (tile_var_ref id_scan "scan_sbuf")
                      (tile_var_ref id_da "dA_sbuf") (tile_var_ref id_db "dB_sbuf")
                      (tile_var_ref id_car "carry_sbuf") TileBinMul TileBinAdd tile_d tile_l
                  ] ++ carry_update ++ y_stmts ++ store_y) in
                let body := [
                  TsFor "di" (TixConst 0%Z) (TixConst (ceil_div_z d_dim 128%Z)) (TixConst 1%Z) TlkParallel [
                    TsLet "d0" (TixMul (TixVar "di") (TixConst 128%Z));
                    TsLet "d_cur" (TixMin (TixConst 128%Z) (TixSub (TixConst d_dim) d0));
                    TsFor "si" (TixConst 0%Z) (TixConst s_dim) (TixConst 1%Z) TlkSequential
                      (tpb_finish b_si1 [] (init_carry ++ tpb_finish b_li6 [] [l_loop]))
                  ]
                ] in
                Some (mk_tile_program sym (ttc_arch caps) hbm_decls params ["out_hbm"]
                        (nat_dedup (in_ids ++ [ob])) [ob] [] 1%Z (tss_sbuf_ssa_unpin sched) body)
            | _, _, _, _, _ => None
            end
      end
  end.


(** ** 6. Trainium Multi-Stage Fused Slice Lowerers *)

Definition match_elem_add_stage (st : bound_pipeline_stage) : option (nat * nat * nat * Z) :=
  match bps_bound st with
  | BoundElementwiseDag e =>
      match bed_stores e with
      | [bs] =>
          match unwrap_cast_expr (bsd_expr (bes_expr bs)) with
          | SEBinary BinAdd e1 e2 =>
              match unwrap_cast_expr e1, unwrap_cast_expr e2 with
              | SELoad p1 _ _, SELoad p2 _ _ =>
                  match stage_buf st p1, stage_buf st p2, stage_buf st (bes_out_buf bs) with
                  | Some b1, Some b2, Some bo => Some (b1, b2, bo, (bed_m e * bed_n e)%Z)
                  | _, _, _ => None
                  end
              | _, _ => None
              end
          | _ => None
          end
      | _ => None
      end
  | _ => None
  end.

Definition match_elem_add_stage_fmts (st : bound_pipeline_stage)
    : option (nat * floating_format * nat * floating_format * nat * Z) :=
  match bps_bound st with
  | BoundElementwiseDag e =>
      match bed_stores e with
      | [bs] =>
          match unwrap_cast_expr (bsd_expr (bes_expr bs)) with
          | SEBinary BinAdd e1 e2 =>
              match unwrap_cast_expr e1, unwrap_cast_expr e2 with
              | SELoad p1 f1 _, SELoad p2 f2 _ =>
                  match stage_buf st p1, stage_buf st p2, stage_buf st (bes_out_buf bs) with
                  | Some b1, Some b2, Some bo => Some (b1, f1, b2, f2, bo, (bed_m e * bed_n e)%Z)
                  | _, _, _ => None
                  end
              | _, _ => None
              end
          | _ => None
          end
      | _ => None
      end
  | _ => None
  end.

Fixpoint find_buf_load_fmt (target_p : nat) (e : bound_scalar_expr) : option floating_format :=
  match e with
  | SEConstF _ _ | SEParamFloat _ _ | SECarry _ => None
  | SELoad p fmt _ => if Nat.eqb p target_p then Some fmt else None
  | SEConvert _ _ _ x | SEUnary _ x => find_buf_load_fmt target_p x
  | SEBinary _ a b =>
      match find_buf_load_fmt target_p a with
      | Some f => Some f
      | None => find_buf_load_fmt target_p b
      end
  | SEFma a b c =>
      match find_buf_load_fmt target_p a with
      | Some f => Some f
      | None =>
          match find_buf_load_fmt target_p b with
          | Some f => Some f
          | None => find_buf_load_fmt target_p c
          end
      end
  | SESelect _ y n =>
      match find_buf_load_fmt target_p y with
      | Some f => Some f
      | None => find_buf_load_fmt target_p n
      end
  end.

Definition row_reduce_buf_fmt (r : bound_row_reduce) (p : nat) : floating_format :=
  match find_buf_load_fmt p (bsd_expr (brr_apply_dag r)) with
  | Some f => f
  | None =>
      match brr_combiner r with
      | Some comb =>
          match find_buf_load_fmt p (bsd_expr comb) with
          | Some f => f
          | None => brr_input_dtype r
          end
      | None => brr_input_dtype r
      end
  end.

Definition match_elem_silu_mul_stage (st : bound_pipeline_stage)
    : option (nat * nat * nat * floating_format) :=
  match bps_bound st with
  | BoundElementwiseDag e =>
      match bed_stores e with
      | [bs] =>
          let check_pair e_gate e_up :=
            match unwrap_cast_expr e_gate, unwrap_cast_expr e_up with
            | SEUnary UnarySilu eg, eu =>
                match unwrap_cast_expr eg, unwrap_cast_expr eu with
                | SELoad pg _ _, SELoad pu _ _ =>
                    match stage_buf st pg, stage_buf st pu, stage_buf st (bes_out_buf bs) with
                    | Some bg, Some bu, Some bo => Some (bg, bu, bo, bes_out_dtype bs)
                    | _, _, _ => None
                    end
                | _, _ => None
                end
            | _, _ => None
            end in
          match unwrap_cast_expr (bsd_expr (bes_expr bs)) with
          | SEBinary BinMul e1 e2 =>
              match check_pair e1 e2 with
              | Some r => Some r
              | None => check_pair e2 e1
              end
          | _ => None
          end
      | _ => None
      end
  | _ => None
  end.

(** *** 6.1 Fused [FspPreNormContraction] ([[add?; rmsnorm; gemm]]) *)

Definition lower_trn_fused_prenorm_contraction
    (caps : tile_target_caps) (sched : tile_schedule_spec) (sym : string)
    (add_opt : option (nat * floating_format * nat * floating_format * nat))
    (st_rms : bound_pipeline_stage) (r : bound_row_reduce)
    (st_mm : bound_pipeline_stage) (c : bound_contraction)
    (live_after : list nat)
    : option (tile_program * list nat) :=
  match brr_kind r with
  | RowNormSumSq =>
      match stage_buf st_rms (brr_input_buf r), stage_buf_opt st_rms (brr_residual_buf r),
            stage_buf_opt st_rms (brr_weight_buf r), stage_buf st_rms (brr_out_buf r),
            stage_buf st_mm (bc_lhs_buf c), stage_buf st_mm (bc_rhs_buf c), stage_buf st_mm (bc_out_buf c) with
      | Some rms_in, Some rms_res_opt, Some wb_opt, Some rms_out, Some mm_lhs, Some mm_rhs, Some mm_out =>
          let m := bc_m c in let n := bc_n c in let k := bc_k c in
          let m_nat := Z.to_nat m in let n_nat := Z.to_nat n in let k_nat := Z.to_nat k in
          let add_ok :=
            match add_opt with
            | Some (_, _, _, _, a_out) =>
                Nat.eqb a_out rms_in &&
                match rms_res_opt with None => true | Some _ => false end
            | None => true
            end in
          let inter_bufs :=
            nat_dedup (rms_out :: match add_opt with Some (_, _, _, _, ao) => [ao] | None => [] end) in
          if add_ok && contraction_dims_posb c && Nat.eqb rms_out mm_lhs &&
             (brr_m r =? m)%Z && (brr_n r =? k)%Z &&
             (bc_batch c =? 1)%Z && (bc_n_q_heads c =? 1)%Z &&
             negb (bc_lhs_transposed c) && negb (bc_rhs_transposed c) &&
             dead_intermediates_okb inter_bufs live_after then
            let tile_n : nat := if (n <=? 128)%Z then 128%nat else 512%nat in
            let tile_n_z := Z.of_nat tile_n in
            let out_dt := floating_to_tile_dtype caps (bc_out_dtype c) in
            let in_dt := floating_to_tile_dtype caps (brr_input_dtype r) in
            let w_dt :=
              match brr_weight_buf r with
              | Some wp => floating_to_tile_dtype caps (row_reduce_buf_fmt r wp)
              | None => in_dt
              end in
            let rhs_dt := floating_to_tile_dtype caps (bc_rhs_dtype c) in
            let eps_sv :=
              match brr_eps_bits r with
              | Some bits => match fp32_bits_to_trn_scalar bits with Some sv => sv | None => TscSci 1%Z (-6)%Z end
              | None => TscSci 1%Z (-6)%Z
              end in
            let inv_k_sv := TscRatio 1%Z k in
            let '(in_a, in_a_dt, in_b_opt, in_b_dt) :=
              match add_opt with
              | Some (a0, f0, a1, f1, _) =>
                  (a0, floating_to_tile_dtype caps f0, Some a1, floating_to_tile_dtype caps f1)
              | None =>
                  let bdt :=
                    match brr_residual_buf r with
                    | Some rp => floating_to_tile_dtype caps (row_reduce_buf_fmt r rp)
                    | None => in_dt
                    end in
                  (rms_in, in_dt, rms_res_opt, bdt)
              end in
            let in_ids := nat_dedup
              (in_a :: (match in_b_opt with Some b => [b] | None => [] end) ++
                       (match wb_opt with Some w => [w] | None => [] end) ++ [mm_rhs]) in
            let hbm_decls :=
              [mk_hbm_decl_static in_a (buf_var in_a) [m_nat; k_nat] in_a_dt false false] ++
              (match in_b_opt with
               | Some b1 =>
                   if Nat.eqb b1 in_a then []
                   else [mk_hbm_decl_static b1 (buf_var b1) [m_nat; k_nat] in_b_dt false false]
               | None => []
               end) ++
              (match wb_opt with
               | Some wb => [mk_hbm_decl_static wb (buf_var wb) [1%nat; k_nat] w_dt false false]
               | None => []
               end) ++
              [mk_hbm_decl_static mm_rhs (buf_var mm_rhs) [k_nat; n_nat] rhs_dt false false;
               mk_hbm_decl_static mm_out "out_hbm" [m_nat; n_nat] out_dt true true] in
            let fast_path : bool :=
              (m mod 128 =? 0)%Z && (128 <=? k)%Z && (k <=? 4096)%Z && (k mod 128 =? 0)%Z &&
              ((n <=? 128)%Z || (n mod 512 =? 0)%Z) in
            if fast_path then
              let k_tiles_z := (k / 128)%Z in
              let k_tiles_nat := Z.to_nat k_tiles_z in
              let in_is_bf := tile_dtype_is_bf16b in_dt in
              let b_w0 := tpb_init in
              let '(id_wb, b_wb, hoist_w_stmts) :=
                match wb_opt with
                | Some wb =>
                    let '(id_ws, bw1) := tpb_alloc_2d b_w0 "w_s" 1%nat k_nat w_dt false in
                    let b_wb0 := tpb_fork bw1 in
                    let '(id_wb, b_wb1) := tpb_alloc_2d b_wb0 "w_b" 128%nat k_nat w_dt false in
                    (id_wb, b_wb1,
                     tpb_finish bw1 [] [
                       TsHbmLoad (tile_var_ref id_ws "w_s")
                                 (hbm_ref2 wb (buf_var wb) (TixConst 0%Z) (TixConst 1%Z) (TixConst 0%Z) (TixConst k))
                                 1%nat k_nat false;
                       TsBroadcastRow (tile_var_ref id_wb "w_b") (tile_var_ref id_ws "w_s") 128%nat k_nat w_dt
                     ])
                | None => (0%nat, b_w0, [])
                end in
              let b_xs0 := tpb_fork b_wb in
              let '(id_xts, b_xs1) := tpb_alloc b_xs0 "x_t_strip" 128%nat [k_tiles_nat; 128%nat] TileBF16 false in
              let b_xn0 := tpb_fork b_xs1 in
              let '(id_src_tr, v_src_tr, b_xn1) :=
                if in_is_bf then
                  let '(ih, b1) := tpb_alloc_2d b_xn0 "h_sbuf" 128%nat k_nat TileBF16 false in
                  (ih, "h_sbuf", b1)
                else
                  let '(ix, b1) := tpb_alloc_2d b_xn0 "x_norm_bf" 128%nat k_nat TileBF16 false in
                  (ix, "x_norm_bf", b1) in
              let b_rm0 := tpb_fork b_xn1 in
              let '(id_h, v_h, b_rm1) :=
                if in_is_bf then (id_src_tr, v_src_tr, b_rm0)
                else
                  let '(ih, b1) := tpb_alloc_2d b_rm0 "h_sbuf" 128%nat k_nat in_dt false in
                  (ih, "h_sbuf", b1) in
              let '(id_b, id_sq, v_sq, b_rm2) :=
                match in_b_opt with
                | Some _ =>
                    (* Reuse dead b_sbuf as sq destination so activation_reduce(square) needs 0 extra SBUF! *)
                    let '(ib, b1) := tpb_alloc_2d b_rm1 "b_sbuf" 128%nat k_nat in_dt false in
                    (ib, ib, "b_sbuf", b1)
                | None =>
                    let '(isq, b1) := tpb_alloc_2d b_rm1 "sq_sbuf" 128%nat k_nat in_dt false in
                    (0%nat, isq, "sq_sbuf", b1)
                end in
              let '(id_ss,  b_rm3) := tpb_alloc_2d b_rm2 "s_sum" 128%nat 1%nat TileF32 false in
              let '(id_ir,  b_rm4) := tpb_alloc_2d b_rm3 "inv_rms" 128%nat 1%nat TileF32 false in
              let b_wt0 := tpb_fork b_rm4 in
              let '(id_wt,  b_wt1) := tpb_alloc_2d b_wt0 "w_tile" 128%nat tile_n TileBF16 false in
              let b_dr0 := tpb_fork b_wt1 in
              let '(id_cs,  b_dr1) := tpb_alloc_2d b_dr0 "c_sbuf" 128%nat tile_n out_dt false in
              let m0 := TixVar "m0" in let k0 := TixVar "k0" in
              let n0 := TixVar "n0" in let n_cur := TixVar "n_cur" in
              let load_h_full :=
                match in_b_opt with
                | Some b1 =>
                    [TsHbmLoad (tile_var_ref id_h v_h)
                               (hbm_ref2 in_a (buf_var in_a) m0 (TixAdd m0 (TixConst 128%Z)) (TixConst 0%Z) (TixConst k))
                               128%nat k_nat false;
                     TsHbmLoad (tile_var_ref id_b "b_sbuf")
                               (hbm_ref2 b1 (buf_var b1) m0 (TixAdd m0 (TixConst 128%Z)) (TixConst 0%Z) (TixConst k))
                               128%nat k_nat false;
                     TsElemBinary (tile_var_ref id_h v_h)
                       (tile_var_ref id_h v_h) (tile_var_ref id_b "b_sbuf") TileBinAdd None]
                | None =>
                    [TsHbmLoad (tile_var_ref id_h v_h)
                               (hbm_ref2 in_a (buf_var in_a) m0 (TixAdd m0 (TixConst 128%Z)) (TixConst 0%Z) (TixConst k))
                               128%nat k_nat false]
                end in
              let apply_w_full :=
                match wb_opt with
                | Some _ =>
                    [TsElemBinary (tile_var_ref id_h v_h)
                       (tile_var_ref id_h v_h) (tile_var_ref id_wb "w_b") TileBinMul None]
                | None => []
                end in
              let maybe_cast_bf :=
                if in_is_bf then []
                else
                  [TsElemUnaryExact (tile_var_ref id_src_tr v_src_tr) (tile_var_ref id_h v_h)
                     (TileUnaryCast TileBF16) false None] in
              let phase1_norm :=
                tpb_finish b_rm4 [] (
                  load_h_full ++ [
                    TsElemBinary (tile_var_ref id_sq v_sq)
                      (tile_var_ref id_h v_h) (tile_var_ref id_h v_h) TileBinMul None;
                    TsRowReduce (tile_var_ref id_ss "s_sum") (tile_var_ref id_sq v_sq)
                      TileRedAdd 1%nat 128%nat k_nat;
                    TsElemScalar (tile_var_ref id_ss "s_sum") (tile_var_ref id_ss "s_sum")
                      TileBinMul inv_k_sv (Some (TileBinAdd, eps_sv)) false None;
                    TsElemLut (tile_var_ref id_ir "inv_rms") (tile_var_ref id_ss "s_sum")
                      TileLutRsqrt None None false None;
                    TsElemScalar (tile_var_ref id_h v_h) (tile_var_ref id_h v_h)
                      TileBinMul (TscRef (tile_var_ref id_ir "inv_rms")) None false None
                  ] ++ apply_w_full ++ maybe_cast_bf
                ) in
              let phase2_transpose := [
                TsFor "ki" (TixConst 0%Z) (TixConst k_tiles_z) (TixConst 1%Z) TlkParallel [
                  TsLet "k0" (TixMul (TixVar "ki") (TixConst 128%Z));
                  TsTranspose 7%Z "t_psum"
                    (tile_ref3_mid id_xts "x_t_strip" (TixConst 0%Z) (TixConst 128%Z) (TixVar "ki")
                                   (TixConst 0%Z) (TixConst 128%Z))
                    (tile_ref2 id_src_tr v_src_tr (TixConst 0%Z) (TixConst 128%Z)
                               k0 (TixAdd k0 (TixConst 128%Z)))
                    128%nat 128%nat TileBF16 false
                ]
              ] in
              let phase3_gemm := [
                TsFor "ni" (TixConst 0%Z) (TixConst (ceil_div_z n tile_n_z)) (TixConst 1%Z) TlkParallel ([
                  TsLet "n0" (TixMul (TixVar "ni") (TixConst tile_n_z));
                  TsLet "n_cur" (TixMin (TixConst tile_n_z) (TixSub (TixConst n) n0))
                ] ++ tpb_finish b_wt1 [] [
                  TsFor "ki" (TixConst 0%Z) (TixConst k_tiles_z) (TixConst 1%Z) TlkReduce [
                    TsLet "k0" (TixMul (TixVar "ki") (TixConst 128%Z));
                    trn_tile_load_2d id_wt "w_tile" mm_rhs (buf_var mm_rhs) 128%nat tile_n
                      k0 (TixConst 128%Z) n0 n_cur [];
                    TsContraction 0%Z (accum_var_ref 0%Z "c_psum")
                      (tile_ref3_mid id_xts "x_t_strip" (TixConst 0%Z) (TixConst 128%Z) (TixVar "ki")
                                     (TixConst 0%Z) (TixConst 128%Z))
                      (tile_var_ref id_wt "w_tile")
                      128%nat 128%nat tile_n TileBF16 (TamOnLoopIv "ki") false
                  ]
                ] ++ tpb_finish b_dr1 [] [
                  TsAccumDrain (tile_var_ref id_cs "c_sbuf") 0%Z "c_psum" 128%nat tile_n None false;
                  TsHbmStore (hbm_ref2 mm_out "out_hbm" m0 (TixAdd m0 (TixConst 128%Z)) n0 (TixAdd n0 n_cur))
                             (tile_ref2 id_cs "c_sbuf" (TixConst 0%Z) (TixConst 128%Z) (TixConst 0%Z) n_cur)
                             128%nat tile_n
                ])
              ] in
              let psums := [
                TsAllocAccum 0%Z "c_psum" 128%nat tile_n;
                TsAllocAccum 7%Z "t_psum" 128%nat 128%nat
              ] in
              let mi_body :=
                TsLet "m0" (TixMul (TixVar "mi") (TixConst 128%Z)) ::
                tpb_finish b_xs1 [] (
                  tpb_finish b_xn1 [] (phase1_norm ++ phase2_transpose) ++
                  phase3_gemm
                ) in
              let body :=
                psums ++ tpb_finish b_wb hoist_w_stmts [
                  TsFor "mi" (TixConst 0%Z) (TixConst (m / 128)%Z) (TixConst 1%Z) TlkParallel mi_body
                ] in
              Some (mk_tile_program sym (ttc_arch caps) hbm_decls (map buf_var in_ids) ["out_hbm"]
                      (nat_dedup (in_ids ++ [mm_out])) [mm_out] inter_bufs 1%Z
                      (tss_sbuf_ssa_unpin sched) body,
                    inter_bufs)
            else
              (* General 2-pass fallback for ragged shapes or K > 4096. *)
              let b_m0 := tpb_init in
              let '(id_ts,  b_m1) := tpb_alloc_2d b_m0 "tot_sum" 128%nat 1%nat TileF32 true in
              let '(id_rm,  b_m2) := tpb_alloc_2d b_m1 "rms_sbuf" 128%nat 1%nat TileF32 false in
              let '(id_ir,  b_m3) := tpb_alloc_2d b_m2 "inv_rms" 128%nat 1%nat TileF32 false in
              let b_p10 := tpb_fork b_m3 in
              let '(id_a1,  b_p11) :=
                match in_b_opt with
                | Some _ => tpb_alloc_2d b_p10 "a_sbuf" 128%nat 128%nat TileF32 false
                | None => (0%nat, b_p10)
                end in
              let '(id_b1,  b_p12) :=
                match in_b_opt with
                | Some _ => tpb_alloc_2d b_p11 "b_sbuf" 128%nat 128%nat TileF32 false
                | None => (0%nat, b_p11)
                end in
              let '(id_h1,  b_p13) := tpb_alloc_2d b_p12 "h_fp32" 128%nat 128%nat TileF32 false in
              let '(id_sq,  b_p14) := tpb_alloc_2d b_p13 "sq_fp32" 128%nat 128%nat TileF32 false in
              let '(id_ps,  b_p15) := tpb_alloc_2d b_p14 "part_sum" 128%nat 1%nat TileF32 false in
              let b_p20 := tpb_fork b_p15 in
              let '(id_a2,  b_p21) :=
                match in_b_opt with
                | Some _ => tpb_alloc_2d b_p20 "a_sbuf_2" 128%nat 128%nat TileF32 false
                | None => (0%nat, b_p20)
                end in
              let '(id_b2,  b_p22) :=
                match in_b_opt with
                | Some _ => tpb_alloc_2d b_p21 "b_sbuf_2" 128%nat 128%nat TileF32 false
                | None => (0%nat, b_p21)
                end in
              let '(id_h2,  b_p23) := tpb_alloc_2d b_p22 "h_fp32_2" 128%nat 128%nat TileF32 false in
              let '(id_g,   b_p24) :=
                match wb_opt with
                | Some _ => tpb_alloc_2d b_p23 "g_sbuf" 1%nat 128%nat TileF32 false
                | None => (0%nat, b_p23)
                end in
              let '(id_gb,  b_p25) :=
                match wb_opt with
                | Some _ => tpb_alloc_2d b_p24 "g_bcast" 128%nat 128%nat TileF32 false
                | None => (0%nat, b_p24)
                end in
              let '(id_xn,  b_p26) := tpb_alloc_2d b_p25 "x_norm_bf" 128%nat 128%nat TileBF16 false in
              let '(id_xt,  b_p27) := tpb_alloc_2d b_p26 "x_t_bf" 128%nat 128%nat TileBF16 false in
              let '(id_w,   b_p28) := tpb_alloc_2d b_p27 "w_tile" 128%nat tile_n TileBF16 false in
              let b_dr0 := tpb_fork b_p28 in
              let '(id_c,   b_dr1) := tpb_alloc_2d b_dr0 "c_sbuf" 128%nat tile_n out_dt false in
              let m0 := TixVar "m0" in let m_cur := TixVar "m_cur" in
              let k0 := TixVar "k0" in let k_cur := TixVar "k_cur" in
              let n0 := TixVar "n0" in let n_cur := TixVar "n_cur" in
              let load_h (ia : nat) (va : string) (ib_id : nat) (vb : string) (ih : nat) (vh : string) :=
                match in_b_opt with
                | Some b1 =>
                    [trn_tile_load_2d ia va in_a (buf_var in_a) 128%nat 128%nat m0 m_cur k0 k_cur [];
                     trn_tile_load_2d ib_id vb b1 (buf_var b1) 128%nat 128%nat m0 m_cur k0 k_cur [];
                     TsElemBinary (tile_var_ref ih vh) (tile_var_ref ia va) (tile_var_ref ib_id vb) TileBinAdd None]
                | None =>
                    [trn_tile_load_2d ih vh in_a (buf_var in_a) 128%nat 128%nat m0 m_cur k0 k_cur []]
                end in
              let apply_w :=
                match wb_opt with
                | Some wb =>
                    [trn_tile_load_row1 id_g "g_sbuf" wb (buf_var wb) 128%nat (TixConst 0%Z) k0 k_cur;
                     TsBroadcastRow (tile_var_ref id_gb "g_bcast") (tile_var_ref id_g "g_sbuf") 128%nat 128%nat TileF32;
                     TsElemBinary (tile_var_ref id_h2 "h_fp32_2")
                       (tile_var_ref id_h2 "h_fp32_2") (tile_var_ref id_gb "g_bcast") TileBinMul None]
                | None => []
                end in
              let body := [
                TsAllocAccum 0%Z "c_psum" 128%nat tile_n;
                TsAllocAccum 7%Z "t_psum" 128%nat 128%nat;
                TsFor "mi" (TixConst 0%Z) (TixConst (ceil_div_z m 128%Z)) (TixConst 1%Z) TlkParallel
                  (tpb_finish b_m3 [] ([
                    TsLet "m0" (TixMul (TixVar "mi") (TixConst 128%Z));
                    TsLet "m_cur" (TixMin (TixConst 128%Z) (TixSub (TixConst m) m0))
                  ] ++ tpb_finish b_p15 [] [
                    TsFor "ki" (TixConst 0%Z) (TixConst (ceil_div_z k 128%Z)) (TixConst 1%Z) TlkSequential ([
                      TsLet "k0" (TixMul (TixVar "ki") (TixConst 128%Z));
                      TsLet "k_cur" (TixMin (TixConst 128%Z) (TixSub (TixConst k) k0))
                    ] ++ load_h id_a1 "a_sbuf" id_b1 "b_sbuf" id_h1 "h_fp32" ++ [
                      TsElemBinary (tile_var_ref id_sq "sq_fp32")
                        (tile_var_ref id_h1 "h_fp32") (tile_var_ref id_h1 "h_fp32") TileBinMul None;
                      TsRowReduce (tile_var_ref id_ps "part_sum") (tile_var_ref id_sq "sq_fp32")
                        TileRedAdd 1%nat 128%nat 128%nat;
                      TsElemBinary (tile_var_ref id_ts "tot_sum")
                        (tile_var_ref id_ts "tot_sum") (tile_var_ref id_ps "part_sum") TileBinAdd None
                    ])
                  ] ++ [
                    TsElemScalar (tile_var_ref id_rm "rms_sbuf") (tile_var_ref id_ts "tot_sum")
                      TileBinMul inv_k_sv (Some (TileBinAdd, eps_sv)) false None;
                    TsElemLut (tile_var_ref id_ir "inv_rms") (tile_var_ref id_rm "rms_sbuf")
                      TileLutRsqrt None None false None;
                    TsFor "ni" (TixConst 0%Z) (TixConst (ceil_div_z n tile_n_z)) (TixConst 1%Z) TlkParallel ([
                      TsLet "n0" (TixMul (TixVar "ni") (TixConst tile_n_z));
                      TsLet "n_cur" (TixMin (TixConst tile_n_z) (TixSub (TixConst n) n0))
                    ] ++ tpb_finish b_p28 [] [
                      TsFor "ki" (TixConst 0%Z) (TixConst (ceil_div_z k 128%Z)) (TixConst 1%Z) TlkReduce ([
                        TsLet "k0" (TixMul (TixVar "ki") (TixConst 128%Z));
                        TsLet "k_cur" (TixMin (TixConst 128%Z) (TixSub (TixConst k) k0))
                      ] ++ load_h id_a2 "a_sbuf_2" id_b2 "b_sbuf_2" id_h2 "h_fp32_2" ++ [
                        TsElemScalar (tile_var_ref id_h2 "h_fp32_2") (tile_var_ref id_h2 "h_fp32_2")
                          TileBinMul (TscRef (tile_var_ref id_ir "inv_rms")) None false None
                      ] ++ apply_w ++ [
                        TsElemUnaryExact (tile_var_ref id_xn "x_norm_bf") (tile_var_ref id_h2 "h_fp32_2")
                          (TileUnaryCast TileBF16) false None;
                        TsTranspose 7%Z "t_psum" (tile_var_ref id_xt "x_t_bf")
                          (tile_var_ref id_xn "x_norm_bf") 128%nat 128%nat TileBF16 false;
                        trn_tile_load_2d id_w "w_tile" mm_rhs (buf_var mm_rhs) 128%nat tile_n k0 k_cur n0 n_cur [];
                        TsContraction 0%Z (accum_var_ref 0%Z "c_psum")
                          (tile_var_ref id_xt "x_t_bf") (tile_var_ref id_w "w_tile")
                          128%nat 128%nat tile_n TileBF16 (TamOnLoopIv "ki") false
                      ])
                    ] ++ tpb_finish b_dr1 [] [
                      TsAccumDrain (tile_var_ref id_c "c_sbuf") 0%Z "c_psum" 128%nat tile_n None false;
                      TsHbmStore (hbm_ref2 mm_out "out_hbm" m0 (TixAdd m0 m_cur) n0 (TixAdd n0 n_cur))
                                 (tile_ref2 id_c "c_sbuf" (TixConst 0%Z) m_cur (TixConst 0%Z) n_cur)
                                 128%nat tile_n
                    ])
                  ]))
              ] in
              Some (mk_tile_program sym (ttc_arch caps) hbm_decls (map buf_var in_ids) ["out_hbm"]
                      (nat_dedup (in_ids ++ [mm_out])) [mm_out] inter_bufs 1%Z
                      (tss_sbuf_ssa_unpin sched) body,
                    inter_bufs)
          else None
      | _, _, _, _, _, _, _ => None
      end
  | _ => None
  end.

(** *** 6.2 Fused [FspPostContractionRowReduce]: [[gemm; add?; rmsnorm]] *)

Definition lower_trn_fused_post_contraction_norm
    (caps : tile_target_caps) (sched : tile_schedule_spec) (sym : string)
    (st_mm : bound_pipeline_stage) (c : bound_contraction)
    (add_opt : option (nat * floating_format * nat * floating_format * nat))
    (st_rms : bound_pipeline_stage) (r : bound_row_reduce)
    (live_after : list nat)
    : option (tile_program * list nat) :=
  match brr_kind r with
  | RowNormSumSq =>
      match stage_buf st_mm (bc_lhs_buf c), stage_buf st_mm (bc_rhs_buf c), stage_buf st_mm (bc_out_buf c),
            stage_buf st_rms (brr_input_buf r), stage_buf_opt st_rms (brr_residual_buf r),
            stage_buf_opt st_rms (brr_weight_buf r), stage_buf st_rms (brr_out_buf r) with
      | Some mm_lhs, Some mm_rhs, Some mm_out, Some rms_in, Some rms_res_opt, Some wb_opt, Some rms_out =>
          let m := bc_m c in let n := bc_n c in let k := bc_k c in
          let m_nat := Z.to_nat m in let n_nat := Z.to_nat n in let k_nat := Z.to_nat k in
          let '(chain_ok, c_res_opt, c_res_fmt, raw_inter) :=
            match add_opt with
            | Some (a0, f0, a1, f1, a_out) =>
                let c_other :=
                  if Nat.eqb a0 mm_out then Some (a1, f1)
                  else if Nat.eqb a1 mm_out then Some (a0, f0)
                  else None in
                match c_other with
                | Some (cb, cf) => (Nat.eqb a_out rms_in, Some cb, cf, [mm_out; a_out])
                | None => (false, None, Binary32, [])
                end
            | None =>
                if Nat.eqb mm_out rms_in then
                  let cf :=
                    match brr_residual_buf r with
                    | Some rp => row_reduce_buf_fmt r rp
                    | None => Binary32
                    end in
                  (true, rms_res_opt, cf, [mm_out])
                else match rms_res_opt with
                     | Some rb =>
                         if Nat.eqb mm_out rb then
                           (true, Some rms_in, row_reduce_buf_fmt r (brr_input_buf r), [mm_out])
                         else (false, None, Binary32, [])
                     | None => (false, None, Binary32, [])
                     end
            end in
          let inter_bufs := nat_dedup raw_inter in
          if chain_ok && contraction_dims_posb c &&
             (brr_m r =? m)%Z && (brr_n r =? n)%Z &&
             (bc_batch c =? 1)%Z && (bc_n_q_heads c =? 1)%Z &&
             negb (bc_lhs_transposed c) && negb (bc_rhs_transposed c) &&
             dead_intermediates_okb inter_bufs live_after then
            let out_dt := floating_to_tile_dtype caps (brr_out_dtype r) in
            let c_res_dt := floating_to_tile_dtype caps c_res_fmt in
            let w_dt :=
              match brr_weight_buf r with
              | Some wp => floating_to_tile_dtype caps (row_reduce_buf_fmt r wp)
              | None => TileF32
              end in
            let need_bf := tile_dtype_is_bf16b out_dt in
            let eps_sv :=
              match brr_eps_bits r with
              | Some bits => match fp32_bits_to_trn_scalar bits with Some sv => sv | None => TscSci 1%Z (-6)%Z end
              | None => TscSci 1%Z (-6)%Z
              end in
            let inv_n_sv := TscRatio 1%Z n in
            let in_ids := nat_dedup
              ([mm_lhs; mm_rhs] ++ (match c_res_opt with Some cb => [cb] | None => [] end) ++
               (match wb_opt with Some w => [w] | None => [] end)) in
            let hbm_decls :=
              [mk_hbm_decl_static mm_lhs (buf_var mm_lhs) [m_nat; k_nat] (floating_to_tile_dtype caps (bc_lhs_dtype c)) false false;
               mk_hbm_decl_static mm_rhs (buf_var mm_rhs) [k_nat; n_nat] (floating_to_tile_dtype caps (bc_rhs_dtype c)) false false] ++
              (match c_res_opt with
               | Some cb => [mk_hbm_decl_static cb (buf_var cb) [m_nat; n_nat] c_res_dt false false]
               | None => []
               end) ++
              (match wb_opt with
               | Some wb => [mk_hbm_decl_static wb (buf_var wb) [1%nat; n_nat] w_dt false false]
               | None => []
               end) ++
              [mk_hbm_decl_static rms_out "out_hbm" [m_nat; n_nat] out_dt true true] in
            let fast_path : bool :=
              (m mod 128 =? 0)%Z && (128 <=? n)%Z && (n <=? 4096)%Z && (n mod 128 =? 0)%Z &&
              (k mod 128 =? 0)%Z in
            if fast_path then
              let tile_n : nat := if (n mod 512 =? 0)%Z then 512%nat else 128%nat in
              let tile_n_z := Z.of_nat tile_n in
              let b_w0 := tpb_init in
              let '(id_wb, b_wb, hoist_w_stmts) :=
                match wb_opt with
                | Some wb =>
                    let '(id_ws, bw1) := tpb_alloc_2d b_w0 "w_s" 1%nat n_nat w_dt false in
                    let b_wb0 := tpb_fork bw1 in
                    let '(id_wb, b_wb1) := tpb_alloc_2d b_wb0 "w_b" 128%nat n_nat w_dt false in
                    (id_wb, b_wb1,
                     tpb_finish bw1 [] [
                       TsHbmLoad (tile_var_ref id_ws "w_s")
                                 (hbm_ref2 wb (buf_var wb) (TixConst 0%Z) (TixConst 1%Z) (TixConst 0%Z) (TixConst n))
                                 1%nat n_nat false;
                       TsBroadcastRow (tile_var_ref id_wb "w_b") (tile_var_ref id_ws "w_s") 128%nat n_nat w_dt
                     ])
                | None => (0%nat, b_w0, [])
                end in
              let b_h0 := tpb_fork b_wb in
              let '(id_h,  b_h1) := tpb_alloc_2d b_h0 "h_sbuf" 128%nat n_nat TileF32 false in
              let b_k0 := tpb_fork b_h1 in
              let '(id_ar, b_k1) := tpb_alloc_2d b_k0 "a_raw" 128%nat 128%nat TileBF16 false in
              let '(id_at, b_k2) := tpb_alloc_2d b_k1 "a_t" 128%nat 128%nat TileBF16 false in
              let '(id_bt, b_k3) := tpb_alloc_2d b_k2 "b_tile" 128%nat tile_n TileBF16 false in
              let b_ad0 := tpb_fork b_k3 in
              let '(id_ab, b_ad1) :=
                match c_res_opt with
                | Some _ => tpb_alloc_2d b_ad0 "ab_sbuf" 128%nat tile_n TileF32 false
                | None => (0%nat, b_ad0)
                end in
              let '(id_cs, b_ad2) :=
                match c_res_opt with
                | Some _ => tpb_alloc_2d b_ad1 "c_sbuf" 128%nat tile_n c_res_dt false
                | None => (0%nat, b_ad1)
                end in
              let b_n0 := tpb_fork b_ad2 in
              let '(id_sq, b_n1) := tpb_alloc_2d b_n0 "sq_sbuf" 128%nat n_nat out_dt false in
              let '(id_ss, b_n2) := tpb_alloc_2d b_n1 "s_sum" 128%nat 1%nat TileF32 false in
              let '(id_ir, b_n3) := tpb_alloc_2d b_n2 "inv_rms" 128%nat 1%nat TileF32 false in
              let '(id_yb, b_n4) :=
                if need_bf then tpb_alloc_2d b_n3 "y_bf" 128%nat n_nat TileBF16 false
                else (0%nat, b_n3) in
              let m0 := TixVar "m0" in let n0 := TixVar "n0" in let k0 := TixVar "k0" in
              let drain_to_h :=
                match c_res_opt with
                | Some cb =>
                    tpb_finish b_ad2 [] [
                      TsAccumDrain (tile_var_ref id_ab "ab_sbuf") 0%Z "c_psum" 128%nat tile_n None false;
                      TsHbmLoad (tile_var_ref id_cs "c_sbuf")
                                (hbm_ref2 cb (buf_var cb) m0 (TixAdd m0 (TixConst 128%Z))
                                          n0 (TixAdd n0 (TixConst tile_n_z)))
                                128%nat tile_n false;
                      TsElemBinary
                        (tile_ref2 id_h "h_sbuf" (TixConst 0%Z) (TixConst 128%Z)
                                   n0 (TixAdd n0 (TixConst tile_n_z)))
                        (tile_var_ref id_ab "ab_sbuf") (tile_var_ref id_cs "c_sbuf") TileBinAdd None
                    ]
                | None =>
                    [TsAccumDrain
                       (tile_ref2 id_h "h_sbuf" (TixConst 0%Z) (TixConst 128%Z)
                                  n0 (TixAdd n0 (TixConst tile_n_z)))
                       0%Z "c_psum" 128%nat tile_n None false]
                end in
              let phase1_gemm := [
                TsFor "ni" (TixConst 0%Z) (TixConst (n / tile_n_z)%Z) (TixConst 1%Z) TlkParallel ([
                  TsLet "n0" (TixMul (TixVar "ni") (TixConst tile_n_z))
                ] ++ tpb_finish b_k3 [] [
                  TsFor "ki" (TixConst 0%Z) (TixConst (k / 128)%Z) (TixConst 1%Z) TlkReduce [
                    TsLet "k0" (TixMul (TixVar "ki") (TixConst 128%Z));
                    TsHbmLoad (tile_var_ref id_ar "a_raw")
                              (hbm_ref2 mm_lhs (buf_var mm_lhs) m0 (TixAdd m0 (TixConst 128%Z))
                                        k0 (TixAdd k0 (TixConst 128%Z)))
                              128%nat 128%nat false;
                    TsHbmLoad (tile_var_ref id_bt "b_tile")
                              (hbm_ref2 mm_rhs (buf_var mm_rhs) k0 (TixAdd k0 (TixConst 128%Z))
                                        n0 (TixAdd n0 (TixConst tile_n_z)))
                              128%nat tile_n false;
                    TsTranspose 7%Z "t_psum" (tile_var_ref id_at "a_t") (tile_var_ref id_ar "a_raw")
                      128%nat 128%nat TileBF16 false;
                    TsContraction 0%Z (accum_var_ref 0%Z "c_psum")
                      (tile_var_ref id_at "a_t") (tile_var_ref id_bt "b_tile")
                      128%nat 128%nat tile_n TileBF16 (TamOnLoopIv "ki") false
                  ]
                ] ++ drain_to_h)
              ] in
              let scale_and_store :=
                match wb_opt, need_bf with
                | Some _, true =>
                    [TsElemScalar (tile_var_ref id_h "h_sbuf") (tile_var_ref id_h "h_sbuf")
                       TileBinMul (TscRef (tile_var_ref id_ir "inv_rms")) None false None;
                     TsElemBinary (tile_var_ref id_yb "y_bf")
                       (tile_var_ref id_h "h_sbuf") (tile_var_ref id_wb "w_b") TileBinMul None;
                     TsHbmStore (hbm_ref2 rms_out "out_hbm" m0 (TixAdd m0 (TixConst 128%Z)) (TixConst 0%Z) (TixConst n))
                                (tile_var_ref id_yb "y_bf") 128%nat n_nat]
                | None, true =>
                    [TsElemScalar (tile_var_ref id_yb "y_bf") (tile_var_ref id_h "h_sbuf")
                       TileBinMul (TscRef (tile_var_ref id_ir "inv_rms")) None false None;
                     TsHbmStore (hbm_ref2 rms_out "out_hbm" m0 (TixAdd m0 (TixConst 128%Z)) (TixConst 0%Z) (TixConst n))
                                (tile_var_ref id_yb "y_bf") 128%nat n_nat]
                | Some _, false =>
                    [TsElemScalar (tile_var_ref id_h "h_sbuf") (tile_var_ref id_h "h_sbuf")
                       TileBinMul (TscRef (tile_var_ref id_ir "inv_rms")) None false None;
                     TsElemBinary (tile_var_ref id_h "h_sbuf")
                       (tile_var_ref id_h "h_sbuf") (tile_var_ref id_wb "w_b") TileBinMul None;
                     TsHbmStore (hbm_ref2 rms_out "out_hbm" m0 (TixAdd m0 (TixConst 128%Z)) (TixConst 0%Z) (TixConst n))
                                (tile_var_ref id_h "h_sbuf") 128%nat n_nat]
                | None, false =>
                    [TsElemScalar (tile_var_ref id_h "h_sbuf") (tile_var_ref id_h "h_sbuf")
                       TileBinMul (TscRef (tile_var_ref id_ir "inv_rms")) None false None;
                     TsHbmStore (hbm_ref2 rms_out "out_hbm" m0 (TixAdd m0 (TixConst 128%Z)) (TixConst 0%Z) (TixConst n))
                                (tile_var_ref id_h "h_sbuf") 128%nat n_nat]
                end in
              let phase2_norm :=
                tpb_finish b_n4 [] ([
                  TsElemBinary (tile_var_ref id_sq "sq_sbuf")
                    (tile_var_ref id_h "h_sbuf") (tile_var_ref id_h "h_sbuf") TileBinMul None;
                  TsRowReduce (tile_var_ref id_ss "s_sum") (tile_var_ref id_sq "sq_sbuf")
                    TileRedAdd 1%nat 128%nat n_nat;
                  TsElemScalar (tile_var_ref id_ss "s_sum") (tile_var_ref id_ss "s_sum")
                    TileBinMul inv_n_sv (Some (TileBinAdd, eps_sv)) false None;
                  TsElemLut (tile_var_ref id_ir "inv_rms") (tile_var_ref id_ss "s_sum")
                    TileLutRsqrt None None false None
                ] ++ scale_and_store) in
              let body := [
                TsAllocAccum 0%Z "c_psum" 128%nat tile_n;
                TsAllocAccum 7%Z "t_psum" 128%nat 128%nat
              ] ++ tpb_finish b_wb hoist_w_stmts [
                TsFor "mi" (TixConst 0%Z) (TixConst (m / 128)%Z) (TixConst 1%Z) TlkParallel
                  (TsLet "m0" (TixMul (TixVar "mi") (TixConst 128%Z)) ::
                   tpb_finish b_h1 [] (phase1_gemm ++ phase2_norm))
              ] in
              Some (mk_tile_program sym (ttc_arch caps) hbm_decls (map buf_var in_ids) ["out_hbm"]
                      (nat_dedup (in_ids ++ [rms_out])) [rms_out] inter_bufs 1%Z
                      (tss_sbuf_ssa_unpin sched) body,
                    inter_bufs)
            else
              (* General 2-pass fallback for ragged shapes or N > 4096. *)
              let tile_n : nat := if (n <=? 128)%Z then 128%nat else 512%nat in
              let tile_n_z := Z.of_nat tile_n in
              let b_m0 := tpb_init in
              let '(id_ts,  b_m1) := tpb_alloc_2d b_m0 "tot_sum" 128%nat 1%nat TileF32 true in
              let '(id_rm,  b_m2) := tpb_alloc_2d b_m1 "rms_sbuf" 128%nat 1%nat TileF32 false in
              let '(id_ir,  b_m3) := tpb_alloc_2d b_m2 "inv_rms" 128%nat 1%nat TileF32 false in
              let b_k10 := tpb_fork b_m3 in
              let '(id_ar1, b_k11) := tpb_alloc_2d b_k10 "a_raw_1" 128%nat 128%nat TileBF16 false in
              let '(id_at1, b_k12) := tpb_alloc_2d b_k11 "a_t_1" 128%nat 128%nat TileBF16 false in
              let '(id_bt1, b_k13) := tpb_alloc_2d b_k12 "b_tile_1" 128%nat tile_n TileBF16 false in
              let b_p10 := tpb_fork b_k13 in
              let '(id_ab1, b_p11) := tpb_alloc_2d b_p10 "ab_sbuf_1" 128%nat tile_n TileF32 false in
              let '(id_cs1, b_p12) :=
                match c_res_opt with
                | Some _ => tpb_alloc_2d b_p11 "c_sbuf_1" 128%nat tile_n c_res_dt false
                | None => (0%nat, b_p11)
                end in
              let '(id_h1,  b_p13) := tpb_alloc_2d b_p12 "h_sbuf_1" 128%nat tile_n TileF32 true in
              let '(id_sq,  b_p14) := tpb_alloc_2d b_p13 "sq_sbuf" 128%nat tile_n TileF32 false in
              let '(id_ps,  b_p15) := tpb_alloc_2d b_p14 "part_sum" 128%nat 1%nat TileF32 false in
              let b_k20 := tpb_fork b_p15 in
              let '(id_ar2, b_k21) := tpb_alloc_2d b_k20 "a_raw_2" 128%nat 128%nat TileBF16 false in
              let '(id_at2, b_k22) := tpb_alloc_2d b_k21 "a_t_2" 128%nat 128%nat TileBF16 false in
              let '(id_bt2, b_k23) := tpb_alloc_2d b_k22 "b_tile_2" 128%nat tile_n TileBF16 false in
              let b_p20 := tpb_fork b_k23 in
              let '(id_ab2, b_p21) := tpb_alloc_2d b_p20 "ab_sbuf_2" 128%nat tile_n TileF32 false in
              let '(id_cs2, b_p22) :=
                match c_res_opt with
                | Some _ => tpb_alloc_2d b_p21 "c_sbuf_2" 128%nat tile_n c_res_dt false
                | None => (0%nat, b_p21)
                end in
              let '(id_h2,  b_p23) := tpb_alloc_2d b_p22 "h_sbuf_2" 128%nat tile_n TileF32 true in
              let '(id_g,   b_p24) :=
                match wb_opt with
                | Some _ => tpb_alloc_2d b_p23 "g_sbuf" 1%nat tile_n w_dt false
                | None => (0%nat, b_p23)
                end in
              let '(id_gb,  b_p25) :=
                match wb_opt with
                | Some _ => tpb_alloc_2d b_p24 "g_bcast" 128%nat tile_n w_dt false
                | None => (0%nat, b_p24)
                end in
              let '(id_y,   b_p26) := tpb_alloc_2d b_p25 "y_sbuf" 128%nat tile_n TileF32 false in
              let '(id_yb,  b_p27) :=
                if need_bf then tpb_alloc_2d b_p26 "y_bf" 128%nat tile_n TileBF16 false
                else (0%nat, b_p26) in
              let m0 := TixVar "m0" in let m_cur := TixVar "m_cur" in
              let k0 := TixVar "k0" in let k_cur := TixVar "k_cur" in
              let n0 := TixVar "n0" in let n_cur := TixVar "n_cur" in
              let mk_gemm_step (bk : tp_builder) (iar : nat) (var_ar : string)
                  (iat : nat) (var_at : string) (ibt : nat) (var_bt : string) :=
                tpb_finish bk [] [
                  TsFor "ki" (TixConst 0%Z) (TixConst (ceil_div_z k 128%Z)) (TixConst 1%Z) TlkReduce [
                    TsLet "k0" (TixMul (TixVar "ki") (TixConst 128%Z));
                    TsLet "k_cur" (TixMin (TixConst 128%Z) (TixSub (TixConst k) k0));
                    trn_tile_load_2d iar var_ar mm_lhs (buf_var mm_lhs) 128%nat 128%nat m0 m_cur k0 k_cur [];
                    trn_tile_load_2d ibt var_bt mm_rhs (buf_var mm_rhs) 128%nat tile_n k0 k_cur n0 n_cur [];
                    TsTranspose 7%Z "t_psum" (tile_var_ref iat var_at) (tile_var_ref iar var_ar)
                      128%nat 128%nat TileBF16 false;
                    TsContraction 0%Z (accum_var_ref 0%Z "c_psum")
                      (tile_var_ref iat var_at) (tile_var_ref ibt var_bt)
                      128%nat 128%nat tile_n TileBF16 (TamOnLoopIv "ki") false
                  ]
                ] in
              let mk_drain_h (iab : nat) (vab : string) (ics : nat) (vcs : string) (ih : nat) (vh : string) :=
                TsAccumDrain (tile_var_ref iab vab) 0%Z "c_psum" 128%nat tile_n None false ::
                match c_res_opt with
                | Some cb =>
                    [trn_tile_load_2d ics vcs cb (buf_var cb) 128%nat tile_n m0 m_cur n0 n_cur [];
                     TsElemBinary
                       (tile_ref2 ih vh (TixConst 0%Z) m_cur (TixConst 0%Z) n_cur)
                       (tile_ref2 iab vab (TixConst 0%Z) m_cur (TixConst 0%Z) n_cur)
                       (tile_ref2 ics vcs (TixConst 0%Z) m_cur (TixConst 0%Z) n_cur) TileBinAdd None]
                | None =>
                    [TsElemUnaryExact
                       (tile_ref2 ih vh (TixConst 0%Z) m_cur (TixConst 0%Z) n_cur)
                       (tile_ref2 iab vab (TixConst 0%Z) m_cur (TixConst 0%Z) n_cur)
                       TileUnaryCopy false None]
                end in
              let apply_w :=
                match wb_opt with
                | Some wb =>
                    [trn_tile_load_row1 id_g "g_sbuf" wb (buf_var wb) tile_n (TixConst 0%Z) n0 n_cur;
                     TsBroadcastRow (tile_var_ref id_gb "g_bcast") (tile_var_ref id_g "g_sbuf") 128%nat tile_n w_dt;
                     TsElemBinary
                       (tile_ref2 id_y "y_sbuf" (TixConst 0%Z) m_cur (TixConst 0%Z) n_cur)
                       (tile_ref2 id_y "y_sbuf" (TixConst 0%Z) m_cur (TixConst 0%Z) n_cur)
                       (tile_ref2 id_gb "g_bcast" (TixConst 0%Z) m_cur (TixConst 0%Z) n_cur) TileBinMul None]
                | None => []
                end in
              let store_y :=
                if need_bf then
                  [TsElemUnaryExact
                     (tile_ref2 id_yb "y_bf" (TixConst 0%Z) m_cur (TixConst 0%Z) n_cur)
                     (tile_ref2 id_y "y_sbuf" (TixConst 0%Z) m_cur (TixConst 0%Z) n_cur)
                     (TileUnaryCast TileBF16) false None;
                   TsHbmStore (hbm_ref2 rms_out "out_hbm" m0 (TixAdd m0 m_cur) n0 (TixAdd n0 n_cur))
                              (tile_ref2 id_yb "y_bf" (TixConst 0%Z) m_cur (TixConst 0%Z) n_cur)
                              128%nat tile_n]
                else
                  [TsHbmStore (hbm_ref2 rms_out "out_hbm" m0 (TixAdd m0 m_cur) n0 (TixAdd n0 n_cur))
                              (tile_ref2 id_y "y_sbuf" (TixConst 0%Z) m_cur (TixConst 0%Z) n_cur)
                              128%nat tile_n] in
              let body := [
                TsAllocAccum 0%Z "c_psum" 128%nat tile_n;
                TsAllocAccum 7%Z "t_psum" 128%nat 128%nat;
                TsFor "mi" (TixConst 0%Z) (TixConst (ceil_div_z m 128%Z)) (TixConst 1%Z) TlkParallel
                  (tpb_finish b_m3 [] [
                    TsLet "m0" (TixMul (TixVar "mi") (TixConst 128%Z));
                    TsLet "m_cur" (TixMin (TixConst 128%Z) (TixSub (TixConst m) m0));
                    TsFor "ni" (TixConst 0%Z) (TixConst (ceil_div_z n tile_n_z)) (TixConst 1%Z) TlkSequential ([
                      TsLet "n0" (TixMul (TixVar "ni") (TixConst tile_n_z));
                      TsLet "n_cur" (TixMin (TixConst tile_n_z) (TixSub (TixConst n) n0))
                    ] ++ mk_gemm_step b_k13 id_ar1 "a_raw_1" id_at1 "a_t_1" id_bt1 "b_tile_1" ++
                    tpb_finish b_p15 [] (
                      mk_drain_h id_ab1 "ab_sbuf_1" id_cs1 "c_sbuf_1" id_h1 "h_sbuf_1" ++ [
                        TsElemBinary (tile_var_ref id_sq "sq_sbuf")
                          (tile_var_ref id_h1 "h_sbuf_1") (tile_var_ref id_h1 "h_sbuf_1") TileBinMul None;
                        TsRowReduce (tile_var_ref id_ps "part_sum") (tile_var_ref id_sq "sq_sbuf")
                          TileRedAdd 1%nat 128%nat tile_n;
                        TsElemBinary (tile_var_ref id_ts "tot_sum")
                          (tile_var_ref id_ts "tot_sum") (tile_var_ref id_ps "part_sum") TileBinAdd None
                      ]
                    ));
                    TsElemScalar (tile_var_ref id_rm "rms_sbuf") (tile_var_ref id_ts "tot_sum")
                      TileBinMul inv_n_sv (Some (TileBinAdd, eps_sv)) false None;
                    TsElemLut (tile_var_ref id_ir "inv_rms") (tile_var_ref id_rm "rms_sbuf")
                      TileLutRsqrt None None false None;
                    TsFor "ni" (TixConst 0%Z) (TixConst (ceil_div_z n tile_n_z)) (TixConst 1%Z) TlkParallel ([
                      TsLet "n0" (TixMul (TixVar "ni") (TixConst tile_n_z));
                      TsLet "n_cur" (TixMin (TixConst tile_n_z) (TixSub (TixConst n) n0))
                    ] ++ mk_gemm_step b_k23 id_ar2 "a_raw_2" id_at2 "a_t_2" id_bt2 "b_tile_2" ++
                    tpb_finish b_p27 [] (
                      mk_drain_h id_ab2 "ab_sbuf_2" id_cs2 "c_sbuf_2" id_h2 "h_sbuf_2" ++ [
                        TsElemScalar (tile_var_ref id_y "y_sbuf") (tile_var_ref id_h2 "h_sbuf_2")
                          TileBinMul (TscRef (tile_var_ref id_ir "inv_rms")) None false None
                      ] ++ apply_w ++ store_y
                    ))
                  ])
              ] in
              Some (mk_tile_program sym (ttc_arch caps) hbm_decls (map buf_var in_ids) ["out_hbm"]
                      (nat_dedup (in_ids ++ [rms_out])) [rms_out] inter_bufs 1%Z
                      (tss_sbuf_ssa_unpin sched) body,
                    inter_bufs)
          else None
      | _, _, _, _, _, _, _ => None
      end
  | _ => None
  end.

(** *** 6.3 Fused [FspPostContractionRowReduce]: [[bmm; softmax]] *)

Definition lower_trn_fused_bmm_softmax
    (caps : tile_target_caps) (sched : tile_schedule_spec) (sym : string)
    (st_mm : bound_pipeline_stage) (c : bound_contraction)
    (st_sm : bound_pipeline_stage) (r : bound_row_reduce)
    (live_after : list nat)
    : option (tile_program * list nat) :=
  match brr_kind r with
  | RowSoftmax =>
      match stage_buf st_mm (bc_lhs_buf c), stage_buf st_mm (bc_rhs_buf c), stage_buf st_mm (bc_out_buf c),
            stage_buf st_sm (brr_input_buf r), stage_buf st_sm (brr_out_buf r) with
      | Some qb, Some kb, Some sb_mid, Some sm_in, Some ob =>
          let bsz := bc_batch c in let m := bc_m c in let n := bc_n c in let k := bc_k c in
          let b_nat := Z.to_nat bsz in let m_nat := Z.to_nat m in
          let n_nat := Z.to_nat n in let k_nat := Z.to_nat k in
          if contraction_dims_posb c && Nat.eqb sb_mid sm_in &&
             (brr_m r =? (bsz * m)%Z)%Z && (brr_n r =? n)%Z &&
             (bc_n_q_heads c =? 1)%Z && negb (bc_lhs_transposed c) &&
             dead_intermediates_okb [sb_mid] live_after then
            let rhs_t := bc_rhs_transposed c in
            let out_dt := floating_to_tile_dtype caps (brr_out_dtype r) in
            let need_bf := tile_dtype_is_bf16b out_dt in
            let scale_opt :=
              match extract_epilogue_scale (bc_dot_id c) (bsd_expr (bc_epilogue c)) with
              | Some bits => fp32_bits_to_trn_scalar bits
              | None =>
                  match brr_scale_bits r with
                  | Some bits => fp32_bits_to_trn_scalar bits
                  | None => None
                  end
              end in
            let neg_big := TscSci (-1)%Z 30%Z in
            let b_pref := if (1 <? bsz)%Z then [TisIndex (TixVar "bi")] else [] in
            let q_dims := if (1 <? bsz)%Z then [b_nat; m_nat; k_nat] else [m_nat; k_nat] in
            let k_dims :=
              let kn := if rhs_t then [n_nat; k_nat] else [k_nat; n_nat] in
              if (1 <? bsz)%Z then b_nat :: kn else kn in
            let out_dims := if (1 <? bsz)%Z then [b_nat; m_nat; n_nat] else [m_nat; n_nat] in
            let hbm_decls := [
              mk_hbm_decl_static qb (buf_var qb) q_dims (floating_to_tile_dtype caps (bc_lhs_dtype c)) false false;
              mk_hbm_decl_static kb (buf_var kb) k_dims (floating_to_tile_dtype caps (bc_rhs_dtype c)) false false;
              mk_hbm_decl_static ob "out_hbm" out_dims out_dt true true
            ] in
            let tile_k : nat := trn_clamped_tile_k k in
            let tile_k_z := Z.of_nat tile_k in
            let fast_path : bool :=
              (m mod 128 =? 0)%Z && (128 <=? n)%Z && (n <=? 2048)%Z && (n mod 128 =? 0)%Z &&
              ((k <=? 128)%Z || (k mod 128 =? 0)%Z) in
            if fast_path then
              let tile_n : nat :=
                if rhs_t then 128%nat
                else if (n mod 512 =? 0)%Z then 512%nat else 128%nat in
              let tile_n_z := Z.of_nat tile_n in
              let b_s0 := tpb_init in
              let '(id_sall, b_s1) := tpb_alloc_2d b_s0 "s_all" 128%nat n_nat TileF32 false in
              let b_k0 := tpb_fork b_s1 in
              let '(id_qr, b_k1) := tpb_alloc_2d b_k0 "q_raw" 128%nat tile_k TileBF16 false in
              let '(id_qt, b_k2) := tpb_alloc_2d b_k1 "q_t" tile_k 128%nat TileBF16 false in
              let '(id_kr, b_k3) :=
                if rhs_t then tpb_alloc_2d b_k2 "k_raw" 128%nat tile_k TileBF16 false
                else (0%nat, b_k2) in
              let '(id_kt, b_k4) := tpb_alloc_2d b_k3 "k_tile" tile_k tile_n TileBF16 false in
              let b_sm0 := tpb_fork b_k4 in
              let '(id_mt,  b_sm1) := tpb_alloc_2d b_sm0 "m_tile" 128%nat 1%nat TileF32 false in
              let '(id_sh,  b_sm2) := tpb_alloc_2d b_sm1 "shifted" 128%nat n_nat TileF32 false in
              let '(id_exp, b_sm3) := tpb_alloc_2d b_sm2 "exp_sbuf" 128%nat n_nat TileF32 false in
              let '(id_lt,  b_sm4) := tpb_alloc_2d b_sm3 "l_tile" 128%nat 1%nat TileF32 false in
              let '(id_il,  b_sm5) := tpb_alloc_2d b_sm4 "inv_l" 128%nat 1%nat TileF32 false in
              let '(id_obf, b_sm6) :=
                if need_bf then tpb_alloc_2d b_sm5 "out_bf" 128%nat n_nat TileBF16 false
                else (0%nat, b_sm5) in
              let m0 := TixVar "m0" in let n0 := TixVar "n0" in
              let k0 := TixVar "k0" in let k_cur := TixVar "k_cur" in
              let load_k :=
                if rhs_t then
                  [trn_tile_load_2d id_kr "k_raw" kb (buf_var kb) 128%nat tile_k n0 (TixConst 128%Z) k0 k_cur b_pref;
                   TsTranspose 7%Z "t_psum" (tile_var_ref id_kt "k_tile") (tile_var_ref id_kr "k_raw")
                     128%nat tile_k TileBF16 false]
                else
                  [trn_tile_load_2d id_kt "k_tile" kb (buf_var kb) tile_k tile_n k0 k_cur n0 (TixConst tile_n_z) b_pref] in
              let maybe_scale :=
                match scale_opt with
                | Some sv => [TsElemScalar (tile_var_ref id_sall "s_all") (tile_var_ref id_sall "s_all")
                                TileBinMul sv None false None]
                | None => []
                end in
              let store_y :=
                if need_bf then
                  [TsElemUnaryExact (tile_var_ref id_obf "out_bf") (tile_var_ref id_exp "exp_sbuf")
                     (TileUnaryCast TileBF16) false None;
                   TsHbmStore (hbm_ref_pref ob "out_hbm" b_pref m0 (TixAdd m0 (TixConst 128%Z)) (TixConst 0%Z) (TixConst n))
                              (tile_var_ref id_obf "out_bf") 128%nat n_nat]
                else
                  [TsHbmStore (hbm_ref_pref ob "out_hbm" b_pref m0 (TixAdd m0 (TixConst 128%Z)) (TixConst 0%Z) (TixConst n))
                              (tile_var_ref id_exp "exp_sbuf") 128%nat n_nat] in
              let m_loop := [
                TsFor "mi" (TixConst 0%Z) (TixConst (m / 128)%Z) (TixConst 1%Z) TlkParallel
                  (TsLet "m0" (TixMul (TixVar "mi") (TixConst 128%Z)) ::
                   tpb_finish b_s1 [] ([
                     TsFor "ni" (TixConst 0%Z) (TixConst (n / tile_n_z)%Z) (TixConst 1%Z) TlkParallel ([
                       TsLet "n0" (TixMul (TixVar "ni") (TixConst tile_n_z))
                     ] ++ tpb_finish b_k4 [] [
                       TsFor "ki" (TixConst 0%Z) (TixConst (ceil_div_z k tile_k_z)) (TixConst 1%Z) TlkReduce ([
                         TsLet "k0" (TixMul (TixVar "ki") (TixConst tile_k_z));
                         TsLet "k_cur" (TixMin (TixConst tile_k_z) (TixSub (TixConst k) k0));
                         trn_tile_load_2d id_qr "q_raw" qb (buf_var qb) 128%nat tile_k m0 (TixConst 128%Z) k0 k_cur b_pref;
                         TsTranspose 7%Z "t_psum" (tile_var_ref id_qt "q_t") (tile_var_ref id_qr "q_raw")
                           128%nat tile_k TileBF16 false
                       ] ++ load_k ++ [
                         TsContraction 0%Z (accum_var_ref 0%Z "s_psum")
                           (tile_var_ref id_qt "q_t") (tile_var_ref id_kt "k_tile")
                           128%nat tile_k tile_n TileBF16 (TamOnLoopIv "ki") false
                       ])
                     ] ++ [
                       TsAccumDrain
                         (tile_ref2 id_sall "s_all" (TixConst 0%Z) (TixConst 128%Z)
                                    n0 (TixAdd n0 (TixConst tile_n_z)))
                         0%Z "s_psum" 128%nat tile_n None false
                     ])
                   ] ++ maybe_scale ++ tpb_finish b_sm6 [] ([
                     TsRowReduce (tile_var_ref id_mt "m_tile") (tile_var_ref id_sall "s_all")
                       TileRedMax 1%nat 128%nat n_nat;
                     TsElemScalar (tile_var_ref id_sh "shifted") (tile_var_ref id_sall "s_all")
                       TileBinSub (TscRef (tile_var_ref id_mt "m_tile")) None false None;
                     TsElemLut (tile_var_ref id_exp "exp_sbuf") (tile_var_ref id_sh "shifted")
                       TileLutExp None None false None;
                     TsRowReduce (tile_var_ref id_lt "l_tile") (tile_var_ref id_exp "exp_sbuf")
                       TileRedAdd 1%nat 128%nat n_nat;
                     TsElemLut (tile_var_ref id_il "inv_l") (tile_var_ref id_lt "l_tile")
                       TileLutRecip None None true None;
                     TsElemScalar (tile_var_ref id_exp "exp_sbuf") (tile_var_ref id_exp "exp_sbuf")
                       TileBinMul (TscRef (tile_var_ref id_il "inv_l")) None false None
                   ] ++ store_y)))
              ] in
              let body := [
                TsAllocAccum 0%Z "s_psum" 128%nat tile_n;
                TsAllocAccum 7%Z "t_psum" tile_k 128%nat
              ] ++ (if (1 <? bsz)%Z then
                      [TsFor "bi" (TixConst 0%Z) (TixConst bsz) (TixConst 1%Z) TlkParallel m_loop]
                    else m_loop) in
              Some (mk_tile_program sym (ttc_arch caps) hbm_decls [buf_var qb; buf_var kb] ["out_hbm"]
                      (nat_dedup [qb; kb; ob]) [ob] [sb_mid] 1%Z (tss_sbuf_ssa_unpin sched) body,
                    [sb_mid])
            else
              (* General 2-pass online softmax fallback. *)
              let tile_n : nat :=
                if rhs_t then 128%nat
                else if (n <=? 128)%Z then 128%nat else 512%nat in
              let tile_n_z := Z.of_nat tile_n in
              let b_m0 := tpb_init in
              let '(id_mr, b_m1) := tpb_alloc_2d b_m0 "m_run" 128%nat 1%nat TileF32 true in
              let '(id_lr, b_m2) := tpb_alloc_2d b_m1 "l_run" 128%nat 1%nat TileF32 true in
              let '(id_il, b_m3) := tpb_alloc_2d b_m2 "inv_l" 128%nat 1%nat TileF32 false in
              let b_k10 := tpb_fork b_m3 in
              let '(id_qr1, b_k11) := tpb_alloc_2d b_k10 "q_raw_1" 128%nat tile_k TileBF16 false in
              let '(id_qt1, b_k12) := tpb_alloc_2d b_k11 "q_t_1" tile_k 128%nat TileBF16 false in
              let '(id_kr1, b_k13) :=
                if rhs_t then tpb_alloc_2d b_k12 "k_raw_1" 128%nat tile_k TileBF16 false
                else (0%nat, b_k12) in
              let '(id_kt1, b_k14) := tpb_alloc_2d b_k13 "k_tile_1" tile_k tile_n TileBF16 false in
              let b_p10 := tpb_fork b_k14 in
              let '(id_s1,  b_p11) := tpb_alloc_2d b_p10 "s_sbuf_1" 128%nat tile_n TileF32 false in
              let '(id_sh1, b_p12) := tpb_alloc_2d b_p11 "shifted_1" 128%nat tile_n TileF32 false in
              let '(id_ex1, b_p13) := tpb_alloc_2d b_p12 "exp_sbuf_1" 128%nat tile_n TileF32 false in
              let '(id_mc,  b_p14) := tpb_alloc_2d b_p13 "m_cur_buf" 128%nat 1%nat TileF32 false in
              let '(id_mn,  b_p15) := tpb_alloc_2d b_p14 "m_new" 128%nat 1%nat TileF32 false in
              let '(id_md,  b_p16) := tpb_alloc_2d b_p15 "m_diff" 128%nat 1%nat TileF32 false in
              let '(id_al,  b_p17) := tpb_alloc_2d b_p16 "alpha" 128%nat 1%nat TileF32 false in
              let '(id_lt,  b_p18) := tpb_alloc_2d b_p17 "l_tile" 128%nat 1%nat TileF32 false in
              let b_k20 := tpb_fork b_p18 in
              let '(id_qr2, b_k21) := tpb_alloc_2d b_k20 "q_raw_2" 128%nat tile_k TileBF16 false in
              let '(id_qt2, b_k22) := tpb_alloc_2d b_k21 "q_t_2" tile_k 128%nat TileBF16 false in
              let '(id_kr2, b_k23) :=
                if rhs_t then tpb_alloc_2d b_k22 "k_raw_2" 128%nat tile_k TileBF16 false
                else (0%nat, b_k22) in
              let '(id_kt2, b_k24) := tpb_alloc_2d b_k23 "k_tile_2" tile_k tile_n TileBF16 false in
              let b_p20 := tpb_fork b_k24 in
              let '(id_s2,  b_p21) := tpb_alloc_2d b_p20 "s_sbuf_2" 128%nat tile_n TileF32 false in
              let '(id_sh2, b_p22) := tpb_alloc_2d b_p21 "shifted_2" 128%nat tile_n TileF32 false in
              let '(id_ex2, b_p23) := tpb_alloc_2d b_p22 "exp_sbuf_2" 128%nat tile_n TileF32 false in
              let '(id_obf, b_p24) :=
                if need_bf then tpb_alloc_2d b_p23 "out_bf" 128%nat tile_n TileBF16 false
                else (0%nat, b_p23) in
              let m0 := TixVar "m0" in let m_cur := TixVar "m_cur" in
              let n0 := TixVar "n0" in let n_cur := TixVar "n_cur" in
              let k0 := TixVar "k0" in let k_cur := TixVar "k_cur" in
              let mk_qk (bk : tp_builder) (iqr : nat) (vqr : string) (iqt : nat) (vqt : string)
                  (ikr : nat) (vkr : string) (ikt : nat) (vkt : string) :=
                let load_k :=
                  if rhs_t then
                    [trn_tile_load_2d ikr vkr kb (buf_var kb) 128%nat tile_k n0 n_cur k0 k_cur b_pref;
                     TsTranspose 7%Z "t_psum" (tile_var_ref ikt vkt) (tile_var_ref ikr vkr)
                       128%nat tile_k TileBF16 false]
                  else
                    [trn_tile_load_2d ikt vkt kb (buf_var kb) tile_k tile_n k0 k_cur n0 n_cur b_pref] in
                tpb_finish bk [] [
                  TsFor "ki" (TixConst 0%Z) (TixConst (ceil_div_z k tile_k_z)) (TixConst 1%Z) TlkReduce ([
                    TsLet "k0" (TixMul (TixVar "ki") (TixConst tile_k_z));
                    TsLet "k_cur" (TixMin (TixConst tile_k_z) (TixSub (TixConst k) k0));
                    trn_tile_load_2d iqr vqr qb (buf_var qb) 128%nat tile_k m0 m_cur k0 k_cur b_pref;
                    TsTranspose 7%Z "t_psum" (tile_var_ref iqt vqt) (tile_var_ref iqr vqr)
                      128%nat tile_k TileBF16 false
                  ] ++ load_k ++ [
                    TsContraction 0%Z (accum_var_ref 0%Z "s_psum")
                      (tile_var_ref iqt vqt) (tile_var_ref ikt vkt)
                      128%nat tile_k tile_n TileBF16 (TamOnLoopIv "ki") false
                  ])
                ] in
              let mk_drain_s (is_id : nat) (vs : string) :=
                TsAccumDrain (tile_var_ref is_id vs) 0%Z "s_psum" 128%nat tile_n None false ::
                (match scale_opt with
                 | Some sv => [TsElemScalar (tile_var_ref is_id vs) (tile_var_ref is_id vs)
                                 TileBinMul sv None false None]
                 | None => []
                 end) ++ [
                  TsIf (TcondCmp TcmpLt n_cur (TixConst tile_n_z))
                    [trn_fill_slice_const
                       (tile_ref2 is_id vs (TixConst 0%Z) (TixConst 128%Z) n_cur (TixConst tile_n_z))
                       neg_big]
                    []
                ] in
              let store_y :=
                if need_bf then
                  [TsElemUnaryExact
                     (tile_ref2 id_obf "out_bf" (TixConst 0%Z) m_cur (TixConst 0%Z) n_cur)
                     (tile_ref2 id_ex2 "exp_sbuf_2" (TixConst 0%Z) m_cur (TixConst 0%Z) n_cur)
                     (TileUnaryCast TileBF16) false None;
                   TsHbmStore (hbm_ref_pref ob "out_hbm" b_pref m0 (TixAdd m0 m_cur) n0 (TixAdd n0 n_cur))
                              (tile_ref2 id_obf "out_bf" (TixConst 0%Z) m_cur (TixConst 0%Z) n_cur)
                              128%nat tile_n]
                else
                  [TsHbmStore (hbm_ref_pref ob "out_hbm" b_pref m0 (TixAdd m0 m_cur) n0 (TixAdd n0 n_cur))
                              (tile_ref2 id_ex2 "exp_sbuf_2" (TixConst 0%Z) m_cur (TixConst 0%Z) n_cur)
                              128%nat tile_n] in
              let m_loop := [
                TsFor "mi" (TixConst 0%Z) (TixConst (ceil_div_z m 128%Z)) (TixConst 1%Z) TlkParallel
                  (tpb_finish b_m3 [] [
                    TsLet "m0" (TixMul (TixVar "mi") (TixConst 128%Z));
                    TsLet "m_cur" (TixMin (TixConst 128%Z) (TixSub (TixConst m) m0));
                    TsElemScalar (tile_var_ref id_mr "m_run") (tile_var_ref id_mr "m_run")
                      TileBinAdd neg_big None false None;
                    TsFor "ni" (TixConst 0%Z) (TixConst (ceil_div_z n tile_n_z)) (TixConst 1%Z) TlkSequential ([
                      TsLet "n0" (TixMul (TixVar "ni") (TixConst tile_n_z));
                      TsLet "n_cur" (TixMin (TixConst tile_n_z) (TixSub (TixConst n) n0))
                    ] ++ mk_qk b_k14 id_qr1 "q_raw_1" id_qt1 "q_t_1" id_kr1 "k_raw_1" id_kt1 "k_tile_1" ++
                    tpb_finish b_p18 [] (mk_drain_s id_s1 "s_sbuf_1" ++ [
                      TsRowReduce (tile_var_ref id_mc "m_cur_buf") (tile_var_ref id_s1 "s_sbuf_1")
                        TileRedMax 1%nat 128%nat tile_n;
                      TsElemBinary (tile_var_ref id_mn "m_new")
                        (tile_var_ref id_mr "m_run") (tile_var_ref id_mc "m_cur_buf") TileBinMax None;
                      TsElemBinary (tile_var_ref id_md "m_diff")
                        (tile_var_ref id_mr "m_run") (tile_var_ref id_mn "m_new") TileBinSub None;
                      TsElemLut (tile_var_ref id_al "alpha") (tile_var_ref id_md "m_diff")
                        TileLutExp None None false None;
                      TsElemScalar (tile_var_ref id_sh1 "shifted_1") (tile_var_ref id_s1 "s_sbuf_1")
                        TileBinSub (TscRef (tile_var_ref id_mn "m_new")) None false None;
                      TsElemLut (tile_var_ref id_ex1 "exp_sbuf_1") (tile_var_ref id_sh1 "shifted_1")
                        TileLutExp None None false None;
                      TsRowReduce
                        (tile_ref2 id_lt "l_tile" (TixConst 0%Z) m_cur (TixConst 0%Z) (TixConst 1%Z))
                        (tile_ref2 id_ex1 "exp_sbuf_1" (TixConst 0%Z) m_cur (TixConst 0%Z) n_cur)
                        TileRedAdd 1%nat 128%nat tile_n;
                      TsElemBinary (tile_var_ref id_lr "l_run")
                        (tile_var_ref id_lr "l_run") (tile_var_ref id_al "alpha") TileBinMul None;
                      TsElemBinary
                        (tile_ref2 id_lr "l_run" (TixConst 0%Z) m_cur (TixConst 0%Z) (TixConst 1%Z))
                        (tile_ref2 id_lr "l_run" (TixConst 0%Z) m_cur (TixConst 0%Z) (TixConst 1%Z))
                        (tile_ref2 id_lt "l_tile" (TixConst 0%Z) m_cur (TixConst 0%Z) (TixConst 1%Z))
                        TileBinAdd None;
                      TsElemUnaryExact (tile_var_ref id_mr "m_run") (tile_var_ref id_mn "m_new")
                        TileUnaryCopy false None
                    ]));
                    TsElemLut
                      (tile_ref2 id_il "inv_l" (TixConst 0%Z) m_cur (TixConst 0%Z) (TixConst 1%Z))
                      (tile_ref2 id_lr "l_run" (TixConst 0%Z) m_cur (TixConst 0%Z) (TixConst 1%Z))
                      TileLutRecip None None true None;
                    TsFor "ni" (TixConst 0%Z) (TixConst (ceil_div_z n tile_n_z)) (TixConst 1%Z) TlkParallel ([
                      TsLet "n0" (TixMul (TixVar "ni") (TixConst tile_n_z));
                      TsLet "n_cur" (TixMin (TixConst tile_n_z) (TixSub (TixConst n) n0))
                    ] ++ mk_qk b_k24 id_qr2 "q_raw_2" id_qt2 "q_t_2" id_kr2 "k_raw_2" id_kt2 "k_tile_2" ++
                    tpb_finish b_p24 [] (mk_drain_s id_s2 "s_sbuf_2" ++ [
                      TsElemScalar (tile_var_ref id_sh2 "shifted_2") (tile_var_ref id_s2 "s_sbuf_2")
                        TileBinSub (TscRef (tile_var_ref id_mr "m_run")) None false None;
                      TsElemLut (tile_var_ref id_ex2 "exp_sbuf_2") (tile_var_ref id_sh2 "shifted_2")
                        TileLutExp None None false None;
                      TsElemScalar
                        (tile_ref2 id_ex2 "exp_sbuf_2" (TixConst 0%Z) m_cur (TixConst 0%Z) n_cur)
                        (tile_ref2 id_ex2 "exp_sbuf_2" (TixConst 0%Z) m_cur (TixConst 0%Z) n_cur)
                        TileBinMul
                        (TscRef (tile_ref2 id_il "inv_l" (TixConst 0%Z) m_cur (TixConst 0%Z) (TixConst 1%Z)))
                        None false None
                    ] ++ store_y))
                  ])
              ] in
              let body := [
                TsAllocAccum 0%Z "s_psum" 128%nat tile_n;
                TsAllocAccum 7%Z "t_psum" tile_k 128%nat
              ] ++ (if (1 <? bsz)%Z then
                      [TsFor "bi" (TixConst 0%Z) (TixConst bsz) (TixConst 1%Z) TlkParallel m_loop]
                    else m_loop) in
              Some (mk_tile_program sym (ttc_arch caps) hbm_decls [buf_var qb; buf_var kb] ["out_hbm"]
                      (nat_dedup [qb; kb; ob]) [ob] [sb_mid] 1%Z (tss_sbuf_ssa_unpin sched) body,
                    [sb_mid])
          else None
      | _, _, _, _, _ => None
      end
  | _ => None
  end.

(** *** 6.4 Fused [FspSiblingGatedContraction] (3-Stage & 4-Stage SwiGLU) *)

Definition lower_trn_fused_sibling_gated
    (caps : tile_target_caps) (sched : tile_schedule_spec) (sym : string)
    (st_g : bound_pipeline_stage) (cg : bound_contraction)
    (st_u : bound_pipeline_stage) (cu : bound_contraction)
    (st_e : bound_pipeline_stage)
    (down_opt : option (bound_pipeline_stage * bound_contraction))
    (live_after : list nat)
    : option (tile_program * list nat) :=
  match stage_buf st_g (bc_lhs_buf cg), stage_buf st_g (bc_rhs_buf cg), stage_buf st_g (bc_out_buf cg),
        stage_buf st_u (bc_lhs_buf cu), stage_buf st_u (bc_rhs_buf cu), stage_buf st_u (bc_out_buf cu),
        match_elem_silu_mul_stage st_e with
  | Some xg, Some wg, Some g_out, Some xu, Some wu, Some u_out, Some (eg, eu, e_out, e_dt) =>
      let m := bc_m cg in let n := bc_n cg in let k := bc_k cg in
      let m_nat := Z.to_nat m in let n_nat := Z.to_nat n in let k_nat := Z.to_nat k in
      if contraction_dims_posb cg && contraction_dims_posb cu &&
         Nat.eqb xg xu && Nat.eqb g_out eg && Nat.eqb u_out eu &&
         (bc_m cu =? m)%Z && (bc_n cu =? n)%Z && (bc_k cu =? k)%Z &&
         (bc_batch cg =? 1)%Z && (bc_batch cu =? 1)%Z &&
         negb (bc_lhs_transposed cg) && negb (bc_rhs_transposed cg) &&
         negb (bc_lhs_transposed cu) && negb (bc_rhs_transposed cu) then
        match down_opt with
        | None =>
            let inter := nat_dedup [g_out; u_out] in
            if dead_intermediates_okb inter live_after then
              let tile_n : nat := if (n <=? 128)%Z then 128%nat else 512%nat in
              let tile_n_z := Z.of_nat tile_n in
              let out_dt := floating_to_tile_dtype caps e_dt in
              let need_bf := tile_dtype_is_bf16b out_dt in
              let b_k0 := tpb_init in
              let '(id_xr, b_k1) := tpb_alloc_2d b_k0 "x_raw" 128%nat 128%nat TileBF16 false in
              let '(id_xt, b_k2) := tpb_alloc_2d b_k1 "x_t" 128%nat 128%nat TileBF16 false in
              let '(id_wg, b_k3) := tpb_alloc_2d b_k2 "w_gate" 128%nat tile_n TileBF16 false in
              let '(id_wu, b_k4) := tpb_alloc_2d b_k3 "w_up" 128%nat tile_n TileBF16 false in
              let b_e0 := tpb_fork b_k4 in
              let '(id_gs, b_e1) := tpb_alloc_2d b_e0 "gate_sbuf" 128%nat tile_n TileF32 false in
              let '(id_us, b_e2) := tpb_alloc_2d b_e1 "up_sbuf" 128%nat tile_n TileF32 false in
              let '(id_si, b_e3) := tpb_alloc_2d b_e2 "silu_sbuf" 128%nat tile_n TileF32 false in
              let '(id_os, b_e4) :=
                if need_bf then tpb_alloc_2d b_e3 "out_sbuf" 128%nat tile_n TileBF16 false
                else (0%nat, b_e3) in
              let m0 := TixVar "m0" in let m_cur := TixVar "m_cur" in
              let n0 := TixVar "n0" in let n_cur := TixVar "n_cur" in
              let k0 := TixVar "k0" in let k_cur := TixVar "k_cur" in
              let store_stmts :=
                if need_bf then
                  [TsElemUnaryExact (tile_var_ref id_os "out_sbuf") (tile_var_ref id_si "silu_sbuf")
                     (TileUnaryCast TileBF16) false None;
                   TsHbmStore (hbm_ref2 e_out "out_hbm" m0 (TixAdd m0 m_cur) n0 (TixAdd n0 n_cur))
                              (tile_ref2 id_os "out_sbuf" (TixConst 0%Z) m_cur (TixConst 0%Z) n_cur)
                              128%nat tile_n]
                else
                  [TsHbmStore (hbm_ref2 e_out "out_hbm" m0 (TixAdd m0 m_cur) n0 (TixAdd n0 n_cur))
                              (tile_ref2 id_si "silu_sbuf" (TixConst 0%Z) m_cur (TixConst 0%Z) n_cur)
                              128%nat tile_n] in
              let body := [
                TsAllocAccum 0%Z "gate_psum" 128%nat tile_n;
                TsAllocAccum 1%Z "up_psum" 128%nat tile_n;
                TsAllocAccum 7%Z "t_psum" 128%nat 128%nat;
                TsFor "mi" (TixConst 0%Z) (TixConst (ceil_div_z m 128%Z)) (TixConst 1%Z) TlkParallel [
                  TsLet "m0" (TixMul (TixVar "mi") (TixConst 128%Z));
                  TsLet "m_cur" (TixMin (TixConst 128%Z) (TixSub (TixConst m) m0));
                  TsFor "ni" (TixConst 0%Z) (TixConst (ceil_div_z n tile_n_z)) (TixConst 1%Z) TlkParallel ([
                    TsLet "n0" (TixMul (TixVar "ni") (TixConst tile_n_z));
                    TsLet "n_cur" (TixMin (TixConst tile_n_z) (TixSub (TixConst n) n0))
                  ] ++ tpb_finish b_k4 [] [
                    TsFor "ki" (TixConst 0%Z) (TixConst (ceil_div_z k 128%Z)) (TixConst 1%Z) TlkReduce [
                      TsLet "k0" (TixMul (TixVar "ki") (TixConst 128%Z));
                      TsLet "k_cur" (TixMin (TixConst 128%Z) (TixSub (TixConst k) k0));
                      trn_tile_load_2d id_xr "x_raw" xg (buf_var xg) 128%nat 128%nat m0 m_cur k0 k_cur [];
                      TsTranspose 7%Z "t_psum" (tile_var_ref id_xt "x_t") (tile_var_ref id_xr "x_raw")
                        128%nat 128%nat TileBF16 false;
                      trn_tile_load_2d id_wg "w_gate" wg (buf_var wg) 128%nat tile_n k0 k_cur n0 n_cur [];
                      trn_tile_load_2d id_wu "w_up" wu (buf_var wu) 128%nat tile_n k0 k_cur n0 n_cur [];
                      TsContraction 0%Z (accum_var_ref 0%Z "gate_psum")
                        (tile_var_ref id_xt "x_t") (tile_var_ref id_wg "w_gate")
                        128%nat 128%nat tile_n TileBF16 (TamOnLoopIv "ki") false;
                      TsContraction 1%Z (accum_var_ref 1%Z "up_psum")
                        (tile_var_ref id_xt "x_t") (tile_var_ref id_wu "w_up")
                        128%nat 128%nat tile_n TileBF16 (TamOnLoopIv "ki") false
                    ]
                  ] ++ tpb_finish b_e4 [] ([
                    TsAccumDrain (tile_var_ref id_gs "gate_sbuf") 0%Z "gate_psum" 128%nat tile_n None false;
                    TsAccumDrain (tile_var_ref id_us "up_sbuf") 1%Z "up_psum" 128%nat tile_n None false;
                    TsElemLut (tile_var_ref id_si "silu_sbuf") (tile_var_ref id_gs "gate_sbuf")
                      TileLutSilu None None false None;
                    TsElemBinary (tile_var_ref id_si "silu_sbuf")
                      (tile_var_ref id_si "silu_sbuf") (tile_var_ref id_us "up_sbuf") TileBinMul None
                  ] ++ store_stmts))
                ]
              ] in
              let hbm_decls := [
                mk_hbm_decl_static xg (buf_var xg) [m_nat; k_nat] (floating_to_tile_dtype caps (bc_lhs_dtype cg)) false false;
                mk_hbm_decl_static wg (buf_var wg) [k_nat; n_nat] (floating_to_tile_dtype caps (bc_rhs_dtype cg)) false false;
                mk_hbm_decl_static wu (buf_var wu) [k_nat; n_nat] (floating_to_tile_dtype caps (bc_rhs_dtype cu)) false false;
                mk_hbm_decl_static e_out "out_hbm" [m_nat; n_nat] out_dt true true
              ] in
              Some (mk_tile_program sym (ttc_arch caps) hbm_decls [buf_var xg; buf_var wg; buf_var wu] ["out_hbm"]
                      (nat_dedup [xg; wg; wu; e_out]) [e_out] inter 1%Z (tss_sbuf_ssa_unpin sched) body,
                    inter)
            else None
        | Some (st_d, cd) =>
            match stage_buf st_d (bc_lhs_buf cd), stage_buf st_d (bc_rhs_buf cd), stage_buf st_d (bc_out_buf cd) with
            | Some d_lhs, Some wd, Some d_out =>
                let d_n := bc_n cd in let d_n_nat := Z.to_nat d_n in
                let inter := nat_dedup [g_out; u_out; e_out] in
                if contraction_dims_posb cd && Nat.eqb e_out d_lhs && (bc_m cd =? m)%Z && (bc_k cd =? n)%Z &&
                   (bc_batch cd =? 1)%Z && negb (bc_lhs_transposed cd) && negb (bc_rhs_transposed cd) &&
                   dead_intermediates_okb inter live_after then
                  let tile_dn : nat := if (d_n <=? 128)%Z then 128%nat else 512%nat in
                  let tile_dn_z := Z.of_nat tile_dn in
                  let out_dt := floating_to_tile_dtype caps (bc_out_dtype cd) in
                  let b_k0 := tpb_init in
                  let '(id_xr, b_k1) := tpb_alloc_2d b_k0 "x_raw" 128%nat 128%nat TileBF16 false in
                  let '(id_xt, b_k2) := tpb_alloc_2d b_k1 "x_t" 128%nat 128%nat TileBF16 false in
                  let '(id_wg, b_k3) := tpb_alloc_2d b_k2 "w_gate" 128%nat 128%nat TileBF16 false in
                  let '(id_wu, b_k4) := tpb_alloc_2d b_k3 "w_up" 128%nat 128%nat TileBF16 false in
                  let b_h0 := tpb_fork b_k4 in
                  let '(id_gs, b_h1) := tpb_alloc_2d b_h0 "gate_sbuf" 128%nat 128%nat TileF32 false in
                  let '(id_us, b_h2) := tpb_alloc_2d b_h1 "up_sbuf" 128%nat 128%nat TileF32 false in
                  let '(id_hb, b_h3) := tpb_alloc_2d b_h2 "h_bf" 128%nat 128%nat TileBF16 true in
                  let '(id_ht, b_h4) := tpb_alloc_2d b_h3 "h_t" 128%nat 128%nat TileBF16 false in
                  let '(id_wd, b_h5) := tpb_alloc_2d b_h4 "w_down" 128%nat tile_dn TileBF16 false in
                  let b_d0 := tpb_fork b_h5 in
                  let '(id_os, b_d1) := tpb_alloc_2d b_d0 "out_sbuf" 128%nat tile_dn out_dt false in
                  let m0 := TixVar "m0" in let m_cur := TixVar "m_cur" in
                  let dn0 := TixVar "dn0" in let dn_cur := TixVar "dn_cur" in
                  let h0 := TixVar "h0" in let h_cur := TixVar "h_cur" in
                  let k0 := TixVar "k0" in let k_cur := TixVar "k_cur" in
                  let body := [
                    TsAllocAccum 0%Z "gate_psum" 128%nat 128%nat;
                    TsAllocAccum 1%Z "up_psum" 128%nat 128%nat;
                    TsAllocAccum 2%Z "out_psum" 128%nat tile_dn;
                    TsAllocAccum 7%Z "t_psum" 128%nat 128%nat;
                    TsFor "mi" (TixConst 0%Z) (TixConst (ceil_div_z m 128%Z)) (TixConst 1%Z) TlkParallel [
                      TsLet "m0" (TixMul (TixVar "mi") (TixConst 128%Z));
                      TsLet "m_cur" (TixMin (TixConst 128%Z) (TixSub (TixConst m) m0));
                      TsFor "dni" (TixConst 0%Z) (TixConst (ceil_div_z d_n tile_dn_z)) (TixConst 1%Z) TlkParallel ([
                        TsLet "dn0" (TixMul (TixVar "dni") (TixConst tile_dn_z));
                        TsLet "dn_cur" (TixMin (TixConst tile_dn_z) (TixSub (TixConst d_n) dn0));
                        TsFor "hi" (TixConst 0%Z) (TixConst (ceil_div_z n 128%Z)) (TixConst 1%Z) TlkReduce ([
                          TsLet "h0" (TixMul (TixVar "hi") (TixConst 128%Z));
                          TsLet "h_cur" (TixMin (TixConst 128%Z) (TixSub (TixConst n) h0))
                        ] ++ tpb_finish b_k4 [] [
                          TsFor "ki" (TixConst 0%Z) (TixConst (ceil_div_z k 128%Z)) (TixConst 1%Z) TlkReduce [
                            TsLet "k0" (TixMul (TixVar "ki") (TixConst 128%Z));
                            TsLet "k_cur" (TixMin (TixConst 128%Z) (TixSub (TixConst k) k0));
                            trn_tile_load_2d id_xr "x_raw" xg (buf_var xg) 128%nat 128%nat m0 m_cur k0 k_cur [];
                            TsTranspose 7%Z "t_psum" (tile_var_ref id_xt "x_t") (tile_var_ref id_xr "x_raw")
                              128%nat 128%nat TileBF16 false;
                            trn_tile_load_2d id_wg "w_gate" wg (buf_var wg) 128%nat 128%nat k0 k_cur h0 h_cur [];
                            trn_tile_load_2d id_wu "w_up" wu (buf_var wu) 128%nat 128%nat k0 k_cur h0 h_cur [];
                            TsContraction 0%Z (accum_var_ref 0%Z "gate_psum")
                              (tile_var_ref id_xt "x_t") (tile_var_ref id_wg "w_gate")
                              128%nat 128%nat 128%nat TileBF16 (TamOnLoopIv "ki") false;
                            TsContraction 1%Z (accum_var_ref 1%Z "up_psum")
                              (tile_var_ref id_xt "x_t") (tile_var_ref id_wu "w_up")
                              128%nat 128%nat 128%nat TileBF16 (TamOnLoopIv "ki") false
                          ]
                        ] ++ tpb_finish b_h5 [] [
                          TsAccumDrain (tile_var_ref id_gs "gate_sbuf") 0%Z "gate_psum" 128%nat 128%nat None false;
                          TsAccumDrain (tile_var_ref id_us "up_sbuf") 1%Z "up_psum" 128%nat 128%nat None false;
                          TsElemLut (tile_var_ref id_gs "gate_sbuf") (tile_var_ref id_gs "gate_sbuf")
                            TileLutSilu None None false None;
                          TsElemBinary (tile_var_ref id_gs "gate_sbuf")
                            (tile_var_ref id_gs "gate_sbuf") (tile_var_ref id_us "up_sbuf") TileBinMul None;
                          TsElemUnaryExact
                            (tile_ref2 id_hb "h_bf" (TixConst 0%Z) m_cur (TixConst 0%Z) h_cur)
                            (tile_ref2 id_gs "gate_sbuf" (TixConst 0%Z) m_cur (TixConst 0%Z) h_cur)
                            (TileUnaryCast TileBF16) false None;
                          TsTranspose 7%Z "t_psum" (tile_var_ref id_ht "h_t") (tile_var_ref id_hb "h_bf")
                            128%nat 128%nat TileBF16 false;
                          trn_tile_load_2d id_wd "w_down" wd (buf_var wd) 128%nat tile_dn h0 h_cur dn0 dn_cur [];
                          TsContraction 2%Z (accum_var_ref 2%Z "out_psum")
                            (tile_var_ref id_ht "h_t") (tile_var_ref id_wd "w_down")
                            128%nat 128%nat tile_dn TileBF16 (TamOnLoopIv "hi") false
                        ])
                      ] ++ tpb_finish b_d1 [] [
                        TsAccumDrain (tile_var_ref id_os "out_sbuf") 2%Z "out_psum" 128%nat tile_dn None false;
                        TsHbmStore (hbm_ref2 d_out "out_hbm" m0 (TixAdd m0 m_cur) dn0 (TixAdd dn0 dn_cur))
                                   (tile_ref2 id_os "out_sbuf" (TixConst 0%Z) m_cur (TixConst 0%Z) dn_cur)
                                   128%nat tile_dn
                      ])
                    ]
                  ] in
                  let hbm_decls := [
                    mk_hbm_decl_static xg (buf_var xg) [m_nat; k_nat] (floating_to_tile_dtype caps (bc_lhs_dtype cg)) false false;
                    mk_hbm_decl_static wg (buf_var wg) [k_nat; n_nat] (floating_to_tile_dtype caps (bc_rhs_dtype cg)) false false;
                    mk_hbm_decl_static wu (buf_var wu) [k_nat; n_nat] (floating_to_tile_dtype caps (bc_rhs_dtype cu)) false false;
                    mk_hbm_decl_static wd (buf_var wd) [n_nat; d_n_nat] (floating_to_tile_dtype caps (bc_rhs_dtype cd)) false false;
                    mk_hbm_decl_static d_out "out_hbm" [m_nat; d_n_nat] out_dt true true
                  ] in
                  Some (mk_tile_program sym (ttc_arch caps) hbm_decls
                          [buf_var xg; buf_var wg; buf_var wu; buf_var wd] ["out_hbm"]
                          (nat_dedup [xg; wg; wu; wd; d_out]) [d_out] inter 1%Z
                          (tss_sbuf_ssa_unpin sched) body,
                        inter)
                else None
            | _, _, _ => None
            end
        end
      else None
  | _, _, _, _, _, _, _ => None
  end.

(** *** 6.5 Fused [FspSharedAccumSum] (3-Stage & 4-Stage LoRA in Shared PSUM) *)

Definition lower_trn_fused_shared_accum_sum
    (caps : tile_target_caps) (sched : tile_schedule_spec) (sym : string)
    (st_w : bound_pipeline_stage) (cw : bound_contraction)
    (st_a : bound_pipeline_stage) (ca : bound_contraction)
    (st_b : bound_pipeline_stage) (cb : bound_contraction)
    (add_opt : option bound_pipeline_stage)
    (live_after : list nat)
    : option (tile_program * list nat) :=
  match stage_buf st_w (bc_lhs_buf cw), stage_buf st_w (bc_rhs_buf cw), stage_buf st_w (bc_out_buf cw),
        stage_buf st_a (bc_lhs_buf ca), stage_buf st_a (bc_rhs_buf ca), stage_buf st_a (bc_out_buf ca),
        stage_buf st_b (bc_lhs_buf cb), stage_buf st_b (bc_rhs_buf cb), stage_buf st_b (bc_out_buf cb) with
  | Some xw, Some wb, Some w_out, Some xa, Some ab, Some a_out, Some blhs, Some bb, Some b_out =>
      let m := bc_m cw in let n := bc_n cw in let k := bc_k cw in let r_dim := bc_n ca in
      let m_nat := Z.to_nat m in let n_nat := Z.to_nat n in
      let k_nat := Z.to_nat k in let r_nat := Z.to_nat r_dim in
      let '(chain_ok, final_out, out_fmt, raw_inter) :=
        match add_opt with
        | Some st_add =>
            match match_elem_add_stage st_add with
            | Some (e1, e2, e_out, _) =>
                let ok :=
                  (Nat.eqb e1 w_out && Nat.eqb e2 b_out) ||
                  (Nat.eqb e1 b_out && Nat.eqb e2 w_out) in
                (ok, e_out, bc_out_dtype cb, [w_out; a_out; b_out])
            | None => (false, 0%nat, Binary32, [])
            end
        | None =>
            let reads_w := existsb (fun p => match stage_buf st_b p with Some b => Nat.eqb b w_out | None => false end)
                                   (bc_epilogue_extra_reads cb) in
            (reads_w, b_out, bc_out_dtype cb, [w_out; a_out])
        end in
      let inter := nat_dedup raw_inter in
      if chain_ok && contraction_dims_posb cw && contraction_dims_posb ca && contraction_dims_posb cb &&
         Nat.eqb xw xa && Nat.eqb a_out blhs &&
         (bc_m ca =? m)%Z && (bc_k ca =? k)%Z &&
         (bc_m cb =? m)%Z && (bc_k cb =? r_dim)%Z && (bc_n cb =? n)%Z &&
         (bc_batch cw =? 1)%Z && (bc_batch ca =? 1)%Z && (bc_batch cb =? 1)%Z &&
         negb (bc_lhs_transposed cw) && negb (bc_rhs_transposed cw) &&
         negb (bc_lhs_transposed ca) && negb (bc_rhs_transposed ca) &&
         negb (bc_lhs_transposed cb) && negb (bc_rhs_transposed cb) &&
         dead_intermediates_okb inter live_after then
        let tile_n : nat := if (n <=? 128)%Z then 128%nat else 512%nat in
        let tile_n_z := Z.of_nat tile_n in
        let tile_r : nat := trn_clamped_tile_k r_dim in
        let tile_r_z := Z.of_nat tile_r in
        let ht_bank : Z := if Nat.eqb tile_r 128%nat then 7%Z else 6%Z in
        let ht_psum_name : string := if Nat.eqb tile_r 128%nat then "t_psum" else "ht_psum" in
        let extra_ht_psum : list tile_stmt :=
          if Nat.eqb tile_r 128%nat then [] else [TsAllocAccum 6%Z "ht_psum" tile_r 128%nat] in
        let out_dt := floating_to_tile_dtype caps out_fmt in
        let hbm_decls := [
          mk_hbm_decl_static xw (buf_var xw) [m_nat; k_nat] (floating_to_tile_dtype caps (bc_lhs_dtype cw)) false false;
          mk_hbm_decl_static wb (buf_var wb) [k_nat; n_nat] (floating_to_tile_dtype caps (bc_rhs_dtype cw)) false false;
          mk_hbm_decl_static ab (buf_var ab) [k_nat; r_nat] (floating_to_tile_dtype caps (bc_rhs_dtype ca)) false false;
          mk_hbm_decl_static bb (buf_var bb) [r_nat; n_nat] (floating_to_tile_dtype caps (bc_rhs_dtype cb)) false false;
          mk_hbm_decl_static final_out "out_hbm" [m_nat; n_nat] out_dt true true
        ] in
        let fast_path : bool :=
          (m mod 128 =? 0)%Z && (k mod 128 =? 0)%Z && (k <=? 4096)%Z && (r_dim <=? 128)%Z in
        if fast_path then
          let k_tiles_z := (k / 128)%Z in
          let k_tiles_nat := Z.to_nat k_tiles_z in
          let b_mi0 := tpb_init in
          let '(id_xts, b_mi1) := tpb_alloc b_mi0 "x_t_strip" 128%nat [k_tiles_nat; 128%nat] TileBF16 false in
          let '(id_ht,  b_mi2) := tpb_alloc_2d b_mi1 "h_t" tile_r 128%nat TileBF16 false in
          let b_a0 := tpb_fork b_mi2 in
          let '(id_xr,  b_a1) := tpb_alloc_2d b_a0 "x_raw" 128%nat 128%nat TileBF16 false in
          let '(id_at,  b_a2) := tpb_alloc_2d b_a1 "a_tile" 128%nat tile_r TileBF16 false in
          let b_hs0 := tpb_fork b_a2 in
          let '(id_hs,  b_hs1) := tpb_alloc_2d b_hs0 "h_sbuf" 128%nat tile_r TileBF16 false in
          let b_bt0 := tpb_fork b_hs1 in
          let '(id_bt,  b_bt1) := tpb_alloc_2d b_bt0 "b_tile" tile_r tile_n TileBF16 false in
          let b_wt0 := tpb_fork b_bt1 in
          let '(id_wt,  b_wt1) := tpb_alloc_2d b_wt0 "w_tile" 128%nat tile_n TileBF16 false in
          let b_os0 := tpb_fork b_wt1 in
          let '(id_os,  b_os1) := tpb_alloc_2d b_os0 "out_sbuf" 128%nat tile_n out_dt false in
          let m0 := TixVar "m0" in let n0 := TixVar "n0" in
          let n_cur := TixVar "n_cur" in let k0 := TixVar "k0" in
          let body := [
            TsAllocAccum 0%Z "h_psum" 128%nat tile_r;
            TsAllocAccum 1%Z "y_psum" 128%nat tile_n;
            TsAllocAccum 7%Z "t_psum" 128%nat 128%nat
          ] ++ extra_ht_psum ++ [
            TsFor "mi" (TixConst 0%Z) (TixConst (m / 128)%Z) (TixConst 1%Z) TlkParallel
              (TsLet "m0" (TixMul (TixVar "mi") (TixConst 128%Z)) ::
               tpb_finish b_mi2 [] (
                 (* Phase 1: pre-load & transpose X[mi] ONCE into x_t_strip, compute H = X[mi] @ A ONCE. *)
                 tpb_finish b_a2 [] [
                   TsFor "ki" (TixConst 0%Z) (TixConst k_tiles_z) (TixConst 1%Z) TlkReduce [
                     TsLet "k0" (TixMul (TixVar "ki") (TixConst 128%Z));
                     TsHbmLoad (tile_var_ref id_xr "x_raw")
                               (hbm_ref2 xw (buf_var xw) m0 (TixAdd m0 (TixConst 128%Z))
                                         k0 (TixAdd k0 (TixConst 128%Z)))
                               128%nat 128%nat false;
                     TsTranspose 7%Z "t_psum"
                       (tile_ref3_mid id_xts "x_t_strip" (TixConst 0%Z) (TixConst 128%Z) (TixVar "ki")
                                      (TixConst 0%Z) (TixConst 128%Z))
                       (tile_var_ref id_xr "x_raw") 128%nat 128%nat TileBF16 false;
                     trn_tile_load_2d id_at "a_tile" ab (buf_var ab) 128%nat tile_r
                       k0 (TixConst 128%Z) (TixConst 0%Z) (TixConst r_dim) [];
                     TsContraction 0%Z (accum_var_ref 0%Z "h_psum")
                       (tile_ref3_mid id_xts "x_t_strip" (TixConst 0%Z) (TixConst 128%Z) (TixVar "ki")
                                      (TixConst 0%Z) (TixConst 128%Z))
                       (tile_var_ref id_at "a_tile")
                       128%nat 128%nat tile_r TileBF16 (TamOnLoopIv "ki") false
                   ]
                 ] ++
                 tpb_finish b_hs1 [] [
                   TsAccumDrain (tile_var_ref id_hs "h_sbuf") 0%Z "h_psum" 128%nat tile_r None false;
                   TsTranspose ht_bank ht_psum_name (tile_var_ref id_ht "h_t") (tile_var_ref id_hs "h_sbuf")
                     128%nat tile_r TileBF16 false
                 ] ++ [
                   (* Phase 2: seed y_psum with H @ B, then accumulate X @ W in the same PSUM bank. *)
                   TsFor "ni" (TixConst 0%Z) (TixConst (ceil_div_z n tile_n_z)) (TixConst 1%Z) TlkParallel ([
                     TsLet "n0" (TixMul (TixVar "ni") (TixConst tile_n_z));
                     TsLet "n_cur" (TixMin (TixConst tile_n_z) (TixSub (TixConst n) n0))
                   ] ++ tpb_finish b_bt1 [] [
                     trn_tile_load_2d id_bt "b_tile" bb (buf_var bb) tile_r tile_n
                       (TixConst 0%Z) (TixConst r_dim) n0 n_cur [];
                     TsContraction 1%Z (accum_var_ref 1%Z "y_psum")
                       (tile_var_ref id_ht "h_t") (tile_var_ref id_bt "b_tile")
                       128%nat tile_r tile_n TileBF16 TamOverwrite false
                   ] ++ tpb_finish b_wt1 [] [
                     TsFor "ki" (TixConst 0%Z) (TixConst k_tiles_z) (TixConst 1%Z) TlkReduce [
                       TsLet "k0" (TixMul (TixVar "ki") (TixConst 128%Z));
                       trn_tile_load_2d id_wt "w_tile" wb (buf_var wb) 128%nat tile_n
                         k0 (TixConst 128%Z) n0 n_cur [];
                       TsContraction 1%Z (accum_var_ref 1%Z "y_psum")
                         (tile_ref3_mid id_xts "x_t_strip" (TixConst 0%Z) (TixConst 128%Z) (TixVar "ki")
                                        (TixConst 0%Z) (TixConst 128%Z))
                         (tile_var_ref id_wt "w_tile")
                         128%nat 128%nat tile_n TileBF16 TamAccum false
                     ]
                   ] ++ tpb_finish b_os1 [] [
                     TsAccumDrain (tile_var_ref id_os "out_sbuf") 1%Z "y_psum" 128%nat tile_n None false;
                     TsHbmStore (hbm_ref2 final_out "out_hbm" m0 (TixAdd m0 (TixConst 128%Z)) n0 (TixAdd n0 n_cur))
                                (tile_ref2 id_os "out_sbuf" (TixConst 0%Z) (TixConst 128%Z) (TixConst 0%Z) n_cur)
                                128%nat tile_n
                   ])
                 ]
               ))
          ] in
          Some (mk_tile_program sym (ttc_arch caps) hbm_decls
                  [buf_var xw; buf_var wb; buf_var ab; buf_var bb] ["out_hbm"]
                  (nat_dedup [xw; wb; ab; bb; final_out]) [final_out] inter 1%Z
                  (tss_sbuf_ssa_unpin sched) body,
                inter)
        else
          (* General fallback for ragged shapes, K > 4096, or rank R > 128. *)
          let b_k10 := tpb_init in
          let '(id_xr1, b_k11) := tpb_alloc_2d b_k10 "x_raw_1" 128%nat 128%nat TileBF16 false in
          let '(id_xt1, b_k12) := tpb_alloc_2d b_k11 "x_t_1" 128%nat 128%nat TileBF16 false in
          let '(id_at,  b_k13) := tpb_alloc_2d b_k12 "a_tile" 128%nat tile_r TileBF16 false in
          let b_r0 := tpb_fork b_k13 in
          let '(id_hs,  b_r1) := tpb_alloc_2d b_r0 "h_sbuf" 128%nat tile_r TileBF16 false in
          let '(id_ht,  b_r2) := tpb_alloc_2d b_r1 "h_t" tile_r 128%nat TileBF16 false in
          let '(id_bt,  b_r3) := tpb_alloc_2d b_r2 "b_tile" tile_r tile_n TileBF16 false in
          let b_k20 := tpb_fork b_r3 in
          let '(id_xr2, b_k21) := tpb_alloc_2d b_k20 "x_raw_2" 128%nat 128%nat TileBF16 false in
          let '(id_xt2, b_k22) := tpb_alloc_2d b_k21 "x_t_2" 128%nat 128%nat TileBF16 false in
          let '(id_wt,  b_k23) := tpb_alloc_2d b_k22 "w_tile" 128%nat tile_n TileBF16 false in
          let b_os0 := tpb_fork b_k23 in
          let '(id_os,  b_os1) := tpb_alloc_2d b_os0 "out_sbuf" 128%nat tile_n out_dt false in
          let m0 := TixVar "m0" in let m_cur := TixVar "m_cur" in
          let n0 := TixVar "n0" in let n_cur := TixVar "n_cur" in
          let r0 := TixVar "r0" in let r_cur := TixVar "r_cur" in
          let k0 := TixVar "k0" in let k_cur := TixVar "k_cur" in
          let body := [
            TsAllocAccum 0%Z "h_psum" 128%nat tile_r;
            TsAllocAccum 1%Z "y_psum" 128%nat tile_n;
            TsAllocAccum 7%Z "t_psum" 128%nat 128%nat
          ] ++ extra_ht_psum ++ [
            TsFor "mi" (TixConst 0%Z) (TixConst (ceil_div_z m 128%Z)) (TixConst 1%Z) TlkParallel [
              TsLet "m0" (TixMul (TixVar "mi") (TixConst 128%Z));
              TsLet "m_cur" (TixMin (TixConst 128%Z) (TixSub (TixConst m) m0));
              TsFor "ni" (TixConst 0%Z) (TixConst (ceil_div_z n tile_n_z)) (TixConst 1%Z) TlkParallel ([
                TsLet "n0" (TixMul (TixVar "ni") (TixConst tile_n_z));
                TsLet "n_cur" (TixMin (TixConst tile_n_z) (TixSub (TixConst n) n0));
                TsFor "ri" (TixConst 0%Z) (TixConst (ceil_div_z r_dim tile_r_z)) (TixConst 1%Z) TlkReduce ([
                  TsLet "r0" (TixMul (TixVar "ri") (TixConst tile_r_z));
                  TsLet "r_cur" (TixMin (TixConst tile_r_z) (TixSub (TixConst r_dim) r0))
                ] ++ tpb_finish b_k13 [] [
                  TsFor "ki" (TixConst 0%Z) (TixConst (ceil_div_z k 128%Z)) (TixConst 1%Z) TlkReduce [
                    TsLet "k0" (TixMul (TixVar "ki") (TixConst 128%Z));
                    TsLet "k_cur" (TixMin (TixConst 128%Z) (TixSub (TixConst k) k0));
                    trn_tile_load_2d id_xr1 "x_raw_1" xw (buf_var xw) 128%nat 128%nat m0 m_cur k0 k_cur [];
                    trn_tile_load_2d id_at "a_tile" ab (buf_var ab) 128%nat tile_r k0 k_cur r0 r_cur [];
                    TsTranspose 7%Z "t_psum" (tile_var_ref id_xt1 "x_t_1") (tile_var_ref id_xr1 "x_raw_1")
                      128%nat 128%nat TileBF16 false;
                    TsContraction 0%Z (accum_var_ref 0%Z "h_psum")
                      (tile_var_ref id_xt1 "x_t_1") (tile_var_ref id_at "a_tile")
                      128%nat 128%nat tile_r TileBF16 (TamOnLoopIv "ki") false
                  ]
                ] ++ tpb_finish b_r3 [] [
                  TsAccumDrain (tile_var_ref id_hs "h_sbuf") 0%Z "h_psum" 128%nat tile_r None false;
                  TsTranspose ht_bank ht_psum_name (tile_var_ref id_ht "h_t") (tile_var_ref id_hs "h_sbuf")
                    128%nat tile_r TileBF16 false;
                  trn_tile_load_2d id_bt "b_tile" bb (buf_var bb) tile_r tile_n r0 r_cur n0 n_cur [];
                  TsContraction 1%Z (accum_var_ref 1%Z "y_psum")
                    (tile_var_ref id_ht "h_t") (tile_var_ref id_bt "b_tile")
                    128%nat tile_r tile_n TileBF16 (TamOnLoopIv "ri") false
                ])
              ] ++ tpb_finish b_k23 [] [
                TsFor "ki" (TixConst 0%Z) (TixConst (ceil_div_z k 128%Z)) (TixConst 1%Z) TlkReduce [
                  TsLet "k0" (TixMul (TixVar "ki") (TixConst 128%Z));
                  TsLet "k_cur" (TixMin (TixConst 128%Z) (TixSub (TixConst k) k0));
                  trn_tile_load_2d id_xr2 "x_raw_2" xw (buf_var xw) 128%nat 128%nat m0 m_cur k0 k_cur [];
                  trn_tile_load_2d id_wt "w_tile" wb (buf_var wb) 128%nat tile_n k0 k_cur n0 n_cur [];
                  TsTranspose 7%Z "t_psum" (tile_var_ref id_xt2 "x_t_2") (tile_var_ref id_xr2 "x_raw_2")
                    128%nat 128%nat TileBF16 false;
                  TsContraction 1%Z (accum_var_ref 1%Z "y_psum")
                    (tile_var_ref id_xt2 "x_t_2") (tile_var_ref id_wt "w_tile")
                    128%nat 128%nat tile_n TileBF16 TamAccum false
                ]
              ] ++ tpb_finish b_os1 [] [
                TsAccumDrain (tile_var_ref id_os "out_sbuf") 1%Z "y_psum" 128%nat tile_n None false;
                TsHbmStore (hbm_ref2 final_out "out_hbm" m0 (TixAdd m0 m_cur) n0 (TixAdd n0 n_cur))
                           (tile_ref2 id_os "out_sbuf" (TixConst 0%Z) m_cur (TixConst 0%Z) n_cur)
                           128%nat tile_n
              ])
            ]
          ] in
          Some (mk_tile_program sym (ttc_arch caps) hbm_decls
                  [buf_var xw; buf_var wb; buf_var ab; buf_var bb] ["out_hbm"]
                  (nat_dedup [xw; wb; ab; bb; final_out]) [final_out] inter 1%Z
                  (tss_sbuf_ssa_unpin sched) body,
                inter)
      else None
  | _, _, _, _, _, _, _, _, _ => None
  end.

(** *** 6.6 Fused [FspOnlineAttention] (FlashAttention-2 / GQA Causal SDPA) *)

Definition lower_trn_fused_online_attention
    (caps : tile_target_caps) (sched : tile_schedule_spec) (sym : string)
    (st_qk : bound_pipeline_stage) (cqk : bound_contraction)
    (st_sm : bound_pipeline_stage) (rsm : bound_row_reduce)
    (st_pv : bound_pipeline_stage) (cpv : bound_contraction)
    (live_after : list nat)
    : option (tile_program * list nat) :=
  match brr_kind rsm with
  | RowSoftmax =>
      match stage_buf st_qk (bc_lhs_buf cqk), stage_buf st_qk (bc_rhs_buf cqk), stage_buf st_qk (bc_out_buf cqk),
            stage_buf st_sm (brr_input_buf rsm), stage_buf st_sm (brr_out_buf rsm),
            stage_buf st_pv (bc_lhs_buf cpv), stage_buf st_pv (bc_rhs_buf cpv), stage_buf st_pv (bc_out_buf cpv) with
      | Some qb, Some kb, Some s_buf, Some sm_in, Some p_buf, Some pv_lhs, Some vb, Some ob =>
          let bsz := bc_batch cqk in
          let nqh := bc_n_q_heads cqk in
          let nkvh := bc_n_kv_heads cqk in
          let gr := bc_group_ratio cqk in
          let m := bc_m cqk in let n := bc_n cqk in let d_head := bc_k cqk in
          let b_nat := Z.to_nat bsz in let nqh_nat := Z.to_nat nqh in let nkvh_nat := Z.to_nat nkvh in
          let m_nat := Z.to_nat m in let n_nat := Z.to_nat n in let hd_nat := Z.to_nat d_head in
          let inter := nat_dedup [s_buf; p_buf] in
          let is_causal :=
            match bc_mask cqk with
            | CMaskCausalLower _ => true
            | _ => false
            end in
          if contraction_dims_posb cqk && contraction_dims_posb cpv &&
             Nat.eqb s_buf sm_in && Nat.eqb p_buf pv_lhs &&
             (d_head <=? 128)%Z &&
             (brr_m rsm =? (bsz * nqh * m)%Z)%Z && (brr_n rsm =? n)%Z &&
             (bc_batch cpv =? bsz)%Z && (bc_n_q_heads cpv =? nqh)%Z &&
             (bc_n_kv_heads cpv =? nkvh)%Z && (bc_group_ratio cpv =? gr)%Z &&
             (bc_m cpv =? m)%Z && (bc_k cpv =? n)%Z && (bc_n cpv =? d_head)%Z &&
             negb (bc_lhs_transposed cqk) && negb (bc_lhs_transposed cpv) && negb (bc_rhs_transposed cpv) &&
             dead_intermediates_okb inter live_after then
            let rhs_t := bc_rhs_transposed cqk in
            let out_dt := floating_to_tile_dtype caps (bc_out_dtype cpv) in
            let need_bf := tile_dtype_is_bf16b out_dt in
            let scale_opt :=
              match extract_epilogue_scale (bc_dot_id cqk) (bsd_expr (bc_epilogue cqk)) with
              | Some bits => fp32_bits_to_trn_scalar bits
              | None =>
                  match brr_scale_bits rsm with
                  | Some bits => fp32_bits_to_trn_scalar bits
                  | None => None
                  end
              end in
            let neg_big := TscSci (-1)%Z 30%Z in
            let zero_flt := TscSci 0%Z 0%Z in
            let q_pref :=
              if (1 <? bsz)%Z && (1 <? nqh)%Z then [TisIndex (TixVar "bi"); TisIndex (TixVar "qh")]
              else if (1 <? bsz)%Z then [TisIndex (TixVar "bi")]
              else if (1 <? nqh)%Z then [TisIndex (TixVar "qh")]
              else [] in
            let kv_pref :=
              if (1 <? bsz)%Z && (1 <? nqh)%Z then [TisIndex (TixVar "bi"); TisIndex (TixVar "kvh")]
              else if (1 <? bsz)%Z then [TisIndex (TixVar "bi")]
              else if (1 <? nqh)%Z then [TisIndex (TixVar "kvh")]
              else [] in
            let q_dims :=
              if (1 <? bsz)%Z && (1 <? nqh)%Z then [b_nat; nqh_nat; m_nat; hd_nat]
              else if (1 <? bsz)%Z then [b_nat; m_nat; hd_nat]
              else if (1 <? nqh)%Z then [nqh_nat; m_nat; hd_nat]
              else [m_nat; hd_nat] in
            let k_dims :=
              let kd := if rhs_t then [n_nat; hd_nat] else [hd_nat; n_nat] in
              if (1 <? bsz)%Z && (1 <? nqh)%Z then b_nat :: nkvh_nat :: kd
              else if (1 <? bsz)%Z then b_nat :: kd
              else if (1 <? nqh)%Z then nkvh_nat :: kd
              else kd in
            let v_dims :=
              if (1 <? bsz)%Z && (1 <? nqh)%Z then [b_nat; nkvh_nat; n_nat; hd_nat]
              else if (1 <? bsz)%Z then [b_nat; n_nat; hd_nat]
              else if (1 <? nqh)%Z then [nkvh_nat; n_nat; hd_nat]
              else [n_nat; hd_nat] in
            let hbm_decls := [
              mk_hbm_decl_static qb (buf_var qb) q_dims (floating_to_tile_dtype caps (bc_lhs_dtype cqk)) false false;
              mk_hbm_decl_static kb (buf_var kb) k_dims (floating_to_tile_dtype caps (bc_rhs_dtype cqk)) false false;
              mk_hbm_decl_static vb (buf_var vb) v_dims (floating_to_tile_dtype caps (bc_rhs_dtype cpv)) false false;
              mk_hbm_decl_static ob "out_hbm" q_dims out_dt true true
            ] in
            let m0 := TixVar "m0" in
            let can_hoist_kv : bool :=
              (tss_hoist_readonly sched || (n <=? 2048)%Z) &&
              (d_head =? 128)%Z &&
              (128 <=? m)%Z && (m mod 128 =? 0)%Z &&
              (128 <=? n)%Z && (n <=? 4096)%Z &&
              (n * 10 <=? ttc_scratchpad_bytes caps / 4)%Z &&
              (n mod 128 =? 0)%Z in
            if can_hoist_kv then
              let n_128_z := (n / 128)%Z in
              let n_128_nat := Z.to_nat n_128_z in
              let qk_w : nat := if (n mod 512 =? 0)%Z then 512%nat else 128%nat in
              let qk_w_z := Z.of_nat qk_w in
              let n_qkw_z := (n / qk_w_z)%Z in
              let b_kv0 := tpb_init in
              let '(id_kth, b_kv1) := tpb_alloc_2d b_kv0 "k_t_hoist" 128%nat n_nat TileBF16 false in
              let '(id_vh,  b_kv2) := tpb_alloc b_kv1 "v_hoist" 128%nat [n_128_nat; 128%nat] TileBF16 false in
              let b_kld0 := tpb_fork b_kv2 in
              let '(id_kld, b_kld1) :=
                if rhs_t then tpb_alloc_2d b_kld0 "k_load" 128%nat 128%nat TileBF16 false
                else (0%nat, b_kld0) in
              let b_q0 := tpb_fork b_kld1 in
              let '(id_q,   b_q1) := tpb_alloc_2d b_q0 "q_sbuf" 128%nat 128%nat TileBF16 false in
              let b_qt0 := tpb_fork b_q1 in
              let '(id_qt,  b_qt1) := tpb_alloc_2d b_qt0 "q_t_sbuf" 128%nat 128%nat TileBF16 false in
              let b_s0 := tpb_fork b_qt1 in
              let '(id_s,   b_s1) := tpb_alloc_2d b_s0 "s_sbuf" 128%nat n_nat TileF32 is_causal in
              let b_sm0 := tpb_fork b_s1 in
              let '(id_mt,  b_sm1) := tpb_alloc_2d b_sm0 "m_tile" 128%nat 1%nat TileF32 false in
              let '(id_sh,  b_sm2) := tpb_alloc_2d b_sm1 "s_shift" 128%nat n_nat TileF32 false in
              let '(id_lt,  b_sm3) := tpb_alloc_2d b_sm2 "l_tile" 128%nat 1%nat TileF32 false in
              let b_il0 := tpb_fork b_sm3 in
              let '(id_il,  b_il1) := tpb_alloc_2d b_il0 "inv_l" 128%nat 1%nat TileF32 false in
              let b_pb0 := tpb_fork b_il1 in
              let '(id_pbf, b_pb1) := tpb_alloc_2d b_pb0 "p_bf" 128%nat n_nat TileBF16 false in
              let b_pv0 := tpb_fork b_pb1 in
              let '(id_pt,  b_pv1) := tpb_alloc_2d b_pv0 "p_t_sub" 128%nat 128%nat TileBF16 false in
              let b_o0 := tpb_fork b_pv1 in
              let '(id_pv,  b_o1) := tpb_alloc_2d b_o0 "pv_sbuf" 128%nat 128%nat TileF32 false in
              let '(id_obf, b_o2) :=
                if need_bf then tpb_alloc_2d b_o1 "o_bf" 128%nat 128%nat TileBF16 false
                else (0%nat, b_o1) in
              let h0 := TixVar "h0" in let n5 := TixVar "n5" in let j0 := TixVar "j0" in
              let hoist_kv_stmts :=
                if rhs_t then
                  tpb_finish b_kld1 [] [
                    TsFor "hi" (TixConst 0%Z) (TixConst n_128_z) (TixConst 1%Z) TlkParallel [
                      TsLet "h0" (TixMul (TixVar "hi") (TixConst 128%Z));
                      TsHbmLoad (tile_var_ref id_kld "k_load")
                                (hbm_ref_pref kb (buf_var kb) kv_pref h0 (TixAdd h0 (TixConst 128%Z))
                                              (TixConst 0%Z) (TixConst 128%Z))
                                128%nat 128%nat false;
                      TsTranspose 5%Z "kt_psum"
                        (tile_ref2 id_kth "k_t_hoist" (TixConst 0%Z) (TixConst 128%Z) h0 (TixAdd h0 (TixConst 128%Z)))
                        (tile_var_ref id_kld "k_load") 128%nat 128%nat TileBF16 false;
                      TsHbmLoad (tile_ref3_mid id_vh "v_hoist" (TixConst 0%Z) (TixConst 128%Z) (TixVar "hi")
                                               (TixConst 0%Z) (TixConst 128%Z))
                                (hbm_ref_pref vb (buf_var vb) kv_pref h0 (TixAdd h0 (TixConst 128%Z))
                                              (TixConst 0%Z) (TixConst 128%Z))
                                128%nat 128%nat false
                    ]
                  ]
                else
                  [TsHbmLoad (tile_var_ref id_kth "k_t_hoist")
                             (hbm_ref_pref kb (buf_var kb) kv_pref (TixConst 0%Z) (TixConst 128%Z)
                                           (TixConst 0%Z) (TixConst n))
                             128%nat n_nat false;
                   TsFor "hi" (TixConst 0%Z) (TixConst n_128_z) (TixConst 1%Z) TlkParallel [
                     TsLet "h0" (TixMul (TixVar "hi") (TixConst 128%Z));
                     TsHbmLoad (tile_ref3_mid id_vh "v_hoist" (TixConst 0%Z) (TixConst 128%Z) (TixVar "hi")
                                              (TixConst 0%Z) (TixConst 128%Z))
                               (hbm_ref_pref vb (buf_var vb) kv_pref h0 (TixAdd h0 (TixConst 128%Z))
                                             (TixConst 0%Z) (TixConst 128%Z))
                               128%nat 128%nat false
                   ]] in
              let s_chunk_h :=
                tile_ref2 id_s "s_sbuf" (TixConst 0%Z) (TixConst 128%Z)
                  n5 (TixAdd n5 (TixConst qk_w_z)) in
              let qk_nb_body :=
                if is_causal then
                  [TsLet "n5" (TixMul (TixVar "nb") (TixConst qk_w_z));
                   TsIf (TcondCmp TcmpLe n5 (TixAdd m0 (TixConst 127%Z)))
                     [TsContraction 0%Z (accum_var_ref 0%Z "s_psum")
                        (tile_var_ref id_qt "q_t_sbuf")
                        (tile_ref2 id_kth "k_t_hoist" (TixConst 0%Z) (TixConst 128%Z)
                                   n5 (TixAdd n5 (TixConst qk_w_z)))
                        128%nat 128%nat qk_w TileBF16 TamOverwrite false;
                      TsAccumDrain s_chunk_h 0%Z "s_psum" 128%nat qk_w scale_opt false;
                      TsIf (TcondCmp TcmpGt (TixAdd n5 (TixConst qk_w_z)) (TixAdd m0 (TixConst 1%Z)))
                        [TsCausalMask s_chunk_h s_chunk_h qk_w (TixSub m0 n5) neg_big]
                        []]
                     [TsFillScalar s_chunk_h neg_big None]]
                else
                  [TsLet "n5" (TixMul (TixVar "nb") (TixConst qk_w_z));
                   TsContraction 0%Z (accum_var_ref 0%Z "s_psum")
                     (tile_var_ref id_qt "q_t_sbuf")
                     (tile_ref2 id_kth "k_t_hoist" (TixConst 0%Z) (TixConst 128%Z)
                                n5 (TixAdd n5 (TixConst qk_w_z)))
                     128%nat 128%nat qk_w TileBF16 TamOverwrite false;
                   TsAccumDrain s_chunk_h 0%Z "s_psum" 128%nat qk_w None false] in
              let maybe_scale :=
                if is_causal then []
                else
                  match scale_opt with
                  | Some sv => [TsElemScalar (tile_var_ref id_s "s_sbuf") (tile_var_ref id_s "s_sbuf")
                                  TileBinMul sv None false None]
                  | None => []
                  end in
              let pv_ji_step := [
                TsTranspose 7%Z "p_psum" (tile_var_ref id_pt "p_t_sub")
                  (tile_ref2 id_pbf "p_bf" (TixConst 0%Z) (TixConst 128%Z) j0 (TixAdd j0 (TixConst 128%Z)))
                  128%nat 128%nat TileBF16 false;
                TsContraction 1%Z (accum_var_ref 1%Z "pv_psum")
                  (tile_var_ref id_pt "p_t_sub")
                  (tile_ref3_mid id_vh "v_hoist" (TixConst 0%Z) (TixConst 128%Z) (TixVar "ji")
                                 (TixConst 0%Z) (TixConst 128%Z))
                  128%nat 128%nat 128%nat TileBF16 (TamOnLoopIv "ji") false
              ] in
              let pv_ji_body :=
                if is_causal then
                  [TsLet "j0" (TixMul (TixVar "ji") (TixConst 128%Z));
                   TsIf (TcondCmp TcmpLe j0 (TixAdd m0 (TixConst 127%Z))) pv_ji_step []]
                else
                  TsLet "j0" (TixMul (TixVar "ji") (TixConst 128%Z)) :: pv_ji_step in
              let store_hoist_o :=
                if need_bf then
                  [TsElemUnaryExact (tile_var_ref id_obf "o_bf") (tile_var_ref id_pv "pv_sbuf")
                     (TileUnaryCast TileBF16) false None;
                   TsHbmStore (hbm_ref_pref ob "out_hbm" q_pref m0 (TixAdd m0 (TixConst 128%Z))
                                            (TixConst 0%Z) (TixConst 128%Z))
                              (tile_var_ref id_obf "o_bf") 128%nat 128%nat]
                else
                  [TsHbmStore (hbm_ref_pref ob "out_hbm" q_pref m0 (TixAdd m0 (TixConst 128%Z))
                                           (TixConst 0%Z) (TixConst 128%Z))
                              (tile_var_ref id_pv "pv_sbuf") 128%nat 128%nat] in
              let mi_stmts :=
                TsLet "m0" (TixMul (TixVar "mi") (TixConst 128%Z)) ::
                tpb_finish b_il1 [] (
                  tpb_finish b_pb1 [] (
                    tpb_finish b_s1 [] (
                      tpb_finish b_qt1 [] (
                        tpb_finish b_q1 [] [
                          TsHbmLoad (tile_var_ref id_q "q_sbuf")
                                    (hbm_ref_pref qb (buf_var qb) q_pref m0 (TixAdd m0 (TixConst 128%Z))
                                                  (TixConst 0%Z) (TixConst 128%Z))
                                    128%nat 128%nat false;
                          TsTranspose 6%Z "q_psum" (tile_var_ref id_qt "q_t_sbuf") (tile_var_ref id_q "q_sbuf")
                            128%nat 128%nat TileBF16 false
                        ] ++ [
                          TsFor "nb" (TixConst 0%Z) (TixConst n_qkw_z) (TixConst 1%Z) TlkParallel qk_nb_body
                        ]
                      ) ++ maybe_scale ++
                      tpb_finish b_sm3 [] [
                        TsRowReduce (tile_var_ref id_mt "m_tile") (tile_var_ref id_s "s_sbuf")
                          TileRedMax 1%nat 128%nat n_nat;
                        TsElemScalar (tile_var_ref id_sh "s_shift") (tile_var_ref id_s "s_sbuf")
                          TileBinSub (TscRef (tile_var_ref id_mt "m_tile")) None false None;
                        TsElemLut (tile_var_ref id_s "s_sbuf") (tile_var_ref id_sh "s_shift")
                          TileLutExp None None false None;
                        TsRowReduce (tile_var_ref id_lt "l_tile") (tile_var_ref id_s "s_sbuf")
                          TileRedAdd 1%nat 128%nat n_nat;
                        TsElemLut (tile_var_ref id_il "inv_l") (tile_var_ref id_lt "l_tile")
                          TileLutRecip None None true None
                      ] ++ [
                        TsElemUnaryExact (tile_var_ref id_pbf "p_bf") (tile_var_ref id_s "s_sbuf")
                          (TileUnaryCast TileBF16) false None
                      ]
                    ) ++ tpb_finish b_pv1 [] [
                      TsFor "ji" (TixConst 0%Z) (TixConst n_128_z) (TixConst 1%Z) TlkReduce pv_ji_body
                    ]
                  ) ++ tpb_finish b_o2 [] ([
                    TsAccumDrain (tile_var_ref id_pv "pv_sbuf") 1%Z "pv_psum" 128%nat 128%nat None false;
                    (* Unfused drain + mul(inv_l) so TileOptPasses.pass_peephole_fuse fuses into scaled drain. *)
                    TsElemScalar (tile_var_ref id_pv "pv_sbuf") (tile_var_ref id_pv "pv_sbuf")
                      TileBinMul (TscRef (tile_var_ref id_il "inv_l")) None false None
                  ] ++ store_hoist_o)
                ) in
              let m_loop_h := [
                TsFor "mi" (TixConst 0%Z) (TixConst (m / 128)%Z) (TixConst 1%Z) TlkParallel mi_stmts
              ] in
              let kv_scope_body :=
                if (1 <? nqh)%Z then
                  let g_loop :=
                    if (1 <? gr)%Z then
                      [TsFor "gi" (TixConst 0%Z) (TixConst gr) (TixConst 1%Z) TlkParallel
                         (TsLet "qh" (TixAdd (TixMul (TixVar "kvh") (TixConst gr)) (TixVar "gi")) :: m_loop_h)]
                    else
                      (TsLet "qh" (TixVar "kvh") :: m_loop_h) in
                  [TsFor "kvh" (TixConst 0%Z) (TixConst nkvh) (TixConst 1%Z) TlkParallel
                     (tpb_finish b_kv2 [] (hoist_kv_stmts ++ g_loop))]
                else
                  tpb_finish b_kv2 [] (hoist_kv_stmts ++ m_loop_h) in
              let psums_h :=
                [TsAllocAccum 0%Z "s_psum" 128%nat qk_w;
                 TsAllocAccum 1%Z "pv_psum" 128%nat 128%nat] ++
                (if rhs_t then [TsAllocAccum 5%Z "kt_psum" 128%nat 128%nat] else []) ++
                [TsAllocAccum 6%Z "q_psum" 128%nat 128%nat;
                 TsAllocAccum 7%Z "p_psum" 128%nat 128%nat] in
              let body :=
                psums_h ++
                (if (1 <? bsz)%Z then
                   [TsFor "bi" (TixConst 0%Z) (TixConst bsz) (TixConst 1%Z) TlkParallel kv_scope_body]
                 else kv_scope_body) in
              Some (mk_tile_program sym (ttc_arch caps) hbm_decls [buf_var qb; buf_var kb; buf_var vb] ["out_hbm"]
                      (nat_dedup [qb; kb; vb; ob]) [ob] inter 1%Z (tss_sbuf_ssa_unpin sched) body,
                    inter)
            else
              (* Online multi-block FlashAttention-2 fallback (S > 2048, ragged, or d_head < 128). *)
              let kv_w : nat :=
                if (2048 <=? n)%Z && (n mod 2048 =? 0)%Z && negb is_causal &&
                   (d_head =? 128)%Z && (m mod 128 =? 0)%Z then 2048%nat
                else if (512 <=? n)%Z && (n mod 512 =? 0)%Z && negb is_causal then 512%nat
                else 128%nat in
              let kv_w_z := Z.of_nat kv_w in
              let num_subs : Z := (kv_w_z / 128)%Z in
              let aligned_online : bool :=
                (512 <=? kv_w_z)%Z && (kv_w_z mod 512 =? 0)%Z &&
                (d_head =? 128)%Z && (m mod 128 =? 0)%Z &&
                (n mod kv_w_z =? 0)%Z && negb is_causal in
              if aligned_online then
                (* Aligned non-causal multi-block path (e.g. S=4096, D=128):
                   ni-scoped k_t_blk (128, kv_w) & v_blk_nd (128, kv_w/128, 128) +
                   512-wide QK^T chunks on bank 0 + PV directly from v_blk_nd on bank 1. *)
                let num_subs_nat := Z.to_nat num_subs in
                let n_qkw_z : Z := (kv_w_z / 512)%Z in
                let b_m0 := tpb_init in
                let '(id_qt,  b_m1) := tpb_alloc_2d b_m0 "q_t_sbuf" 128%nat 128%nat TileBF16 false in
                let '(id_oa,  b_m2) := tpb_alloc_2d b_m1 "o_acc" 128%nat 128%nat TileF32 true in
                let '(id_mr,  b_m3) := tpb_alloc_2d b_m2 "m_run" 128%nat 1%nat TileF32 true in
                let '(id_lr,  b_m4) := tpb_alloc_2d b_m3 "l_run" 128%nat 1%nat TileF32 true in
                let b_q0 := tpb_fork b_m4 in
                let '(id_q,   b_q1) := tpb_alloc_2d b_q0 "q_sbuf" 128%nat 128%nat TileBF16 false in
                let b_kv0 := tpb_fork b_q1 in
                let '(id_ktb, b_kv1) := tpb_alloc_2d b_kv0 "k_t_blk" 128%nat kv_w TileBF16 false in
                let '(id_vb,  b_kv2) := tpb_alloc b_kv1 "v_blk_nd" 128%nat [num_subs_nat; 128%nat] TileBF16 false in
                let b_kld0 := tpb_fork b_kv2 in
                let '(id_kld, b_kld1) :=
                  if rhs_t then tpb_alloc_2d b_kld0 "k_load" 128%nat 128%nat TileBF16 false
                  else (0%nat, b_kld0) in
                let b_pq0 := tpb_fork b_kld1 in
                let '(id_s,   b_pq1) := tpb_alloc_2d b_pq0 "s_sbuf" 128%nat kv_w TileF32 false in
                let '(id_sh,  b_pq2) := tpb_alloc_2d b_pq1 "s_shift" 128%nat kv_w TileF32 false in
                let '(id_pbf, b_pq3) := tpb_alloc_2d b_pq2 "p_bf" 128%nat kv_w TileBF16 false in
                let '(id_pt,  b_pq4) := tpb_alloc_2d b_pq3 "p_t_sub" 128%nat 128%nat TileBF16 false in
                let '(id_pv,  b_pq5) := tpb_alloc_2d b_pq4 "pv_sbuf" 128%nat 128%nat TileF32 false in
                let '(id_mc,  b_pq6) := tpb_alloc_2d b_pq5 "m_tile" 128%nat 1%nat TileF32 false in
                let '(id_mn,  b_pq7) := tpb_alloc_2d b_pq6 "m_new" 128%nat 1%nat TileF32 false in
                let '(id_md,  b_pq8) := tpb_alloc_2d b_pq7 "m_diff" 128%nat 1%nat TileF32 false in
                let '(id_al,  b_pq9) := tpb_alloc_2d b_pq8 "alpha" 128%nat 1%nat TileF32 false in
                let '(id_lt,  b_pq10) := tpb_alloc_2d b_pq9 "l_tile" 128%nat 1%nat TileF32 false in
                let b_ep0 := tpb_fork b_pq10 in
                let '(id_il,  b_ep1) := tpb_alloc_2d b_ep0 "inv_l" 128%nat 1%nat TileF32 false in
                let '(id_obf, b_ep2) :=
                  if need_bf then tpb_alloc_2d b_ep1 "o_bf" 128%nat 128%nat TileBF16 false
                  else (0%nat, b_ep1) in
                let n0 := TixVar "n0" in
                let h0 := TixVar "h0" in let kh0 := TixVar "k_h0" in
                let n5 := TixVar "n5" in let j0 := TixVar "j0" in
                let load_kv_blk :=
                  if rhs_t then
                    [TsFor "hi" (TixConst 0%Z) (TixConst num_subs) (TixConst 1%Z) TlkParallel
                       (tpb_finish b_kld1 [] [
                         TsLet "h0" (TixMul (TixVar "hi") (TixConst 128%Z));
                         TsLet "k_h0" (TixAdd n0 h0);
                         TsHbmLoad (tile_var_ref id_kld "k_load")
                                   (hbm_ref_pref kb (buf_var kb) kv_pref kh0 (TixAdd kh0 (TixConst 128%Z))
                                                 (TixConst 0%Z) (TixConst 128%Z))
                                   128%nat 128%nat false;
                         TsTranspose 7%Z "t_psum"
                           (tile_ref2 id_ktb "k_t_blk" (TixConst 0%Z) (TixConst 128%Z)
                                      h0 (TixAdd h0 (TixConst 128%Z)))
                           (tile_var_ref id_kld "k_load") 128%nat 128%nat TileBF16 false;
                         TsHbmLoad (tile_ref3_mid id_vb "v_blk_nd" (TixConst 0%Z) (TixConst 128%Z)
                                                  (TixVar "hi") (TixConst 0%Z) (TixConst 128%Z))
                                   (hbm_ref_pref vb (buf_var vb) kv_pref kh0 (TixAdd kh0 (TixConst 128%Z))
                                                 (TixConst 0%Z) (TixConst 128%Z))
                                   128%nat 128%nat false
                       ])]
                  else
                    [TsHbmLoad (tile_var_ref id_ktb "k_t_blk")
                               (hbm_ref_pref kb (buf_var kb) kv_pref (TixConst 0%Z) (TixConst 128%Z)
                                             n0 (TixAdd n0 (TixConst kv_w_z)))
                               128%nat kv_w false;
                     TsFor "hi" (TixConst 0%Z) (TixConst num_subs) (TixConst 1%Z) TlkParallel [
                       TsLet "k_h0" (TixAdd n0 (TixMul (TixVar "hi") (TixConst 128%Z)));
                       TsHbmLoad (tile_ref3_mid id_vb "v_blk_nd" (TixConst 0%Z) (TixConst 128%Z)
                                                (TixVar "hi") (TixConst 0%Z) (TixConst 128%Z))
                                 (hbm_ref_pref vb (buf_var vb) kv_pref kh0 (TixAdd kh0 (TixConst 128%Z))
                                               (TixConst 0%Z) (TixConst 128%Z))
                                 128%nat 128%nat false
                     ]] in
                let s_chunk :=
                  tile_ref2 id_s "s_sbuf" (TixConst 0%Z) (TixConst 128%Z)
                    n5 (TixAdd n5 (TixConst 512%Z)) in
                let maybe_scale_chunk :=
                  match scale_opt with
                  | Some sv => [TsElemScalar s_chunk s_chunk TileBinMul sv None false None]
                  | None => []
                  end in
                let qk_loop :=
                  TsFor "nb" (TixConst 0%Z) (TixConst n_qkw_z) (TixConst 1%Z) TlkParallel ([
                    TsLet "n5" (TixMul (TixVar "nb") (TixConst 512%Z));
                    TsContraction 0%Z (accum_var_ref 0%Z "s_psum")
                      (tile_var_ref id_qt "q_t_sbuf")
                      (tile_ref2 id_ktb "k_t_blk" (TixConst 0%Z) (TixConst 128%Z)
                                 n5 (TixAdd n5 (TixConst 512%Z)))
                      128%nat 128%nat 512%nat TileBF16 TamOverwrite false;
                    TsAccumDrain s_chunk 0%Z "s_psum" 128%nat 512%nat None false
                  ] ++ maybe_scale_chunk) in
                let pv_loop :=
                  TsFor "ji" (TixConst 0%Z) (TixConst num_subs) (TixConst 1%Z) TlkReduce [
                    TsLet "j0" (TixMul (TixVar "ji") (TixConst 128%Z));
                    TsTranspose 7%Z "t_psum" (tile_var_ref id_pt "p_t_sub")
                      (tile_ref2 id_pbf "p_bf" (TixConst 0%Z) (TixConst 128%Z)
                                 j0 (TixAdd j0 (TixConst 128%Z)))
                      128%nat 128%nat TileBF16 false;
                    TsContraction 1%Z (accum_var_ref 1%Z "pv_psum")
                      (tile_var_ref id_pt "p_t_sub")
                      (tile_ref3_mid id_vb "v_blk_nd" (TixConst 0%Z) (TixConst 128%Z)
                                     (TixVar "ji") (TixConst 0%Z) (TixConst 128%Z))
                      128%nat 128%nat 128%nat TileBF16 (TamOnLoopIv "ji") false
                  ] in
                let per_q_kv :=
                  tpb_finish b_pq10 [] [
                    qk_loop;
                    TsRowReduce (tile_var_ref id_mc "m_tile") (tile_var_ref id_s "s_sbuf")
                      TileRedMax 1%nat 128%nat kv_w;
                    TsElemBinary (tile_var_ref id_mn "m_new")
                      (tile_var_ref id_mr "m_run") (tile_var_ref id_mc "m_tile") TileBinMax None;
                    TsElemBinary (tile_var_ref id_md "m_diff")
                      (tile_var_ref id_mr "m_run") (tile_var_ref id_mn "m_new") TileBinSub None;
                    TsElemLut (tile_var_ref id_al "alpha") (tile_var_ref id_md "m_diff")
                      TileLutExp None None false None;
                    TsElemScalar (tile_var_ref id_sh "s_shift") (tile_var_ref id_s "s_sbuf")
                      TileBinSub (TscRef (tile_var_ref id_mn "m_new")) None false None;
                    TsElemLut (tile_var_ref id_s "s_sbuf") (tile_var_ref id_sh "s_shift")
                      TileLutExp None None false None;
                    TsRowReduce (tile_var_ref id_lt "l_tile") (tile_var_ref id_s "s_sbuf")
                      TileRedAdd 1%nat 128%nat kv_w;
                    TsElemUnaryExact (tile_var_ref id_pbf "p_bf") (tile_var_ref id_s "s_sbuf")
                      (TileUnaryCast TileBF16) false None;
                    TsElemBinary (tile_var_ref id_lr "l_run")
                      (tile_var_ref id_lr "l_run") (tile_var_ref id_al "alpha") TileBinMul None;
                    TsElemBinary (tile_var_ref id_lr "l_run")
                      (tile_var_ref id_lr "l_run") (tile_var_ref id_lt "l_tile") TileBinAdd None;
                    TsElemUnaryExact (tile_var_ref id_mr "m_run") (tile_var_ref id_mn "m_new")
                      TileUnaryCopy false None;
                    pv_loop;
                    TsAccumDrain (tile_var_ref id_pv "pv_sbuf") 1%Z "pv_psum" 128%nat 128%nat None false;
                    TsElemScalar (tile_var_ref id_oa "o_acc") (tile_var_ref id_oa "o_acc")
                      TileBinMul (TscRef (tile_var_ref id_al "alpha")) None false None;
                    TsElemBinary (tile_var_ref id_oa "o_acc")
                      (tile_var_ref id_oa "o_acc") (tile_var_ref id_pv "pv_sbuf") TileBinAdd None
                  ] in
                let kv_iter :=
                  TsLet "n0" (TixMul (TixVar "ni") (TixConst kv_w_z)) ::
                  tpb_finish b_kv2 [] (load_kv_blk ++ per_q_kv) in
                let store_o :=
                  if need_bf then
                    [TsElemUnaryExact (tile_var_ref id_obf "o_bf") (tile_var_ref id_oa "o_acc")
                       (TileUnaryCast TileBF16) false None;
                     TsHbmStore
                       (hbm_ref_pref ob "out_hbm" q_pref m0 (TixAdd m0 (TixConst 128%Z))
                                     (TixConst 0%Z) (TixConst 128%Z))
                       (tile_var_ref id_obf "o_bf") 128%nat 128%nat]
                  else
                    [TsHbmStore
                       (hbm_ref_pref ob "out_hbm" q_pref m0 (TixAdd m0 (TixConst 128%Z))
                                     (TixConst 0%Z) (TixConst 128%Z))
                       (tile_var_ref id_oa "o_acc") 128%nat 128%nat] in
                let m_loop := [
                  TsFor "mi" (TixConst 0%Z) (TixConst (m / 128)%Z) (TixConst 1%Z) TlkParallel
                    (tpb_finish b_m4 [] ([
                      TsLet "m0" (TixMul (TixVar "mi") (TixConst 128%Z))
                    ] ++ tpb_finish b_q1 [] [
                      TsHbmLoad (tile_var_ref id_q "q_sbuf")
                                (hbm_ref_pref qb (buf_var qb) q_pref m0 (TixAdd m0 (TixConst 128%Z))
                                              (TixConst 0%Z) (TixConst 128%Z))
                                128%nat 128%nat false;
                      TsTranspose 7%Z "t_psum" (tile_var_ref id_qt "q_t_sbuf") (tile_var_ref id_q "q_sbuf")
                        128%nat 128%nat TileBF16 false
                    ] ++ [
                      TsElemScalar (tile_var_ref id_mr "m_run") (tile_var_ref id_mr "m_run")
                        TileBinAdd neg_big None false None;
                      TsFor "ni" (TixConst 0%Z) (TixConst (n / kv_w_z)%Z) (TixConst 1%Z) TlkSequential kv_iter
                    ] ++ tpb_finish b_ep2 [] ([
                      TsElemLut (tile_var_ref id_il "inv_l") (tile_var_ref id_lr "l_run")
                        TileLutRecip None None true None;
                      TsElemScalar (tile_var_ref id_oa "o_acc") (tile_var_ref id_oa "o_acc")
                        TileBinMul (TscRef (tile_var_ref id_il "inv_l")) None false None
                    ] ++ store_o)))
                ] in
                let wrapped :=
                  let with_qh :=
                    if (1 <? nqh)%Z then
                      [TsFor "qh" (TixConst 0%Z) (TixConst nqh) (TixConst 1%Z) TlkParallel
                         (TsLet "kvh" (TixFloorDiv (TixVar "qh") (TixConst gr)) :: m_loop)]
                    else m_loop in
                  if (1 <? bsz)%Z then
                    [TsFor "bi" (TixConst 0%Z) (TixConst bsz) (TixConst 1%Z) TlkParallel with_qh]
                  else with_qh in
                let body := [
                  TsAllocAccum 0%Z "s_psum" 128%nat 512%nat;
                  TsAllocAccum 1%Z "pv_psum" 128%nat 128%nat;
                  TsAllocAccum 7%Z "t_psum" 128%nat 128%nat
                ] ++ wrapped in
                Some (mk_tile_program sym (ttc_arch caps) hbm_decls [buf_var qb; buf_var kb; buf_var vb] ["out_hbm"]
                        (nat_dedup [qb; kb; vb; ob]) [ob] inter 1%Z (tss_sbuf_ssa_unpin sched) body,
                      inter)
              else
              let b_m0 := tpb_init in
              let '(id_qt,  b_m1) := tpb_alloc_2d b_m0 "q_t_sbuf" 128%nat 128%nat TileBF16 false in
              let '(id_oa,  b_m2) := tpb_alloc_2d b_m1 "o_acc" 128%nat 128%nat TileF32 true in
              let '(id_mr,  b_m3) := tpb_alloc_2d b_m2 "m_run" 128%nat 1%nat TileF32 true in
              let '(id_lr,  b_m4) := tpb_alloc_2d b_m3 "l_run" 128%nat 1%nat TileF32 true in
              let b_q0 := tpb_fork b_m4 in
              let '(id_q,   b_q1) := tpb_alloc_2d b_q0 "q_sbuf" 128%nat 128%nat TileBF16 false in
              let b_ni0 := tpb_fork b_q1 in
              let '(id_ks,  b_ni1) :=
                if rhs_t then tpb_alloc_2d b_ni0 "k_sub" 128%nat 128%nat TileBF16 false
                else (0%nat, b_ni0) in
              let '(id_kt,  b_ni2) := tpb_alloc_2d b_ni1 "k_t_sub" 128%nat 128%nat TileBF16 false in
              let '(id_vs,  b_ni3) := tpb_alloc_2d b_ni2 "v_sub" 128%nat 128%nat TileBF16 false in
              let '(id_s,   b_ni4) := tpb_alloc_2d b_ni3 "s_sbuf" 128%nat kv_w TileF32 false in
              let '(id_sh,  b_ni5) := tpb_alloc_2d b_ni4 "s_shift" 128%nat kv_w TileF32 false in
              let '(id_pbf, b_ni6) := tpb_alloc_2d b_ni5 "p_bf" 128%nat kv_w TileBF16 false in
              let '(id_pt,  b_ni7) := tpb_alloc_2d b_ni6 "p_t_sub" 128%nat 128%nat TileBF16 false in
              let '(id_pv,  b_ni8) := tpb_alloc_2d b_ni7 "pv_sbuf" 128%nat 128%nat TileF32 false in
              let '(id_mc,  b_ni9) := tpb_alloc_2d b_ni8 "m_tile" 128%nat 1%nat TileF32 false in
              let '(id_mn,  b_ni10) := tpb_alloc_2d b_ni9 "m_new" 128%nat 1%nat TileF32 false in
              let '(id_md,  b_ni11) := tpb_alloc_2d b_ni10 "m_diff" 128%nat 1%nat TileF32 false in
              let '(id_al,  b_ni12) := tpb_alloc_2d b_ni11 "alpha" 128%nat 1%nat TileF32 false in
              let '(id_lt,  b_ni13) := tpb_alloc_2d b_ni12 "l_tile" 128%nat 1%nat TileF32 false in
              let b_ep0 := tpb_fork b_ni13 in
              let '(id_il,  b_ep1) := tpb_alloc_2d b_ep0 "inv_l" 128%nat 1%nat TileF32 false in
              let '(id_obf, b_ep2) :=
                if need_bf then tpb_alloc_2d b_ep1 "o_bf" 128%nat 128%nat TileBF16 false
                else (0%nat, b_ep1) in
              let m_cur := TixVar "m_cur" in
              let n0 := TixVar "n0" in let n_cur := TixVar "n_cur" in
              let sn0 := TixVar "sub_n0" in let slen := TixVar "sub_len" in
              let j_off := TixMul (TixVar "ji") (TixConst 128%Z) in
              let load_k_t :=
                if rhs_t then
                  [trn_tile_load_2d id_ks "k_sub" kb (buf_var kb) 128%nat 128%nat
                     sn0 slen (TixConst 0%Z) (TixConst d_head) kv_pref;
                   TsTranspose 7%Z "t_psum" (tile_var_ref id_kt "k_t_sub") (tile_var_ref id_ks "k_sub")
                     128%nat 128%nat TileBF16 false]
                else
                  [trn_tile_load_2d id_kt "k_t_sub" kb (buf_var kb) 128%nat 128%nat
                     (TixConst 0%Z) (TixConst d_head) sn0 slen kv_pref] in
              let qk_loop :=
                TsFor "ji" (TixConst 0%Z) (TixConst num_subs) (TixConst 1%Z) TlkParallel ([
                  TsLet "sub_n0" (TixAdd n0 j_off);
                  TsLet "sub_len" (TixMin (TixConst 128%Z) (TixSub (TixConst n) sn0))
                ] ++ load_k_t ++ [
                  TsContraction 0%Z (accum_var_ref 0%Z "s_psum")
                    (tile_var_ref id_qt "q_t_sbuf") (tile_var_ref id_kt "k_t_sub")
                    128%nat 128%nat 128%nat TileBF16 TamOverwrite false;
                  TsAccumDrain
                    (tile_ref2 id_s "s_sbuf" (TixConst 0%Z) (TixConst 128%Z)
                               j_off (TixAdd j_off (TixConst 128%Z)))
                    0%Z "s_psum" 128%nat 128%nat None false
                ]) in
              let maybe_scale :=
                match scale_opt with
                | Some sv => [TsElemScalar (tile_var_ref id_s "s_sbuf") (tile_var_ref id_s "s_sbuf")
                                TileBinMul sv None false None]
                | None => []
                end in
              let causal_mask_s :=
                if is_causal then
                  [TsIf (TcondCmp TcmpGt (TixSub (TixAdd n0 n_cur) (TixConst 1%Z)) m0)
                     [TsCausalMask (tile_var_ref id_s "s_sbuf") (tile_var_ref id_s "s_sbuf")
                        kv_w (TixSub m0 n0) neg_big]
                     []]
                else [] in
              let causal_zero_p :=
                if is_causal then
                  [TsIf (TcondCmp TcmpGt (TixSub (TixAdd n0 n_cur) (TixConst 1%Z)) m0)
                     [TsCausalMask (tile_var_ref id_s "s_sbuf") (tile_var_ref id_s "s_sbuf")
                        kv_w (TixSub m0 n0) zero_flt]
                     []]
                else [] in
              let pv_loop :=
                TsFor "ji" (TixConst 0%Z) (TixConst num_subs) (TixConst 1%Z) TlkReduce [
                  TsLet "sub_n0" (TixAdd n0 j_off);
                  TsLet "sub_len" (TixMin (TixConst 128%Z) (TixSub (TixConst n) sn0));
                  TsTranspose 7%Z "t_psum" (tile_var_ref id_pt "p_t_sub")
                    (tile_ref2 id_pbf "p_bf" (TixConst 0%Z) (TixConst 128%Z)
                               j_off (TixAdd j_off (TixConst 128%Z)))
                    128%nat 128%nat TileBF16 false;
                  trn_tile_load_2d id_vs "v_sub" vb (buf_var vb) 128%nat 128%nat
                    sn0 slen (TixConst 0%Z) (TixConst d_head) kv_pref;
                  TsContraction 1%Z (accum_var_ref 1%Z "pv_psum")
                    (tile_var_ref id_pt "p_t_sub") (tile_var_ref id_vs "v_sub")
                    128%nat 128%nat 128%nat TileBF16 (TamOnLoopIv "ji") false
                ] in
              let kv_step_body :=
                [qk_loop] ++ maybe_scale ++ [
                  TsIf (TcondCmp TcmpLt n_cur (TixConst kv_w_z))
                    [trn_fill_slice_const
                       (tile_ref2 id_s "s_sbuf" (TixConst 0%Z) (TixConst 128%Z) n_cur (TixConst kv_w_z))
                       neg_big]
                    []
                ] ++ causal_mask_s ++ [
                  TsRowReduce (tile_var_ref id_mc "m_tile") (tile_var_ref id_s "s_sbuf")
                    TileRedMax 1%nat 128%nat kv_w;
                  TsElemBinary (tile_var_ref id_mn "m_new")
                    (tile_var_ref id_mr "m_run") (tile_var_ref id_mc "m_tile") TileBinMax None;
                  TsElemBinary (tile_var_ref id_md "m_diff")
                    (tile_var_ref id_mr "m_run") (tile_var_ref id_mn "m_new") TileBinSub None;
                  TsElemLut (tile_var_ref id_al "alpha") (tile_var_ref id_md "m_diff")
                    TileLutExp None None false None;
                  TsElemScalar (tile_var_ref id_sh "s_shift") (tile_var_ref id_s "s_sbuf")
                    TileBinSub (TscRef (tile_var_ref id_mn "m_new")) None false None;
                  TsElemLut (tile_var_ref id_s "s_sbuf") (tile_var_ref id_sh "s_shift")
                    TileLutExp None None false None;
                  TsIf (TcondCmp TcmpLt n_cur (TixConst kv_w_z))
                    [trn_fill_slice_const
                       (tile_ref2 id_s "s_sbuf" (TixConst 0%Z) (TixConst 128%Z) n_cur (TixConst kv_w_z))
                       (TscInt 0%Z)]
                    []
                ] ++ causal_zero_p ++ [
                  TsRowReduce (tile_var_ref id_lt "l_tile") (tile_var_ref id_s "s_sbuf")
                    TileRedAdd 1%nat 128%nat kv_w;
                  TsElemBinary (tile_var_ref id_lr "l_run")
                    (tile_var_ref id_lr "l_run") (tile_var_ref id_al "alpha") TileBinMul None;
                  TsElemBinary (tile_var_ref id_lr "l_run")
                    (tile_var_ref id_lr "l_run") (tile_var_ref id_lt "l_tile") TileBinAdd None;
                  TsElemUnaryExact (tile_var_ref id_mr "m_run") (tile_var_ref id_mn "m_new")
                    TileUnaryCopy false None;
                  TsElemUnaryExact (tile_var_ref id_pbf "p_bf") (tile_var_ref id_s "s_sbuf")
                    (TileUnaryCast TileBF16) false None;
                  pv_loop;
                  TsAccumDrain (tile_var_ref id_pv "pv_sbuf") 1%Z "pv_psum" 128%nat 128%nat None false;
                  TsElemScalar (tile_var_ref id_oa "o_acc") (tile_var_ref id_oa "o_acc")
                    TileBinMul (TscRef (tile_var_ref id_al "alpha")) None false None;
                  TsElemBinary (tile_var_ref id_oa "o_acc")
                    (tile_var_ref id_oa "o_acc") (tile_var_ref id_pv "pv_sbuf") TileBinAdd None
                ] in
              let kv_iter :=
                if is_causal then
                  [TsLet "n0" (TixMul (TixVar "ni") (TixConst kv_w_z));
                   TsLet "n_cur" (TixMin (TixConst kv_w_z) (TixSub (TixConst n) n0));
                   TsIf (TcondCmp TcmpLe n0 (TixSub (TixAdd m0 m_cur) (TixConst 1%Z)))
                     kv_step_body []]
                else
                  [TsLet "n0" (TixMul (TixVar "ni") (TixConst kv_w_z));
                   TsLet "n_cur" (TixMin (TixConst kv_w_z) (TixSub (TixConst n) n0))] ++ kv_step_body in
              let store_o :=
                if need_bf then
                  [TsElemUnaryExact
                     (tile_ref2 id_obf "o_bf" (TixConst 0%Z) m_cur (TixConst 0%Z) (TixConst d_head))
                     (tile_ref2 id_oa "o_acc" (TixConst 0%Z) m_cur (TixConst 0%Z) (TixConst d_head))
                     (TileUnaryCast TileBF16) false None;
                   TsHbmStore
                     (hbm_ref_pref ob "out_hbm" q_pref m0 (TixAdd m0 m_cur) (TixConst 0%Z) (TixConst d_head))
                     (tile_ref2 id_obf "o_bf" (TixConst 0%Z) m_cur (TixConst 0%Z) (TixConst d_head))
                     128%nat 128%nat]
                else
                  [TsHbmStore
                     (hbm_ref_pref ob "out_hbm" q_pref m0 (TixAdd m0 m_cur) (TixConst 0%Z) (TixConst d_head))
                     (tile_ref2 id_oa "o_acc" (TixConst 0%Z) m_cur (TixConst 0%Z) (TixConst d_head))
                     128%nat 128%nat] in
              let m_loop := [
                TsFor "mi" (TixConst 0%Z) (TixConst (ceil_div_z m 128%Z)) (TixConst 1%Z) TlkParallel
                  (tpb_finish b_m4 [] ([
                    TsLet "m0" (TixMul (TixVar "mi") (TixConst 128%Z));
                    TsLet "m_cur" (TixMin (TixConst 128%Z) (TixSub (TixConst m) m0))
                  ] ++ tpb_finish b_q1 [] [
                    trn_tile_load_2d id_q "q_sbuf" qb (buf_var qb) 128%nat 128%nat
                      m0 m_cur (TixConst 0%Z) (TixConst d_head) q_pref;
                    TsTranspose 7%Z "t_psum" (tile_var_ref id_qt "q_t_sbuf") (tile_var_ref id_q "q_sbuf")
                      128%nat 128%nat TileBF16 false
                  ] ++ [
                    TsElemScalar (tile_var_ref id_mr "m_run") (tile_var_ref id_mr "m_run")
                      TileBinAdd neg_big None false None
                  ] ++ tpb_finish b_ni13 [] [
                    TsFor "ni" (TixConst 0%Z) (TixConst (ceil_div_z n kv_w_z)) (TixConst 1%Z) TlkSequential kv_iter
                  ] ++ tpb_finish b_ep2 [] ([
                    TsElemLut
                      (tile_ref2 id_il "inv_l" (TixConst 0%Z) m_cur (TixConst 0%Z) (TixConst 1%Z))
                      (tile_ref2 id_lr "l_run" (TixConst 0%Z) m_cur (TixConst 0%Z) (TixConst 1%Z))
                      TileLutRecip None None true None;
                    TsElemScalar
                      (tile_ref2 id_oa "o_acc" (TixConst 0%Z) m_cur (TixConst 0%Z) (TixConst d_head))
                      (tile_ref2 id_oa "o_acc" (TixConst 0%Z) m_cur (TixConst 0%Z) (TixConst d_head))
                      TileBinMul
                      (TscRef (tile_ref2 id_il "inv_l" (TixConst 0%Z) m_cur (TixConst 0%Z) (TixConst 1%Z)))
                      None false None
                  ] ++ store_o)))
              ] in
              let wrapped :=
                let with_qh :=
                  if (1 <? nqh)%Z then
                    [TsFor "qh" (TixConst 0%Z) (TixConst nqh) (TixConst 1%Z) TlkParallel
                       (TsLet "kvh" (TixFloorDiv (TixVar "qh") (TixConst gr)) :: m_loop)]
                  else m_loop in
                if (1 <? bsz)%Z then
                  [TsFor "bi" (TixConst 0%Z) (TixConst bsz) (TixConst 1%Z) TlkParallel with_qh]
                else with_qh in
              let body := [
                TsAllocAccum 0%Z "s_psum" 128%nat 128%nat;
                TsAllocAccum 1%Z "pv_psum" 128%nat 128%nat;
                TsAllocAccum 7%Z "t_psum" 128%nat 128%nat
              ] ++ wrapped in
              Some (mk_tile_program sym (ttc_arch caps) hbm_decls [buf_var qb; buf_var kb; buf_var vb] ["out_hbm"]
                      (nat_dedup [qb; kb; vb; ob]) [ob] inter 1%Z (tss_sbuf_ssa_unpin sched) body,
                    inter)
          else None
      | _, _, _, _, _, _, _, _ => None
      end
  | _ => None
  end.


(** ** 7. TPU Single-Stage & Multi-Stage Lowerers ([tpu_v5e] / [tpu_v6e]) *)

(** *** 7.1 TPU BF16 GEMM (128x128 [tpu_v5e] / 256x256 [tpu_v6e], Optional Epilogue) *)

Definition lower_tpu_contraction
    (caps : tile_target_caps) (sym : string)
    (st : bound_pipeline_stage) (c : bound_contraction)
    : option tile_program :=
  if negb (contraction_dims_posb c && (bc_batch c =? 1)%Z && (bc_n_q_heads c =? 1)%Z) then None
  else
  match stage_buf st (bc_lhs_buf c), stage_buf st (bc_rhs_buf c), stage_buf st (bc_out_buf c) with
  | Some lb, Some rb, Some ob =>
      let m := bc_m c in let n := bc_n c in let k := bc_k c in
      let m_nat := Z.to_nat m in let n_nat := Z.to_nat n in let k_nat := Z.to_nat k in
      let tile := ttc_tile_p caps in
      let tile_z := Z.of_nat tile in
      let m_pad := pad_up_z m tile_z in
      let n_pad := pad_up_z n tile_z in
      let k_pad := pad_up_z k tile_z in
      let lhs_hbm_dt := floating_to_tile_dtype caps (bc_lhs_dtype c) in
      let rhs_hbm_dt := floating_to_tile_dtype caps (bc_rhs_dtype c) in
      let out_hbm_dt := floating_to_tile_dtype caps (bc_out_dtype c) in
      let lhs_t := bc_lhs_transposed c in
      let rhs_t := bc_rhs_transposed c in
      let lhs_need_raw := negb (tile_dtype_is_bf16b lhs_hbm_dt) || lhs_t in
      let rhs_need_raw := negb (tile_dtype_is_bf16b rhs_hbm_dt) || rhs_t in
      let out_need_bf16 := tile_dtype_is_bf16b out_hbm_dt in
      let trivial_epi := expr_is_trivial_carry (bc_dot_id c) (bsd_expr (bc_epilogue c)) in
      let epi_expr := bsd_expr (bc_epilogue c) in
      let epi_clf := classify_load_index true false n in
      let epi_loads :=
        if trivial_epi then [] else dedup_load_keys (collect_expr_loads_raw epi_clf epi_expr) in
      let n_temps := if trivial_epi then 0%nat else Nat.max 2%nat (expr_temp_need epi_expr) in
      match map_option (fun lk => stage_buf st (dlk_buf lk)) epi_loads with
      | None => None
      | Some extra_ids =>
          let tb0 := tpb_init in
          let lhs_need_t_tmp := negb (tile_dtype_is_bf16b lhs_hbm_dt) && lhs_t in
          let rhs_need_t_tmp := negb (tile_dtype_is_bf16b rhs_hbm_dt) && rhs_t in
          let '(id_ar, tb1) :=
            if lhs_need_raw then tpb_alloc_2d tb0 "a_raw" tile tile lhs_hbm_dt false
            else (0%nat, tb0) in
          let '(id_at, tb1b) :=
            if lhs_need_t_tmp then tpb_alloc_2d tb1 "a_t_tile" tile tile TileBF16 false
            else (0%nat, tb1) in
          let '(id_a,  tb2) := tpb_alloc_2d tb1b "a_tile" tile tile TileBF16 false in
          let '(id_br, tb3) :=
            if rhs_need_raw then tpb_alloc_2d tb2 "b_raw" tile tile rhs_hbm_dt false
            else (0%nat, tb2) in
          let '(id_bt, tb3b) :=
            if rhs_need_t_tmp then tpb_alloc_2d tb3 "b_t_tile" tile tile TileBF16 false
            else (0%nat, tb3) in
          let '(id_b,  tb4) := tpb_alloc_2d tb3b "b_tile" tile tile TileBF16 false in
          let '(id_c,  tb5) := tpb_alloc_2d tb4 "c_tile" tile tile TileF32 false in
          let '(id_cb, tb6) :=
            if out_need_bf16 then tpb_alloc_2d tb5 "c_bf16" tile tile TileBF16 false
            else (0%nat, tb5) in
          let '(lbs,   tb7) := tpu_alloc_dag_loads caps tb6 0%nat tile tile epi_loads in
          let '(tmps,  tb8) := tpb_alloc_temps_aux tb7 0%nat n_temps tile tile false in
          let lv := buf_var lb in let rv := buf_var rb in let ov := buf_var ob in
          let a_shape := if lhs_t then [k_nat; m_nat] else [m_nat; k_nat] in
          let b_shape := if rhs_t then [n_nat; k_nat] else [k_nat; n_nat] in
          let load_a :=
            let '(dst_id, dst_v, post) :=
              match tile_dtype_is_bf16b lhs_hbm_dt, lhs_t with
              | true, false => (id_a, "a_tile", [])
              | true, true =>
                  (id_ar, "a_raw",
                   [TsTranspose 0%Z "" (tile_var_ref id_a "a_tile") (tile_var_ref id_ar "a_raw")
                      tile tile TileBF16 false])
              | false, false =>
                  (id_ar, "a_raw",
                   [TsElemUnaryExact (tile_var_ref id_a "a_tile") (tile_var_ref id_ar "a_raw")
                      (TileUnaryCast TileBF16) false None])
              | false, true =>
                  (id_ar, "a_raw",
                   [TsElemUnaryExact (tile_var_ref id_at "a_t_tile") (tile_var_ref id_ar "a_raw")
                      (TileUnaryCast TileBF16) false None;
                    TsTranspose 0%Z "" (tile_var_ref id_a "a_tile") (tile_var_ref id_at "a_t_tile")
                      tile tile TileBF16 false])
              end in
            let src := if lhs_t then hbm_idx2 lb lv (TixVar "ki") (TixVar "mi")
                       else hbm_idx2 lb lv (TixVar "mi") (TixVar "ki") in
            TsHbmLoad (tile_var_ref dst_id dst_v) src tile tile true :: post in
          let load_b :=
            let '(dst_id, dst_v, post) :=
              match tile_dtype_is_bf16b rhs_hbm_dt, rhs_t with
              | true, false => (id_b, "b_tile", [])
              | true, true =>
                  (id_br, "b_raw",
                   [TsTranspose 0%Z "" (tile_var_ref id_b "b_tile") (tile_var_ref id_br "b_raw")
                      tile tile TileBF16 false])
              | false, false =>
                  (id_br, "b_raw",
                   [TsElemUnaryExact (tile_var_ref id_b "b_tile") (tile_var_ref id_br "b_raw")
                      (TileUnaryCast TileBF16) false None])
              | false, true =>
                  (id_br, "b_raw",
                   [TsElemUnaryExact (tile_var_ref id_bt "b_t_tile") (tile_var_ref id_br "b_raw")
                      (TileUnaryCast TileBF16) false None;
                    TsTranspose 0%Z "" (tile_var_ref id_b "b_tile") (tile_var_ref id_bt "b_t_tile")
                      tile tile TileBF16 false])
              end in
            let src := if rhs_t then hbm_idx2 rb rv (TixVar "ni") (TixVar "ki")
                       else hbm_idx2 rb rv (TixVar "ki") (TixVar "ni") in
            TsHbmLoad (tile_var_ref dst_id dst_v) src tile tile true :: post in
          let emit_extra_load (ml : tpu_loaded_buf) : option tile_stmt :=
            match stage_buf st (dlk_buf (tpulb_key ml)) with
            | None => None
            | Some hid =>
                let hv := buf_var hid in
                match dlk_kind (tpulb_key ml) with
                | DlkRowBcast =>
                    Some (TsHbmLoad (tile_var_ref (tpulb_tid ml) (tpulb_var ml))
                            (hbm_idx2 hid hv (TixConst 0%Z) (TixVar "ni")) 1%nat tile true)
                | _ =>
                    Some (TsHbmLoad (tile_var_ref (tpulb_tid ml) (tpulb_var ml))
                            (hbm_idx2 hid hv (TixVar "mi") (TixVar "ni")) tile tile true)
                end
            end in
          let epi_opt :=
            if trivial_epi then Some (id_c, "c_tile", [])
            else
              match map_option emit_extra_load lbs with
              | None => None
              | Some ld_stmts =>
                  let denv :=
                    mk_tpu_dag_env epi_clf
                      (map (fun ml => (tpulb_key ml, (tpulb_tid ml, tpulb_var ml))) lbs)
                      [(bc_dot_id c, (id_c, "c_tile"))] tmps None in
                  match compile_expr_tpu denv 0%nat epi_expr, tmps with
                  | Some estmts, (t0_id, t0_v) :: _ =>
                      Some (t0_id, t0_v, ld_stmts ++ estmts)
                  | _, _ => None
                  end
              end in
          match epi_opt with
          | None => None
          | Some (res_id, res_v, epi_stmts) =>
              let store_c :=
                if out_need_bf16 then
                  [TsElemUnaryExact (tile_var_ref id_cb "c_bf16") (tile_var_ref res_id res_v)
                     (TileUnaryCast TileBF16) false None;
                   TsHbmStore (hbm_idx2 ob ov (TixVar "mi") (TixVar "ni"))
                              (tile_var_ref id_cb "c_bf16") tile tile]
                else
                  [TsHbmStore (hbm_idx2 ob ov (TixVar "mi") (TixVar "ni"))
                              (tile_var_ref res_id res_v) tile tile] in
              let body := [
                TsFor "mi" (TixConst 0%Z) (TixConst m_pad) (TixConst tile_z) TlkParallel [
                  TsFor "ni" (TixConst 0%Z) (TixConst n_pad) (TixConst tile_z) TlkParallel ([
                    TsZeroTile id_c "c_tile";
                    TsFor "ki" (TixConst 0%Z) (TixConst k_pad) (TixConst tile_z) TlkReduce
                      (load_a ++ load_b ++ [
                        TsContraction 0%Z (tile_var_ref id_c "c_tile")
                          (tile_var_ref id_a "a_tile") (tile_var_ref id_b "b_tile")
                          tile tile tile TileBF16 TamAccum false
                      ])
                  ] ++ epi_stmts ++ store_c)
                ]
              ] in
              let extra_decls_opt :=
                map_option (fun ml =>
                  match stage_buf st (dlk_buf (tpulb_key ml)) with
                  | Some hid =>
                      let sh := match dlk_kind (tpulb_key ml) with
                                | DlkRowBcast => [1%nat; n_nat]
                                | _ => [m_nat; n_nat] end in
                      Some (mk_hbm_decl_static hid (buf_var hid) sh (tpulb_dt ml) false false)
                  | None => None
                  end) lbs in
              match extra_decls_opt with
              | None => None
              | Some extra_decls =>
                  let hbm_decls :=
                    [mk_hbm_decl_static lb lv a_shape lhs_hbm_dt false false;
                     mk_hbm_decl_static rb rv b_shape rhs_hbm_dt false false] ++
                    extra_decls ++
                    [mk_hbm_decl_static ob ov [m_nat; n_nat] out_hbm_dt true false] in
                  Some (mk_tile_program sym (ttc_arch caps) hbm_decls (map thd_name hbm_decls) []
                          (nat_dedup (lb :: rb :: extra_ids ++ [ob])) [ob] [] 1%Z false
                          (tpb_finish tb8 [] body))
              end
          end
      end
  | _, _, _ => None
  end.

(** *** 7.2 TPU RowReduce Lowerers (RMSNorm & Online Softmax) *)

Definition tpu_rmsnorm_tile_m (tile rows : nat) : nat :=
  if Nat.ltb tile rows then tile
  else Nat.min tile (Nat.max 8%nat (ceil_div_nat rows 8%nat * 8%nat)).

Definition lower_tpu_rmsnorm
    (caps : tile_target_caps) (sym : string)
    (st : bound_pipeline_stage) (r : bound_row_reduce)
    : option tile_program :=
  if negb (row_reduce_dims_posb r) then None
  else
  match stage_buf st (brr_input_buf r), stage_buf_opt st (brr_residual_buf r),
        stage_buf_opt st (brr_weight_buf r), stage_buf st (brr_out_buf r) with
  | Some ib, Some rb_opt, Some wb_opt, Some ob =>
      let m := brr_m r in let n := brr_n r in
      let m_nat := Z.to_nat m in let n_nat := Z.to_nat n in
      let tm := tpu_rmsnorm_tile_m (ttc_tile_p caps) m_nat in
      let tm_z := Z.of_nat tm in
      let m_pad := pad_up_z m tm_z in
      let inv_d_sc := ratio_to_tpu_scalar 1%Z n in
      let eps_sc :=
        match brr_eps_bits r with
        | Some bits => match fp32_bits_to_tpu_scalar bits with Some sc => sc | None => TscSci 1%Z (-6)%Z end
        | None => TscSci 1%Z (-6)%Z
        end in
      let dom_lo := tpu_safe_pos_domain_lo eps_sc in
      let in_dt := floating_to_tile_dtype caps (brr_input_dtype r) in
      let out_dt := floating_to_tile_dtype caps (brr_out_dtype r) in
      let in_is_bf := tile_dtype_is_bf16b in_dt in
      let out_is_bf := tile_dtype_is_bf16b out_dt in
      let tb0 := tpb_init in
      let '(id_xr, tb0a) :=
        if in_is_bf then tpb_alloc_2d tb0 "x_raw" tm n_nat TileBF16 false
        else (0%nat, tb0) in
      let '(id_x,  tb1)  := tpb_alloc_2d tb0a "x_tile" tm n_nat TileF32 false in
      let '(id_rr, tb1a) :=
        match rb_opt, in_is_bf with
        | Some _, true => tpb_alloc_2d tb1 "r_raw" tm n_nat TileBF16 false
        | _, _ => (0%nat, tb1)
        end in
      let '(id_r,  tb2)  :=
        match rb_opt with
        | Some _ => tpb_alloc_2d tb1a "r_tile" tm n_nat TileF32 false
        | None => (0%nat, tb1a)
        end in
      let '(id_wr, tb2a) :=
        match wb_opt, in_is_bf with
        | Some _, true => tpb_alloc_2d tb2 "w_raw" 1%nat n_nat TileBF16 false
        | _, _ => (0%nat, tb2)
        end in
      let '(id_w,  tb3)  :=
        match wb_opt with
        | Some _ => tpb_alloc_2d tb2a "w_tile" 1%nat n_nat TileF32 false
        | None => (0%nat, tb2a)
        end in
      let '(id_sq, tb4)  := tpb_alloc_2d tb3 "x_sq" tm n_nat TileF32 false in
      let '(id_rs, tb5)  := tpb_alloc_2d tb4 "row_sum" tm 1%nat TileF32 false in
      let '(id_rm, tb6)  := tpb_alloc_2d tb5 "row_mean" tm 1%nat TileF32 false in
      let '(id_rv, tb7)  := tpb_alloc_2d tb6 "row_var" tm 1%nat TileF32 false in
      let '(id_ir, tb8)  := tpb_alloc_2d tb7 "inv_rms" tm 1%nat TileF32 false in
      let '(id_nm, tb9)  := tpb_alloc_2d tb8 "normed" tm n_nat TileF32 false in
      let '(id_y,  tb10) := tpb_alloc_2d tb9 "y_tile" tm n_nat TileF32 false in
      let '(id_yb, tb11) :=
        if out_is_bf then tpb_alloc_2d tb10 "y_bf16" tm n_nat TileBF16 false
        else (0%nat, tb10) in
      let iv := buf_var ib in let ov := buf_var ob in
      let load_w :=
        match wb_opt with
        | Some wb =>
            if in_is_bf then
              [TsHbmLoad (tile_var_ref id_wr "w_raw")
                 (hbm_idx2 wb (buf_var wb) (TixConst 0%Z) (TixConst 0%Z)) 1%nat n_nat true;
               TsElemUnaryExact (tile_var_ref id_w "w_tile") (tile_var_ref id_wr "w_raw")
                 (TileUnaryCast TileF32) false None]
            else
              [TsHbmLoad (tile_var_ref id_w "w_tile")
                 (hbm_idx2 wb (buf_var wb) (TixConst 0%Z) (TixConst 0%Z)) 1%nat n_nat true]
        | None => []
        end in
      let load_x :=
        if in_is_bf then
          [TsHbmLoad (tile_var_ref id_xr "x_raw")
             (hbm_idx2 ib iv (TixVar "mi") (TixConst 0%Z)) tm n_nat true;
           TsElemUnaryExact (tile_var_ref id_x "x_tile") (tile_var_ref id_xr "x_raw")
             (TileUnaryCast TileF32) false None]
        else
          [TsHbmLoad (tile_var_ref id_x "x_tile")
             (hbm_idx2 ib iv (TixVar "mi") (TixConst 0%Z)) tm n_nat true] in
      let add_res :=
        match rb_opt with
        | Some rb =>
            (if in_is_bf then
               [TsHbmLoad (tile_var_ref id_rr "r_raw")
                  (hbm_idx2 rb (buf_var rb) (TixVar "mi") (TixConst 0%Z)) tm n_nat true;
                TsElemUnaryExact (tile_var_ref id_r "r_tile") (tile_var_ref id_rr "r_raw")
                  (TileUnaryCast TileF32) false None]
             else
               [TsHbmLoad (tile_var_ref id_r "r_tile")
                  (hbm_idx2 rb (buf_var rb) (TixVar "mi") (TixConst 0%Z)) tm n_nat true]) ++
            [TsElemBinary (tile_var_ref id_x "x_tile")
               (tile_var_ref id_x "x_tile") (tile_var_ref id_r "r_tile") TileBinAdd None]
        | None => []
        end in
      let apply_w :=
        match wb_opt with
        | Some _ =>
            [TsElemBinary (tile_var_ref id_y "y_tile")
               (tile_var_ref id_nm "normed") (tile_var_ref id_w "w_tile") TileBinMul None]
        | None =>
            [TsElemUnaryExact (tile_var_ref id_y "y_tile") (tile_var_ref id_nm "normed")
               TileUnaryCopy false None]
        end in
      let store_y :=
        if out_is_bf then
          [TsElemUnaryExact (tile_var_ref id_yb "y_bf16") (tile_var_ref id_y "y_tile")
             (TileUnaryCast TileBF16) false None;
           TsHbmStore (hbm_idx2 ob ov (TixVar "mi") (TixConst 0%Z))
             (tile_var_ref id_yb "y_bf16") tm n_nat]
        else
          [TsHbmStore (hbm_idx2 ob ov (TixVar "mi") (TixConst 0%Z))
             (tile_var_ref id_y "y_tile") tm n_nat] in
      let body := load_w ++ [
        TsFor "mi" (TixConst 0%Z) (TixConst m_pad) (TixConst tm_z) TlkParallel (
          load_x ++ add_res ++ [
          TsElemBinary (tile_var_ref id_sq "x_sq")
            (tile_var_ref id_x "x_tile") (tile_var_ref id_x "x_tile") TileBinMul None;
          TsRowReduce (tile_var_ref id_rs "row_sum") (tile_var_ref id_sq "x_sq")
            TileRedAdd 1%nat tm n_nat;
          TsElemScalar (tile_var_ref id_rm "row_mean") (tile_var_ref id_rs "row_sum")
            TileBinMul inv_d_sc None false None;
          TsElemScalar (tile_var_ref id_rv "row_var") (tile_var_ref id_rm "row_mean")
            TileBinAdd eps_sc None false None;
          TsElemLut (tile_var_ref id_ir "inv_rms") (tile_var_ref id_rv "row_var")
            TileLutRsqrt None (Some (dom_lo, TscSci 1%Z 6%Z)) false None;
          TsElemBinary (tile_var_ref id_nm "normed")
            (tile_var_ref id_x "x_tile") (tile_var_ref id_ir "inv_rms") TileBinMul None
        ] ++ apply_w ++ store_y)
      ] in
      let hbm_decls :=
        [mk_hbm_decl_static ib iv [m_nat; n_nat] in_dt false false] ++
        (match rb_opt with Some rb => [mk_hbm_decl_static rb (buf_var rb) [m_nat; n_nat] in_dt false false] | None => [] end) ++
        (match wb_opt with Some wb => [mk_hbm_decl_static wb (buf_var wb) [1%nat; n_nat] in_dt false false] | None => [] end) ++
        [mk_hbm_decl_static ob ov [m_nat; n_nat] out_dt true false] in
      let all_ids := nat_dedup
        ([ib] ++ (match rb_opt with Some b => [b] | None => [] end) ++
         (match wb_opt with Some w => [w] | None => [] end) ++ [ob]) in
      Some (mk_tile_program sym (ttc_arch caps) hbm_decls (map thd_name hbm_decls) []
              all_ids [ob] [] 1%Z false (tpb_finish tb11 [] body))
  | _, _, _, _ => None
  end.

Definition lower_tpu_online_softmax
    (caps : tile_target_caps) (sym : string)
    (st : bound_pipeline_stage) (r : bound_row_reduce)
    : option tile_program :=
  if negb (row_reduce_dims_posb r) then None
  else
  match stage_buf st (brr_input_buf r), stage_buf st (brr_out_buf r) with
  | Some ib, Some ob =>
      let m := brr_m r in let n := brr_n r in
      let m_nat := Z.to_nat m in let n_nat := Z.to_nat n in
      let tile := ttc_tile_p caps in
      let tm := Nat.min tile m_nat in
      let tn := Nat.min tile n_nat in
      let tm_z := Z.of_nat tm in let tn_z := Z.of_nat tn in
      let m_pad := pad_up_z m tm_z in
      let full_n := ((n / tn_z) * tn_z)%Z in
      let rem_n := Z.to_nat (n - full_n)%Z in
      let scale_opt :=
        match brr_scale_bits r with
        | Some bits => fp32_bits_to_tpu_scalar bits
        | None => None
        end in
      let in_dt := floating_to_tile_dtype caps (brr_input_dtype r) in
      let out_dt := floating_to_tile_dtype caps (brr_out_dtype r) in
      let in_is_bf := tile_dtype_is_bf16b in_dt in
      let out_is_bf := tile_dtype_is_bf16b out_dt in
      let tb0 := tpb_init in
      let '(id_xr,  tb0a) :=
        if in_is_bf then tpb_alloc_2d tb0 "x_raw" tm tn TileBF16 false
        else (0%nat, tb0) in
      let '(id_x,   tb1)  := tpb_alloc_2d tb0a "x_tile" tm tn TileF32 false in
      let '(id_mr,  tb2)  := tpb_alloc_2d tb1 "m_run" tm 1%nat TileF32 false in
      let '(id_mt,  tb3)  := tpb_alloc_2d tb2 "m_tile" tm 1%nat TileF32 false in
      let '(id_mn,  tb4)  := tpb_alloc_2d tb3 "m_new" tm 1%nat TileF32 false in
      let '(id_md,  tb5)  := tpb_alloc_2d tb4 "m_diff" tm 1%nat TileF32 false in
      let '(id_al,  tb6)  := tpb_alloc_2d tb5 "alpha" tm 1%nat TileF32 false in
      let '(id_lr,  tb7)  := tpb_alloc_2d tb6 "l_run" tm 1%nat TileF32 false in
      let '(id_ls,  tb8)  := tpb_alloc_2d tb7 "l_scaled" tm 1%nat TileF32 false in
      let '(id_lt,  tb9)  := tpb_alloc_2d tb8 "l_tile" tm 1%nat TileF32 false in
      let '(id_il,  tb10) := tpb_alloc_2d tb9 "inv_l" tm 1%nat TileF32 false in
      let '(id_sh,  tb11) := tpb_alloc_2d tb10 "shifted" tm tn TileF32 false in
      let '(id_ex,  tb12) := tpb_alloc_2d tb11 "exp_tile" tm tn TileF32 false in
      let '(id_out, tb13) := tpb_alloc_2d tb12 "out_tile" tm tn TileF32 false in
      let '(id_obf, tb14) :=
        if out_is_bf then tpb_alloc_2d tb13 "out_bf16" tm tn TileBF16 false
        else (0%nat, tb13) in
      let iv := buf_var ib in let ov := buf_var ob in
      let load_x col_idx ac :=
        if in_is_bf then
          [TsHbmLoad (tile_var_ref id_xr "x_raw") (hbm_idx2 ib iv (TixVar "mi") col_idx) tm ac true;
           TsElemUnaryExact (tile_var_ref id_x "x_tile") (tile_var_ref id_xr "x_raw")
             (TileUnaryCast TileF32) false (Some (tm, ac))]
        else
          [TsHbmLoad (tile_var_ref id_x "x_tile") (hbm_idx2 ib iv (TixVar "mi") col_idx) tm ac true] in
      let store_out col_idx ac :=
        if out_is_bf then
          [TsElemUnaryExact (tile_var_ref id_obf "out_bf16") (tile_var_ref id_out "out_tile")
             (TileUnaryCast TileBF16) false (Some (tm, ac));
           TsHbmStore (hbm_idx2 ob ov (TixVar "mi") col_idx) (tile_var_ref id_obf "out_bf16") tm ac]
        else
          [TsHbmStore (hbm_idx2 ob ov (TixVar "mi") col_idx) (tile_var_ref id_out "out_tile") tm ac] in
      let maybe_sc ac :=
        match scale_opt with
        | Some sc => [TsElemScalar (tile_var_ref id_x "x_tile") (tile_var_ref id_x "x_tile")
                        TileBinMul sc None false (Some (tm, ac))]
        | None => []
        end in
      let pass1 (col_idx : tix_expr) (ac : nat) :=
        load_x col_idx ac ++
        maybe_sc ac ++ [
          TsRowReduce (tile_var_ref id_mt "m_tile") (tile_var_ref id_x "x_tile") TileRedMax 1%nat tm ac;
          TsElemBinary (tile_var_ref id_mn "m_new")
            (tile_var_ref id_mr "m_run") (tile_var_ref id_mt "m_tile") TileBinMax None;
          TsElemBinary (tile_var_ref id_md "m_diff")
            (tile_var_ref id_mr "m_run") (tile_var_ref id_mn "m_new") TileBinSub None;
          TsElemLut (tile_var_ref id_al "alpha") (tile_var_ref id_md "m_diff")
            TileLutExp None None false None;
          TsElemBinary (tile_var_ref id_ls "l_scaled")
            (tile_var_ref id_lr "l_run") (tile_var_ref id_al "alpha") TileBinMul None;
          TsElemBinary (tile_var_ref id_sh "shifted")
            (tile_var_ref id_x "x_tile") (tile_var_ref id_mn "m_new") TileBinSub (Some (tm, ac));
          TsElemLut (tile_var_ref id_ex "exp_tile") (tile_var_ref id_sh "shifted")
            TileLutExp None None false (Some (tm, ac));
          TsRowReduce (tile_var_ref id_lt "l_tile") (tile_var_ref id_ex "exp_tile") TileRedAdd 1%nat tm ac;
          TsElemBinary (tile_var_ref id_lr "l_run")
            (tile_var_ref id_ls "l_scaled") (tile_var_ref id_lt "l_tile") TileBinAdd None;
          TsElemUnaryExact (tile_var_ref id_mr "m_run") (tile_var_ref id_mn "m_new")
            TileUnaryCopy false None
        ] in
      let pass2 (col_idx : tix_expr) (ac : nat) :=
        load_x col_idx ac ++
        maybe_sc ac ++ [
          TsElemBinary (tile_var_ref id_sh "shifted")
            (tile_var_ref id_x "x_tile") (tile_var_ref id_mr "m_run") TileBinSub (Some (tm, ac));
          TsElemLut (tile_var_ref id_ex "exp_tile") (tile_var_ref id_sh "shifted")
            TileLutExp None None false (Some (tm, ac));
          TsElemBinary (tile_var_ref id_out "out_tile")
            (tile_var_ref id_ex "exp_tile") (tile_var_ref id_il "inv_l") TileBinMul (Some (tm, ac))
        ] ++ store_out col_idx ac in
      let p1_full :=
        if (0 <? full_n)%Z then
          [TsFor "ni" (TixConst 0%Z) (TixConst full_n) (TixConst tn_z) TlkSequential
             (pass1 (TixVar "ni") tn)]
        else [] in
      let p1_rem := if Nat.ltb 0%nat rem_n then pass1 (TixConst full_n) rem_n else [] in
      let p2_full :=
        if (0 <? full_n)%Z then
          [TsFor "ni" (TixConst 0%Z) (TixConst full_n) (TixConst tn_z) TlkParallel
             (pass2 (TixVar "ni") tn)]
        else [] in
      let p2_rem := if Nat.ltb 0%nat rem_n then pass2 (TixConst full_n) rem_n else [] in
      let body := [
        TsFor "mi" (TixConst 0%Z) (TixConst m_pad) (TixConst tm_z) TlkParallel ([
          TsFillScalar (tile_var_ref id_mr "m_run") (TscSci (-1)%Z 30%Z) None;
          TsZeroTile id_lr "l_run"
        ] ++ p1_full ++ p1_rem ++ [
          TsElemLut (tile_var_ref id_il "inv_l") (tile_var_ref id_lr "l_run")
            TileLutRecip None (Some (TscSci 1%Z (-6)%Z, TscSci 1%Z 6%Z)) false None
        ] ++ p2_full ++ p2_rem)
      ] in
      let hbm_decls := [
        mk_hbm_decl_static ib iv [m_nat; n_nat] in_dt false false;
        mk_hbm_decl_static ob ov [m_nat; n_nat] out_dt true false
      ] in
      Some (mk_tile_program sym (ttc_arch caps) hbm_decls (map thd_name hbm_decls) []
              (nat_dedup [ib; ob]) [ob] [] 1%Z false (tpb_finish tb14 [] body))
  | _, _ => None
  end.

(** *** 7.3 TPU Generic Elementwise DAG Lowerer *)

Definition lower_tpu_elementwise
    (caps : tile_target_caps) (sym : string)
    (st : bound_pipeline_stage) (e : bound_elementwise_dag)
    : option tile_program :=
  if negb (ew_dims_posb e) || bed_split_half e then None
  else
  let m := bed_m e in let n := bed_n e in
  let m_nat := Z.to_nat m in let n_nat := Z.to_nat n in
  let tile := ttc_tile_p caps in
  let tm := Nat.min tile m_nat in
  let tn := Nat.min tile n_nat in
  let tm_z := Z.of_nat tm in let tn_z := Z.of_nat tn in
  let m_pad := pad_up_z m tm_z in
  let n_pad := pad_up_z n tn_z in
  let clf := classify_load_index (bed_is_2d e) false n in
  let all_stores := bed_stores e in
  let all_exprs := map (fun s => bsd_expr (bes_expr s)) all_stores in
  let load_keys := dedup_load_keys (flat_map (collect_expr_loads_raw clf) all_exprs) in
  let n_temps := fold_left Nat.max (map expr_temp_need all_exprs) 2%nat in
  let any_bf16 :=
    existsb (fun s => tile_dtype_is_bf16b (floating_to_tile_dtype caps (bes_out_dtype s)))
            all_stores in
  match map_option (fun s => stage_buf st (bes_out_buf s)) all_stores,
        map_option (fun lk => stage_buf st (dlk_buf lk)) load_keys with
  | Some raw_out_ids, Some raw_in_ids =>
      let out_ids := nat_dedup raw_out_ids in
      let in_ids := nat_dedup raw_in_ids in
      let tb0 := tpb_init in
      let '(lbs,    tb1) := tpu_alloc_dag_loads caps tb0 0%nat tm tn load_keys in
      let '(tmps,   tb2) := tpb_alloc_temps_aux tb1 0%nat n_temps tm tn false in
      let '(id_obf, tb3) :=
        if any_bf16 then tpb_alloc_2d tb2 "out_bf16" tm tn TileBF16 false
        else (0%nat, tb2) in
      let denv :=
        mk_tpu_dag_env clf
          (map (fun ml => (tpulb_key ml, (tpulb_tid ml, tpulb_var ml))) lbs)
          [] tmps None in
      let emit_ld (ml : tpu_loaded_buf) : option tile_stmt :=
        match stage_buf st (dlk_buf (tpulb_key ml)) with
        | None => None
        | Some hid =>
            let hv := buf_var hid in
            match dlk_kind (tpulb_key ml) with
            | DlkRowBcast =>
                Some (TsHbmLoad (tile_var_ref (tpulb_tid ml) (tpulb_var ml))
                        (hbm_idx2 hid hv (TixConst 0%Z) (TixVar "ni")) 1%nat tn true)
            | _ =>
                Some (TsHbmLoad (tile_var_ref (tpulb_tid ml) (tpulb_var ml))
                        (hbm_idx2 hid hv (TixVar "mi") (TixVar "ni")) tm tn true)
            end
        end in
      let compile_st (bs : bound_ew_store) : option (list tile_stmt) :=
        match stage_buf st (bes_out_buf bs),
              compile_expr_tpu denv 0%nat (bsd_expr (bes_expr bs)),
              tmps with
        | Some bid, Some ev, (t0_id, t0_v) :: _ =>
            let ov := buf_var bid in
            let odt := floating_to_tile_dtype caps (bes_out_dtype bs) in
            let store_s :=
              if tile_dtype_is_bf16b odt then
                [TsElemUnaryExact (tile_var_ref id_obf "out_bf16") (tile_var_ref t0_id t0_v)
                   (TileUnaryCast TileBF16) false None;
                 TsHbmStore (hbm_idx2 bid ov (TixVar "mi") (TixVar "ni"))
                   (tile_var_ref id_obf "out_bf16") tm tn]
              else
                [TsHbmStore (hbm_idx2 bid ov (TixVar "mi") (TixVar "ni"))
                   (tile_var_ref t0_id t0_v) tm tn] in
            Some (ev ++ store_s)
        | _, _, _ => None
        end in
      let in_decls_opt :=
        map_option (fun ml =>
          match stage_buf st (dlk_buf (tpulb_key ml)) with
          | Some hid =>
              let sh := match dlk_kind (tpulb_key ml) with
                        | DlkRowBcast => [1%nat; n_nat]
                        | _ => [m_nat; n_nat] end in
              Some (mk_hbm_decl_static hid (buf_var hid) sh (tpulb_dt ml) false false)
          | None => None
          end) lbs in
      let out_decls_opt :=
        map_option (fun bs =>
          match stage_buf st (bes_out_buf bs) with
          | Some bid =>
              Some (mk_hbm_decl_static bid (buf_var bid) [m_nat; n_nat]
                      (floating_to_tile_dtype caps (bes_out_dtype bs)) true false)
          | None => None
          end) all_stores in
      match map_option emit_ld lbs, map_option compile_st all_stores, in_decls_opt, out_decls_opt with
      | Some ld_stmts, Some st_lists, Some in_decls, Some out_decls =>
          let hbm_decls := in_decls ++ out_decls in
          let body := [
            TsFor "mi" (TixConst 0%Z) (TixConst m_pad) (TixConst tm_z) TlkParallel [
              TsFor "ni" (TixConst 0%Z) (TixConst n_pad) (TixConst tn_z) TlkParallel
                (ld_stmts ++ List.concat st_lists)
            ]
          ] in
          Some (mk_tile_program sym (ttc_arch caps) hbm_decls (map thd_name hbm_decls) []
                  (nat_dedup (in_ids ++ out_ids)) out_ids [] 1%Z false
                  (tpb_finish tb3 [] body))
      | _, _, _, _ => None
      end
  | _, _ => None
  end.

(** *** 7.4 TPU Fused Online SDPA ([FspOnlineAttention]) *)

Definition lower_tpu_fused_online_attention
    (caps : tile_target_caps) (sym : string)
    (st_qk : bound_pipeline_stage) (cqk : bound_contraction)
    (st_sm : bound_pipeline_stage) (rsm : bound_row_reduce)
    (st_pv : bound_pipeline_stage) (cpv : bound_contraction)
    (live_after : list nat)
    : option (tile_program * list nat) :=
  match brr_kind rsm, bc_mask cqk with
  | RowSoftmax, CMaskNone =>
      match stage_buf st_qk (bc_lhs_buf cqk), stage_buf st_qk (bc_rhs_buf cqk), stage_buf st_qk (bc_out_buf cqk),
            stage_buf st_sm (brr_input_buf rsm), stage_buf st_sm (brr_out_buf rsm),
            stage_buf st_pv (bc_lhs_buf cpv), stage_buf st_pv (bc_rhs_buf cpv), stage_buf st_pv (bc_out_buf cpv) with
      | Some qb, Some kb, Some s_buf, Some sm_in, Some p_buf, Some pv_lhs, Some vb, Some ob =>
          let tile := ttc_tile_p caps in
          let q_len := bc_m cqk in let kv_len := bc_n cqk in let d_head := bc_k cqk in
          let q_nat := Z.to_nat q_len in let kv_nat := Z.to_nat kv_len in let hd_nat := Z.to_nat d_head in
          let inter := nat_dedup [s_buf; p_buf] in
          if contraction_dims_posb cqk && contraction_dims_posb cpv &&
             Nat.eqb s_buf sm_in && Nat.eqb p_buf pv_lhs &&
             (bc_batch cqk =? 1)%Z && (bc_n_q_heads cqk =? 1)%Z &&
             (bc_batch cpv =? 1)%Z && (bc_n_q_heads cpv =? 1)%Z &&
             (d_head <=? Z.of_nat tile)%Z &&
             (brr_m rsm =? q_len)%Z && (brr_n rsm =? kv_len)%Z &&
             (bc_m cpv =? q_len)%Z && (bc_k cpv =? kv_len)%Z && (bc_n cpv =? d_head)%Z &&
             negb (bc_lhs_transposed cqk) && negb (bc_lhs_transposed cpv) && negb (bc_rhs_transposed cpv) &&
             dead_intermediates_okb inter live_after then
            let rhs_t := bc_rhs_transposed cqk in
            let tq := Nat.min tile q_nat in
            let tkv := Nat.min tile kv_nat in
            let tq_z := Z.of_nat tq in let tkv_z := Z.of_nat tkv in
            let q_pad := pad_up_z q_len tq_z in
            let full_kv := ((kv_len / tkv_z) * tkv_z)%Z in
            let rem_kv := Z.to_nat (kv_len - full_kv)%Z in
            let scale_opt :=
              match extract_epilogue_scale (bc_dot_id cqk) (bsd_expr (bc_epilogue cqk)) with
              | Some bits => fp32_bits_to_tpu_scalar bits
              | None =>
                  match brr_scale_bits rsm with
                  | Some bits => fp32_bits_to_tpu_scalar bits
                  | None => None
                  end
              end in
            let q_dt := floating_to_tile_dtype caps (bc_lhs_dtype cqk) in
            let k_dt := floating_to_tile_dtype caps (bc_rhs_dtype cqk) in
            let v_dt := floating_to_tile_dtype caps (bc_rhs_dtype cpv) in
            let o_dt := floating_to_tile_dtype caps (bc_out_dtype cpv) in
            let q_need_raw := negb (tile_dtype_is_bf16b q_dt) in
            let k_need_raw := negb (tile_dtype_is_bf16b k_dt) in
            let v_need_raw := negb (tile_dtype_is_bf16b v_dt) in
            let o_need_bf := tile_dtype_is_bf16b o_dt in
            let tb0 := tpb_init in
            let '(id_qr,  tb0a) :=
              if q_need_raw then tpb_alloc_2d tb0 "q_raw" tq hd_nat q_dt false
              else (0%nat, tb0) in
            let '(id_q,   tb1)  := tpb_alloc_2d tb0a "q_tile" tq hd_nat TileBF16 false in
            let '(id_kr,  tb1a) :=
              if k_need_raw then
                tpb_alloc_2d tb1 "k_raw" (if rhs_t then tkv else hd_nat)
                  (if rhs_t then hd_nat else tkv) k_dt false
              else (0%nat, tb1) in
            let '(id_k,   tb2)  :=
              if rhs_t then tpb_alloc_2d tb1a "k_tile" tkv hd_nat TileBF16 false
              else (0%nat, tb1a) in
            let '(id_kt,  tb3)  := tpb_alloc_2d tb2 "kt_tile" hd_nat tkv TileBF16 false in
            let '(id_vr,  tb3a) :=
              if v_need_raw then tpb_alloc_2d tb3 "v_raw" tkv hd_nat v_dt false
              else (0%nat, tb3) in
            let '(id_v,   tb4)  := tpb_alloc_2d tb3a "v_tile" tkv hd_nat TileBF16 false in
            let '(id_s,   tb5)  := tpb_alloc_2d tb4 "s_tile" tq tkv TileF32 false in
            let '(id_pf,  tb6)  := tpb_alloc_2d tb5 "p_f32" tq tkv TileF32 false in
            let '(id_pb,  tb7)  := tpb_alloc_2d tb6 "p_bf16" tq tkv TileBF16 false in
            let '(id_oa,  tb8)  := tpb_alloc_2d tb7 "o_acc" tq hd_nat TileF32 false in
            let '(id_oo,  tb9)  := tpb_alloc_2d tb8 "o_out" tq hd_nat TileF32 false in
            let '(id_obf, tb9a) :=
              if o_need_bf then tpb_alloc_2d tb9 "o_bf16" tq hd_nat TileBF16 false
              else (0%nat, tb9) in
            let '(id_mr,  tb10) := tpb_alloc_2d tb9a "m_run" tq 1%nat TileF32 false in
            let '(id_mt,  tb11) := tpb_alloc_2d tb10 "m_tile" tq 1%nat TileF32 false in
            let '(id_mn,  tb12) := tpb_alloc_2d tb11 "m_new" tq 1%nat TileF32 false in
            let '(id_md,  tb13) := tpb_alloc_2d tb12 "m_diff" tq 1%nat TileF32 false in
            let '(id_al,  tb14) := tpb_alloc_2d tb13 "alpha" tq 1%nat TileF32 false in
            let '(id_lr,  tb15) := tpb_alloc_2d tb14 "l_run" tq 1%nat TileF32 false in
            let '(id_ls,  tb16) := tpb_alloc_2d tb15 "l_scaled" tq 1%nat TileF32 false in
            let '(id_lt,  tb17) := tpb_alloc_2d tb16 "l_tile" tq 1%nat TileF32 false in
            let '(id_il,  tb18) := tpb_alloc_2d tb17 "inv_l" tq 1%nat TileF32 false in
            let qv := buf_var qb in let kv := buf_var kb in let vv := buf_var vb in let ov := buf_var ob in
            let load_q :=
              if q_need_raw then
                [TsHbmLoad (tile_var_ref id_qr "q_raw")
                   (hbm_idx2 qb qv (TixVar "qi") (TixConst 0%Z)) tq hd_nat true;
                 TsElemUnaryExact (tile_var_ref id_q "q_tile") (tile_var_ref id_qr "q_raw")
                   (TileUnaryCast TileBF16) false None]
              else
                [TsHbmLoad (tile_var_ref id_q "q_tile")
                   (hbm_idx2 qb qv (TixVar "qi") (TixConst 0%Z)) tq hd_nat true] in
            let store_o :=
              if o_need_bf then
                [TsElemUnaryExact (tile_var_ref id_obf "o_bf16") (tile_var_ref id_oo "o_out")
                   (TileUnaryCast TileBF16) false None;
                 TsHbmStore (hbm_idx2 ob ov (TixVar "qi") (TixConst 0%Z))
                   (tile_var_ref id_obf "o_bf16") tq hd_nat]
              else
                [TsHbmStore (hbm_idx2 ob ov (TixVar "qi") (TixConst 0%Z))
                   (tile_var_ref id_oo "o_out") tq hd_nat] in
            let kv_block (kv_idx : tix_expr) (akv : nat) :=
              let load_k :=
                if rhs_t then
                  (if k_need_raw then
                     [TsHbmLoad (tile_var_ref id_kr "k_raw") (hbm_idx2 kb kv kv_idx (TixConst 0%Z)) akv hd_nat true;
                      TsElemUnaryExact (tile_var_ref id_k "k_tile") (tile_var_ref id_kr "k_raw")
                        (TileUnaryCast TileBF16) false (Some (akv, hd_nat))]
                   else
                     [TsHbmLoad (tile_var_ref id_k "k_tile") (hbm_idx2 kb kv kv_idx (TixConst 0%Z)) akv hd_nat true]) ++
                  [TsTranspose 0%Z "" (tile_var_ref id_kt "kt_tile") (tile_var_ref id_k "k_tile")
                     akv hd_nat TileBF16 false]
                else
                  if k_need_raw then
                    [TsHbmLoad (tile_var_ref id_kr "k_raw") (hbm_idx2 kb kv (TixConst 0%Z) kv_idx) hd_nat akv true;
                     TsElemUnaryExact (tile_var_ref id_kt "kt_tile") (tile_var_ref id_kr "k_raw")
                       (TileUnaryCast TileBF16) false (Some (hd_nat, akv))]
                  else
                    [TsHbmLoad (tile_var_ref id_kt "kt_tile") (hbm_idx2 kb kv (TixConst 0%Z) kv_idx) hd_nat akv true] in
              let load_v :=
                if v_need_raw then
                  [TsHbmLoad (tile_var_ref id_vr "v_raw") (hbm_idx2 vb vv kv_idx (TixConst 0%Z)) akv hd_nat true;
                   TsElemUnaryExact (tile_var_ref id_v "v_tile") (tile_var_ref id_vr "v_raw")
                     (TileUnaryCast TileBF16) false (Some (akv, hd_nat))]
                else
                  [TsHbmLoad (tile_var_ref id_v "v_tile") (hbm_idx2 vb vv kv_idx (TixConst 0%Z)) akv hd_nat true] in
              load_k ++ load_v ++ [
                TsContraction 0%Z (tile_var_ref id_s "s_tile")
                  (tile_var_ref id_q "q_tile") (tile_var_ref id_kt "kt_tile")
                  tq hd_nat akv TileBF16 TamOverwrite false
              ] ++
              (match scale_opt with
               | Some sc => [TsElemScalar (tile_var_ref id_s "s_tile") (tile_var_ref id_s "s_tile")
                               TileBinMul sc None false (Some (tq, akv))]
               | None => []
               end) ++ [
                TsRowReduce (tile_var_ref id_mt "m_tile") (tile_var_ref id_s "s_tile") TileRedMax 1%nat tq akv;
                TsElemBinary (tile_var_ref id_mn "m_new")
                  (tile_var_ref id_mr "m_run") (tile_var_ref id_mt "m_tile") TileBinMax None;
                TsElemBinary (tile_var_ref id_md "m_diff")
                  (tile_var_ref id_mr "m_run") (tile_var_ref id_mn "m_new") TileBinSub None;
                TsElemLut (tile_var_ref id_al "alpha") (tile_var_ref id_md "m_diff")
                  TileLutExp None None false None;
                TsElemBinary (tile_var_ref id_ls "l_scaled")
                  (tile_var_ref id_lr "l_run") (tile_var_ref id_al "alpha") TileBinMul None;
                TsElemBinary (tile_var_ref id_oa "o_acc")
                  (tile_var_ref id_oa "o_acc") (tile_var_ref id_al "alpha") TileBinMul None;
                TsElemBinary (tile_var_ref id_pf "p_f32")
                  (tile_var_ref id_s "s_tile") (tile_var_ref id_mn "m_new") TileBinSub (Some (tq, akv));
                TsElemLut (tile_var_ref id_pf "p_f32") (tile_var_ref id_pf "p_f32")
                  TileLutExp None None false (Some (tq, akv));
                TsRowReduce (tile_var_ref id_lt "l_tile") (tile_var_ref id_pf "p_f32") TileRedAdd 1%nat tq akv;
                TsElemBinary (tile_var_ref id_lr "l_run")
                  (tile_var_ref id_ls "l_scaled") (tile_var_ref id_lt "l_tile") TileBinAdd None;
                TsElemUnaryExact (tile_var_ref id_mr "m_run") (tile_var_ref id_mn "m_new")
                  TileUnaryCopy false None;
                TsZeroTile id_pb "p_bf16";
                TsElemUnaryExact (tile_var_ref id_pb "p_bf16") (tile_var_ref id_pf "p_f32")
                  (TileUnaryCast TileBF16) false (Some (tq, akv));
                TsContraction 0%Z (tile_var_ref id_oa "o_acc")
                  (tile_var_ref id_pb "p_bf16") (tile_var_ref id_v "v_tile")
                  tq akv hd_nat TileBF16 TamAccum false
              ] in
            let kv_full :=
              if (0 <? full_kv)%Z then
                [TsFor "kvi" (TixConst 0%Z) (TixConst full_kv) (TixConst tkv_z) TlkSequential
                   (kv_block (TixVar "kvi") tkv)]
              else [] in
            let kv_rem := if Nat.ltb 0%nat rem_kv then kv_block (TixConst full_kv) rem_kv else [] in
            let body := [
              TsFor "qi" (TixConst 0%Z) (TixConst q_pad) (TixConst tq_z) TlkParallel (
                load_q ++ [
                TsZeroTile id_oa "o_acc";
                TsFillScalar (tile_var_ref id_mr "m_run") (TscSci (-1)%Z 30%Z) None;
                TsZeroTile id_lr "l_run"
              ] ++ kv_full ++ kv_rem ++ [
                TsElemLut (tile_var_ref id_il "inv_l") (tile_var_ref id_lr "l_run")
                  TileLutRecip None (Some (TscSci 1%Z (-6)%Z, TscSci 1%Z 6%Z)) false None;
                TsElemBinary (tile_var_ref id_oo "o_out")
                  (tile_var_ref id_oa "o_acc") (tile_var_ref id_il "inv_l") TileBinMul None
              ] ++ store_o)
            ] in
            let k_shape := if rhs_t then [kv_nat; hd_nat] else [hd_nat; kv_nat] in
            let hbm_decls := [
              mk_hbm_decl_static qb qv [q_nat; hd_nat] q_dt false false;
              mk_hbm_decl_static kb kv k_shape k_dt false false;
              mk_hbm_decl_static vb vv [kv_nat; hd_nat] v_dt false false;
              mk_hbm_decl_static ob ov [q_nat; hd_nat] o_dt true false
            ] in
            Some (mk_tile_program sym (ttc_arch caps) hbm_decls (map thd_name hbm_decls) []
                    (nat_dedup [qb; kb; vb; ob]) [ob] inter 1%Z false
                    (tpb_finish tb18 [] body),
                  inter)
          else None
      | _, _, _, _, _, _, _, _ => None
      end
  | _, _ => None
  end.

(** ** 8. Unified Slice Matcher, Entrypoints & Closed Soundness Theorems *)

Definition lower_single_stage
    (caps : tile_target_caps) (sched : tile_schedule_spec)
    (sym : string) (st : bound_pipeline_stage)
    : option tile_program :=
  if ttc_uses_static_tail_peel caps then
    match bps_bound st with
    | BoundContraction c => lower_tpu_contraction caps sym st c
    | BoundRowReduce r =>
        match brr_kind r with
        | RowSoftmax => lower_tpu_online_softmax caps sym st r
        | RowNormSumSq | RowNormSum => lower_tpu_rmsnorm caps sym st r
        end
    | BoundElementwiseDag e => lower_tpu_elementwise caps sym st e
    | BoundAffineScan _ => None
    end
  else
    match bps_bound st with
    | BoundContraction c => lower_trn_contraction caps sched sym st c
    | BoundRowReduce r => lower_trn_row_reduce caps sched sym st r
    | BoundElementwiseDag e => lower_trn_elementwise caps sched sym st e
    | BoundAffineScan sc => lower_trn_affine_scan caps sched sym st sc
    end.

Definition match_and_lower_tile_slice
    (caps : tile_target_caps) (sched : tile_schedule_spec)
    (sym : string) (stages : list bound_pipeline_stage) (live_after : list nat)
    : option (fused_slice_plan * tile_program * list nat) :=
  match stages with
  | [] => None
  | [st] =>
      option_map (fun tp => (FspSingle st, tp, []))
        (lower_single_stage caps sched sym st)
  | [st0; st1] =>
      if ttc_uses_static_tail_peel caps then None
      else
        match bps_bound st0, bps_bound st1 with
        | BoundRowReduce r, BoundContraction c =>
            option_map (fun '(tp, disc) => (FspPreNormContraction None st0 st1, tp, disc))
              (lower_trn_fused_prenorm_contraction caps sched sym None st0 r st1 c live_after)
        | BoundContraction c, BoundRowReduce r =>
            match brr_kind r with
            | RowSoftmax =>
                option_map (fun '(tp, disc) => (FspPostContractionRowReduce st0 None st1, tp, disc))
                  (lower_trn_fused_bmm_softmax caps sched sym st0 c st1 r live_after)
            | RowNormSumSq | RowNormSum =>
                option_map (fun '(tp, disc) => (FspPostContractionRowReduce st0 None st1, tp, disc))
                  (lower_trn_fused_post_contraction_norm caps sched sym st0 c None st1 r live_after)
            end
        | _, _ => None
        end
  | [st0; st1; st2] =>
      if ttc_uses_static_tail_peel caps then
        match bps_bound st0, bps_bound st1, bps_bound st2 with
        | BoundContraction cqk, BoundRowReduce rsm, BoundContraction cpv =>
            option_map (fun '(tp, disc) => (FspOnlineAttention st0 st1 st2, tp, disc))
              (lower_tpu_fused_online_attention caps sym st0 cqk st1 rsm st2 cpv live_after)
        | _, _, _ => None
        end
      else
        match bps_bound st0, bps_bound st1, bps_bound st2 with
        | BoundElementwiseDag _, BoundRowReduce r, BoundContraction c =>
            match match_elem_add_stage_fmts st0 with
            | Some (a0, f0, a1, f1, ao, _) =>
                option_map (fun '(tp, disc) => (FspPreNormContraction (Some st0) st1 st2, tp, disc))
                  (lower_trn_fused_prenorm_contraction caps sched sym (Some (a0, f0, a1, f1, ao)) st1 r st2 c live_after)
            | None => None
            end
        | BoundContraction c, BoundElementwiseDag _, BoundRowReduce r =>
            match match_elem_add_stage_fmts st1 with
            | Some (a0, f0, a1, f1, ao, _) =>
                option_map (fun '(tp, disc) => (FspPostContractionRowReduce st0 (Some st1) st2, tp, disc))
                  (lower_trn_fused_post_contraction_norm caps sched sym st0 c (Some (a0, f0, a1, f1, ao)) st2 r live_after)
            | None => None
            end
        | BoundContraction cg, BoundContraction cu, BoundElementwiseDag _ =>
            option_map (fun '(tp, disc) => (FspSiblingGatedContraction st0 st1 st2 None, tp, disc))
              (lower_trn_fused_sibling_gated caps sched sym st0 cg st1 cu st2 None live_after)
        | BoundContraction cw, BoundContraction ca, BoundContraction cb =>
            option_map (fun '(tp, disc) => (FspSharedAccumSum st0 st1 st2, tp, disc))
              (lower_trn_fused_shared_accum_sum caps sched sym st0 cw st1 ca st2 cb None live_after)
        | BoundContraction cqk, BoundRowReduce rsm, BoundContraction cpv =>
            option_map (fun '(tp, disc) => (FspOnlineAttention st0 st1 st2, tp, disc))
              (lower_trn_fused_online_attention caps sched sym st0 cqk st1 rsm st2 cpv live_after)
        | _, _, _ => None
        end
  | [st0; st1; st2; st3] =>
      if ttc_uses_static_tail_peel caps then None
      else
        match bps_bound st0, bps_bound st1, bps_bound st2, bps_bound st3 with
        | BoundContraction cg, BoundContraction cu, BoundElementwiseDag _, BoundContraction cd =>
            option_map (fun '(tp, disc) => (FspSiblingGatedContraction st0 st1 st2 (Some st3), tp, disc))
              (lower_trn_fused_sibling_gated caps sched sym st0 cg st1 cu st2 (Some (st3, cd)) live_after)
        | BoundContraction cw, BoundContraction ca, BoundContraction cb, BoundElementwiseDag _ =>
            option_map (fun '(tp, disc) => (FspSharedAccumSum st0 st1 st2, tp, disc))
              (lower_trn_fused_shared_accum_sum caps sched sym st0 cw st1 ca st2 cb (Some st3) live_after)
        | _, _, _, _ => None
        end
  | _ => None
  end.

Fixpoint list_nat_eqb (xs ys : list nat) : bool :=
  match xs, ys with
  | [], [] => true
  | x :: xr, y :: yr => Nat.eqb x y && list_nat_eqb xr yr
  | _, _ => false
  end.

Definition finalize_lowered_slice
    (caps : tile_target_caps) (live_after : list nat)
    (plan : fused_slice_plan) (tp : tile_program) (disc : list nat)
    : option (fused_slice_plan * tile_program * list nat) :=
  if dead_intermediates_okb disc live_after &&
     String.eqb (tp_arch tp) (ttc_arch caps) &&
     list_nat_eqb (tp_discarded_bufs tp) disc
  then Some (plan, tp, disc)
  else None.

Definition lower_bound_slice_to_tile_program
    (caps : tile_target_caps) (sched : tile_schedule_spec)
    (sym : string) (stages : list bound_pipeline_stage) (live_after : list nat)
    : option (fused_slice_plan * tile_program * list nat) :=
  if tile_schedule_target_legalb (ttc_arch caps) sched then
    match match_and_lower_tile_slice caps sched sym stages live_after with
    | Some (plan, tp, disc) => finalize_lowered_slice caps live_after plan tp disc
    | None => None
    end
  else None.

Definition lower_bound_slice_for_arch
    (arch : string) (sched : tile_schedule_spec)
    (sym : string) (stages : list bound_pipeline_stage) (live_after : list nat)
    : option (fused_slice_plan * tile_program * list nat) :=
  match tile_target_caps_of_arch arch with
  | Some caps => lower_bound_slice_to_tile_program caps sched sym stages live_after
  | None => None
  end.

(** *** 8.1 Closed Soundness Theorems (Zero Axioms, Zero [Admitted]) *)

Local Lemma nat_inb_false_not_in : forall b xs,
  nat_inb b xs = false -> ~ In b xs.
Proof.
  intros b xs.
  induction xs as [|x rest IH]; cbn; intro H; [tauto|].
  apply Bool.orb_false_iff in H as [Hne Hrest].
  intros [-> | Hin].
  - rewrite Nat.eqb_refl in Hne. discriminate.
  - exact (IH Hrest Hin).
Qed.

Lemma dead_intermediates_okb_sound : forall inter live,
  dead_intermediates_okb inter live = true ->
  forall b, In b inter -> ~ In b live.
Proof.
  intros inter live H b Hin.
  unfold dead_intermediates_okb in H.
  rewrite forallb_forall in H.
  specialize (H b Hin).
  apply Bool.negb_true_iff in H.
  exact (nat_inb_false_not_in b live H).
Qed.

Lemma list_nat_eqb_eq : forall xs ys,
  list_nat_eqb xs ys = true -> xs = ys.
Proof.
  induction xs as [|x xr IH]; destruct ys as [|y yr]; cbn; intro H; try discriminate.
  - reflexivity.
  - apply Bool.andb_true_iff in H as [Hxy Hrec].
    apply Nat.eqb_eq in Hxy.
    specialize (IH yr Hrec).
    congruence.
Qed.

Local Lemma finalize_lowered_slice_sound :
  forall caps live plan tp disc plan' tp' disc',
    finalize_lowered_slice caps live plan tp disc = Some (plan', tp', disc') ->
    plan' = plan /\ tp' = tp /\ disc' = disc /\
    tp_arch tp = ttc_arch caps /\
    tp_discarded_bufs tp = disc /\
    (forall b, In b disc -> ~ In b live).
Proof.
  intros caps live plan tp disc plan' tp' disc' H.
  unfold finalize_lowered_slice in H.
  destruct (dead_intermediates_okb disc live) eqn:Hdead;
  destruct (String.eqb (tp_arch tp) (ttc_arch caps)) eqn:Harch;
  destruct (list_nat_eqb (tp_discarded_bufs tp) disc) eqn:Hdisc;
    cbn [andb] in H; try discriminate.
  injection H as <- <- <-.
  repeat split; try reflexivity.
  - apply String.eqb_eq. exact Harch.
  - apply list_nat_eqb_eq. exact Hdisc.
  - exact (dead_intermediates_okb_sound disc live Hdead).
Qed.

Theorem lower_bound_slice_to_tile_program_discarded_dead :
  forall caps sched sym stages live plan tp disc,
    lower_bound_slice_to_tile_program caps sched sym stages live = Some (plan, tp, disc) ->
    tp_discarded_bufs tp = disc /\ (forall b, In b disc -> ~ In b live).
Proof.
  intros caps sched sym stages live plan tp disc H.
  unfold lower_bound_slice_to_tile_program in H.
  destruct (tile_schedule_target_legalb (ttc_arch caps) sched); [|discriminate].
  destruct (match_and_lower_tile_slice caps sched sym stages live) as [[[p t] d]|]; [|discriminate].
  apply finalize_lowered_slice_sound in H as [-> [-> [-> [_ [Hdisc Hdead]]]]].
  split; assumption.
Qed.

Theorem lower_bound_slice_to_tile_program_arch :
  forall caps sched sym stages live plan tp disc,
    lower_bound_slice_to_tile_program caps sched sym stages live = Some (plan, tp, disc) ->
    tp_arch tp = ttc_arch caps.
Proof.
  intros caps sched sym stages live plan tp disc H.
  unfold lower_bound_slice_to_tile_program in H.
  destruct (tile_schedule_target_legalb (ttc_arch caps) sched); [|discriminate].
  destruct (match_and_lower_tile_slice caps sched sym stages live) as [[[p t] d]|]; [|discriminate].
  apply finalize_lowered_slice_sound in H as [-> [-> [-> [Harch _]]]].
  exact Harch.
Qed.

Theorem lower_bound_slice_for_arch_sound :
  forall arch sched sym stages live plan tp disc,
    lower_bound_slice_for_arch arch sched sym stages live = Some (plan, tp, disc) ->
    tp_arch tp = arch /\
    tp_discarded_bufs tp = disc /\
    (forall b, In b disc -> ~ In b live).
Proof.
  intros arch sched sym stages live plan tp disc H.
  unfold lower_bound_slice_for_arch in H.
  destruct (tile_target_caps_of_arch arch) as [caps|] eqn:Hcaps; [|discriminate].
  pose proof (tile_target_caps_of_arch_sound arch caps Hcaps) as Harch_caps.
  pose proof (lower_bound_slice_to_tile_program_arch _ _ _ _ _ _ _ _ H) as Htp_arch.
  pose proof (lower_bound_slice_to_tile_program_discarded_dead _ _ _ _ _ _ _ _ H) as [Hdisc Hdead].
  split; [congruence | split; assumption].
Qed.

Theorem lower_bound_slice_for_arch_rejects_cuda :
  forall sched sym stages live,
    lower_bound_slice_for_arch "sm_80" sched sym stages live = None /\
    lower_bound_slice_for_arch "sm_90a" sched sym stages live = None.
Proof.
  intros sched sym stages live.
  destruct tile_target_caps_rejects_cuda as [H80 H90].
  unfold lower_bound_slice_for_arch.
  rewrite H80, H90. split; reflexivity.
Qed.
