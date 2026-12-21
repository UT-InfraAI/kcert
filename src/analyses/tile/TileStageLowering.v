(** * Verified Single-Stage [scf.for] Lowering to Target-Neutral 2D Tile IR.

    Layer 1 ([Kcert.Analyses.tile], 0 TCB). Imports ONLY [Stdlib.*],
    [Kcert.Spec.*], and [Kcert.Analyses.*]. Zero axioms, zero [Admitted],
    zero [Reals] (100% [Closed under the global context]).

    Provides:
    1. Recursive scalar-DAG-to-tile-op compiler ([lower_scalar_expr_to_tile_ops])
       lowering arbitrary [bound_scalar_expr] trees into [(tile_p, tile_f)]
       [tile_op] sequences with eager temporary-tile freeing, plus the LUT/VPU
       obligation collector ([collect_tile_lut_obligations]).
    2. Single-stage lowering ([lower_bound_scf_stage]) covering all 4
       [bound_scf_stage] constructors:
       - [BoundContraction] (tiled [ToHbmLoad], automatic Trainium LHS
         [ToTranspose] elided when [bc_lhs_transposed = true], [ToContraction],
         [ToAccumDrain], scalar epilogue DAG, [ToHbmStore])
       - [BoundRowReduce] ([RowNormSumSq], [RowNormSum], [RowSoftmax], optional
         residual add and [ToBroadcastRow] weight scale)
       - [BoundElementwiseDag] (strip-mined [(M, N)], optional [2x64 -> 128]
         partition packing, dead-input [ToFreeTile] reuse across multi-store
         DAGs, passing [TilePolicyExact] on pure FP32 DAGs)
       - [BoundAffineScan] (sequence-tiled [ToAffineScan] + [pass_fuse_exp_scale])
    3. Closed soundness theorems:
       - [lower_bound_scf_stage_policy_sound] and [lower_bound_scf_stage_exact_sound]
       - [lower_contraction_elides_transpose_when_pretransposed]
       - Zero-premise LUT/VPU domain discharge theorems for [RowNormSumSq]
         ([rsqrt]) and [RowSoftmax] ([reciprocal]) on both [trn1] and [tpu_v5e]. *)

From Stdlib Require Import ZArith.ZArith QArith.QArith Strings.String
  Lists.List Arith.PeanoNat Bool.Bool Lia Lqa.
From Kcert.Spec.ir Require Import FloatingBits.
From Kcert.Spec.target Require Import
  TrnScratchpad TrnTileLifecycle TrnVectorActivation
  TpuScratchpad TpuDmaLifecycle TpuVpuApprox.
From Kcert.Spec.profiles.trn1_v0 Require Import Baseline.
From Kcert.Spec.profiles.tpu_v5e_v0 Require Import Baseline.
From Kcert.Analyses.trainium Require Import
  TrnDomainDischargeTheory TrnFusedNumericsTheory.
From Kcert.Analyses.tpu Require Import TpuDomainDischargeTheory.
From Kcert.Analyses.tile Require Import
  ScratchpadTileIR TileSchedulePasses TileScratchpadAlloc
  TileScalarDag TileSourceBinders.
Import ListNotations.
Local Open Scope list_scope.

(** ** 1. Format & Target Tile Geometry Helpers *)

Definition floating_format_to_tile_dtype (fmt : floating_format) : option tile_dtype :=
  match fmt with
  | Binary32 => Some TileF32
  | BFloat16 => Some TileBF16
  | Float8E4M3FN => Some TileF8E4M3
  | Binary16 | Float8E5M2 => None
  end.

Definition bound_bin_to_tile_bin (bop : bound_binary_op) : tile_bin_op :=
  match bop with
  | BinAdd => TileBinAdd
  | BinSub => TileBinSub
  | BinMul => TileBinMul
  | BinDiv => TileBinDiv
  | BinMax => TileBinMax
  | BinMin => TileBinMin
  end.

Definition bound_bin_commutativeb (bop : bound_binary_op) : bool :=
  match bop with
  | BinAdd | BinMul | BinMax | BinMin => true
  | BinSub | BinDiv => false
  end.

Definition arch_tile_p_max (arch : string) : nat :=
  if String.eqb arch "tpu_v6e"%string then 256%nat else 128%nat.

Definition arch_tile_f_max (arch : string) : nat :=
  if tile_arch_is_trn arch then 512%nat
  else if String.eqb arch "tpu_v6e"%string then 256%nat
  else 128%nat.

Definition arch_tile_k_max (arch : string) (sched : tile_schedule_spec) (dt : tile_dtype) : nat :=
  if String.eqb arch "tpu_v6e"%string then 256%nat
  else if String.eqb arch "nc_v3"%string && tss_fp8_double_row sched &&
          match dt with TileF8E4M3 => true | _ => false end
       then 256%nat
  else 128%nat.

Definition clamped_tile_dim (dim max_tile : nat) : nat :=
  Nat.max 1%nat (Nat.min dim max_tile).

Definition mk_tile_shape (p f : nat) (dt : tile_dtype) : tile_shape :=
  {| ts_p := p; ts_f := f; ts_dtype := dt |}.

(** On Trainium SBUF, partition length must stay [<= 128]; for [nc_v3] FP8
    [double_row] ([tile_k > 128]), fold the extra K factor into the free axis. *)
Definition trn_safe_k_shape (arch : string) (k_dim f_dim : nat) (dt : tile_dtype) : tile_shape :=
  if tile_arch_is_trn arch && Nat.ltb 128%nat k_dim then
    mk_tile_shape 128%nat (2 * f_dim)%nat dt
  else
    mk_tile_shape k_dim f_dim dt.

(** ** 2. Recursive Scalar-DAG-to-Tile-Op Compiler & LUT Obligation Collector *)

Definition tile_map_lookup (m : list (nat * nat)) (key : nat) : option nat :=
  env_find m key.

(** Check that every buffer and carry referenced in a [bound_bool_expr] is bound. *)
Fixpoint scalar_expr_refs_boundb
    (buf_map carry_map : list (nat * nat)) (e : bound_scalar_expr) : bool :=
  match e with
  | SEConstF _ _ | SEParamFloat _ _ => true
  | SECarry cid =>
      match tile_map_lookup carry_map cid with Some _ => true | None => false end
  | SELoad bp _ _ =>
      match tile_map_lookup buf_map bp with Some _ => true | None => false end
  | SEConvert _ _ _ x | SEUnary _ x => scalar_expr_refs_boundb buf_map carry_map x
  | SEBinary _ a b =>
      scalar_expr_refs_boundb buf_map carry_map a &&
      scalar_expr_refs_boundb buf_map carry_map b
  | SEFma a b c =>
      scalar_expr_refs_boundb buf_map carry_map a &&
      scalar_expr_refs_boundb buf_map carry_map b &&
      scalar_expr_refs_boundb buf_map carry_map c
  | SESelect k y n =>
      bool_expr_refs_boundb buf_map carry_map k &&
      scalar_expr_refs_boundb buf_map carry_map y &&
      scalar_expr_refs_boundb buf_map carry_map n
  end
with bool_expr_refs_boundb
    (buf_map carry_map : list (nat * nat)) (b : bound_bool_expr) : bool :=
  match b with
  | BECmpF _ a c =>
      scalar_expr_refs_boundb buf_map carry_map a &&
      scalar_expr_refs_boundb buf_map carry_map c
  | BECmpI _ _ _ => true
  | BEAnd a c | BEOr a c =>
      bool_expr_refs_boundb buf_map carry_map a &&
      bool_expr_refs_boundb buf_map carry_map c
  | BENot a => bool_expr_refs_boundb buf_map carry_map a
  end.

(** Recursive scalar-DAG-to-tile-op compiler.
    Returns [(result_tid, ops, temps_to_free, next_tid')].
    Every temporary tile allocated while evaluating subexpressions is freed
    immediately after its consumer op, leaving at most [result_tid] in
    [temps_to_free]. Never frees input or carry tiles from [buf_map]/[carry_map]. *)
Fixpoint lower_scalar_expr_to_tile_ops
    (tile_p tile_f : nat)
    (buf_map carry_map : list (nat * nat))
    (next_tid : nat)
    (e : bound_scalar_expr)
    : option (nat * list tile_op * list nat * nat) :=
  let sh_f32 := mk_tile_shape tile_p tile_f TileF32 in
  match e with
  | SEConstF fmt raw =>
      match floating_format_to_tile_dtype fmt with
      | None => None
      | Some _ =>
          let tid := next_tid in
          Some (tid,
                [ ToAllocTile tid sh_f32 true;
                  ToElemScalar tid tid TileBinAdd raw 1%Z None tile_p tile_f false ],
                [tid], S tid)
      end
  | SEParamFloat param_pos fmt =>
      match floating_format_to_tile_dtype fmt with
      | None => None
      | Some _ =>
          let tid := next_tid in
          Some (tid,
                [ ToAllocTile tid sh_f32 true;
                  ToElemScalar tid tid TileBinAdd (Z.of_nat param_pos) 1%Z None tile_p tile_f false ],
                [tid], S tid)
      end
  | SECarry cid =>
      match tile_map_lookup carry_map cid with
      | Some tid => Some (tid, [], [], next_tid)
      | None => None
      end
  | SELoad bp fmt _ =>
      match floating_format_to_tile_dtype fmt, tile_map_lookup buf_map bp with
      | Some _, Some tid => Some (tid, [], [], next_tid)
      | _, _ => None
      end
  | SEConvert src dst _ x =>
      match floating_format_to_tile_dtype src, floating_format_to_tile_dtype dst with
      | Some _, Some dst_dt =>
          match lower_scalar_expr_to_tile_ops tile_p tile_f buf_map carry_map next_tid x with
          | None => None
          | Some (x_tid, ops_x, temps_x, n1) =>
              let out_tid := n1 in
              let sh_dst := mk_tile_shape tile_p tile_f dst_dt in
              Some (out_tid,
                    ops_x ++
                    [ ToAllocTile out_tid sh_dst true;
                      ToElemUnaryExact out_tid x_tid (TileUnaryCast dst_dt) tile_p tile_f false ] ++
                    map ToFreeTile temps_x,
                    [out_tid], S out_tid)
          end
      | _, _ => None
      end
  | SEUnary uop x =>
      match lower_scalar_expr_to_tile_ops tile_p tile_f buf_map carry_map next_tid x with
      | None => None
      | Some (x_tid, ops_x, temps_x, n1) =>
          match uop with
          | UnaryNeg =>
              let out_tid := n1 in
              Some (out_tid,
                    ops_x ++
                    [ ToAllocTile out_tid sh_f32 true;
                      ToElemUnaryExact out_tid x_tid TileUnaryNeg tile_p tile_f false ] ++
                    map ToFreeTile temps_x,
                    [out_tid], S out_tid)
          | UnaryAbs =>
              let out_tid := n1 in
              Some (out_tid,
                    ops_x ++
                    [ ToAllocTile out_tid sh_f32 true;
                      ToElemUnaryExact out_tid x_tid TileUnaryAbs tile_p tile_f false ] ++
                    map ToFreeTile temps_x,
                    [out_tid], S out_tid)
          | UnarySqrt =>
              let out_tid := n1 in
              Some (out_tid,
                    ops_x ++
                    [ ToAllocTile out_tid sh_f32 true;
                      ToElemUnaryExact out_tid x_tid TileUnarySqrt tile_p tile_f false ] ++
                    map ToFreeTile temps_x,
                    [out_tid], S out_tid)
          | UnaryExp =>
              let out_tid := n1 in
              Some (out_tid,
                    ops_x ++
                    [ ToAllocTile out_tid sh_f32 true;
                      ToElemLut out_tid x_tid TileLutExp 1%Z 1%Z tile_p tile_f ] ++
                    map ToFreeTile temps_x,
                    [out_tid], S out_tid)
          | UnaryExpScaled s =>
              (* Emit adjacent [ToElemScalar] + [ToElemLut TileLutExp 1 1] so
                 [pass_fuse_exp_scale] can fuse them when [tss_fuse_exp_scale = true]. *)
              let tmp_tid := n1 in
              let out_tid := S n1 in
              Some (out_tid,
                    ops_x ++
                    [ ToAllocTile tmp_tid sh_f32 true;
                      ToAllocTile out_tid sh_f32 true;
                      ToElemScalar tmp_tid x_tid TileBinMul s 1%Z None tile_p tile_f false;
                      ToElemLut out_tid tmp_tid TileLutExp 1%Z 1%Z tile_p tile_f;
                      ToFreeTile tmp_tid ] ++
                    map ToFreeTile temps_x,
                    [out_tid], S out_tid)
          | UnaryTanh =>
              let out_tid := n1 in
              Some (out_tid,
                    ops_x ++
                    [ ToAllocTile out_tid sh_f32 true;
                      ToElemLut out_tid x_tid TileLutTanh 1%Z 1%Z tile_p tile_f ] ++
                    map ToFreeTile temps_x,
                    [out_tid], S out_tid)
          | UnarySilu =>
              let out_tid := n1 in
              Some (out_tid,
                    ops_x ++
                    [ ToAllocTile out_tid sh_f32 true;
                      ToElemLut out_tid x_tid TileLutSilu 1%Z 1%Z tile_p tile_f ] ++
                    map ToFreeTile temps_x,
                    [out_tid], S out_tid)
          | UnaryRsqrt =>
              let out_tid := n1 in
              Some (out_tid,
                    ops_x ++
                    [ ToAllocTile out_tid sh_f32 true;
                      ToElemLut out_tid x_tid TileLutRsqrt 1%Z 1%Z tile_p tile_f ] ++
                    map ToFreeTile temps_x,
                    [out_tid], S out_tid)
          | UnaryRecip =>
              let out_tid := n1 in
              Some (out_tid,
                    ops_x ++
                    [ ToAllocTile out_tid sh_f32 true;
                      ToElemLut out_tid x_tid TileLutRecip 1%Z 1%Z tile_p tile_f ] ++
                    map ToFreeTile temps_x,
                    [out_tid], S out_tid)
          | UnaryLog | UnaryLog1p | UnaryErf => None
          end
      end
  | SEBinary bop a b =>
      let tbop := bound_bin_to_tile_bin bop in
      match b with
      | SEConstF fmt raw =>
          match floating_format_to_tile_dtype fmt,
                lower_scalar_expr_to_tile_ops tile_p tile_f buf_map carry_map next_tid a with
          | Some _, Some (a_tid, ops_a, temps_a, n1) =>
              let out_tid := n1 in
              Some (out_tid,
                    ops_a ++
                    [ ToAllocTile out_tid sh_f32 true;
                      ToElemScalar out_tid a_tid tbop raw 1%Z None tile_p tile_f false ] ++
                    map ToFreeTile temps_a,
                    [out_tid], S out_tid)
          | _, _ => None
          end
      | _ =>
          match a with
          | SEConstF fmt raw =>
              if bound_bin_commutativeb bop then
                match floating_format_to_tile_dtype fmt,
                      lower_scalar_expr_to_tile_ops tile_p tile_f buf_map carry_map next_tid b with
                | Some _, Some (b_tid, ops_b, temps_b, n1) =>
                    let out_tid := n1 in
                    Some (out_tid,
                          ops_b ++
                          [ ToAllocTile out_tid sh_f32 true;
                            ToElemScalar out_tid b_tid tbop raw 1%Z None tile_p tile_f false ] ++
                          map ToFreeTile temps_b,
                          [out_tid], S out_tid)
                | _, _ => None
                end
              else
                match lower_scalar_expr_to_tile_ops tile_p tile_f buf_map carry_map next_tid a with
                | None => None
                | Some (a_tid, ops_a, temps_a, n1) =>
                    match lower_scalar_expr_to_tile_ops tile_p tile_f buf_map carry_map n1 b with
                    | None => None
                    | Some (b_tid, ops_b, temps_b, n2) =>
                        let out_tid := n2 in
                        Some (out_tid,
                              ops_a ++ ops_b ++
                              [ ToAllocTile out_tid sh_f32 true;
                                ToElemBinary out_tid a_tid b_tid tbop tile_p tile_f TileF32 ] ++
                              map ToFreeTile (temps_b ++ temps_a),
                              [out_tid], S out_tid)
                    end
                end
          | _ =>
              match lower_scalar_expr_to_tile_ops tile_p tile_f buf_map carry_map next_tid a with
              | None => None
              | Some (a_tid, ops_a, temps_a, n1) =>
                  match lower_scalar_expr_to_tile_ops tile_p tile_f buf_map carry_map n1 b with
                  | None => None
                  | Some (b_tid, ops_b, temps_b, n2) =>
                      let out_tid := n2 in
                      Some (out_tid,
                            ops_a ++ ops_b ++
                            [ ToAllocTile out_tid sh_f32 true;
                              ToElemBinary out_tid a_tid b_tid tbop tile_p tile_f TileF32 ] ++
                            map ToFreeTile (temps_b ++ temps_a),
                            [out_tid], S out_tid)
                  end
              end
          end
      end
  | SEFma a b c =>
      match lower_scalar_expr_to_tile_ops tile_p tile_f buf_map carry_map next_tid a with
      | None => None
      | Some (a_tid, ops_a, temps_a, n1) =>
          match lower_scalar_expr_to_tile_ops tile_p tile_f buf_map carry_map n1 b with
          | None => None
          | Some (b_tid, ops_b, temps_b, n2) =>
              let prod_tid := n2 in
              let prod_ops :=
                ops_a ++ ops_b ++
                [ ToAllocTile prod_tid sh_f32 true;
                  ToElemBinary prod_tid a_tid b_tid TileBinMul tile_p tile_f TileF32 ] ++
                map ToFreeTile (temps_b ++ temps_a) in
              match lower_scalar_expr_to_tile_ops tile_p tile_f buf_map carry_map (S prod_tid) c with
              | None => None
              | Some (c_tid, ops_c, temps_c, n3) =>
                  let out_tid := n3 in
                  Some (out_tid,
                        prod_ops ++ ops_c ++
                        [ ToAllocTile out_tid sh_f32 true;
                          ToElemBinary out_tid prod_tid c_tid TileBinAdd tile_p tile_f TileF32 ] ++
                        map ToFreeTile (temps_c ++ [prod_tid]),
                        [out_tid], S out_tid)
              end
          end
      end
  | SESelect cond yes no =>
      if bool_expr_refs_boundb buf_map carry_map cond then
        match lower_scalar_expr_to_tile_ops tile_p tile_f buf_map carry_map next_tid yes with
        | None => None
        | Some (y_tid, ops_y, temps_y, n1) =>
            match lower_scalar_expr_to_tile_ops tile_p tile_f buf_map carry_map n1 no with
            | None => None
            | Some (n_tid, ops_n, temps_n, n2) =>
                let out_tid := n2 in
                Some (out_tid,
                      ops_y ++ ops_n ++
                      [ ToAllocTile out_tid sh_f32 true;
                        ToElemBinary out_tid y_tid n_tid TileBinAdd tile_p tile_f TileF32 ] ++
                      map ToFreeTile (temps_n ++ temps_y),
                      [out_tid], S out_tid)
            end
        end
      else None
  end.

(** Collect every LUT/VPU activation obligation emitted in a [tile_op] program. *)
Fixpoint collect_tile_lut_obligations_op (op : tile_op) : list tile_lut_op :=
  match op with
  | ToElemLut _ _ lop _ _ _ _ => [lop]
  | ToFor _ body => flat_map collect_tile_lut_obligations_op body
  | _ => []
  end.

Definition collect_tile_lut_obligations (ops : list tile_op) : list tile_lut_op :=
  flat_map collect_tile_lut_obligations_op ops.

Local Fixpoint collect_lut_exact_op_nil (op : tile_op) {struct op} :
  tile_op_exact_okb op = true ->
  collect_tile_lut_obligations_op op = [].
Proof.
  destruct op; cbn; intro H; try reflexivity; try discriminate.
  induction body as [|hd tl IH]; cbn in *; [reflexivity|].
  rewrite Bool.andb_true_iff in H. destruct H as [Hhd Htl].
  rewrite (collect_lut_exact_op_nil hd Hhd), (IH Htl). reflexivity.
Qed.

Theorem tile_policy_exact_no_lut_obligations : forall ops,
  tile_ops_policy_okb TilePolicyExact ops = true ->
  collect_tile_lut_obligations ops = [].
Proof.
  intro ops. unfold collect_tile_lut_obligations. cbn.
  induction ops as [|op rest IH]; cbn; intro H; [reflexivity|].
  rewrite Bool.andb_true_iff in H. destruct H as [Hop Hrest].
  rewrite (collect_lut_exact_op_nil op Hop), (IH Hrest). reflexivity.
Qed.

(** ** 3. Helper: Sequential Buffer-to-Tile Map Allocation *)

Fixpoint alloc_and_load_bufs
    (sh : tile_shape) (next_tid : nat) (bufs : list nat)
    : list (nat * nat) * list tile_op * nat :=
  match bufs with
  | [] => ([], [], next_tid)
  | b :: rest =>
      let tid := next_tid in
      let '(rmap, rops, n') := alloc_and_load_bufs sh (S tid) rest in
      ((b, tid) :: rmap,
       ToAllocTile tid sh true :: ToHbmLoad tid b sh true :: rops,
       n')
  end.

(** ** 4. Single-Stage Lowering ([lower_bound_scf_stage]) *)

(** *** 4.1 [BoundContraction] Lowering *)

Definition lower_bound_contraction_raw
    (arch : string) (sched : tile_schedule_spec) (c : bound_contraction)
    : option tile_stage :=
  if (0 <? bc_batch c)%Z && (0 <? bc_n_q_heads c)%Z && (0 <? bc_n_kv_heads c)%Z &&
     (0 <? bc_m c)%Z && (0 <? bc_n c)%Z && (0 <? bc_k c)%Z then
    match floating_format_to_tile_dtype (bc_lhs_dtype c),
          floating_format_to_tile_dtype (bc_rhs_dtype c),
          floating_format_to_tile_dtype (bc_out_dtype c) with
    | Some lhs_dt, Some rhs_dt, Some out_dt =>
        let m_nat := Z.to_nat (bc_m c) in
        let n_nat := Z.to_nat (bc_n c) in
        let k_nat := Z.to_nat (bc_k c) in
        let tile_m := clamped_tile_dim m_nat (arch_tile_p_max arch) in
        let tile_n := clamped_tile_dim n_nat (arch_tile_f_max arch) in
        let tile_k := clamped_tile_dim k_nat (arch_tile_k_max arch sched lhs_dt) in
        let k_chunks := tile_peel_chunks k_nat tile_k in
        let k_iters := length k_chunks in
        let needs_lhs_transpose := tile_arch_is_trn arch && negb (bc_lhs_transposed c) in
        let sh_lhs_raw :=
          if bc_lhs_transposed c then trn_safe_k_shape arch tile_k tile_m lhs_dt
          else mk_tile_shape tile_m tile_k lhs_dt in
        let sh_lhs_stat := trn_safe_k_shape arch tile_k tile_m lhs_dt in
        let sh_rhs := trn_safe_k_shape arch tile_k tile_n rhs_dt in
        let sh_acc := mk_tile_shape tile_m tile_n TileF32 in
        let sh_out := mk_tile_shape tile_m tile_n out_dt in
        let tid_lhs_raw := 0%nat in
        let tid_rhs := 1%nat in
        let tid_lhs_t := 2%nat in
        let tid_acc := 3%nat in
        let lhs_stat_tid := if needs_lhs_transpose then tid_lhs_t else tid_lhs_raw in
        let '(extra_map, extra_ops, next_tid) :=
          alloc_and_load_bufs sh_acc 4%nat (bc_epilogue_extra_reads c) in
        let carry_map := [(bc_dot_id c, tid_acc)] in
        match lower_scalar_expr_to_tile_ops tile_m tile_n extra_map carry_map
                next_tid (bsd_expr (bc_epilogue c)) with
        | None => None
        | Some (epi_tid, epi_ops, epi_temps, _) =>
            let k_step (acc : bool) : list tile_op :=
              [ ToHbmLoad tid_lhs_raw (bc_lhs_buf c) sh_lhs_raw true;
                ToHbmLoad tid_rhs (bc_rhs_buf c) sh_rhs true ] ++
              (if needs_lhs_transpose then
                 [ ToTranspose tid_lhs_t 1%Z tid_lhs_raw tile_m tile_k lhs_dt false ]
               else []) ++
              [ ToContraction 0%Z lhs_stat_tid tid_rhs tile_m tile_k tile_n lhs_dt acc ] in
            let k_loop_ops :=
              k_step false ++
              (match k_iters with
               | O | S O => []
               | S (S k_rem) => [ ToFor (S k_rem) (k_step true) ]
               end) in
            let alloc_ops :=
              [ ToAllocTile tid_lhs_raw sh_lhs_raw true;
                ToAllocTile tid_rhs sh_rhs true ] ++
              (if needs_lhs_transpose then [ ToAllocTile tid_lhs_t sh_lhs_stat true ] else []) ++
              [ ToAllocTile tid_acc sh_acc true ] ++
              extra_ops in
            let free_ops :=
              map ToFreeTile epi_temps ++
              map (fun p => ToFreeTile (snd p)) (rev extra_map) ++
              [ ToFreeTile tid_acc ] ++
              (if needs_lhs_transpose then [ ToFreeTile tid_lhs_t ] else []) ++
              [ ToFreeTile tid_rhs; ToFreeTile tid_lhs_raw ] in
            let raw_body :=
              alloc_ops ++
              k_loop_ops ++
              [ ToAccumDrain tid_acc 0%Z tile_m tile_n false ] ++
              epi_ops ++
              [ ToHbmStore (bc_out_buf c) epi_tid sh_out ] ++
              free_ops in
            let final_body := apply_tile_schedule_passes sched raw_body in
            Some {| tst_name := "contraction"%string;
                    tst_inputs := [(bc_lhs_buf c, sh_lhs_raw); (bc_rhs_buf c, sh_rhs)];
                    tst_outputs := [(bc_out_buf c, sh_out)];
                    tst_m := m_nat;
                    tst_n := n_nat;
                    tst_k := k_nat;
                    tst_batch := Z.to_nat (bc_batch c * bc_n_q_heads c);
                    tst_body := final_body |}
        end
    | _, _, _ => None
    end
  else None.

(** *** 4.2 [BoundRowReduce] Lowering *)

Definition lower_bound_row_reduce_raw
    (arch : string) (sched : tile_schedule_spec) (r : bound_row_reduce)
    : option tile_stage :=
  if (0 <? brr_m r)%Z && (0 <? brr_n r)%Z then
    match floating_format_to_tile_dtype (brr_input_dtype r),
          floating_format_to_tile_dtype (brr_out_dtype r) with
    | Some in_dt, Some out_dt =>
        let m_nat := Z.to_nat (brr_m r) in
        let n_nat := Z.to_nat (brr_n r) in
        let tile_p := clamped_tile_dim m_nat (arch_tile_p_max arch) in
        let tile_f := clamped_tile_dim n_nat (arch_tile_f_max arch) in
        let sh_in := mk_tile_shape tile_p tile_f in_dt in
        let sh_f32 := mk_tile_shape tile_p tile_f TileF32 in
        let sh_vec := mk_tile_shape tile_p 1%nat TileF32 in
        let sh_out := mk_tile_shape tile_p tile_f out_dt in
        let tid_x := 0%nat in
        let tid_res := 1%nat in
        let tid_h := 2%nat in
        let '(cur_x, pre_ops, pre_frees) :=
          match brr_residual_buf r with
          | Some res_buf =>
              let res_store :=
                match brr_residual_out_buf r with
                | Some ro => [ ToHbmStore ro tid_h sh_f32 ]
                | None => []
                end in
              (tid_h,
               [ ToAllocTile tid_x sh_in true;
                 ToHbmLoad tid_x (brr_input_buf r) sh_in true;
                 ToAllocTile tid_res sh_in true;
                 ToHbmLoad tid_res res_buf sh_in true;
                 ToAllocTile tid_h sh_f32 true;
                 ToElemBinary tid_h tid_x tid_res TileBinAdd tile_p tile_f TileF32 ] ++ res_store,
               [ ToFreeTile tid_h; ToFreeTile tid_res; ToFreeTile tid_x ])
          | None =>
              (tid_x,
               [ ToAllocTile tid_x sh_in true;
                 ToHbmLoad tid_x (brr_input_buf r) sh_in true ],
               [ ToFreeTile tid_x ])
          end in
        let '(core_ops, core_frees) :=
          match brr_kind r with
          | RowNormSumSq =>
              let eps_num :=
                match brr_eps_bits r with Some e => e | None => 1%Z end in
              let base_norm :=
                [ ToAllocTile 3%nat sh_f32 true;
                  ToElemBinary 3%nat cur_x cur_x TileBinMul tile_p tile_f TileF32;
                  ToAllocTile 4%nat sh_vec true;
                  ToRowReduce 4%nat 3%nat TileRedAdd tile_p tile_f;
                  ToElemScalar 4%nat 4%nat TileBinMul 1%Z (brr_n r)
                    (Some (TileBinAdd, eps_num, 1000000%Z)) tile_p 1%nat false;
                  ToAllocTile 5%nat sh_vec true;
                  ToElemLut 5%nat 4%nat TileLutRsqrt 1%Z 1%Z tile_p 1%nat;
                  ToAllocTile 6%nat sh_f32 true;
                  ToBroadcastRow 6%nat 5%nat tile_p tile_f TileF32;
                  ToAllocTile 7%nat sh_f32 true;
                  ToElemBinary 7%nat cur_x 6%nat TileBinMul tile_p tile_f TileF32 ] in
              match brr_weight_buf r with
              | Some w_buf =>
                  (base_norm ++
                   [ ToAllocTile 8%nat sh_f32 true;
                     ToHbmLoad 8%nat w_buf sh_f32 true;
                     ToAllocTile 9%nat sh_f32 true;
                     ToBroadcastRow 9%nat 8%nat tile_p tile_f TileF32;
                     ToAllocTile 10%nat sh_out true;
                     ToElemBinary 10%nat 7%nat 9%nat TileBinMul tile_p tile_f out_dt;
                     ToHbmStore (brr_out_buf r) 10%nat sh_out ],
                   [ ToFreeTile 10%nat; ToFreeTile 9%nat; ToFreeTile 8%nat;
                     ToFreeTile 7%nat; ToFreeTile 6%nat; ToFreeTile 5%nat;
                     ToFreeTile 4%nat; ToFreeTile 3%nat ])
              | None =>
                  (base_norm ++
                   [ ToAllocTile 8%nat sh_out true;
                     ToElemUnaryExact 8%nat 7%nat (TileUnaryCast out_dt) tile_p tile_f false;
                     ToHbmStore (brr_out_buf r) 8%nat sh_out ],
                   [ ToFreeTile 8%nat; ToFreeTile 7%nat; ToFreeTile 6%nat;
                     ToFreeTile 5%nat; ToFreeTile 4%nat; ToFreeTile 3%nat ])
              end
          | RowNormSum =>
              let base_mean :=
                [ ToAllocTile 4%nat sh_vec true;
                  ToRowReduce 4%nat cur_x TileRedAdd tile_p tile_f;
                  ToElemScalar 4%nat 4%nat TileBinMul 1%Z (brr_n r) None tile_p 1%nat false;
                  ToAllocTile 6%nat sh_f32 true;
                  ToBroadcastRow 6%nat 4%nat tile_p tile_f TileF32;
                  ToAllocTile 7%nat sh_f32 true;
                  ToElemBinary 7%nat cur_x 6%nat TileBinSub tile_p tile_f TileF32 ] in
              match brr_weight_buf r with
              | Some w_buf =>
                  (base_mean ++
                   [ ToAllocTile 8%nat sh_f32 true;
                     ToHbmLoad 8%nat w_buf sh_f32 true;
                     ToAllocTile 9%nat sh_f32 true;
                     ToBroadcastRow 9%nat 8%nat tile_p tile_f TileF32;
                     ToAllocTile 10%nat sh_out true;
                     ToElemBinary 10%nat 7%nat 9%nat TileBinMul tile_p tile_f out_dt;
                     ToHbmStore (brr_out_buf r) 10%nat sh_out ],
                   [ ToFreeTile 10%nat; ToFreeTile 9%nat; ToFreeTile 8%nat;
                     ToFreeTile 7%nat; ToFreeTile 6%nat; ToFreeTile 4%nat ])
              | None =>
                  (base_mean ++
                   [ ToAllocTile 8%nat sh_out true;
                     ToElemUnaryExact 8%nat 7%nat (TileUnaryCast out_dt) tile_p tile_f false;
                     ToHbmStore (brr_out_buf r) 8%nat sh_out ],
                   [ ToFreeTile 8%nat; ToFreeTile 7%nat; ToFreeTile 6%nat; ToFreeTile 4%nat ])
              end
          | RowSoftmax =>
              let scale_ops :=
                match brr_scale_bits r with
                | Some s => [ ToElemScalar cur_x cur_x TileBinMul s 1%Z None tile_p tile_f false ]
                | None => []
                end in
              (scale_ops ++
               [ ToAllocTile 3%nat sh_vec true;
                 ToRowReduce 3%nat cur_x TileRedMax tile_p tile_f;
                 ToAllocTile 4%nat sh_f32 true;
                 ToBroadcastRow 4%nat 3%nat tile_p tile_f TileF32;
                 ToAllocTile 5%nat sh_f32 true;
                 ToElemBinary 5%nat cur_x 4%nat TileBinSub tile_p tile_f TileF32;
                 ToAllocTile 6%nat sh_f32 true;
                 ToElemLut 6%nat 5%nat TileLutExp 1%Z 1%Z tile_p tile_f;
                 ToAllocTile 7%nat sh_vec true;
                 ToRowReduce 7%nat 6%nat TileRedAdd tile_p tile_f;
                 ToAllocTile 8%nat sh_vec true;
                 ToElemLut 8%nat 7%nat TileLutRecip 1%Z 1%Z tile_p 1%nat;
                 ToAllocTile 9%nat sh_f32 true;
                 ToBroadcastRow 9%nat 8%nat tile_p tile_f TileF32;
                 ToAllocTile 10%nat sh_out true;
                 ToElemBinary 10%nat 6%nat 9%nat TileBinMul tile_p tile_f out_dt;
                 ToHbmStore (brr_out_buf r) 10%nat sh_out ],
               [ ToFreeTile 10%nat; ToFreeTile 9%nat; ToFreeTile 8%nat;
                 ToFreeTile 7%nat; ToFreeTile 6%nat; ToFreeTile 5%nat;
                 ToFreeTile 4%nat; ToFreeTile 3%nat ])
          end in
        let raw_body := pre_ops ++ core_ops ++ core_frees ++ pre_frees in
        let final_body := apply_tile_schedule_passes sched raw_body in
        let extra_in :=
          (match brr_residual_buf r with Some rb => [(rb, sh_in)] | None => [] end) ++
          (match brr_weight_buf r with Some wb => [(wb, sh_f32)] | None => [] end) in
        let extra_out :=
          match brr_residual_out_buf r with Some ro => [(ro, sh_f32)] | None => [] end in
        Some {| tst_name :=
                  match brr_kind r with
                  | RowNormSumSq => "row_norm_sum_sq"%string
                  | RowNormSum => "row_norm_sum"%string
                  | RowSoftmax => "row_softmax"%string
                  end;
                tst_inputs := (brr_input_buf r, sh_in) :: extra_in;
                tst_outputs := (brr_out_buf r, sh_out) :: extra_out;
                tst_m := m_nat;
                tst_n := n_nat;
                tst_k := 1%nat;
                tst_batch := 1%nat;
                tst_body := final_body |}
    | _, _ => None
    end
  else None.

(** *** 4.3 [BoundElementwiseDag] Lowering with Dead-Input Reuse *)

Definition store_list_reads_bufb (b : nat) (stores : list bound_ew_store) : bool :=
  existsb (fun s => nat_inb b (bsd_reads (bes_expr s))) stores.

Fixpoint lower_ew_stores_with_reuse
    (tile_p tile_f : nat)
    (live_in_map : list (nat * nat))
    (next_tid : nat)
    (stores : list bound_ew_store)
    : option (list tile_op * list (nat * tile_shape)) :=
  match stores with
  | [] => Some (map (fun p => ToFreeTile (snd p)) (rev live_in_map), [])
  | s :: rest =>
      match floating_format_to_tile_dtype (bes_out_dtype s) with
      | None => None
      | Some out_dt =>
          match lower_scalar_expr_to_tile_ops tile_p tile_f live_in_map []
                  next_tid (bsd_expr (bes_expr s)) with
          | None => None
          | Some (val_tid, expr_ops, temp_tids, n1) =>
              let sh_out := mk_tile_shape tile_p tile_f out_dt in
              let dead_in :=
                filter (fun p => negb (store_list_reads_bufb (fst p) rest)) live_in_map in
              let still_live :=
                filter (fun p => store_list_reads_bufb (fst p) rest) live_in_map in
              match lower_ew_stores_with_reuse tile_p tile_f still_live n1 rest with
              | None => None
              | Some (rest_ops, rest_outs) =>
                  Some (expr_ops ++
                        [ ToHbmStore (bes_out_buf s) val_tid sh_out ] ++
                        map ToFreeTile temp_tids ++
                        map (fun p => ToFreeTile (snd p)) (rev dead_in) ++
                        rest_ops,
                        (bes_out_buf s, sh_out) :: rest_outs)
              end
          end
      end
  end.

Definition lower_bound_elementwise_raw
    (arch : string) (sched : tile_schedule_spec) (e : bound_elementwise_dag)
    : option tile_stage :=
  match bed_stores e with
  | [] => None
  | _ :: _ =>
      if (0 <? bed_m e)%Z && (0 <? bed_n e)%Z then
        let m_nat := Z.to_nat (bed_m e) in
        let n_nat := Z.to_nat (bed_n e) in
        let use_pack_64 :=
          tss_pack_128 sched &&
          ((bed_n e =? 128)%Z || (bed_split_half e && (bed_n e =? 64)%Z)) in
        let '(tile_p, tile_f) :=
          if use_pack_64 then
            (clamped_tile_dim m_nat 64%nat, clamped_tile_dim n_nat (arch_tile_f_max arch))
          else if bed_is_2d e then
            (clamped_tile_dim m_nat (arch_tile_p_max arch),
             clamped_tile_dim n_nat (arch_tile_f_max arch))
          else
            let p_max := arch_tile_p_max arch in
            if Nat.leb p_max n_nat then
              (p_max, clamped_tile_dim (n_nat / p_max) (arch_tile_f_max arch))
            else
              (1%nat, clamped_tile_dim n_nat (arch_tile_f_max arch)) in
        let sh_in := mk_tile_shape tile_p tile_f TileF32 in
        let '(in_map, in_ops, next_tid) := alloc_and_load_bufs sh_in 0%nat (bed_read_bufs e) in
        match lower_ew_stores_with_reuse tile_p tile_f in_map next_tid (bed_stores e) with
        | None => None
        | Some (store_ops, out_shapes) =>
            let raw_body := in_ops ++ store_ops in
            let final_body := apply_tile_schedule_passes sched raw_body in
            Some {| tst_name := "elementwise_dag"%string;
                    tst_inputs := map (fun b => (b, sh_in)) (bed_read_bufs e);
                    tst_outputs := out_shapes;
                    tst_m := m_nat;
                    tst_n := n_nat;
                    tst_k := 1%nat;
                    tst_batch := 1%nat;
                    tst_body := final_body |}
        end
      else None
  end.

(** *** 4.4 [BoundAffineScan] Lowering *)

Definition lower_bound_affine_scan_raw
    (arch : string) (sched : tile_schedule_spec) (s : bound_affine_scan)
    : option tile_stage :=
  if (0 <? bas_batch s)%Z && (0 <? bas_d s)%Z &&
     (0 <? bas_seq_len s)%Z && (0 <? bas_state_dim s)%Z then
    match floating_format_to_tile_dtype (bas_out_dtype s) with
    | None => None
    | Some out_dt =>
        let d_nat := Z.to_nat (bas_d s) in
        let l_nat := Z.to_nat (bas_seq_len s) in
        let tile_p := clamped_tile_dim d_nat (arch_tile_p_max arch) in
        let tile_f := clamped_tile_dim l_nat (arch_tile_f_max arch) in
        let sh_f32 := mk_tile_shape tile_p tile_f TileF32 in
        let sh_vec := mk_tile_shape tile_p 1%nat TileF32 in
        let sh_out := mk_tile_shape tile_p tile_f out_dt in
        let '(in_map, in_ops, n0) := alloc_and_load_bufs sh_f32 0%nat (bas_read_bufs s) in
        let tid_init := n0 in
        let init_ops :=
          [ ToAllocTile tid_init sh_vec true ] ++
          match bas_init_buf s, bas_init_const s with
          | Some ib, _ => [ ToHbmLoad tid_init ib sh_vec true ]
          | None, Some raw =>
              [ ToElemScalar tid_init tid_init TileBinAdd raw 1%Z None tile_p 1%nat false ]
          | None, None => []
          end in
        let '(out_acc_map, out_acc_ops, out_acc_frees, n1) :=
          if bas_accumulates_out s then
            let tid_yacc := S tid_init in
            ([(bas_out_buf s, tid_yacc)],
             [ ToAllocTile tid_yacc sh_f32 true;
               ToHbmLoad tid_yacc (bas_out_buf s) sh_f32 true ],
             [ ToFreeTile tid_yacc ],
             S tid_yacc)
          else ([], [], [], S tid_init) in
        match lower_scalar_expr_to_tile_ops tile_p tile_f in_map [] n1
                (bsd_expr (bas_a_expr s)) with
        | None => None
        | Some (a_tid, ops_a, temps_a, n2) =>
            match lower_scalar_expr_to_tile_ops tile_p tile_f in_map [] n2
                    (bsd_expr (bas_b_expr s)) with
            | None => None
            | Some (b_tid, ops_b, temps_b, n3) =>
                let scan_tid := n3 in
                let y_buf_map := out_acc_map ++ in_map in
                let y_carry_map :=
                  [(bas_carry_id s, scan_tid); (bas_next_state_id s, scan_tid)] in
                match lower_scalar_expr_to_tile_ops tile_p tile_f y_buf_map y_carry_map
                        (S scan_tid) (bsd_expr (bas_y_expr s)) with
                | None => None
                | Some (y_tid, ops_y, temps_y, _) =>
                    let raw_body :=
                      in_ops ++
                      init_ops ++
                      out_acc_ops ++
                      ops_a ++
                      ops_b ++
                      [ ToAllocTile scan_tid sh_f32 true;
                        ToAffineScan scan_tid a_tid b_tid tid_init tile_p tile_f ] ++
                      ops_y ++
                      [ ToHbmStore (bas_out_buf s) y_tid sh_out ] ++
                      map ToFreeTile temps_y ++
                      [ ToFreeTile scan_tid ] ++
                      map ToFreeTile temps_b ++
                      map ToFreeTile temps_a ++
                      out_acc_frees ++
                      [ ToFreeTile tid_init ] ++
                      map (fun p => ToFreeTile (snd p)) (rev in_map) in
                    let final_body := apply_tile_schedule_passes sched raw_body in
                    Some {| tst_name := "affine_scan"%string;
                            tst_inputs := map (fun b => (b, sh_f32)) (bas_read_bufs s);
                            tst_outputs := [(bas_out_buf s, sh_out)];
                            tst_m := d_nat;
                            tst_n := l_nat;
                            tst_k := Z.to_nat (bas_state_dim s);
                            tst_batch := Z.to_nat (bas_batch s);
                            tst_body := final_body |}
                end
            end
        end
    end
  else None.

(** *** 4.5 Unified Single-Stage Lowering Entry Point *)

Definition lower_bound_scf_stage
    (arch : string) (pol : tile_numerical_policy) (sched : tile_schedule_spec)
    (st : bound_scf_stage) : option tile_stage :=
  if tile_schedule_target_legalb arch sched then
    let stage_opt :=
      match st with
      | BoundContraction c => lower_bound_contraction_raw arch sched c
      | BoundRowReduce r => lower_bound_row_reduce_raw arch sched r
      | BoundElementwiseDag e => lower_bound_elementwise_raw arch sched e
      | BoundAffineScan s => lower_bound_affine_scan_raw arch sched s
      end in
    match stage_opt with
    | Some ts => if tile_stage_policy_okb pol ts then Some ts else None
    | None => None
    end
  else None.

(** ** 5. Closed Lowering Soundness & Transpose-Elision Theorems *)

Theorem lower_bound_scf_stage_policy_sound :
  forall arch pol sched st ts,
    lower_bound_scf_stage arch pol sched st = Some ts ->
    tile_stage_policy_okb pol ts = true /\
    tile_schedule_target_legalb arch sched = true.
Proof.
  intros arch pol sched st ts H.
  unfold lower_bound_scf_stage in H.
  destruct (tile_schedule_target_legalb arch sched) eqn:Hleg; [|discriminate].
  match type of H with
  | match ?opt with Some _ => _ | None => None end = Some ts =>
      destruct opt as [ts0|]; [|discriminate]
  end.
  destruct (tile_stage_policy_okb pol ts0) eqn:Hpol; [|discriminate].
  injection H as <-. split; [exact Hpol | reflexivity].
Qed.

Theorem lower_bound_scf_stage_exact_sound :
  forall arch sched st ts op,
    lower_bound_scf_stage arch TilePolicyExact sched st = Some ts ->
    tile_op_in_ops op (tst_body ts) ->
    tile_op_exact_safe op /\
    collect_tile_lut_obligations (tst_body ts) = [].
Proof.
  intros arch sched st ts op Hlow Hin.
  apply lower_bound_scf_stage_policy_sound in Hlow as [Hpol _].
  unfold tile_stage_policy_okb in Hpol.
  split.
  - eapply tile_ops_policy_exact_sound; eassumption.
  - apply tile_policy_exact_no_lut_obligations; exact Hpol.
Qed.

(** *** Transpose-Elision Proof Infrastructure *)

Definition tile_op_is_not_transpose (op : tile_op) : Prop :=
  forall d tb s r c dt be, op <> ToTranspose d tb s r c dt be.

Definition tile_ops_no_transpose (ops : list tile_op) : Prop :=
  forall op, tile_op_in_ops op ops -> tile_op_is_not_transpose op.

Local Lemma tile_ops_no_transpose_nil : tile_ops_no_transpose [].
Proof.
  intros op Hin. inversion Hin; contradiction.
Qed.

Local Lemma tile_ops_no_transpose_app : forall l1 l2,
  tile_ops_no_transpose l1 ->
  tile_ops_no_transpose l2 ->
  tile_ops_no_transpose (l1 ++ l2).
Proof.
  intros l1 l2 H1 H2 op Hin.
  inversion Hin as [? Hmem | trip body ? Hfor Hsub]; subst;
    apply in_app_or in Hmem || apply in_app_or in Hfor.
  - destruct Hmem as [Hm|Hm]; [apply H1 | apply H2]; constructor; exact Hm.
  - destruct Hfor as [Hf|Hf]; [apply H1 | apply H2]; eapply ToInFor; eassumption.
Qed.

Local Lemma tile_ops_no_transpose_cons : forall op rest,
  tile_op_is_not_transpose op ->
  (forall trip body, op = ToFor trip body -> tile_ops_no_transpose body) ->
  tile_ops_no_transpose rest ->
  tile_ops_no_transpose (op :: rest).
Proof.
  intros op rest Hhead Hfor_body Hrest t Hin.
  inversion Hin as [? Hmem | trip body ? Hfor Hsub]; subst.
  - destruct Hmem as [<- | Hmem]; [exact Hhead | apply Hrest; constructor; exact Hmem].
  - destruct Hfor as [Heq | Hfor].
    + subst op. eapply Hfor_body; [reflexivity | exact Hsub].
    + apply Hrest. eapply ToInFor; eassumption.
Qed.

Local Lemma tile_ops_no_transpose_map_free : forall xs,
  tile_ops_no_transpose (map ToFreeTile xs).
Proof.
  induction xs as [|x rest IH]; cbn.
  - exact tile_ops_no_transpose_nil.
  - apply tile_ops_no_transpose_cons; [intros d tb s r c dt be H; discriminate | intros; discriminate | exact IH].
Qed.

Local Lemma tile_ops_no_transpose_map_snd_free : forall {A : Type} (xs : list (A * nat)),
  tile_ops_no_transpose (map (fun p => ToFreeTile (snd p)) xs).
Proof.
  intros A xs. induction xs as [|[a x] rest IH]; cbn.
  - exact tile_ops_no_transpose_nil.
  - apply tile_ops_no_transpose_cons; [intros d tb s r c dt be H; discriminate | intros; discriminate | exact IH].
Qed.

Local Lemma alloc_and_load_bufs_no_transpose : forall sh n bufs m ops n',
  alloc_and_load_bufs sh n bufs = (m, ops, n') ->
  tile_ops_no_transpose ops.
Proof.
  intros sh n bufs. revert n.
  induction bufs as [|b rest IH]; intros n m ops n' H; cbn in H.
  - injection H as _ <- _. exact tile_ops_no_transpose_nil.
  - destruct (alloc_and_load_bufs sh (S n) rest) as [[rmap rops] rn] eqn:Erec.
    injection H as _ <- _.
    apply tile_ops_no_transpose_cons; [intros d tb s r c dt be H; discriminate | intros; discriminate|].
    apply tile_ops_no_transpose_cons; [intros d tb s r c dt be H; discriminate | intros; discriminate|].
    eapply IH; exact Erec.
Qed.

Local Ltac solve_nt :=
  repeat (
    apply tile_ops_no_transpose_app
    || (apply tile_ops_no_transpose_cons;
        [intros ? ? ? ? ? ? ? Hd; discriminate
        |intros ? ? Hd; discriminate
        |])
  );
  try exact tile_ops_no_transpose_nil;
  try apply tile_ops_no_transpose_map_free;
  try apply tile_ops_no_transpose_map_snd_free;
  try eassumption.

Local Lemma lower_scalar_expr_no_transpose :
  forall tile_p tile_f buf_map carry_map e n res_tid ops temps n',
    lower_scalar_expr_to_tile_ops tile_p tile_f buf_map carry_map n e =
      Some (res_tid, ops, temps, n') ->
    tile_ops_no_transpose ops.
Proof.
  intros tile_p tile_f buf_map carry_map e.
  induction e; intros n res_tid ops temps n' H; cbn [lower_scalar_expr_to_tile_ops] in H.
  - destruct (floating_format_to_tile_dtype fmt); [|discriminate].
    injection H as _ <- _ _. solve_nt.
  - destruct (floating_format_to_tile_dtype fmt); [|discriminate].
    injection H as _ <- _ _. solve_nt.
  - destruct (tile_map_lookup carry_map ssa_id); [|discriminate].
    injection H as _ <- _ _. exact tile_ops_no_transpose_nil.
  - destruct (floating_format_to_tile_dtype fmt); [|discriminate].
    destruct (tile_map_lookup buf_map buf_pos); [|discriminate].
    injection H as _ <- _ _. exact tile_ops_no_transpose_nil.
  - destruct (floating_format_to_tile_dtype src); [|discriminate].
    destruct (floating_format_to_tile_dtype dst); [|discriminate].
    destruct (lower_scalar_expr_to_tile_ops tile_p tile_f buf_map carry_map n e)
      as [[[[xt xo] xtm] xn]|] eqn:Ex; [|discriminate].
    injection H as _ <- _ _.
    solve_nt; eapply IHe; exact Ex.
  - destruct (lower_scalar_expr_to_tile_ops tile_p tile_f buf_map carry_map n e)
      as [[[[xt xo] xtm] xn]|] eqn:Ex; [|discriminate].
    destruct op; try discriminate;
      injection H as _ <- _ _;
      solve_nt; eapply IHe; exact Ex.
  - assert (Hboth :
      match lower_scalar_expr_to_tile_ops tile_p tile_f buf_map carry_map n e1 with
      | None => None
      | Some (a_tid, ops_a, temps_a, n1) =>
          match lower_scalar_expr_to_tile_ops tile_p tile_f buf_map carry_map n1 e2 with
          | None => None
          | Some (b_tid, ops_b, temps_b, n2) =>
              Some (n2,
                    ops_a ++ ops_b ++
                    [ ToAllocTile n2 (mk_tile_shape tile_p tile_f TileF32) true;
                      ToElemBinary n2 a_tid b_tid (bound_bin_to_tile_bin op) tile_p tile_f TileF32 ] ++
                    map ToFreeTile (temps_b ++ temps_a),
                    [n2], S n2)
          end
      end = Some (res_tid, ops, temps, n') ->
      tile_ops_no_transpose ops).
    { intro Hb.
      destruct (lower_scalar_expr_to_tile_ops tile_p tile_f buf_map carry_map n e1)
        as [[[[at0 ao] atm] an]|] eqn:Ea; [|discriminate].
      destruct (lower_scalar_expr_to_tile_ops tile_p tile_f buf_map carry_map an e2)
        as [[[[bt bo] btm] bn]|] eqn:Eb; [|discriminate].
      injection Hb as _ <- _ _.
      solve_nt; [eapply IHe1; exact Ea | eapply IHe2; exact Eb]. }
    destruct e2 eqn:Ee2;
    [ destruct (floating_format_to_tile_dtype fmt); [|discriminate];
      destruct (lower_scalar_expr_to_tile_ops tile_p tile_f buf_map carry_map n e1)
        as [[[[at0 ao] atm] an]|] eqn:Ea; [|discriminate];
      injection H as _ <- _ _;
      solve_nt; eapply IHe1; exact Ea
    | .. ].
    all:
        destruct e1 eqn:Ee1;
        [ destruct (bound_bin_commutativeb op);
          [ match type of H with
            | match floating_format_to_tile_dtype ?f with
              | Some _ => match ?r with _ => _ end
              | None => _
              end = _ =>
                destruct (floating_format_to_tile_dtype f); [|discriminate];
                destruct r as [[[[bt bo] btm] bn]|] eqn:Eb; [|discriminate]
            end;
            injection H as _ <- _ _;
            solve_nt; eapply IHe2; exact Eb
          | exact (Hboth H) ]
        | exact (Hboth H) | exact (Hboth H) | exact (Hboth H) | exact (Hboth H)
        | exact (Hboth H) | exact (Hboth H) | exact (Hboth H) | exact (Hboth H) ].
  - destruct (lower_scalar_expr_to_tile_ops tile_p tile_f buf_map carry_map n e1)
      as [[[[at0 ao] atm] an]|] eqn:Ea; [|discriminate].
    destruct (lower_scalar_expr_to_tile_ops tile_p tile_f buf_map carry_map an e2)
      as [[[[bt bo] btm] bn]|] eqn:Eb; [|discriminate].
    destruct (lower_scalar_expr_to_tile_ops tile_p tile_f buf_map carry_map (S bn) e3)
      as [[[[ct co] ctm] cn]|] eqn:Ec; [|discriminate].
    injection H as _ <- _ _.
    solve_nt; [eapply IHe1; exact Ea | eapply IHe2; exact Eb | eapply IHe3; exact Ec].
  - destruct (bool_expr_refs_boundb buf_map carry_map cond); [|discriminate].
    destruct (lower_scalar_expr_to_tile_ops tile_p tile_f buf_map carry_map n e1)
      as [[[[yt yo] ytm] yn]|] eqn:Ey; [|discriminate].
    destruct (lower_scalar_expr_to_tile_ops tile_p tile_f buf_map carry_map yn e2)
      as [[[[nt no] ntm] nn]|] eqn:En; [|discriminate].
    injection H as _ <- _ _.
    solve_nt; [eapply IHe1; exact Ey | eapply IHe2; exact En].
Qed.

(** Every verified schedule pass preserves absence of [ToTranspose] ops. *)

Local Lemma pass_pack_no_transpose : forall ops,
  tile_ops_no_transpose ops ->
  tile_ops_no_transpose (pass_pack_partitions_128 ops).
Proof.
  intros ops Hno target Hin.
  unfold pass_pack_partitions_128 in Hin.
  remember (map pass_pack_partitions_128_op ops) as mapped eqn:Em.
  revert ops Em Hno.
  induction Hin as [ops' Hmem | trip body ops' Hfor Hsub IH]; intros ops Em Hno; subst.
  - apply in_map_iff in Hmem as [orig [Heq Hin0]].
    specialize (Hno orig (ToInHere orig ops Hin0)).
    destruct orig; cbn in Heq; subst target;
      try (intros ? ? ? ? ? ? ? Hd; discriminate).
    exfalso. eapply Hno; reflexivity.
  - apply in_map_iff in Hfor as [orig [Heq Hin0]].
    destruct orig; cbn in Heq; try discriminate.
    injection Heq as <- <-.
    eapply IH; [reflexivity|].
    intros op Hop. apply Hno. eapply ToInFor; eassumption.
Qed.

Local Lemma fuse_exp_scale_flat_no_transpose_aux : forall n ops,
  (length ops <= n)%nat ->
  tile_ops_no_transpose ops ->
  tile_ops_no_transpose (fuse_exp_scale_flat ops).
Proof.
  induction n as [|n IH]; intros [|op rest] Hlen Hno; cbn in *; try lia;
    try exact tile_ops_no_transpose_nil.
  assert (Hrest : tile_ops_no_transpose rest).
  { intros t Ht. apply Hno. inversion Ht; subst.
    - constructor; right; assumption.
    - eapply ToInFor; [right; eassumption | assumption]. }
  assert (Hop_nt : tile_op_is_not_transpose op).
  { apply Hno; constructor; left; reflexivity. }
  assert (Hop_for : forall trip body, op = ToFor trip body -> tile_ops_no_transpose body).
  { intros trip body -> t Ht. apply Hno. eapply ToInFor; [left; reflexivity | exact Ht]. }
  destruct op; try (apply tile_ops_no_transpose_cons; [exact Hop_nt | exact Hop_for | apply IH; [lia | exact Hrest]]).
  destruct op0; try (apply tile_ops_no_transpose_cons; [exact Hop_nt | exact Hop_for | apply IH; [lia | exact Hrest]]).
  destruct op1_opt; try (apply tile_ops_no_transpose_cons; [exact Hop_nt | exact Hop_for | apply IH; [lia | exact Hrest]]).
  destruct rest as [|op2 rest'];
    try (apply tile_ops_no_transpose_cons; [exact Hop_nt | exact Hop_for | apply IH; [lia | exact Hrest]]).
  destruct op2; try (apply tile_ops_no_transpose_cons; [exact Hop_nt | exact Hop_for | apply IH; [lia | exact Hrest]]).
  destruct lop; try (apply tile_ops_no_transpose_cons; [exact Hop_nt | exact Hop_for | apply IH; [lia | exact Hrest]]).
  destruct scale_num as [|[| |]|]; try (apply tile_ops_no_transpose_cons; [exact Hop_nt | exact Hop_for | apply IH; [lia | exact Hrest]]).
  destruct scale_den as [|[| |]|]; try (apply tile_ops_no_transpose_cons; [exact Hop_nt | exact Hop_for | apply IH; [lia | exact Hrest]]).
  destruct (Nat.eqb dst_tid src_tid0 && Nat.eqb p p0 && Nat.eqb f f0 && (0 <? c0_den)%Z).
  - apply tile_ops_no_transpose_cons;
      [intros ? ? ? ? ? ? ? Hd; discriminate | intros ? ? Hd; discriminate |].
    apply IH; [cbn [length] in Hlen; lia|].
    intros t Ht. apply Hrest.
    inversion Ht; subst; [constructor; right; assumption | eapply ToInFor; [right; eassumption | assumption]].
  - apply tile_ops_no_transpose_cons; [exact Hop_nt | exact Hop_for | apply IH; [lia | exact Hrest]].
Qed.

Local Lemma fuse_exp_scale_flat_no_transpose : forall ops,
  tile_ops_no_transpose ops ->
  tile_ops_no_transpose (fuse_exp_scale_flat ops).
Proof.
  intros ops Hno. eapply fuse_exp_scale_flat_no_transpose_aux; [apply Nat.le_refl | exact Hno].
Qed.

Local Lemma pass_fuse_exp_scale_op_no_transpose : forall op,
  tile_op_is_not_transpose op ->
  (forall trip body, op = ToFor trip body -> tile_ops_no_transpose body) ->
  tile_op_is_not_transpose (pass_fuse_exp_scale_op op) /\
  (forall trip body, pass_fuse_exp_scale_op op = ToFor trip body -> tile_ops_no_transpose body).
Proof.
  fix IH 1.
  intros op Hop Hfor.
  destruct op; cbn;
    try (split; [exact Hop | intros ? ? Hd; discriminate]).
  split; [intros ? ? ? ? ? ? ? Hd; discriminate|].
  intros trip b Heq. injection Heq as <- <-.
  apply fuse_exp_scale_flat_no_transpose.
  assert (Hbody : tile_ops_no_transpose body) by (apply Hfor with trip_count; reflexivity).
  clear Hfor Hop.
  induction body as [|hd tl IHl]; cbn; [exact tile_ops_no_transpose_nil|].
  assert (Hhd : tile_op_is_not_transpose hd) by (apply Hbody; constructor; left; reflexivity).
  assert (Hhd_for : forall tr bd, hd = ToFor tr bd -> tile_ops_no_transpose bd).
  { intros tr bd -> t Ht. apply Hbody. eapply ToInFor; [left; reflexivity | exact Ht]. }
  destruct (IH hd Hhd Hhd_for) as [H1 H2].
  apply tile_ops_no_transpose_cons; [exact H1 | exact H2 |].
  apply IHl. intros t Ht. apply Hbody.
  inversion Ht; subst; [constructor; right; assumption | eapply ToInFor; [right; eassumption | assumption]].
Qed.

Local Lemma pass_fuse_exp_scale_no_transpose : forall ops,
  tile_ops_no_transpose ops ->
  tile_ops_no_transpose (pass_fuse_exp_scale ops).
Proof.
  intros ops Hno. unfold pass_fuse_exp_scale.
  apply fuse_exp_scale_flat_no_transpose.
  induction ops as [|op rest IH]; cbn; [exact tile_ops_no_transpose_nil|].
  assert (Hop : tile_op_is_not_transpose op) by (apply Hno; constructor; left; reflexivity).
  assert (Hfor : forall tr bd, op = ToFor tr bd -> tile_ops_no_transpose bd).
  { intros tr bd -> t Ht. apply Hno. eapply ToInFor; [left; reflexivity | exact Ht]. }
  destruct (pass_fuse_exp_scale_op_no_transpose op Hop Hfor) as [H1 H2].
  apply tile_ops_no_transpose_cons; [exact H1 | exact H2 |].
  apply IH. intros t Ht. apply Hno.
  inversion Ht; subst; [constructor; right; assumption | eapply ToInFor; [right; eassumption | assumption]].
Qed.

Local Lemma pass_offload_no_transpose : forall ops,
  tile_ops_no_transpose ops ->
  tile_ops_no_transpose (pass_offload_ve_to_se ops).
Proof.
  intros ops Hno target Hin.
  unfold pass_offload_ve_to_se in Hin.
  remember (map pass_offload_ve_to_se_op ops) as mapped eqn:Em.
  revert ops Em Hno.
  induction Hin as [ops' Hmem | trip body ops' Hfor Hsub IH]; intros ops Em Hno; subst.
  - apply in_map_iff in Hmem as [orig [Heq Hin0]].
    specialize (Hno orig (ToInHere orig ops Hin0)).
    destruct orig; cbn in Heq; subst target;
      try (intros ? ? ? ? ? ? ? Hd; discriminate).
    exfalso. eapply Hno; reflexivity.
  - apply in_map_iff in Hfor as [orig [Heq Hin0]].
    destruct orig; cbn in Heq; try discriminate.
    injection Heq as <- <-.
    eapply IH; [reflexivity|].
    intros op Hop. apply Hno. eapply ToInFor; eassumption.
Qed.

Local Lemma pass_dual_drain_no_transpose : forall split ops,
  tile_ops_no_transpose ops ->
  tile_ops_no_transpose (pass_dual_engine_drain split ops).
Proof.
  intros split ops Hno target Hin.
  unfold pass_dual_engine_drain in Hin.
  remember (map (pass_dual_engine_drain_op split) ops) as mapped eqn:Em.
  revert ops Em Hno.
  induction Hin as [ops' Hmem | trip body ops' Hfor Hsub IH]; intros ops Em Hno; subst.
  - apply in_map_iff in Hmem as [orig [Heq Hin0]].
    specialize (Hno orig (ToInHere orig ops Hin0)).
    destruct orig; cbn in Heq; subst target;
      try (intros ? ? ? ? ? ? ? Hd; discriminate).
    exfalso. eapply Hno; reflexivity.
  - apply in_map_iff in Hfor as [orig [Heq Hin0]].
    destruct orig; cbn in Heq; try discriminate.
    injection Heq as <- <-.
    eapply IH; [reflexivity|].
    intros op Hop. apply Hno. eapply ToInFor; eassumption.
Qed.

Local Lemma pass_fp8_split_op_no_transpose : forall op,
  tile_op_is_not_transpose op ->
  (forall trip body, op = ToFor trip body -> tile_ops_no_transpose body) ->
  tile_ops_no_transpose (pass_fp8_double_row_split_op op).
Proof.
  fix IH 1.
  intros op Hop Hfor.
  destruct op; cbn [pass_fp8_double_row_split_op];
    try (apply tile_ops_no_transpose_cons;
         [exact Hop | intros ? ? Hd; discriminate | exact tile_ops_no_transpose_nil]).
  - destruct in_dt;
      try (apply tile_ops_no_transpose_cons;
           [intros ? ? ? ? ? ? ? Hd; discriminate | intros ? ? Hd; discriminate | exact tile_ops_no_transpose_nil]).
    destruct (Nat.ltb 128 k && Nat.leb k 256);
      repeat (apply tile_ops_no_transpose_cons;
              [intros ? ? ? ? ? ? ? Hd; discriminate | intros ? ? Hd; discriminate |]);
      exact tile_ops_no_transpose_nil.
  - apply tile_ops_no_transpose_cons;
      [intros ? ? ? ? ? ? ? Hd; discriminate | | exact tile_ops_no_transpose_nil].
    intros trip b Heq. injection Heq as <- <-.
    assert (Hbody : tile_ops_no_transpose body) by (apply Hfor with trip_count; reflexivity).
    clear Hfor Hop.
    induction body as [|hd tl IHl]; cbn; [exact tile_ops_no_transpose_nil|].
    apply tile_ops_no_transpose_app.
    + apply IH; [apply Hbody; constructor; left; reflexivity|].
      intros tr bd -> t Ht. apply Hbody. eapply ToInFor; [left; reflexivity | exact Ht].
    + apply IHl. intros t Ht. apply Hbody.
      inversion Ht; subst; [constructor; right; assumption | eapply ToInFor; [right; eassumption | assumption]].
Qed.

Local Lemma pass_fp8_split_no_transpose : forall ops,
  tile_ops_no_transpose ops ->
  tile_ops_no_transpose (pass_fp8_double_row_split ops).
Proof.
  intros ops Hno. unfold pass_fp8_double_row_split.
  induction ops as [|op rest IH]; cbn; [exact tile_ops_no_transpose_nil|].
  apply tile_ops_no_transpose_app.
  - apply pass_fp8_split_op_no_transpose;
      [apply Hno; constructor; left; reflexivity|].
    intros tr bd -> t Ht. apply Hno. eapply ToInFor; [left; reflexivity | exact Ht].
  - apply IH. intros t Ht. apply Hno.
    inversion Ht; subst; [constructor; right; assumption | eapply ToInFor; [right; eassumption | assumption]].
Qed.

Theorem apply_tile_schedule_passes_preserves_no_transpose : forall sched ops,
  tile_ops_no_transpose ops ->
  tile_ops_no_transpose (apply_tile_schedule_passes sched ops).
Proof.
  intros sched ops Hno.
  unfold apply_tile_schedule_passes.
  assert (H1 : tile_ops_no_transpose (if tss_pack_128 sched then pass_pack_partitions_128 ops else ops)).
  { destruct (tss_pack_128 sched); [apply pass_pack_no_transpose |]; exact Hno. }
  set (ops1 := if tss_pack_128 sched then pass_pack_partitions_128 ops else ops) in *.
  assert (H2 : tile_ops_no_transpose (if tss_fuse_exp_scale sched then pass_fuse_exp_scale ops1 else ops1)).
  { destruct (tss_fuse_exp_scale sched); [apply pass_fuse_exp_scale_no_transpose |]; exact H1. }
  set (ops2 := if tss_fuse_exp_scale sched then pass_fuse_exp_scale ops1 else ops1) in *.
  assert (H3 : tile_ops_no_transpose (if tss_offload_ve_to_se sched then pass_offload_ve_to_se ops2 else ops2)).
  { destruct (tss_offload_ve_to_se sched); [apply pass_offload_no_transpose |]; exact H2. }
  set (ops3 := if tss_offload_ve_to_se sched then pass_offload_ve_to_se ops2 else ops2) in *.
  assert (H4 : tile_ops_no_transpose
                 (match tss_dual_engine_split sched with
                  | Some split => pass_dual_engine_drain split ops3
                  | None => ops3
                  end)).
  { destruct (tss_dual_engine_split sched); [apply pass_dual_drain_no_transpose |]; exact H3. }
  set (ops4 := match tss_dual_engine_split sched with
               | Some split => pass_dual_engine_drain split ops3
               | None => ops3
               end) in *.
  destruct (tss_fp8_double_row sched); [apply pass_fp8_split_no_transpose |]; exact H4.
Qed.

(** When [bc_lhs_transposed c = true], lowering [BoundContraction c] emits
    zero LHS [ToTranspose] ops on every architecture and schedule. *)
Theorem lower_contraction_elides_transpose_when_pretransposed :
  forall arch pol sched c ts,
    bc_lhs_transposed c = true ->
    lower_bound_scf_stage arch pol sched (BoundContraction c) = Some ts ->
    forall op,
      tile_op_in_ops op (tst_body ts) ->
      forall d tb s r c0 dt be, op <> ToTranspose d tb s r c0 dt be.
Proof.
  intros arch pol sched c ts Hpre Hlow.
  unfold lower_bound_scf_stage in Hlow.
  destruct (tile_schedule_target_legalb arch sched); [|discriminate].
  unfold lower_bound_contraction_raw in Hlow.
  destruct ((0 <? bc_batch c)%Z && (0 <? bc_n_q_heads c)%Z && (0 <? bc_n_kv_heads c)%Z &&
            (0 <? bc_m c)%Z && (0 <? bc_n c)%Z && (0 <? bc_k c)%Z); [|discriminate].
  destruct (floating_format_to_tile_dtype (bc_lhs_dtype c)) as [lhs_dt|]; [|discriminate].
  destruct (floating_format_to_tile_dtype (bc_rhs_dtype c)) as [rhs_dt|]; [|discriminate].
  destruct (floating_format_to_tile_dtype (bc_out_dtype c)) as [out_dt|]; [|discriminate].
  rewrite Hpre in Hlow. rewrite Bool.andb_false_r in Hlow.
  destruct (alloc_and_load_bufs _ 4%nat (bc_epilogue_extra_reads c)) as [[emap eops] en] eqn:Eextra.
  destruct (lower_scalar_expr_to_tile_ops _ _ emap _ en (bsd_expr (bc_epilogue c)))
    as [[[[et eo] etm] en']|] eqn:Eepi; [|discriminate].
  cbv zeta in Hlow.
  match type of Hlow with
  | (if tile_stage_policy_okb pol ?cand then Some ?cand else None) = Some ts =>
      destruct (tile_stage_policy_okb pol cand); [|discriminate];
      injection Hlow as <-
  end.
  cbn [tst_body].
  apply apply_tile_schedule_passes_preserves_no_transpose.
  assert (Hextra_nt : tile_ops_no_transpose eops)
    by (eapply alloc_and_load_bufs_no_transpose; exact Eextra).
  assert (Hepi_nt : tile_ops_no_transpose eo)
    by (eapply lower_scalar_expr_no_transpose; exact Eepi).
  assert (Hkstep : forall acc,
    tile_ops_no_transpose
      ([ ToHbmLoad 0%nat (bc_lhs_buf c)
           (trn_safe_k_shape arch
              (clamped_tile_dim (Z.to_nat (bc_k c)) (arch_tile_k_max arch sched lhs_dt))
              (clamped_tile_dim (Z.to_nat (bc_m c)) (arch_tile_p_max arch)) lhs_dt) true;
         ToHbmLoad 1%nat (bc_rhs_buf c)
           (trn_safe_k_shape arch
              (clamped_tile_dim (Z.to_nat (bc_k c)) (arch_tile_k_max arch sched lhs_dt))
              (clamped_tile_dim (Z.to_nat (bc_n c)) (arch_tile_f_max arch)) rhs_dt) true ] ++
       [] ++
       [ ToContraction 0%Z 0%nat 1%nat
           (clamped_tile_dim (Z.to_nat (bc_m c)) (arch_tile_p_max arch))
           (clamped_tile_dim (Z.to_nat (bc_k c)) (arch_tile_k_max arch sched lhs_dt))
           (clamped_tile_dim (Z.to_nat (bc_n c)) (arch_tile_f_max arch)) lhs_dt acc ])).
  { intro acc. solve_nt. }
  destruct (length (tile_peel_chunks (Z.to_nat (bc_k c))
              (clamped_tile_dim (Z.to_nat (bc_k c)) (arch_tile_k_max arch sched lhs_dt))))
    as [|[|krem]];
    solve_nt.
  apply tile_ops_no_transpose_cons;
    [intros ? ? ? ? ? ? ? Hd; discriminate | | solve_nt].
  intros tr bd Heq. injection Heq as <- <-. apply Hkstep.
Qed.

(** ** 6. Zero-Premise LUT/VPU Domain Discharge Theorems ([trn1] & [tpu_v5e]) *)

Section RowReduceDomainDischarge.
Open Scope Z_scope.

(** Zero-premise [RowNormSumSq] [rsqrt] domain discharge on both AWS Trainium
    ([trn1_lut_params TrnActRsqrt]) and Google TPU ([tpu_vpu_params TpuVpuRsqrt]):
    for any non-empty bounded row [xs] and [eps > 0],
    [mean(x_i^2) + eps >= eps > 0] lies strictly inside both hardware domains. *)
Theorem tile_row_norm_sum_sq_rsqrt_domain_discharge :
  forall scale B eps_scaled xs,
    0 < scale ->
    0 <= B ->
    0 < eps_scaled ->
    xs <> [] ->
    scale * scale <= eps_scaled * 1000000 ->
    B * B + eps_scaled <= 1000000 * (scale * scale) ->
    Forall (fun x => Z.abs x <= B) xs ->
    let n := Z.of_nat (length xs) in
    let num := trn_sum_squares xs + n * eps_scaled in
    let den := n * (scale * scale) in
    n * eps_scaled <= num /\
    0 < num /\
    0 < den /\
    trn_in_domain_q (trn1_lut_params TrnActRsqrt) num den /\
    tpu_in_domain_q (tpu_vpu_params TpuVpuRsqrt) num den.
Proof.
  intros scale B eps_scaled xs Hscale HB Heps Hne Hlo Hhi Hall n num den.
  assert (Hn : 0 < n).
  { subst n. destruct xs; [contradiction | cbn; lia]. }
  assert (Hsum_nn : 0 <= trn_sum_squares xs).
  { clear -Hall. induction Hall as [|x rest _ _ IH]; unfold trn_sum_squares in *; cbn; nia. }
  assert (Hsum_eq : trn_sum_squares xs = tpu_sum_squares xs).
  { clear. induction xs as [|x rest IH]; cbn; [reflexivity | unfold trn_sum_squares, tpu_sum_squares in *; cbn; lia]. }
  split; [subst num; lia|].
  split; [subst num; nia|].
  split; [subst den; nia|].
  split.
  - subst num den n.
    apply (trn_rmsnorm_denom_in_rsqrt_domain (trn1_lut_params TrnActRsqrt)
             scale B eps_scaled xs Hscale HB Heps Hne);
      try exact Hall;
      cbn [trn1_lut_params tde_lo_num tde_lo_den tde_hi_num tde_hi_den]; lia.
  - subst num den n. rewrite Hsum_eq.
    apply (tpu_rmsnorm_denom_in_tpu_vpu_rsqrt_domain scale B eps_scaled xs);
      assumption.
Qed.

(** Zero-premise [RowSoftmax] [reciprocal] domain discharge on both AWS Trainium
    ([trn1_lut_params TrnActRecipVector]) and Google TPU ([tpu_vpu_params TpuVpuRecip]):
    for any non-empty max-shifted score row [x0 :: xs] with [N <= 1_000_000],
    the row exponential sum [l_i] satisfies [1 <= l_i / scale <= N] and lies
    strictly inside both hardware reciprocal domains. *)
Theorem tile_row_softmax_recip_domain_discharge :
  forall scale (exp_scaled : Z -> Z) x0 xs,
    0 < scale ->
    Z.of_nat (length (x0 :: xs)) <= 1000000 ->
    exp_scaled 0 = scale ->
    (forall d, d <= 0 -> 0 <= exp_scaled d <= scale) ->
    let m := trn_row_max x0 xs in
    let exp_terms := map (fun s => exp_scaled (s - m)) (x0 :: xs) in
    let l_i := fold_right Z.add 0 exp_terms in
    scale <= l_i /\
    l_i <= Z.of_nat (length (x0 :: xs)) * scale /\
    trn_in_domain_q (trn1_lut_params TrnActRecipVector) l_i scale /\
    tpu_in_domain_q (tpu_vpu_params TpuVpuRecip) l_i scale.
Proof.
  intros scale exp_scaled x0 xs Hscale Hlen Hexp0 Hexp_bnd m exp_terms l_i.
  assert (Htrn : trn_in_domain_q (trn1_lut_params TrnActRecipVector) l_i scale).
  { subst l_i exp_terms m.
    apply trn_bmm_softmax_sum_in_trn1_reciprocal_domain; assumption. }
  assert (Hge_all : Forall (fun s => s <= m) (x0 :: xs)).
  { subst m. clear. unfold trn_row_max.
    induction xs as [|y ys IH]; cbn [fold_right].
    - constructor; [lia | constructor].
    - inversion IH as [|? ? Hx0 Hys]; subst.
      constructor; [pose proof (Z.le_max_r y (fold_right Z.max x0 ys)); lia|].
      constructor; [apply Z.le_max_l|].
      apply Forall_forall. intros s Hs.
      rewrite Forall_forall in Hys. specialize (Hys s Hs).
      pose proof (Z.le_max_r y (fold_right Z.max x0 ys)). lia. }
  assert (Hatt : Exists (fun s => s = m) (x0 :: xs)).
  { subst m. clear. unfold trn_row_max.
    induction xs as [|y ys IH]; cbn [fold_right].
    - left. reflexivity.
    - destruct (Z.max_dec y (fold_right Z.max x0 ys)) as [Hmax|Hmax]; rewrite Hmax.
      + right. left. reflexivity.
      + inversion IH as [? ? Heq | ? ? Hex]; subst.
        * left. exact Heq.
        * right. right. exact Hex. }
  assert (Hall_terms : Forall (fun t => 0 <= t <= scale) exp_terms).
  { subst exp_terms. apply Forall_map.
    eapply Forall_impl; [|exact Hge_all].
    intros s Hs. cbn beta in Hs. apply Hexp_bnd. lia. }
  assert (Hex_terms : Exists (fun t => t = scale) exp_terms).
  { subst exp_terms. apply Exists_map.
    eapply Exists_impl; [|exact Hatt].
    intros s Hs. cbn beta in Hs. rewrite Hs, Z.sub_diag. exact Hexp0. }
  assert (Hlb : scale <= l_i).
  { subst l_i. clear -Hall_terms Hex_terms.
    induction Hall_terms as [|t rest Ht Hrest IH];
      inversion Hex_terms as [? ? Heq | ? ? Hex']; subst; cbn [fold_right].
    - assert (0 <= fold_right Z.add 0 rest).
      { clear -Hrest. induction Hrest; cbn; lia. }
      lia.
    - specialize (IH Hex'). lia. }
  assert (Hub : l_i <= Z.of_nat (length (x0 :: xs)) * scale).
  { replace (length (x0 :: xs)) with (length exp_terms) by (subst exp_terms; apply length_map).
    subst l_i. clear -Hscale Hall_terms.
    induction Hall_terms as [|t rest Ht Hrest IH]; cbn [fold_right length]; [lia|].
    rewrite Nat2Z.inj_succ. nia. }
  split; [exact Hlb | split; [exact Hub | split; [exact Htrn |]]].
  subst l_i.
  refine (tpu_softmax_sum_in_tpu_vpu_reciprocal_domain scale exp_terms Hscale _ Hall_terms Hex_terms).
  subst exp_terms. rewrite length_map. exact Hlen.
Qed.

End RowReduceDomainDischarge.
