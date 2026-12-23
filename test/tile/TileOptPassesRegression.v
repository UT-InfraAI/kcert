(** * Compile-Time [vm_compute] Regression & Negative-Control Suite for
      [TileOptPasses].

    Exercises EVERY ONE of the 9 generic optimization passes, target schedule
    passes, and the composed [run_tile_opt_pipeline], verifying allocator
    acceptance via [allocate_trn_tile_program] / [allocate_tpu_tile_program] /
    [allocate_tile_program]:
    1. Unit loop unrolling (1-trip [ki] -> [TamOverwrite], 0 loops; 0-trip deleted)
    2. Aligned bound specialization ([min(128, 256 - mi*128)] -> [128], constant
       [TsIf (128 < 128)] eliminated; unaligned [200] preserved)
    3. Reuse loop order swap (pre-transposed GEMM flips [mi/ni] -> [ni/mi];
       non-transposed keeps [mi/ni]; SwiGLU flips [mi/ni] -> [ni/mi]; TPU no-op)
    4. LICM + Trainium N-D K-strip promotion (hoists [w_s]/[w_b]; promotes
       [B_strip] to 3D [[k_tiles; 512]]; promotes [A_t_strip] with pre-drained
       transpose freeing PSUM bank 7; allocator accepted)
    5. Unroll-and-jam (2x2 superblock emits ["psum_00"]..["psum_11"] and passes
       [allocate_trn_tile_program TrnNCv2]; 4x2 uses 8 banks; Mode B [q_unroll=2]
       shares K/V load; TPU identity)
    6. Copy/slice elimination + drain+copy folding + dead-tile coalescing
       (drops redundant copy, forwards Trainium slice, collapses AdamW temp chain,
       never drops type-converting cast; allocator accepted)
    7. Peephole fusion ([ActReduce(Square)], [ActReduce(Exp, Some neg_m)] with
       optional BF16 cast fusion, [exp_scale], [rsqrt], VE scaled PSUM drain,
       sound single causal mask positive & Review Fix B6 negative control, AND
       [TilePolicyExact] negative test confirming zero [TsActReduce] introduced)
    8. Alloc sinking BEFORE peel + first-iter peeling (sinks inner-loop SBUF
       allocs, never into [TsIf], peels iter 0 with fresh [tid'], eliminates all
       [TamOnLoopIv], passes [allocate_trn_tile_program TrnNCv2]; TPU keeps
       top-level allocs and passes [allocate_tpu_tile_program TpuV5e])
    9. Dual-engine drain (skips [scale_opt = Some _], splits [scale_opt = None]
       at [split < 8], preserves [use_se] for [split = 64]), VE->SE offload
       (offloads [TileLutRecip] & eligible ops, keeps [Copy]/[Cast] on VE),
       and end-to-end [run_tile_opt_pipeline] with [sbuf_ssa_unpin] invariance. *)

From Stdlib Require Import ZArith.ZArith Strings.String Lists.List
  Arith.PeanoNat Bool.Bool.
From Kcert.Spec.target Require Import TrnScratchpad TpuScratchpad.
From Kcert.Analyses.tile Require Import
  ScratchpadTileIR TileSchedulePasses TileProgramIR TileProgramAlloc TileOptPasses.
Import ListNotations.
Local Open Scope Z_scope.

(** ** 1. Inspection Helpers *)

Definition mk_tp (arch : string) (lnc : Z) (decls : list tile_hbm_decl)
    (body : list tile_stmt) : tile_program :=
  mk_tile_program "reg_k"%string arch decls [] ["out"%string] [] [] [] lnc false body.

Definition is_some_opt {A : Type} (o : option A) : bool :=
  match o with Some _ => true | None => false end.

Fixpoint count_stmts_matching (pred : tile_stmt -> bool) (stmts : list tile_stmt) : nat :=
  let fix go_stmt (st : tile_stmt) {struct st} : nat :=
    let fix go_list (xs : list tile_stmt) {struct xs} : nat :=
      match xs with
      | [] => 0%nat
      | s :: rest => (go_stmt s + go_list rest)%nat
      end in
    let self := if pred st then 1%nat else 0%nat in
    match st with
    | TsFor _ _ _ _ _ body => (self + go_list body)%nat
    | TsIf _ tb eb => (self + go_list tb + go_list eb)%nat
    | _ => self
    end in
  match stmts with
  | [] => 0%nat
  | s :: rest => (go_stmt s + count_stmts_matching pred rest)%nat
  end.

Definition count_loops (stmts : list tile_stmt) : nat :=
  count_stmts_matching (fun s => match s with TsFor _ _ _ _ _ _ => true | _ => false end) stmts.

Definition count_ifs (stmts : list tile_stmt) : nat :=
  count_stmts_matching (fun s => match s with TsIf _ _ _ => true | _ => false end) stmts.

Definition count_allocs (stmts : list tile_stmt) : nat :=
  count_stmts_matching (fun s => match s with TsAllocTile _ _ _ _ _ _ => true | _ => false end) stmts.

Definition count_copies (stmts : list tile_stmt) : nat :=
  count_stmts_matching
    (fun s => match s with TsElemUnaryExact _ _ TileUnaryCopy _ _ => true | _ => false end)
    stmts.

Definition count_hbm_loads (stmts : list tile_stmt) : nat :=
  count_stmts_matching (fun s => match s with TsHbmLoad _ _ _ _ _ => true | _ => false end) stmts.

Definition count_transposes (stmts : list tile_stmt) : nat :=
  count_stmts_matching (fun s => match s with TsTranspose _ _ _ _ _ _ _ _ => true | _ => false end) stmts.

Definition count_act_reduce (stmts : list tile_stmt) : nat :=
  count_stmts_matching (fun s => match s with TsActReduce _ _ _ _ _ _ => true | _ => false end) stmts.

Definition count_causal_masks (stmts : list tile_stmt) : nat :=
  count_stmts_matching (fun s => match s with TsCausalMask _ _ _ _ _ => true | _ => false end) stmts.

Definition count_tam_on_iv (stmts : list tile_stmt) : nat :=
  count_stmts_matching
    (fun s => match s with TsContraction _ _ _ _ _ _ _ _ (TamOnLoopIv _) _ => true | _ => false end)
    stmts.

Definition count_tam_overwrite (stmts : list tile_stmt) : nat :=
  count_stmts_matching
    (fun s => match s with TsContraction _ _ _ _ _ _ _ _ TamOverwrite _ => true | _ => false end)
    stmts.

Definition count_tam_accum (stmts : list tile_stmt) : nat :=
  count_stmts_matching
    (fun s => match s with TsContraction _ _ _ _ _ _ _ _ TamAccum _ => true | _ => false end)
    stmts.

Definition has_accum_named (nm : string) (stmts : list tile_stmt) : bool :=
  Nat.ltb 0%nat
    (count_stmts_matching
       (fun s => match s with TsAllocAccum _ n _ _ => String.eqb n nm | _ => false end)
       stmts).

Definition has_3d_strip_alloc (f0 f1 : nat) (stmts : list tile_stmt) : bool :=
  Nat.ltb 0%nat
    (count_stmts_matching
       (fun s => match s with
                 | TsAllocTile _ _ _ [d0; d1] _ _ => Nat.eqb d0 f0 && Nat.eqb d1 f1
                 | _ => false
                 end)
       stmts).

Definition outer_inner_loop_ivs (stmts : list tile_stmt) : option (string * string) :=
  match stmts with
  | TsFor iv1 _ _ _ _ body :: _ =>
      let fix find_for (xs : list tile_stmt) : option string :=
        match xs with
        | [] => None
        | TsFor iv2 _ _ _ _ _ :: _ => Some iv2
        | _ :: rest => find_for rest
        end in
      match find_for body with
      | Some iv2 => Some (iv1, iv2)
      | None => None
      end
  | _ => None
  end.

Definition sched_with_sb (sm sn : nat) : tile_schedule_spec :=
  {| tss_superblock_m := sm;
     tss_superblock_n := sn;
     tss_double_buffer := true;
     tss_psum_banks := 8%nat;
     tss_hoist_readonly := false;
     tss_dual_engine_split := None;
     tss_offload_ve_to_se := false;
     tss_pack_128 := false;
     tss_fuse_exp_scale := false;
     tss_spmd_lnc2 := false;
     tss_fp8_double_row := false;
     tss_sbuf_ssa_unpin := false |}.

(** ** 2. Regression 1: Unit Loop Unrolling ([pass_unroll_unit_loops]) *)

Definition reg1_unit_and_zero_loops : tile_program :=
  mk_tp "nc_v2"%string 1 []
    [ TsAllocTile 0%nat "a"%string 128%nat [128%nat] TileBF16 false;
      TsAllocTile 1%nat "b"%string 128%nat [512%nat] TileBF16 false;
      TsAllocTile 2%nat "c"%string 128%nat [512%nat] TileF32 false;
      TsAllocAccum 0 "acc"%string 128%nat 512%nat;
      (* 0-trip loop must be deleted *)
      TsFor "dead"%string (TixConst 0) (TixConst 0) (TixConst 1) TlkParallel
        [ TsZeroTile 2%nat "c"%string ];
      (* 1-trip reduction loop must unroll with TamOnLoopIv "ki" -> TamOverwrite *)
      TsFor "ki"%string (TixConst 0) (TixConst 1) (TixConst 1) TlkReduce
        [ TsHbmLoad (tile_var_ref 0%nat "a"%string)
            (mk_tile_ref (TbrHbm 0%nat "A"%string) [TisIndex (TixVar "ki"%string)]) 128%nat 128%nat false;
          TsHbmLoad (tile_var_ref 1%nat "b"%string)
            (mk_tile_ref (TbrHbm 1%nat "B"%string) [TisIndex (TixVar "ki"%string)]) 128%nat 512%nat false;
          TsContraction 0 (accum_var_ref 0 "acc"%string)
            (tile_var_ref 0%nat "a"%string) (tile_var_ref 1%nat "b"%string)
            128%nat 128%nat 512%nat TileBF16 (TamOnLoopIv "ki"%string) false ];
      TsAccumDrain (tile_var_ref 2%nat "c"%string) 0 "acc"%string 128%nat 512%nat None false;
      TsFreeTile 2%nat; TsFreeTile 1%nat; TsFreeTile 0%nat ].

Theorem reg1_unroll_unit_loops_ok :
  let out := pass_unroll_unit_loops reg1_unit_and_zero_loops in
  Nat.eqb (count_loops (tp_body out)) 0%nat = true /\
  Nat.eqb (count_tam_on_iv (tp_body out)) 0%nat = true /\
  Nat.eqb (count_tam_overwrite (tp_body out)) 1%nat = true /\
  Nat.eqb (count_stmts_matching
             (fun s => match s with TsZeroTile _ _ => true | _ => false end)
             (tp_body out)) 0%nat = true /\
  is_some_opt (allocate_trn_tile_program TrnNCv2 out) = true.
Proof.
  vm_compute. repeat split; reflexivity.
Qed.

(** ** 3. Regression 2: Aligned Bound Specialization ([pass_specialize_aligned_bounds]) *)

Definition reg2_aligned_gemm_guard : tile_program :=
  mk_tp "nc_v2"%string 1 []
    [ TsFor "mi"%string (TixConst 0) (TixConst 2) (TixConst 1) TlkParallel
        [ TsLet "m0"%string (TixMul (TixVar "mi"%string) (TixConst 128));
          TsLet "m_len"%string
            (TixMin (TixConst 128) (TixSub (TixConst 256) (TixVar "m0"%string)));
          TsAllocTile 0%nat "a"%string 128%nat [128%nat] TileBF16 false;
          TsIf (TcondCmp TcmpLt (TixVar "m_len"%string) (TixConst 128))
            [ TsZeroTile 0%nat "a"%string ] [];
          TsHbmLoad
            (mk_tile_ref (TbrTile 0%nat "a"%string)
               [TisRange (TixConst 0) (TixVar "m_len"%string);
                TisRange (TixConst 0) (TixConst 128)])
            (mk_tile_ref (TbrHbm 0%nat "A"%string)
               [TisRange (TixVar "m0"%string) (TixAdd (TixVar "m0"%string) (TixVar "m_len"%string));
                TisRange (TixConst 0) (TixConst 128)])
            128%nat 128%nat false;
          TsFreeTile 0%nat ] ].

Definition reg2_unaligned_guard : tile_program :=
  mk_tp "nc_v2"%string 1 []
    [ TsFor "mi"%string (TixConst 0) (TixConst 2) (TixConst 1) TlkParallel
        [ TsLet "m0"%string (TixMul (TixVar "mi"%string) (TixConst 128));
          TsLet "m_len"%string
            (TixMin (TixConst 128) (TixSub (TixConst 200) (TixVar "m0"%string)));
          TsAllocTile 0%nat "a"%string 128%nat [128%nat] TileBF16 false;
          TsIf (TcondCmp TcmpLt (TixVar "m_len"%string) (TixConst 128))
            [ TsZeroTile 0%nat "a"%string ] [];
          TsFreeTile 0%nat ] ].

Theorem reg2_specialize_aligned_bounds_ok :
  let out_al := pass_specialize_aligned_bounds reg2_aligned_gemm_guard in
  let out_un := pass_specialize_aligned_bounds reg2_unaligned_guard in
  (* Aligned: TsIf eliminated, TsZeroTile eliminated, m_len folded to 128 in slice *)
  Nat.eqb (count_ifs (tp_body out_al)) 0%nat = true /\
  Nat.eqb (count_stmts_matching
             (fun s => match s with TsZeroTile _ _ => true | _ => false end)
             (tp_body out_al)) 0%nat = true /\
  Nat.eqb (count_stmts_matching
             (fun s => match s with
                       | TsHbmLoad dst _ _ _ _ =>
                           match tr_slices dst with
                           | [TisRange (TixConst 0) (TixConst 128);
                              TisRange (TixConst 0) (TixConst 128)] => true
                           | _ => false
                           end
                       | _ => false
                       end)
             (tp_body out_al)) 1%nat = true /\
  (* Unaligned 200: TsIf MUST be preserved *)
  Nat.eqb (count_ifs (tp_body out_un)) 1%nat = true.
Proof.
  vm_compute. repeat split; reflexivity.
Qed.

(** ** 4. Regression 3: Reuse Loop Order Selection ([pass_select_reuse_loop_order]) *)

Definition reg3_pretransposed_gemm : tile_program :=
  mk_tp "nc_v2"%string 1 []
    [ TsFor "mi"%string (TixConst 0) (TixConst 4) (TixConst 1) TlkParallel
        [ TsLet "m0"%string (TixMul (TixVar "mi"%string) (TixConst 128));
          TsFor "ni"%string (TixConst 0) (TixConst 2) (TixConst 1) TlkParallel
            [ TsLet "n0"%string (TixMul (TixVar "ni"%string) (TixConst 512));
              TsAllocAccum 0 "acc"%string 128%nat 512%nat;
              TsContraction 0 (accum_var_ref 0 "acc"%string)
                (tile_var_ref 0%nat "a"%string) (tile_var_ref 1%nat "b"%string)
                128%nat 128%nat 512%nat TileBF16 TamOverwrite false;
              TsAccumDrain (tile_var_ref 2%nat "c"%string) 0 "acc"%string 128%nat 512%nat None false ] ] ].

Definition reg3_nontransposed_gemm : tile_program :=
  mk_tp "nc_v2"%string 1 []
    [ TsFor "mi"%string (TixConst 0) (TixConst 4) (TixConst 1) TlkParallel
        [ TsLet "m0"%string (TixMul (TixVar "mi"%string) (TixConst 128));
          TsFor "ni"%string (TixConst 0) (TixConst 2) (TixConst 1) TlkParallel
            [ TsLet "n0"%string (TixMul (TixVar "ni"%string) (TixConst 512));
              TsHbmLoad (tile_var_ref 0%nat "a"%string)
                (mk_tile_ref (TbrHbm 0%nat "A"%string)
                   [TisRange (TixVar "m0"%string) (TixAdd (TixVar "m0"%string) (TixConst 128))])
                128%nat 128%nat false;
              TsTranspose 7 "tp"%string (tile_var_ref 3%nat "a_t"%string)
                (tile_var_ref 0%nat "a"%string) 128%nat 128%nat TileBF16 false;
              TsContraction 0 (accum_var_ref 0 "acc"%string)
                (tile_var_ref 3%nat "a_t"%string) (tile_var_ref 1%nat "b"%string)
                128%nat 128%nat 512%nat TileBF16 TamOverwrite false;
              TsAccumDrain (tile_var_ref 2%nat "c"%string) 0 "acc"%string 128%nat 512%nat None false ] ] ].

Definition reg3_swiglu : tile_program :=
  mk_tp "nc_v2"%string 1 []
    [ TsFor "mi"%string (TixConst 0) (TixConst 2) (TixConst 1) TlkParallel
        [ TsLet "m0"%string (TixMul (TixVar "mi"%string) (TixConst 128));
          TsFor "ni"%string (TixConst 0) (TixConst 4) (TixConst 1) TlkParallel
            [ TsLet "n0"%string (TixMul (TixVar "ni"%string) (TixConst 512));
              TsHbmLoad (tile_var_ref 0%nat "x"%string)
                (mk_tile_ref (TbrHbm 0%nat "X"%string) [TisIndex (TixVar "m0"%string)])
                128%nat 128%nat false;
              TsTranspose 7 "tp"%string (tile_var_ref 3%nat "x_t"%string)
                (tile_var_ref 0%nat "x"%string) 128%nat 128%nat TileBF16 false;
              TsContraction 0 (accum_var_ref 0 "gate"%string)
                (tile_var_ref 3%nat "x_t"%string) (tile_var_ref 1%nat "wg"%string)
                128%nat 128%nat 512%nat TileBF16 TamOverwrite false;
              TsContraction 1 (accum_var_ref 1 "up"%string)
                (tile_var_ref 3%nat "x_t"%string) (tile_var_ref 2%nat "wu"%string)
                128%nat 128%nat 512%nat TileBF16 TamOverwrite false ] ] ].

Theorem reg3_reuse_loop_order_ok :
  (* Pre-transposed GEMM on Trainium: flips mi/ni -> ni/mi *)
  outer_inner_loop_ivs (tp_body (pass_select_reuse_loop_order trn1_tile_target_caps reg3_pretransposed_gemm)) =
    Some ("ni"%string, "mi"%string) /\
  (* Non-transposed GEMM on Trainium: keeps mi/ni *)
  outer_inner_loop_ivs (tp_body (pass_select_reuse_loop_order trn1_tile_target_caps reg3_nontransposed_gemm)) =
    Some ("mi"%string, "ni"%string) /\
  (* SwiGLU (2 sibling contractions) on Trainium: flips mi/ni -> ni/mi *)
  outer_inner_loop_ivs (tp_body (pass_select_reuse_loop_order trn1_tile_target_caps reg3_swiglu)) =
    Some ("ni"%string, "mi"%string) /\
  (* Pre-transposed GEMM on TPU: never swaps *)
  outer_inner_loop_ivs (tp_body (pass_select_reuse_loop_order tpu_v5e_tile_target_caps reg3_pretransposed_gemm)) =
    Some ("mi"%string, "ni"%string).
Proof.
  vm_compute. repeat split; reflexivity.
Qed.

(** ** 5. Regression 4: LICM & Trainium N-D K-Strip Promotion
          ([pass_hoist_readonly_and_strips]) *)

Definition reg4_rmsnorm_licm : tile_program :=
  mk_tp "nc_v2"%string 1 []
    [ TsFor "mi"%string (TixConst 0) (TixConst 4) (TixConst 1) TlkParallel
        [ TsLet "m0"%string (TixMul (TixVar "mi"%string) (TixConst 128));
          TsAllocTile 0%nat "w_s"%string 1%nat [512%nat] TileF32 false;
          TsHbmLoad (tile_var_ref 0%nat "w_s"%string)
            (mk_tile_ref (TbrHbm 1%nat "W"%string)
               [TisRange (TixConst 0) (TixConst 1); TisRange (TixConst 0) (TixConst 512)])
            1%nat 512%nat false;
          TsAllocTile 1%nat "w_b"%string 128%nat [512%nat] TileF32 false;
          TsBroadcastRow (tile_var_ref 1%nat "w_b"%string) (tile_var_ref 0%nat "w_s"%string)
            128%nat 512%nat TileF32;
          TsAllocTile 2%nat "x"%string 128%nat [512%nat] TileF32 false;
          TsHbmLoad (tile_var_ref 2%nat "x"%string)
            (mk_tile_ref (TbrHbm 0%nat "X"%string)
               [TisRange (TixVar "m0"%string) (TixAdd (TixVar "m0"%string) (TixConst 128));
                TisRange (TixConst 0) (TixConst 512)])
            128%nat 512%nat false;
          TsElemBinary (tile_var_ref 2%nat "x"%string) (tile_var_ref 2%nat "x"%string)
            (tile_var_ref 1%nat "w_b"%string) TileBinMul None;
          TsHbmStore
            (mk_tile_ref (TbrHbm 2%nat "Y"%string)
               [TisRange (TixVar "m0"%string) (TixAdd (TixVar "m0"%string) (TixConst 128));
                TisRange (TixConst 0) (TixConst 512)])
            (tile_var_ref 2%nat "x"%string) 128%nat 512%nat;
          TsFreeTile 2%nat;
          TsFreeTile 1%nat;
          TsFreeTile 0%nat ] ].

Definition reg4_b_strip_gemm : tile_program :=
  mk_tp "nc_v2"%string 1 []
    [ TsFor "ni"%string (TixConst 0) (TixConst 2) (TixConst 1) TlkParallel
        [ TsLet "n0"%string (TixMul (TixVar "ni"%string) (TixConst 512));
          TsFor "mi"%string (TixConst 0) (TixConst 4) (TixConst 1) TlkParallel
            [ TsLet "m0"%string (TixMul (TixVar "mi"%string) (TixConst 128));
              TsAllocAccum 0 "acc"%string 128%nat 512%nat;
              TsFor "ki"%string (TixConst 0) (TixConst 4) (TixConst 1) TlkReduce
                [ TsLet "k0"%string (TixMul (TixVar "ki"%string) (TixConst 128));
                  TsAllocTile 0%nat "a_t"%string 128%nat [128%nat] TileBF16 false;
                  TsHbmLoad (tile_var_ref 0%nat "a_t"%string)
                    (mk_tile_ref (TbrHbm 0%nat "A_t"%string)
                       [TisRange (TixVar "k0"%string) (TixAdd (TixVar "k0"%string) (TixConst 128));
                        TisRange (TixVar "m0"%string) (TixAdd (TixVar "m0"%string) (TixConst 128))])
                    128%nat 128%nat false;
                  TsAllocTile 1%nat "b_tile"%string 128%nat [512%nat] TileBF16 false;
                  TsHbmLoad (tile_var_ref 1%nat "b_tile"%string)
                    (mk_tile_ref (TbrHbm 1%nat "B"%string)
                       [TisRange (TixVar "k0"%string) (TixAdd (TixVar "k0"%string) (TixConst 128));
                        TisRange (TixVar "n0"%string) (TixAdd (TixVar "n0"%string) (TixConst 512))])
                    128%nat 512%nat false;
                  TsContraction 0 (accum_var_ref 0 "acc"%string)
                    (tile_var_ref 0%nat "a_t"%string) (tile_var_ref 1%nat "b_tile"%string)
                    128%nat 128%nat 512%nat TileBF16 (TamOnLoopIv "ki"%string) false;
                  TsFreeTile 1%nat;
                  TsFreeTile 0%nat ];
              TsAllocTile 2%nat "c_tile"%string 128%nat [512%nat] TileF32 false;
              TsAccumDrain (tile_var_ref 2%nat "c_tile"%string) 0 "acc"%string 128%nat 512%nat None false;
              TsHbmStore (hbm_var_ref 2%nat "C"%string) (tile_var_ref 2%nat "c_tile"%string) 128%nat 512%nat;
              TsFreeTile 2%nat ] ] ].

Definition reg4_at_strip_gemm : tile_program :=
  mk_tp "nc_v2"%string 1 []
    [ TsFor "mi"%string (TixConst 0) (TixConst 2) (TixConst 1) TlkParallel
        [ TsLet "m0"%string (TixMul (TixVar "mi"%string) (TixConst 128));
          TsFor "ni"%string (TixConst 0) (TixConst 2) (TixConst 1) TlkParallel
            [ TsLet "n0"%string (TixMul (TixVar "ni"%string) (TixConst 512));
              TsAllocAccum 0 "acc"%string 128%nat 512%nat;
              TsFor "ki"%string (TixConst 0) (TixConst 4) (TixConst 1) TlkReduce
                [ TsLet "k0"%string (TixMul (TixVar "ki"%string) (TixConst 128));
                  TsAllocTile 0%nat "a_tile"%string 128%nat [128%nat] TileBF16 false;
                  TsHbmLoad (tile_var_ref 0%nat "a_tile"%string)
                    (mk_tile_ref (TbrHbm 0%nat "A"%string)
                       [TisRange (TixVar "m0"%string) (TixAdd (TixVar "m0"%string) (TixConst 128));
                        TisRange (TixVar "k0"%string) (TixAdd (TixVar "k0"%string) (TixConst 128))])
                    128%nat 128%nat false;
                  TsAllocAccum 7 "t_psum"%string 128%nat 128%nat;
                  TsAllocTile 1%nat "a_t"%string 128%nat [128%nat] TileBF16 false;
                  TsTranspose 7 "t_psum"%string (tile_var_ref 1%nat "a_t"%string)
                    (tile_var_ref 0%nat "a_tile"%string) 128%nat 128%nat TileBF16 false;
                  TsFreeTile 0%nat;
                  TsAllocTile 2%nat "b_tile"%string 128%nat [512%nat] TileBF16 false;
                  TsHbmLoad (tile_var_ref 2%nat "b_tile"%string)
                    (mk_tile_ref (TbrHbm 1%nat "B"%string)
                       [TisRange (TixVar "k0"%string) (TixAdd (TixVar "k0"%string) (TixConst 128));
                        TisRange (TixVar "n0"%string) (TixAdd (TixVar "n0"%string) (TixConst 512))])
                    128%nat 512%nat false;
                  TsContraction 0 (accum_var_ref 0 "acc"%string)
                    (tile_var_ref 1%nat "a_t"%string) (tile_var_ref 2%nat "b_tile"%string)
                    128%nat 128%nat 512%nat TileBF16 (TamOnLoopIv "ki"%string) false;
                  TsFreeTile 2%nat;
                  TsFreeTile 1%nat ];
              TsAllocTile 3%nat "c_tile"%string 128%nat [512%nat] TileF32 false;
              TsAccumDrain (tile_var_ref 3%nat "c_tile"%string) 0 "acc"%string 128%nat 512%nat None false;
              TsHbmStore (hbm_var_ref 2%nat "C"%string) (tile_var_ref 3%nat "c_tile"%string) 128%nat 512%nat;
              TsFreeTile 3%nat ] ] ].

Definition inner_loop_has_bcast (stmts : list tile_stmt) : bool :=
  existsb (fun s =>
    match s with
    | TsFor _ _ _ _ _ body =>
        existsb (fun x => match x with TsBroadcastRow _ _ _ _ _ => true | _ => false end) body
    | _ => false
    end) stmts.

Definition reduce_loop_has_transpose (stmts : list tile_stmt) : bool :=
  Nat.ltb 0%nat
    (count_stmts_matching
       (fun s => match s with
                 | TsFor _ _ _ _ TlkReduce body => Nat.ltb 0%nat (count_transposes body)
                 | _ => false
                 end)
       stmts).

Theorem reg4_licm_and_strip_promotion_ok :
  let out_licm := pass_hoist_readonly_and_strips trn1_tile_target_caps default_tile_schedule_spec reg4_rmsnorm_licm in
  let out_b := pass_hoist_readonly_and_strips trn1_tile_target_caps default_tile_schedule_spec reg4_b_strip_gemm in
  let out_at := pass_hoist_readonly_and_strips trn1_tile_target_caps default_tile_schedule_spec reg4_at_strip_gemm in
  (* LICM hoisted w_s and w_b out of TsFor "mi", and passes Trainium allocator *)
  negb (inner_loop_has_bcast (tp_body out_licm)) = true /\
  is_some_opt (allocate_trn_tile_program TrnNCv2 out_licm) = true /\
  (* N-D strip promotion: B_strip has 3D shape [4; 512] and passes Trainium allocator *)
  has_3d_strip_alloc 4%nat 512%nat (tp_body out_b) = true /\
  is_some_opt (allocate_trn_tile_program TrnNCv2 out_b) = true /\
  (* N-D strip promotion of A + Transpose: A_t_strip [4; 128], zero TsTranspose in TlkReduce ki loop! *)
  has_3d_strip_alloc 4%nat 128%nat (tp_body out_at) = true /\
  negb (reduce_loop_has_transpose (tp_body out_at)) = true /\
  is_some_opt (allocate_trn_tile_program TrnNCv2 out_at) = true.
Proof.
  vm_compute. repeat split; reflexivity.
Qed.

(** ** 6. Regression 5: Unroll-and-Jam ([pass_unroll_and_jam]) *)

Definition mk_gemm_2d (t_m t_n : Z) : tile_program :=
  mk_tp "nc_v2"%string 1 []
    [ TsFor "mi"%string (TixConst 0) (TixConst t_m) (TixConst 1) TlkParallel
        [ TsLet "m0"%string (TixMul (TixVar "mi"%string) (TixConst 128));
          TsFor "ni"%string (TixConst 0) (TixConst t_n) (TixConst 1) TlkParallel
            [ TsLet "n0"%string (TixMul (TixVar "ni"%string) (TixConst 512));
              TsAllocAccum 0 "acc"%string 128%nat 512%nat;
              TsFor "ki"%string (TixConst 0) (TixConst 4) (TixConst 1) TlkReduce
                [ TsLet "k0"%string (TixMul (TixVar "ki"%string) (TixConst 128));
                  TsAllocTile 0%nat "a_t"%string 128%nat [128%nat] TileBF16 false;
                  TsHbmLoad (tile_var_ref 0%nat "a_t"%string)
                    (mk_tile_ref (TbrHbm 0%nat "A_t"%string)
                       [TisIndex (TixVar "k0"%string); TisIndex (TixVar "m0"%string)])
                    128%nat 128%nat false;
                  TsAllocTile 1%nat "b_tile"%string 128%nat [512%nat] TileBF16 false;
                  TsHbmLoad (tile_var_ref 1%nat "b_tile"%string)
                    (mk_tile_ref (TbrHbm 1%nat "B"%string)
                       [TisIndex (TixVar "k0"%string); TisIndex (TixVar "n0"%string)])
                    128%nat 512%nat false;
                  TsContraction 0 (accum_var_ref 0 "acc"%string)
                    (tile_var_ref 0%nat "a_t"%string) (tile_var_ref 1%nat "b_tile"%string)
                    128%nat 128%nat 512%nat TileBF16 (TamOnLoopIv "ki"%string) false;
                  TsFreeTile 1%nat;
                  TsFreeTile 0%nat ];
              TsAllocTile 2%nat "c_tile"%string 128%nat [512%nat] TileF32 false;
              TsAccumDrain (tile_var_ref 2%nat "c_tile"%string) 0 "acc"%string 128%nat 512%nat None false;
              TsHbmStore
                (mk_tile_ref (TbrHbm 2%nat "C"%string)
                   [TisIndex (TixVar "m0"%string); TisIndex (TixVar "n0"%string)])
                (tile_var_ref 2%nat "c_tile"%string) 128%nat 512%nat;
              TsFreeTile 2%nat ] ] ].

Definition reg5_sdpa_q_unroll : tile_program :=
  mk_tp "nc_v2"%string 1 []
    [ TsFor "qi"%string (TixConst 0) (TixConst 4) (TixConst 1) TlkParallel
        [ TsLet "q0"%string (TixMul (TixVar "qi"%string) (TixConst 128));
          TsAllocTile 0%nat "q_tile"%string 128%nat [128%nat] TileBF16 false;
          TsHbmLoad (tile_var_ref 0%nat "q_tile"%string)
            (mk_tile_ref (TbrHbm 0%nat "Q"%string) [TisIndex (TixVar "q0"%string)])
            128%nat 128%nat false;
          TsAllocTile 1%nat "o_acc"%string 128%nat [128%nat] TileF32 true;
          TsFor "kvi"%string (TixConst 0) (TixConst 4) (TixConst 1) TlkSequential
            [ TsLet "kv0"%string (TixMul (TixVar "kvi"%string) (TixConst 512));
              TsAllocTile 2%nat "k_blk"%string 128%nat [512%nat] TileBF16 false;
              TsHbmLoad (tile_var_ref 2%nat "k_blk"%string)
                (mk_tile_ref (TbrHbm 1%nat "K"%string) [TisIndex (TixVar "kv0"%string)])
                128%nat 512%nat false;
              TsAllocAccum 0 "s_psum"%string 128%nat 512%nat;
              TsContraction 0 (accum_var_ref 0 "s_psum"%string)
                (tile_var_ref 0%nat "q_tile"%string) (tile_var_ref 2%nat "k_blk"%string)
                128%nat 128%nat 512%nat TileBF16 TamOverwrite false;
              TsAllocTile 3%nat "s_tile"%string 128%nat [512%nat] TileF32 false;
              TsAccumDrain (tile_var_ref 3%nat "s_tile"%string) 0 "s_psum"%string 128%nat 512%nat None false;
              TsFreeTile 3%nat;
              TsFreeTile 2%nat ];
          TsHbmStore (hbm_var_ref 2%nat "O"%string) (tile_var_ref 1%nat "o_acc"%string) 128%nat 128%nat;
          TsFreeTile 1%nat;
          TsFreeTile 0%nat ] ].

Definition count_kv_loads_in_seq (stmts : list tile_stmt) : nat :=
  count_stmts_matching
    (fun s => match s with
              | TsFor _ _ _ _ TlkSequential body => Nat.eqb (count_hbm_loads body) 1%nat
              | _ => false
              end)
    stmts.

Theorem reg5_unroll_and_jam_ok :
  let out_2x2 := pass_unroll_and_jam trn1_tile_target_caps (sched_with_sb 2%nat 2%nat) (mk_gemm_2d 2 2) in
  let out_4x2 := pass_unroll_and_jam trn1_tile_target_caps default_tile_schedule_spec (mk_gemm_2d 4 2) in
  let out_q2 := pass_unroll_and_jam trn1_tile_target_caps default_tile_schedule_spec reg5_sdpa_q_unroll in
  let out_tpu := pass_unroll_and_jam tpu_v5e_tile_target_caps default_tile_schedule_spec (mk_gemm_2d 2 2) in
  (* 2x2 superblock: psum_00..psum_11 named, passes Trainium allocator *)
  has_accum_named "psum_00"%string (tp_body out_2x2) = true /\
  has_accum_named "psum_01"%string (tp_body out_2x2) = true /\
  has_accum_named "psum_10"%string (tp_body out_2x2) = true /\
  has_accum_named "psum_11"%string (tp_body out_2x2) = true /\
  is_some_opt (allocate_trn_tile_program TrnNCv2 out_2x2) = true /\
  (* 4x2 superblock: uses all 8 PSUM banks (0..7) and passes Trainium allocator *)
  Nat.eqb (count_distinct_contraction_banks (tp_body out_4x2)) 8%nat = true /\
  is_some_opt (allocate_trn_tile_program TrnNCv2 out_4x2) = true /\
  (* Mode B q_unroll=2: shares single K load inside TlkSequential loop and passes allocator *)
  Nat.eqb (count_kv_loads_in_seq (tp_body out_q2)) 1%nat = true /\
  Nat.eqb (count_stmts_matching
             (fun s => match s with TsContraction _ _ _ _ _ _ _ _ _ _ => true | _ => false end)
             (tp_body out_q2)) 2%nat = true /\
  is_some_opt (allocate_trn_tile_program TrnNCv2 out_q2) = true /\
  (* TPU: identity *)
  Nat.eqb (count_distinct_contraction_banks (tp_body out_tpu)) 1%nat = true.
Proof.
  vm_compute. repeat split; reflexivity.
Qed.

(** ** 7. Regression 6: Copy/Slice Propagation & Dead-Tile Coalescing
          ([pass_copy_slice_and_coalesce]) *)

Definition reg6_copy_and_coalesce : tile_program :=
  mk_tp "nc_v2"%string 1 []
    [ TsAllocTile 0%nat "strip"%string 128%nat [4%nat; 512%nat] TileF32 false;
      TsAllocTile 1%nat "cp"%string 128%nat [512%nat] TileF32 false;
      TsElemUnaryExact (tile_var_ref 1%nat "cp"%string)
        (mk_tile_ref (TbrTile 0%nat "strip"%string)
           [TisRange (TixConst 0) (TixConst 128);
            TisIndex (TixConst 0);
            TisRange (TixConst 0) (TixConst 512)])
        TileUnaryCopy false None;
      (* Chain of dead-temp elementwise ops like AdamW *)
      TsAllocTile 2%nat "t1"%string 128%nat [512%nat] TileF32 false;
      TsElemScalar (tile_var_ref 2%nat "t1"%string) (tile_var_ref 1%nat "cp"%string)
        TileBinMul (TscSci 9 (-1)) None false None;
      TsFreeTile 1%nat;
      TsAllocTile 3%nat "t2"%string 128%nat [512%nat] TileF32 false;
      TsElemScalar (tile_var_ref 3%nat "t2"%string) (tile_var_ref 2%nat "t1"%string)
        TileBinAdd (TscSci 1 (-6)) None false None;
      TsFreeTile 2%nat;
      TsAllocTile 4%nat "t3"%string 128%nat [512%nat] TileF32 false;
      TsElemUnaryExact (tile_var_ref 4%nat "t3"%string) (tile_var_ref 3%nat "t2"%string)
        TileUnarySqrt false None;
      TsFreeTile 3%nat;
      TsHbmStore (hbm_var_ref 0%nat "Y"%string) (tile_var_ref 4%nat "t3"%string) 128%nat 512%nat;
      TsFreeTile 4%nat;
      TsFreeTile 0%nat ].

Definition reg6_drain_copy_and_cast : tile_program :=
  mk_tp "nc_v2"%string 1 []
    [ TsAllocTile 0%nat "a"%string 128%nat [128%nat] TileBF16 false;
      TsAllocTile 1%nat "b"%string 128%nat [512%nat] TileBF16 false;
      TsAllocTile 2%nat "tmp"%string 128%nat [512%nat] TileF32 false;
      TsAllocTile 3%nat "dst"%string 128%nat [512%nat] TileF32 false;
      TsAllocTile 4%nat "dst_bf"%string 128%nat [512%nat] TileBF16 false;
      TsContraction 0 (accum_var_ref 0 "acc"%string)
        (tile_var_ref 0%nat "a"%string) (tile_var_ref 1%nat "b"%string)
        128%nat 128%nat 512%nat TileBF16 TamOverwrite false;
      TsAccumDrain (tile_var_ref 2%nat "tmp"%string) 0 "acc"%string 128%nat 512%nat None false;
      TsElemUnaryExact (tile_var_ref 3%nat "dst"%string) (tile_var_ref 2%nat "tmp"%string)
        TileUnaryCopy false None;
      TsFreeTile 2%nat;
      (* Type-converting cast must NEVER be eliminated *)
      TsElemUnaryExact (tile_var_ref 4%nat "dst_bf"%string) (tile_var_ref 3%nat "dst"%string)
        (TileUnaryCast TileBF16) false None;
      TsHbmStore (hbm_var_ref 2%nat "C"%string) (tile_var_ref 4%nat "dst_bf"%string) 128%nat 512%nat;
      TsFreeTile 4%nat; TsFreeTile 3%nat; TsFreeTile 1%nat; TsFreeTile 0%nat ].

Theorem reg6_copy_slice_and_coalesce_ok :
  let out := pass_copy_slice_and_coalesce trn1_tile_target_caps reg6_copy_and_coalesce in
  let out_dc := pass_copy_slice_and_coalesce trn1_tile_target_caps reg6_drain_copy_and_cast in
  (* Redundant TileUnaryCopy eliminated (0 copies left) *)
  Nat.eqb (count_copies (tp_body out)) 0%nat = true /\
  (* 5 original SBUF allocs collapsed to 2 (strip + 1 coalesced temp)! *)
  Nat.eqb (count_allocs (tp_body reg6_copy_and_coalesce)) 5%nat = true /\
  Nat.eqb (count_allocs (tp_body out)) 2%nat = true /\
  is_some_opt (allocate_trn_tile_program TrnNCv2 out) = true /\
  (* Drain+copy folded (0 copies, 1 fewer alloc), while BF16 cast is preserved! *)
  Nat.eqb (count_copies (tp_body out_dc)) 0%nat = true /\
  Nat.eqb (count_allocs (tp_body out_dc)) 4%nat = true /\
  Nat.eqb (count_stmts_matching
             (fun s => match s with TsElemUnaryExact _ _ (TileUnaryCast TileBF16) _ _ => true | _ => false end)
             (tp_body out_dc)) 1%nat = true /\
  is_some_opt (allocate_trn_tile_program TrnNCv2 out_dc) = true.
Proof.
  vm_compute. repeat split; reflexivity.
Qed.

(** ** 8. Regression 7: Peephole Fusion & Exact-Policy Negative Control
          ([pass_peephole_fuse]) *)

Definition reg7_all_fusions : tile_program :=
  mk_tp "nc_v2"%string 1 []
    [ TsLet "m0"%string (TixMul (TixProgramId 0%nat) (TixConst 128));
      TsAllocTile 0%nat "x"%string 128%nat [512%nat] TileF32 false;
      TsAllocTile 1%nat "sq"%string 128%nat [512%nat] TileF32 false;
      TsAllocTile 2%nat "sum_sq"%string 128%nat [1%nat] TileF32 false;
      (* (a) square + row_reduce(add) -> ActReduce(Square) *)
      TsElemBinary (tile_var_ref 1%nat "sq"%string) (tile_var_ref 0%nat "x"%string)
        (tile_var_ref 0%nat "x"%string) TileBinMul None;
      TsRowReduce (tile_var_ref 2%nat "sum_sq"%string) (tile_var_ref 1%nat "sq"%string)
        TileRedAdd 1%nat 128%nat 512%nat;
      (* (d) sqrt + recip -> rsqrt *)
      TsAllocTile 3%nat "sqt"%string 128%nat [1%nat] TileF32 false;
      TsAllocTile 4%nat "rsq"%string 128%nat [1%nat] TileF32 false;
      TsElemUnaryExact (tile_var_ref 3%nat "sqt"%string) (tile_var_ref 2%nat "sum_sq"%string)
        TileUnarySqrt false None;
      TsElemLut (tile_var_ref 4%nat "rsq"%string) (tile_var_ref 3%nat "sqt"%string)
        TileLutRecip None None false None;
      (* (b) (x - m) -> exp -> row_reduce(add) -> cast_bf16 -> ActReduce(Exp, Some neg_m) *)
      TsAllocTile 5%nat "m_ref"%string 128%nat [1%nat] TileF32 false;
      TsAllocTile 6%nat "sh"%string 128%nat [512%nat] TileF32 false;
      TsAllocTile 7%nat "ex"%string 128%nat [512%nat] TileF32 false;
      TsAllocTile 8%nat "l_sum"%string 128%nat [1%nat] TileF32 false;
      TsAllocTile 9%nat "p_bf"%string 128%nat [512%nat] TileBF16 false;
      TsElemScalar (tile_var_ref 6%nat "sh"%string) (tile_var_ref 0%nat "x"%string)
        TileBinSub (TscRef (tile_var_ref 5%nat "m_ref"%string)) None false None;
      TsElemLut (tile_var_ref 7%nat "ex"%string) (tile_var_ref 6%nat "sh"%string)
        TileLutExp None None false None;
      TsRowReduce (tile_var_ref 8%nat "l_sum"%string) (tile_var_ref 7%nat "ex"%string)
        TileRedAdd 1%nat 128%nat 512%nat;
      TsElemUnaryExact (tile_var_ref 9%nat "p_bf"%string) (tile_var_ref 7%nat "ex"%string)
        (TileUnaryCast TileBF16) false None;
      (* (c) scale * x -> exp -> scaled exp *)
      TsAllocTile 10%nat "sc_x"%string 128%nat [512%nat] TileF32 false;
      TsAllocTile 11%nat "ex_sc"%string 128%nat [512%nat] TileF32 false;
      TsElemScalar (tile_var_ref 10%nat "sc_x"%string) (tile_var_ref 0%nat "x"%string)
        TileBinMul (TscRatio (-1) 2) None false None;
      TsElemLut (tile_var_ref 11%nat "ex_sc"%string) (tile_var_ref 10%nat "sc_x"%string)
        TileLutExp None None false None;
      (* (e) PSUM drain + scalar mul -> VE scaled PSUM drain *)
      TsAllocAccum 0 "acc"%string 128%nat 512%nat;
      TsContraction 0 (accum_var_ref 0 "acc"%string)
        (tile_var_ref 9%nat "p_bf"%string) (tile_var_ref 9%nat "p_bf"%string)
        128%nat 128%nat 512%nat TileBF16 TamOverwrite false;
      TsAllocTile 12%nat "dr_tmp"%string 128%nat [512%nat] TileF32 false;
      TsAllocTile 13%nat "dr_sc"%string 128%nat [512%nat] TileF32 false;
      TsAccumDrain (tile_var_ref 12%nat "dr_tmp"%string) 0 "acc"%string 128%nat 512%nat None false;
      TsElemScalar (tile_var_ref 13%nat "dr_sc"%string) (tile_var_ref 12%nat "dr_tmp"%string)
        TileBinMul (TscRatio 1 8) None false None;
      (* (f) Single-pass causal mask: post-exp zero mask dropped *)
      TsCausalMask (tile_var_ref 13%nat "dr_sc"%string) (tile_var_ref 13%nat "dr_sc"%string)
        512%nat (TixVar "m0"%string) (TscSci (-1) 30);
      TsElemLut (tile_var_ref 13%nat "dr_sc"%string) (tile_var_ref 13%nat "dr_sc"%string)
        TileLutExp None None false None;
      TsCausalMask (tile_var_ref 13%nat "dr_sc"%string) (tile_var_ref 13%nat "dr_sc"%string)
        512%nat (TixVar "m0"%string) (TscSci 0 0);
      TsFreeTile 13%nat; TsFreeTile 12%nat; TsFreeTile 11%nat; TsFreeTile 10%nat;
      TsFreeTile 9%nat; TsFreeTile 8%nat; TsFreeTile 7%nat; TsFreeTile 6%nat;
      TsFreeTile 5%nat; TsFreeTile 4%nat; TsFreeTile 3%nat; TsFreeTile 2%nat;
      TsFreeTile 1%nat; TsFreeTile 0%nat ].

Definition reg7_causal_multiblock_unguarded : tile_program :=
  mk_tp "nc_v2"%string 1 []
    [ TsCausalMask (tile_var_ref 0%nat "s"%string) (tile_var_ref 0%nat "s"%string)
        512%nat (TixSub (TixVar "m0"%string) (TixVar "kv0"%string)) (TscSci (-1) 30);
      TsElemLut (tile_var_ref 0%nat "s"%string) (tile_var_ref 0%nat "s"%string)
        TileLutExp None None false None;
      TsCausalMask (tile_var_ref 0%nat "s"%string) (tile_var_ref 0%nat "s"%string)
        512%nat (TixSub (TixVar "m0"%string) (TixVar "kv0"%string)) (TscSci 0 0) ].

Definition reg7_causal_multiblock_guarded : tile_program :=
  mk_tp "nc_v2"%string 1 []
    [ TsLet "m0"%string (TixMul (TixProgramId 0%nat) (TixConst 128));
      TsLet "kv0"%string (TixMul (TixProgramId 1%nat) (TixConst 128));
      TsLet "q_end"%string (TixAdd (TixVar "m0"%string) (TixConst 127));
      TsIf (TcondCmp TcmpLe (TixVar "kv0"%string) (TixVar "q_end"%string))
        [ TsCausalMask (tile_var_ref 0%nat "s"%string) (tile_var_ref 0%nat "s"%string)
            512%nat (TixSub (TixVar "m0"%string) (TixVar "kv0"%string)) (TscSci (-1) 30);
          TsElemLut (tile_var_ref 0%nat "s"%string) (tile_var_ref 0%nat "s"%string)
            TileLutExp None None false None;
          TsCausalMask (tile_var_ref 0%nat "s"%string) (tile_var_ref 0%nat "s"%string)
            512%nat (TixSub (TixVar "m0"%string) (TixVar "kv0"%string)) (TscSci 0 0) ]
        [] ].

(** Exact-policy negative control: [f = 1] [TsRowReduce] is exact-ok, and under
    [TilePolicyExact] [pass_peephole_fuse] MUST NOT introduce [TsActReduce]! *)
Definition reg7_exact_neg_control : tile_program :=
  mk_tp "nc_v2"%string 1 []
    [ TsAllocTile 0%nat "x"%string 128%nat [1%nat] TileF32 false;
      TsAllocTile 1%nat "sq"%string 128%nat [1%nat] TileF32 false;
      TsAllocTile 2%nat "sum"%string 128%nat [1%nat] TileF32 false;
      TsElemBinary (tile_var_ref 1%nat "sq"%string) (tile_var_ref 0%nat "x"%string)
        (tile_var_ref 0%nat "x"%string) TileBinMul None;
      TsRowReduce (tile_var_ref 2%nat "sum"%string) (tile_var_ref 1%nat "sq"%string)
        TileRedAdd 1%nat 128%nat 1%nat;
      TsFreeTile 2%nat; TsFreeTile 1%nat; TsFreeTile 0%nat ].

Definition sched_exp_scale : tile_schedule_spec :=
  {| tss_superblock_m := 1%nat; tss_superblock_n := 1%nat; tss_double_buffer := true;
     tss_psum_banks := 8%nat; tss_hoist_readonly := false; tss_dual_engine_split := None;
     tss_offload_ve_to_se := false; tss_pack_128 := false; tss_fuse_exp_scale := true;
     tss_spmd_lnc2 := false; tss_fp8_double_row := false; tss_sbuf_ssa_unpin := false |}.

Theorem reg7_peephole_fusion_ok :
  let out := pass_peephole_fuse trn1_tile_target_caps TilePolicyBounded sched_exp_scale reg7_all_fusions in
  let out_ung := pass_peephole_fuse trn1_tile_target_caps TilePolicyBounded default_tile_schedule_spec reg7_causal_multiblock_unguarded in
  let out_grd := pass_peephole_fuse trn1_tile_target_caps TilePolicyBounded default_tile_schedule_spec reg7_causal_multiblock_guarded in
  let out_ex := pass_peephole_fuse trn1_tile_target_caps TilePolicyExact sched_exp_scale reg7_exact_neg_control in
  (* (a) + (b) produced 2 TsActReduce ops (Square and Exp with bias Some neg_m) *)
  Nat.eqb (count_act_reduce (tp_body out)) 2%nat = true /\
  (* (c) fused exp_scale has scale_opt = Some _ *)
  Nat.eqb (count_stmts_matching
             (fun s => match s with TsElemLut _ _ TileLutExp (Some _) _ _ _ => true | _ => false end)
             (tp_body out)) 1%nat = true /\
  (* (d) fused rsqrt *)
  Nat.eqb (count_stmts_matching
             (fun s => match s with TsElemLut _ _ TileLutRsqrt _ _ _ _ => true | _ => false end)
             (tp_body out)) 1%nat = true /\
  (* (e) fused VE scaled PSUM drain *)
  Nat.eqb (count_stmts_matching
             (fun s => match s with TsAccumDrain _ _ _ _ _ (Some _) false => true | _ => false end)
             (tp_body out)) 1%nat = true /\
  (* (f) single-pass causal mask dropped from 2 -> 1 *)
  Nat.eqb (count_causal_masks (tp_body out)) 1%nat = true /\
  (* Review Fix B6: unguarded multi-block keeps BOTH masks (2); guarded drops to 1 *)
  Nat.eqb (count_causal_masks (tp_body out_ung)) 2%nat = true /\
  Nat.eqb (count_causal_masks (tp_body out_grd)) 1%nat = true /\
  (* Exact-policy negative control: ZERO TsActReduce introduced, policy stays true *)
  tile_program_policy_okb TilePolicyExact reg7_exact_neg_control = true /\
  tile_program_policy_okb TilePolicyExact out_ex = true /\
  Nat.eqb (count_act_reduce (tp_body out_ex)) 0%nat = true /\
  is_some_opt (allocate_trn_tile_program TrnNCv2 out) = true.
Proof.
  vm_compute. repeat split; reflexivity.
Qed.

(** ** 9. Regression 8: Alloc Sinking BEFORE First-Iter Peeling
          ([pass_sink_allocs] -> [pass_peel_first_iter]) *)

Definition reg8_sink_then_peel_trn : tile_program :=
  mk_tp "nc_v2"%string 1 []
    [ TsAllocTile 0%nat "a_tile"%string 128%nat [128%nat] TileBF16 false;
      TsAllocTile 1%nat "b_tile"%string 128%nat [512%nat] TileBF16 false;
      TsAllocTile 2%nat "c_tile"%string 128%nat [512%nat] TileF32 false;
      TsAllocAccum 0 "acc"%string 128%nat 512%nat;
      TsFor "ki"%string (TixConst 0) (TixConst 4) (TixConst 1) TlkReduce
        [ TsHbmLoad (tile_var_ref 0%nat "a_tile"%string)
            (mk_tile_ref (TbrHbm 0%nat "A"%string) [TisIndex (TixVar "ki"%string)])
            128%nat 128%nat false;
          TsHbmLoad (tile_var_ref 1%nat "b_tile"%string)
            (mk_tile_ref (TbrHbm 1%nat "B"%string) [TisIndex (TixVar "ki"%string)])
            128%nat 512%nat false;
          TsContraction 0 (accum_var_ref 0 "acc"%string)
            (tile_var_ref 0%nat "a_tile"%string) (tile_var_ref 1%nat "b_tile"%string)
            128%nat 128%nat 512%nat TileBF16 (TamOnLoopIv "ki"%string) false ];
      TsAccumDrain (tile_var_ref 2%nat "c_tile"%string) 0 "acc"%string 128%nat 512%nat None false;
      TsHbmStore (hbm_var_ref 2%nat "C"%string) (tile_var_ref 2%nat "c_tile"%string) 128%nat 512%nat;
      TsFreeTile 2%nat; TsFreeTile 1%nat; TsFreeTile 0%nat ].

Definition reg8_tpu_peel : tile_program :=
  mk_tp "tpu_v5e"%string 1 []
    [ TsAllocTile 0%nat "a_tile"%string 128%nat [128%nat] TileBF16 false;
      TsAllocTile 1%nat "b_tile"%string 128%nat [128%nat] TileBF16 false;
      TsAllocTile 2%nat "c_tile"%string 128%nat [128%nat] TileF32 true;
      TsFor "ki"%string (TixConst 0) (TixConst 4) (TixConst 1) TlkReduce
        [ TsHbmLoad (tile_var_ref 0%nat "a_tile"%string)
            (mk_tile_ref (TbrHbm 0%nat "A"%string) [TisIndex (TixVar "ki"%string)])
            128%nat 128%nat false;
          TsHbmLoad (tile_var_ref 1%nat "b_tile"%string)
            (mk_tile_ref (TbrHbm 1%nat "B"%string) [TisIndex (TixVar "ki"%string)])
            128%nat 128%nat false;
          TsContraction 0 (tile_var_ref 2%nat "c_tile"%string)
            (tile_var_ref 0%nat "a_tile"%string) (tile_var_ref 1%nat "b_tile"%string)
            128%nat 128%nat 128%nat TileBF16 (TamOnLoopIv "ki"%string) false ];
      TsHbmStore (hbm_var_ref 2%nat "C"%string) (tile_var_ref 2%nat "c_tile"%string) 128%nat 128%nat;
      TsFreeTile 2%nat; TsFreeTile 1%nat; TsFreeTile 0%nat ].

Definition reg8_if_nosink : tile_program :=
  mk_tp "nc_v2"%string 1 []
    [ TsAllocTile 0%nat "x"%string 128%nat [128%nat] TileF32 false;
      TsIf (TcondCmp TcmpLt (TixVar "n"%string) (TixConst 128))
        [ TsZeroTile 0%nat "x"%string ]
        [ TsFillScalar (tile_var_ref 0%nat "x"%string) (TscInt 1) None ];
      TsFreeTile 0%nat ].

Theorem reg8_sink_and_peel_ok :
  let sunk := pass_sink_allocs trn1_tile_target_caps reg8_sink_then_peel_trn in
  let peeled := pass_peel_first_iter trn1_tile_target_caps sunk in
  let nosink := pass_sink_allocs trn1_tile_target_caps reg8_if_nosink in
  let tpu_sunk := pass_sink_allocs tpu_v5e_tile_target_caps reg8_tpu_peel in
  let tpu_peeled := pass_peel_first_iter tpu_v5e_tile_target_caps tpu_sunk in
  (* Trainium: a_tile and b_tile sunk into TsFor "ki" -> 2 allocs inside loop *)
  Nat.eqb (count_stmts_matching
             (fun s => match s with TsFor _ _ _ _ TlkReduce body => Nat.eqb (count_allocs body) 2%nat | _ => false end)
             (tp_body sunk)) 1%nat = true /\
  (* Never sinks across branches of a TsIf! *)
  Nat.eqb (count_stmts_matching
             (fun s => match s with TsIf _ tb eb => Nat.eqb (count_allocs tb + count_allocs eb)%nat 0%nat | _ => false end)
             (tp_body nosink)) 1%nat = true /\
  (* After peel: 0 TamOnLoopIv, 1 TamOverwrite (iter 0), 1 TamAccum (rest loop),
     fresh tid's so 5 total TsAllocTile nodes (2 peeled + 2 loop + 1 c_tile),
     and allocate_trn_tile_program TrnNCv2 SUCCEEDS! *)
  Nat.eqb (count_tam_on_iv (tp_body peeled)) 0%nat = true /\
  Nat.eqb (count_tam_overwrite (tp_body peeled)) 1%nat = true /\
  Nat.eqb (count_tam_accum (tp_body peeled)) 1%nat = true /\
  Nat.eqb (count_allocs (tp_body peeled)) 5%nat = true /\
  is_some_opt (allocate_trn_tile_program TrnNCv2 peeled) = true /\
  (* TPU: sink is identity, peel produces static tail [1..4) with 0 TamOnLoopIv,
     and allocate_tpu_tile_program TpuV5e SUCCEEDS! *)
  Nat.eqb (count_tam_on_iv (tp_body tpu_peeled)) 0%nat = true /\
  Nat.eqb (count_allocs (tp_body tpu_peeled)) 3%nat = true /\
  is_some_opt (allocate_tpu_tile_program TpuV5e tpu_peeled) = true.
Proof.
  vm_compute. repeat split; reflexivity.
Qed.

(** ** 10. Regression 9: Dual-Engine Drain, VE->SE Offload, and End-to-End Pipeline *)

Definition reg9_dual_drain_prog : tile_program :=
  mk_tp "nc_v2"%string 1 []
    [ TsAllocTile 0%nat "a"%string 128%nat [128%nat] TileBF16 false;
      TsAllocTile 1%nat "b"%string 128%nat [512%nat] TileBF16 false;
      TsAllocTile 2%nat "c0"%string 128%nat [512%nat] TileF32 false;
      TsAllocTile 3%nat "c4"%string 128%nat [512%nat] TileF32 false;
      TsAllocTile 4%nat "c5"%string 128%nat [512%nat] TileF32 false;
      TsContraction 0 (accum_var_ref 0 "p0"%string)
        (tile_var_ref 0%nat "a"%string) (tile_var_ref 1%nat "b"%string)
        128%nat 128%nat 512%nat TileBF16 TamOverwrite false;
      TsContraction 4 (accum_var_ref 4 "p4"%string)
        (tile_var_ref 0%nat "a"%string) (tile_var_ref 1%nat "b"%string)
        128%nat 128%nat 512%nat TileBF16 TamOverwrite false;
      TsContraction 5 (accum_var_ref 5 "p5"%string)
        (tile_var_ref 0%nat "a"%string) (tile_var_ref 1%nat "b"%string)
        128%nat 128%nat 512%nat TileBF16 TamOverwrite false;
      (* Bank 0 unscaled -> VE (use_se = false) *)
      TsAccumDrain (tile_var_ref 2%nat "c0"%string) 0 "p0"%string 128%nat 512%nat None false;
      (* Bank 4 unscaled -> SE (use_se = true when split = 4) *)
      TsAccumDrain (tile_var_ref 3%nat "c4"%string) 4 "p4"%string 128%nat 512%nat None false;
      (* Bank 5 SCALED -> MUST stay VE (use_se = false) even when b >= split! *)
      TsAccumDrain (tile_var_ref 4%nat "c5"%string) 5 "p5"%string 128%nat 512%nat (Some (TscRatio 1 8)) false;
      TsFreeTile 4%nat; TsFreeTile 3%nat; TsFreeTile 2%nat; TsFreeTile 1%nat; TsFreeTile 0%nat ].

Definition reg9_offload_prog : tile_program :=
  mk_tp "nc_v2"%string 1 []
    [ TsAllocTile 0%nat "x"%string 128%nat [128%nat] TileF32 false;
      TsAllocTile 1%nat "y"%string 128%nat [128%nat] TileF32 false;
      TsElemScalar (tile_var_ref 1%nat "y"%string) (tile_var_ref 0%nat "x"%string)
        TileBinMul (TscSci 9 (-1)) None false None;
      TsElemUnaryExact (tile_var_ref 1%nat "y"%string) (tile_var_ref 1%nat "y"%string)
        TileUnarySqrt false None;
      TsElemUnaryExact (tile_var_ref 0%nat "x"%string) (tile_var_ref 1%nat "y"%string)
        TileUnaryCopy false None;
      TsElemLut (tile_var_ref 1%nat "y"%string) (tile_var_ref 0%nat "x"%string)
        TileLutRecip None None true None;
      TsFreeTile 1%nat; TsFreeTile 0%nat ].

Theorem reg9_schedule_passes_and_pipeline_ok :
  let d4 := pass_tp_dual_engine_drain 4 reg9_dual_drain_prog in
  let d64 := pass_tp_dual_engine_drain 64 reg9_dual_drain_prog in
  let off := pass_tp_offload_ve_to_se reg9_offload_prog in
  let sched_pin := sched_with_unpin default_tile_schedule_spec false in
  let sched_unpin := sched_with_unpin default_tile_schedule_spec true in
  let pipe_pin := run_tile_opt_pipeline trn1_tile_target_caps TilePolicyBounded sched_pin (mk_gemm_2d 2 2) in
  let pipe_unpin := run_tile_opt_pipeline trn1_tile_target_caps TilePolicyBounded sched_unpin (mk_gemm_2d 2 2) in
  (* split = 4: bank 0 stays VE, bank 4 becomes SE, scaled bank 5 stays VE! *)
  Nat.eqb (count_stmts_matching
             (fun s => match s with TsAccumDrain _ 0 _ _ _ None false => true | _ => false end)
             (tp_body d4)) 1%nat = true /\
  Nat.eqb (count_stmts_matching
             (fun s => match s with TsAccumDrain _ 4 _ _ _ None true => true | _ => false end)
             (tp_body d4)) 1%nat = true /\
  Nat.eqb (count_stmts_matching
             (fun s => match s with TsAccumDrain _ 5 _ _ _ (Some _) false => true | _ => false end)
             (tp_body d4)) 1%nat = true /\
  is_some_opt (allocate_trn_tile_program TrnNCv2 d4) = true /\
  (* split = 64 (>= 8): preserves existing use_se = false on bank 4 *)
  Nat.eqb (count_stmts_matching
             (fun s => match s with TsAccumDrain _ 4 _ _ _ None false => true | _ => false end)
             (tp_body d64)) 1%nat = true /\
  (* VE->SE offload: Scalar/Sqrt -> SE, Copy stays VE, Recip -> SE (use_ve_recip = false),
     and passes NCv2 port legality + allocator *)
  Nat.eqb (count_stmts_matching
             (fun s => match s with TsElemScalar _ _ _ _ _ true _ => true | _ => false end)
             (tp_body off)) 1%nat = true /\
  Nat.eqb (count_stmts_matching
             (fun s => match s with TsElemUnaryExact _ _ TileUnarySqrt true _ => true | _ => false end)
             (tp_body off)) 1%nat = true /\
  Nat.eqb (count_stmts_matching
             (fun s => match s with TsElemUnaryExact _ _ TileUnaryCopy false _ => true | _ => false end)
             (tp_body off)) 1%nat = true /\
  Nat.eqb (count_stmts_matching
             (fun s => match s with TsElemLut _ _ TileLutRecip _ _ false _ => true | _ => false end)
             (tp_body off)) 1%nat = true /\
  is_some_opt (allocate_trn_tile_program TrnNCv2 off) = true /\
  (* End-to-end composed pipeline on 2x2 GEMM (pre-transposed AND non-transposed with A_t_strip!):
     P4b hoists A_t_strip BEFORE P5 superblocks 2x2 ("psum_00".."psum_11"),
     P8 sinks allocs BEFORE P9 peels iter 0 -> 0 TamOnLoopIv, passes NCv2 & NCv3 allocator,
     identical SBUF alloc count for pinned vs unpinned! *)
  let pipe_at := run_tile_opt_pipeline trn1_tile_target_caps TilePolicyBounded sched_pin reg4_at_strip_gemm in
  let pipe_tpu := run_tile_opt_pipeline tpu_v5e_tile_target_caps TilePolicyBounded default_tile_schedule_spec reg8_tpu_peel in
  Nat.eqb (count_tam_on_iv (tp_body pipe_pin)) 0%nat = true /\
  Nat.eqb (count_allocs (tp_body pipe_pin)) (count_allocs (tp_body pipe_unpin)) = true /\
  is_some_opt (allocate_tile_program "nc_v2"%string pipe_pin) = true /\
  is_some_opt (allocate_tile_program "nc_v3"%string pipe_pin) = true /\
  has_accum_named "psum_00"%string (tp_body pipe_at) = true /\
  has_accum_named "psum_11"%string (tp_body pipe_at) = true /\
  has_3d_strip_alloc 4%nat 128%nat (tp_body pipe_at) = true /\
  Nat.eqb (count_tam_on_iv (tp_body pipe_at)) 0%nat = true /\
  is_some_opt (allocate_tile_program "nc_v2"%string pipe_at) = true /\
  is_some_opt (allocate_tile_program "nc_v3"%string pipe_at) = true /\
  Nat.eqb (count_tam_on_iv (tp_body pipe_tpu)) 0%nat = true /\
  is_some_opt (allocate_tile_program "tpu_v5e"%string pipe_tpu) = true /\
  is_some_opt (allocate_tile_program "tpu_v6e"%string pipe_tpu) = true.
Proof.
  vm_compute. repeat split; reflexivity.
Qed.

(** ** 11. Audit & Bugfix Regressions (Fixes 1-5) *)

(** *** 11.1 Fix 1: Never sink [zeroed = true] or loop-carried tiles; early scoping *)

Definition reg10_mamba_carry_nosink : tile_program :=
  mk_tp "nc_v2"%string 1 []
    [ TsAllocTile 0%nat "carry_all"%string 128%nat [16%nat] TileF32 true;
      TsAllocTile 1%nat "o_acc"%string 128%nat [128%nat] TileF32 false;
      TsAllocTile 2%nat "tmp_local"%string 128%nat [128%nat] TileF32 false;
      TsFor "li"%string (TixConst 0) (TixConst 2) (TixConst 1) TlkSequential
        [ TsFor "si_loc"%string (TixConst 0) (TixConst 16) (TixConst 1) TlkSequential
            [ TsAllocTile 3%nat "dA"%string 128%nat [128%nat] TileF32 false;
              TsAllocTile 4%nat "dBu"%string 128%nat [128%nat] TileF32 false;
              TsAllocTile 5%nat "scan"%string 128%nat [128%nat] TileF32 false;
              TsHbmLoad (tile_var_ref 3%nat "dA"%string) (hbm_var_ref 0%nat "DA"%string) 128%nat 128%nat false;
              TsHbmLoad (tile_var_ref 4%nat "dBu"%string) (hbm_var_ref 1%nat "DBU"%string) 128%nat 128%nat false;
              TsAffineScan (tile_var_ref 5%nat "scan"%string)
                (tile_var_ref 3%nat "dA"%string) (tile_var_ref 4%nat "dBu"%string)
                (mk_tile_ref (TbrTile 0%nat "carry_all"%string)
                   [TisRange (TixConst 0) (TixConst 128);
                    TisRange (TixVar "si_loc"%string) (TixAdd (TixVar "si_loc"%string) (TixConst 1))])
                TileBinMul TileBinAdd 128%nat 128%nat;
              TsElemUnaryExact
                (mk_tile_ref (TbrTile 0%nat "carry_all"%string)
                   [TisRange (TixConst 0) (TixConst 128);
                    TisRange (TixVar "si_loc"%string) (TixAdd (TixVar "si_loc"%string) (TixConst 1))])
                (mk_tile_ref (TbrTile 5%nat "scan"%string)
                   [TisRange (TixConst 0) (TixConst 128);
                    TisRange (TixConst 127) (TixConst 128)])
                TileUnaryCopy false None;
              (* Loop-carried zeroed=false tile: first use is a READ *)
              TsElemBinary (tile_var_ref 1%nat "o_acc"%string)
                (tile_var_ref 1%nat "o_acc"%string) (tile_var_ref 5%nat "scan"%string)
                TileBinAdd None;
              (* Pure-write loop-local zeroed=false tile: first use is full WRITE *)
              TsElemScalar (tile_var_ref 2%nat "tmp_local"%string)
                (tile_var_ref 5%nat "scan"%string) TileBinMul (TscInt 2) None false None;
              TsHbmStore (hbm_var_ref 2%nat "Y"%string) (tile_var_ref 2%nat "tmp_local"%string) 128%nat 128%nat;
              TsFreeTile 5%nat; TsFreeTile 4%nat; TsFreeTile 3%nat ] ];
      TsFreeTile 2%nat; TsFreeTile 1%nat; TsFreeTile 0%nat ].

Definition is_top_level_alloc (tid : nat) (stmts : list tile_stmt) : bool :=
  existsb (fun s => match s with TsAllocTile t _ _ _ _ _ => Nat.eqb t tid | _ => false end) stmts.

Theorem reg10_fix1_sink_carry_nosink_ok :
  let out := pass_sink_allocs trn1_tile_target_caps reg10_mamba_carry_nosink in
  (* carry_all (zeroed=true) MUST stay at top level, never sunk into li/si_loc *)
  is_top_level_alloc 0%nat (tp_body out) = true /\
  (* o_acc (zeroed=false, loop-carried read-before-write) MUST stay at top level *)
  is_top_level_alloc 1%nat (tp_body out) = true /\
  (* tmp_local (zeroed=false, pure full-write first use) IS sunk into si_loc *)
  is_top_level_alloc 2%nat (tp_body out) = false /\
  Nat.eqb (count_stmts_matching
             (fun s => match s with
                       | TsFor iv _ _ _ _ body =>
                           String.eqb iv "si_loc"%string && is_top_level_alloc 2%nat body
                       | _ => false
                       end)
             (tp_body out)) 1%nat = true /\
  is_some_opt (allocate_trn_tile_program TrnNCv2 out) = true.
Proof.
  vm_compute. repeat split; reflexivity.
Qed.

(** *** 11.2 Fix 2: Zero-padded LICM + P4c 2D/3D outer-loop matrix hoist *)

Definition reg11_zp_licm_and_p4c_2d : tile_program :=
  mk_tp "nc_v2"%string 1 []
    [ TsAllocTile 0%nat "a_raw"%string 128%nat [64%nat] TileBF16 false;
      TsAllocTile 1%nat "a_t"%string 64%nat [128%nat] TileBF16 false;
      TsAllocTile 2%nat "b_tile"%string 64%nat [512%nat] TileBF16 false;
      TsAllocTile 3%nat "c_tile"%string 128%nat [512%nat] TileF32 false;
      TsFor "mi"%string (TixConst 0) (TixConst 4) (TixConst 1) TlkParallel
        [ TsLet "m0"%string (TixMul (TixVar "mi"%string) (TixConst 128));
          TsFor "ni"%string (TixConst 0) (TixConst 4) (TixConst 1) TlkParallel
            [ TsLet "n0"%string (TixMul (TixVar "ni"%string) (TixConst 512));
              TsAllocAccum 7 "t_psum"%string 64%nat 128%nat;
              TsAllocAccum 0 "c_psum"%string 128%nat 512%nat;
              TsZeroTile 0%nat "a_raw"%string;
              TsHbmLoad
                (mk_tile_ref (TbrTile 0%nat "a_raw"%string)
                   [TisRange (TixConst 0) (TixConst 128); TisRange (TixConst 0) (TixConst 64)])
                (mk_tile_ref (TbrHbm 0%nat "A"%string)
                   [TisRange (TixVar "m0"%string) (TixAdd (TixVar "m0"%string) (TixConst 128));
                    TisRange (TixConst 0) (TixConst 64)])
                128%nat 64%nat false;
              TsTranspose 7 "t_psum"%string (tile_var_ref 1%nat "a_t"%string)
                (tile_var_ref 0%nat "a_raw"%string) 128%nat 64%nat TileBF16 true;
              TsHbmLoad (tile_var_ref 2%nat "b_tile"%string)
                (mk_tile_ref (TbrHbm 1%nat "B"%string)
                   [TisRange (TixConst 0) (TixConst 64);
                    TisRange (TixVar "n0"%string) (TixAdd (TixVar "n0"%string) (TixConst 512))])
                64%nat 512%nat false;
              TsContraction 0 (accum_var_ref 0 "c_psum"%string)
                (tile_var_ref 1%nat "a_t"%string) (tile_var_ref 2%nat "b_tile"%string)
                128%nat 64%nat 512%nat TileBF16 TamOverwrite false;
              TsAccumDrain (tile_var_ref 3%nat "c_tile"%string) 0 "c_psum"%string 128%nat 512%nat None false;
              TsHbmStore
                (mk_tile_ref (TbrHbm 2%nat "C"%string)
                   [TisRange (TixVar "m0"%string) (TixAdd (TixVar "m0"%string) (TixConst 128));
                    TisRange (TixVar "n0"%string) (TixAdd (TixVar "n0"%string) (TixConst 512))])
                (tile_var_ref 3%nat "c_tile"%string) 128%nat 512%nat ] ];
      TsFreeTile 3%nat; TsFreeTile 2%nat; TsFreeTile 1%nat; TsFreeTile 0%nat ].

Definition reg11_p4c_3d_weights : tile_program :=
  mk_tp "nc_v2"%string 1 []
    [ TsAllocTile 0%nat "a_t"%string 128%nat [128%nat] TileBF16 false;
      TsAllocTile 1%nat "w_tile"%string 128%nat [512%nat] TileBF16 false;
      TsAllocTile 2%nat "c_tile"%string 128%nat [512%nat] TileF32 false;
      TsFor "mi"%string (TixConst 0) (TixConst 4) (TixConst 1) TlkParallel
        [ TsLet "m0"%string (TixMul (TixVar "mi"%string) (TixConst 128));
          TsFor "ni"%string (TixConst 0) (TixConst 2) (TixConst 1) TlkParallel
            [ TsLet "n0"%string (TixMul (TixVar "ni"%string) (TixConst 512));
              TsAllocAccum 0 "c_psum"%string 128%nat 512%nat;
              TsFor "ki"%string (TixConst 0) (TixConst 4) (TixConst 1) TlkReduce
                [ TsLet "k0"%string (TixMul (TixVar "ki"%string) (TixConst 128));
                  TsHbmLoad (tile_var_ref 0%nat "a_t"%string)
                    (mk_tile_ref (TbrHbm 0%nat "A_t"%string)
                       [TisRange (TixVar "k0"%string) (TixAdd (TixVar "k0"%string) (TixConst 128));
                        TisRange (TixVar "m0"%string) (TixAdd (TixVar "m0"%string) (TixConst 128))])
                    128%nat 128%nat false;
                  TsHbmLoad (tile_var_ref 1%nat "w_tile"%string)
                    (mk_tile_ref (TbrHbm 1%nat "W"%string)
                       [TisRange (TixVar "k0"%string) (TixAdd (TixVar "k0"%string) (TixConst 128));
                        TisRange (TixVar "n0"%string) (TixAdd (TixVar "n0"%string) (TixConst 512))])
                    128%nat 512%nat false;
                  TsContraction 0 (accum_var_ref 0 "c_psum"%string)
                    (tile_var_ref 0%nat "a_t"%string) (tile_var_ref 1%nat "w_tile"%string)
                    128%nat 128%nat 512%nat TileBF16 (TamOnLoopIv "ki"%string) false ];
              TsAccumDrain (tile_var_ref 2%nat "c_tile"%string) 0 "c_psum"%string 128%nat 512%nat None false;
              TsHbmStore
                (mk_tile_ref (TbrHbm 2%nat "C"%string)
                   [TisRange (TixVar "m0"%string) (TixAdd (TixVar "m0"%string) (TixConst 128));
                    TisRange (TixVar "n0"%string) (TixAdd (TixVar "n0"%string) (TixConst 512))])
                (tile_var_ref 2%nat "c_tile"%string) 128%nat 512%nat ] ];
      TsFreeTile 2%nat; TsFreeTile 1%nat; TsFreeTile 0%nat ].

Theorem reg11_fix2_hoist_zp_and_p4c_ok :
  let out2d := pass_hoist_readonly_and_strips trn1_tile_target_caps default_tile_schedule_spec reg11_zp_licm_and_p4c_2d in
  let out3d := pass_hoist_readonly_and_strips trn1_tile_target_caps default_tile_schedule_spec reg11_p4c_3d_weights in
  (* 2D: P4a hoisted zero-padded a_raw->a_t out of ni (0 transposes inside ni),
     P4c hoisted 2D (64, [2048]) b_tile_mat before mi, 0 HBM loads left inside ni! *)
  Nat.eqb (count_stmts_matching
             (fun s => match s with
                       | TsFor iv _ _ _ _ body =>
                           String.eqb iv "ni"%string &&
                           Nat.eqb (count_transposes body) 0%nat &&
                           Nat.eqb (count_hbm_loads body) 0%nat
                       | _ => false
                       end)
             (tp_body out2d)) 1%nat = true /\
  Nat.eqb (count_stmts_matching
             (fun s => match s with TsAllocTile _ _ 64%nat [2048%nat] TileBF16 _ => true | _ => false end)
             (tp_body out2d)) 1%nat = true /\
  is_some_opt (allocate_trn_tile_program TrnNCv2 out2d) = true /\
  (* 3D: P4c hoisted 3D (128, [4; 1024]) w_tile_mat before mi AND P4b hoisted
     3D (128, [4; 128]) a_t_strip before ni -> 0 HBM loads left inside ki! *)
  has_3d_strip_alloc 4%nat 1024%nat (tp_body out3d) = true /\
  has_3d_strip_alloc 4%nat 128%nat (tp_body out3d) = true /\
  Nat.eqb (count_stmts_matching
             (fun s => match s with
                       | TsFor iv _ _ _ TlkReduce body =>
                           String.eqb iv "ki"%string && Nat.eqb (count_hbm_loads body) 0%nat
                       | _ => false
                       end)
             (tp_body out3d)) 1%nat = true /\
  is_some_opt (allocate_trn_tile_program TrnNCv2 out3d) = true.
Proof.
  vm_compute. repeat split; reflexivity.
Qed.

(** *** 11.3 Fix 3: Superblocking fixes (top-level allocs, dead [c_psum],
            SwiGLU 2-accum transpose lift, 3-deep [bi/mi/ni], Mode B [for hi]) *)

Definition reg12_gemm_2x2_top_allocs : tile_program :=
  mk_tp "nc_v2"%string 1 []
    [ TsAllocTile 0%nat "a_raw"%string 128%nat [128%nat] TileBF16 false;
      TsAllocTile 1%nat "a_t"%string 128%nat [128%nat] TileBF16 false;
      TsAllocTile 2%nat "b_tile"%string 128%nat [512%nat] TileBF16 false;
      TsAllocTile 3%nat "c_tile"%string 128%nat [512%nat] TileBF16 false;
      TsFor "mi"%string (TixConst 0) (TixConst 2) (TixConst 1) TlkParallel
        [ TsLet "m0"%string (TixMul (TixVar "mi"%string) (TixConst 128));
          TsFor "ni"%string (TixConst 0) (TixConst 2) (TixConst 1) TlkParallel
            [ TsLet "n0"%string (TixMul (TixVar "ni"%string) (TixConst 512));
              TsAllocAccum 0 "c_psum"%string 128%nat 512%nat;
              TsAllocAccum 7 "t_psum"%string 128%nat 128%nat;
              TsFor "ki"%string (TixConst 0) (TixConst 2) (TixConst 1) TlkReduce
                [ TsLet "k0"%string (TixMul (TixVar "ki"%string) (TixConst 128));
                  TsHbmLoad (tile_var_ref 0%nat "a_raw"%string)
                    (mk_tile_ref (TbrHbm 0%nat "A"%string)
                       [TisRange (TixVar "m0"%string) (TixAdd (TixVar "m0"%string) (TixConst 128));
                        TisRange (TixVar "k0"%string) (TixAdd (TixVar "k0"%string) (TixConst 128))])
                    128%nat 128%nat false;
                  TsTranspose 7 "t_psum"%string (tile_var_ref 1%nat "a_t"%string)
                    (tile_var_ref 0%nat "a_raw"%string) 128%nat 128%nat TileBF16 true;
                  TsHbmLoad (tile_var_ref 2%nat "b_tile"%string)
                    (mk_tile_ref (TbrHbm 1%nat "B"%string)
                       [TisRange (TixVar "k0"%string) (TixAdd (TixVar "k0"%string) (TixConst 128));
                        TisRange (TixVar "n0"%string) (TixAdd (TixVar "n0"%string) (TixConst 512))])
                    128%nat 512%nat false;
                  TsContraction 0 (accum_var_ref 0 "c_psum"%string)
                    (tile_var_ref 1%nat "a_t"%string) (tile_var_ref 2%nat "b_tile"%string)
                    128%nat 128%nat 512%nat TileBF16 (TamOnLoopIv "ki"%string) false ];
              TsAccumDrain (tile_var_ref 3%nat "c_tile"%string) 0 "c_psum"%string 128%nat 512%nat None false;
              TsHbmStore
                (mk_tile_ref (TbrHbm 2%nat "C"%string)
                   [TisRange (TixVar "m0"%string) (TixAdd (TixVar "m0"%string) (TixConst 128));
                    TisRange (TixVar "n0"%string) (TixAdd (TixVar "n0"%string) (TixConst 512))])
                (tile_var_ref 3%nat "c_tile"%string) 128%nat 512%nat ] ];
      TsFreeTile 3%nat; TsFreeTile 2%nat; TsFreeTile 1%nat; TsFreeTile 0%nat ].

Definition reg12_swiglu_2accum : tile_program :=
  mk_tp "nc_v2"%string 1 []
    [ TsAllocTile 0%nat "x_raw"%string 128%nat [128%nat] TileBF16 false;
      TsAllocTile 1%nat "x_t"%string 128%nat [128%nat] TileBF16 false;
      TsAllocTile 2%nat "wg"%string 128%nat [512%nat] TileBF16 false;
      TsAllocTile 3%nat "wu"%string 128%nat [512%nat] TileBF16 false;
      TsAllocTile 4%nat "gs"%string 128%nat [512%nat] TileF32 false;
      TsAllocTile 5%nat "us"%string 128%nat [512%nat] TileF32 false;
      TsFor "ni"%string (TixConst 0) (TixConst 2) (TixConst 1) TlkParallel
        [ TsLet "n0"%string (TixMul (TixVar "ni"%string) (TixConst 512));
          TsFor "mi"%string (TixConst 0) (TixConst 4) (TixConst 1) TlkParallel
            [ TsLet "m0"%string (TixMul (TixVar "mi"%string) (TixConst 128));
              TsAllocAccum 0 "gate_psum"%string 128%nat 512%nat;
              TsAllocAccum 1 "up_psum"%string 128%nat 512%nat;
              TsAllocAccum 7 "t_psum"%string 128%nat 128%nat;
              TsFor "ki"%string (TixConst 0) (TixConst 4) (TixConst 1) TlkReduce
                [ TsLet "k0"%string (TixMul (TixVar "ki"%string) (TixConst 128));
                  TsHbmLoad (tile_var_ref 0%nat "x_raw"%string)
                    (mk_tile_ref (TbrHbm 0%nat "X"%string)
                       [TisRange (TixVar "m0"%string) (TixAdd (TixVar "m0"%string) (TixConst 128));
                        TisRange (TixVar "k0"%string) (TixAdd (TixVar "k0"%string) (TixConst 128))])
                    128%nat 128%nat false;
                  TsTranspose 7 "t_psum"%string (tile_var_ref 1%nat "x_t"%string)
                    (tile_var_ref 0%nat "x_raw"%string) 128%nat 128%nat TileBF16 true;
                  TsHbmLoad (tile_var_ref 2%nat "wg"%string)
                    (mk_tile_ref (TbrHbm 1%nat "Wg"%string)
                       [TisRange (TixVar "k0"%string) (TixAdd (TixVar "k0"%string) (TixConst 128));
                        TisRange (TixVar "n0"%string) (TixAdd (TixVar "n0"%string) (TixConst 512))])
                    128%nat 512%nat false;
                  TsHbmLoad (tile_var_ref 3%nat "wu"%string)
                    (mk_tile_ref (TbrHbm 2%nat "Wu"%string)
                       [TisRange (TixVar "k0"%string) (TixAdd (TixVar "k0"%string) (TixConst 128));
                        TisRange (TixVar "n0"%string) (TixAdd (TixVar "n0"%string) (TixConst 512))])
                    128%nat 512%nat false;
                  TsContraction 0 (accum_var_ref 0 "gate_psum"%string)
                    (tile_var_ref 1%nat "x_t"%string) (tile_var_ref 2%nat "wg"%string)
                    128%nat 128%nat 512%nat TileBF16 (TamOnLoopIv "ki"%string) false;
                  TsContraction 1 (accum_var_ref 1 "up_psum"%string)
                    (tile_var_ref 1%nat "x_t"%string) (tile_var_ref 3%nat "wu"%string)
                    128%nat 128%nat 512%nat TileBF16 (TamOnLoopIv "ki"%string) false ];
              TsAccumDrain (tile_var_ref 4%nat "gs"%string) 0 "gate_psum"%string 128%nat 512%nat None false;
              TsAccumDrain (tile_var_ref 5%nat "us"%string) 1 "up_psum"%string 128%nat 512%nat None false;
              TsElemBinary (tile_var_ref 4%nat "gs"%string)
                (tile_var_ref 4%nat "gs"%string) (tile_var_ref 5%nat "us"%string) TileBinMul None;
              TsHbmStore
                (mk_tile_ref (TbrHbm 3%nat "Y"%string)
                   [TisRange (TixVar "m0"%string) (TixAdd (TixVar "m0"%string) (TixConst 128));
                    TisRange (TixVar "n0"%string) (TixAdd (TixVar "n0"%string) (TixConst 512))])
                (tile_var_ref 4%nat "gs"%string) 128%nat 512%nat ] ];
      TsFreeTile 5%nat; TsFreeTile 4%nat; TsFreeTile 3%nat;
      TsFreeTile 2%nat; TsFreeTile 1%nat; TsFreeTile 0%nat ].

Definition reg12_3deep_bmm : tile_program :=
  mk_tp "nc_v2"%string 1 []
    [ TsFor "bi"%string (TixConst 0) (TixConst 4) (TixConst 1) TlkParallel
        (tp_body (mk_gemm_2d 4 2)) ].

Definition reg12_mode_b_preload_loop : tile_program :=
  mk_tp "nc_v2"%string 1 []
    [ TsFor "mi"%string (TixConst 0) (TixConst 4) (TixConst 1) TlkParallel
        [ TsLet "m0"%string (TixMul (TixVar "mi"%string) (TixConst 128));
          TsAllocTile 0%nat "q_t"%string 128%nat [128%nat] TileBF16 false;
          TsHbmLoad (tile_var_ref 0%nat "q_t"%string)
            (mk_tile_ref (TbrHbm 0%nat "Q"%string) [TisIndex (TixVar "m0"%string)])
            128%nat 128%nat false;
          TsAllocTile 1%nat "o_acc"%string 128%nat [128%nat] TileF32 true;
          TsFor "ni"%string (TixConst 0) (TixConst 4) (TixConst 1) TlkSequential
            [ TsLet "n0"%string (TixMul (TixVar "ni"%string) (TixConst 512));
              TsAllocTile 2%nat "k_blk"%string 128%nat [512%nat] TileBF16 false;
              TsFor "hi"%string (TixConst 0) (TixConst 4) (TixConst 1) TlkParallel
                [ TsLet "h0"%string (TixMul (TixVar "hi"%string) (TixConst 128));
                  TsHbmLoad
                    (mk_tile_ref (TbrTile 2%nat "k_blk"%string)
                       [TisRange (TixConst 0) (TixConst 128);
                        TisRange (TixVar "h0"%string) (TixAdd (TixVar "h0"%string) (TixConst 128))])
                    (mk_tile_ref (TbrHbm 1%nat "K"%string)
                       [TisIndex (TixVar "n0"%string); TisIndex (TixVar "h0"%string)])
                    128%nat 128%nat false ];
              TsAllocAccum 0 "s_psum"%string 128%nat 512%nat;
              TsAllocTile 3%nat "s_tile"%string 128%nat [512%nat] TileF32 false;
              TsFor "sub"%string (TixConst 0) (TixConst 4) (TixConst 1) TlkParallel
                [ TsContraction 0 (accum_var_ref 0 "s_psum"%string)
                    (tile_var_ref 0%nat "q_t"%string) (tile_var_ref 2%nat "k_blk"%string)
                    128%nat 128%nat 128%nat TileBF16 TamOverwrite false;
                  TsAccumDrain (tile_var_ref 3%nat "s_tile"%string) 0 "s_psum"%string 128%nat 128%nat None false ];
              TsFreeTile 3%nat; TsFreeTile 2%nat ];
          TsHbmStore (hbm_var_ref 2%nat "O"%string) (tile_var_ref 1%nat "o_acc"%string) 128%nat 128%nat;
          TsFreeTile 1%nat; TsFreeTile 0%nat ] ].

Theorem reg12_fix3_superblock_and_modes_ok :
  let out_2x2 := run_tile_opt_pipeline trn1_tile_target_caps TilePolicyBounded
                   (sched_with_sb 2%nat 2%nat) reg12_gemm_2x2_top_allocs in
  let out_sw := run_tile_opt_pipeline trn1_tile_target_caps TilePolicyBounded
                  default_tile_schedule_spec reg12_swiglu_2accum in
  let out_3d := pass_unroll_and_jam trn1_tile_target_caps default_tile_schedule_spec reg12_3deep_bmm in
  let out_mb := pass_unroll_and_jam trn1_tile_target_caps default_tile_schedule_spec reg12_mode_b_preload_loop in
  (* 2x2 with top-level allocs: psum_00..11 present, dead c_psum removed, allocator passes! *)
  has_accum_named "psum_00"%string (tp_body out_2x2) = true /\
  has_accum_named "psum_11"%string (tp_body out_2x2) = true /\
  has_accum_named "c_psum"%string (tp_body out_2x2) = false /\
  is_some_opt (allocate_trn_tile_program TrnNCv2 out_2x2) = true /\
  (* SwiGLU 2-accum: lifts x_t_strip before 8-bank ki loop -> 8 distinct banks, allocator passes! *)
  has_3d_strip_alloc 4%nat 128%nat (tp_body out_sw) = true /\
  Nat.eqb (count_distinct_contraction_banks (tp_body out_sw)) 8%nat = true /\
  is_some_opt (allocate_trn_tile_program TrnNCv2 out_sw) = true /\
  (* 3-deep bi/mi/ni: keeps outer bi loop intact (step 1) and superblocks inner mi/ni to 8 banks! *)
  Nat.eqb (count_stmts_matching
             (fun s => match s with
                       | TsFor iv (TixConst 0) (TixConst 4) (TixConst 1) TlkParallel _ =>
                           String.eqb iv "bi"%string
                       | _ => false
                       end)
             (tp_body out_3d)) 1%nat = true /\
  Nat.eqb (count_distinct_contraction_banks (tp_body out_3d)) 8%nat = true /\
  is_some_opt (allocate_trn_tile_program TrnNCv2 out_3d) = true /\
  (* Mode B with shared for-hi preload loop + nested drain: unrolls mi by 2, 1 shared K load loop *)
  Nat.eqb (count_kv_loads_in_seq (tp_body out_mb)) 1%nat = true /\
  Nat.eqb (count_stmts_matching
             (fun s => match s with TsContraction _ _ _ _ _ _ _ _ _ _ => true | _ => false end)
             (tp_body out_mb)) 2%nat = true /\
  is_some_opt (allocate_trn_tile_program TrnNCv2 out_mb) = true.
Proof.
  vm_compute. repeat split; reflexivity.
Qed.

(** *** 11.4 Fix 4: Slice->[TsTranspose] forwarding + AdamW 9->5 tile coalescing *)

Definition reg13_slice_transpose_and_adamw : tile_program :=
  mk_tp "nc_v2"%string 1 []
    [ (* Slice->Transpose forwarding (p_sub / x_blk elimination) *)
      TsAllocTile 0%nat "p_bf"%string 128%nat [512%nat] TileBF16 false;
      TsAllocTile 1%nat "p_sub"%string 128%nat [128%nat] TileBF16 false;
      TsAllocTile 2%nat "p_t"%string 128%nat [128%nat] TileBF16 false;
      TsAllocAccum 7 "t_psum"%string 128%nat 128%nat;
      TsElemUnaryExact (tile_var_ref 1%nat "p_sub"%string)
        (mk_tile_ref (TbrTile 0%nat "p_bf"%string)
           [TisRange (TixConst 0) (TixConst 128); TisRange (TixConst 0) (TixConst 128)])
        TileUnaryCopy false None;
      TsTranspose 7 "t_psum"%string (tile_var_ref 2%nat "p_t"%string)
        (tile_var_ref 1%nat "p_sub"%string) 128%nat 128%nat TileBF16 true;
      TsHbmStore (hbm_var_ref 0%nat "PT"%string) (tile_var_ref 2%nat "p_t"%string) 128%nat 128%nat;
      TsFreeTile 2%nat; TsFreeTile 1%nat; TsFreeTile 0%nat ].

Definition reg13_adamw_9_tiles : tile_program :=
  mk_tp "nc_v2"%string 1 []
    [ TsAllocTile 0%nat "ld_0"%string 128%nat [128%nat] TileF32 false;
      TsAllocTile 1%nat "ld_1"%string 128%nat [128%nat] TileF32 false;
      TsAllocTile 2%nat "ld_2"%string 128%nat [128%nat] TileF32 false;
      TsAllocTile 3%nat "ld_3"%string 128%nat [128%nat] TileF32 false;
      TsAllocTile 4%nat "memo_0"%string 128%nat [128%nat] TileF32 true;
      TsAllocTile 5%nat "memo_1"%string 128%nat [128%nat] TileF32 true;
      TsAllocTile 6%nat "tmp_0"%string 128%nat [128%nat] TileF32 false;
      TsAllocTile 7%nat "tmp_1"%string 128%nat [128%nat] TileF32 true;
      TsAllocTile 8%nat "tmp_2"%string 128%nat [128%nat] TileF32 false;
      TsHbmLoad (tile_var_ref 0%nat "ld_0"%string) (hbm_var_ref 0%nat "P"%string) 128%nat 128%nat false;
      TsHbmLoad (tile_var_ref 1%nat "ld_1"%string) (hbm_var_ref 1%nat "M"%string) 128%nat 128%nat false;
      TsHbmLoad (tile_var_ref 2%nat "ld_2"%string) (hbm_var_ref 2%nat "V"%string) 128%nat 128%nat false;
      TsHbmLoad (tile_var_ref 3%nat "ld_3"%string) (hbm_var_ref 3%nat "G"%string) 128%nat 128%nat false;
      (* m_new = 0.9*m + 0.1*g *)
      TsElemScalar (tile_var_ref 6%nat "tmp_0"%string) (tile_var_ref 1%nat "ld_1"%string)
        TileBinMul (TscSci 9 (-1)) None false None;
      TsElemScalar (tile_var_ref 7%nat "tmp_1"%string) (tile_var_ref 3%nat "ld_3"%string)
        TileBinMul (TscSci 1 (-1)) None false None;
      TsElemBinary (tile_var_ref 4%nat "memo_0"%string)
        (tile_var_ref 6%nat "tmp_0"%string) (tile_var_ref 7%nat "tmp_1"%string) TileBinAdd None;
      TsHbmStore (hbm_var_ref 4%nat "M_out"%string) (tile_var_ref 4%nat "memo_0"%string) 128%nat 128%nat;
      (* v_new = 0.999*v + 0.001*(g*g) *)
      TsElemScalar (tile_var_ref 6%nat "tmp_0"%string) (tile_var_ref 2%nat "ld_2"%string)
        TileBinMul (TscSci 999 (-3)) None false None;
      TsElemBinary (tile_var_ref 7%nat "tmp_1"%string)
        (tile_var_ref 3%nat "ld_3"%string) (tile_var_ref 3%nat "ld_3"%string) TileBinMul None;
      TsElemScalar (tile_var_ref 8%nat "tmp_2"%string) (tile_var_ref 7%nat "tmp_1"%string)
        TileBinMul (TscSci 1 (-3)) None false None;
      TsElemBinary (tile_var_ref 5%nat "memo_1"%string)
        (tile_var_ref 6%nat "tmp_0"%string) (tile_var_ref 8%nat "tmp_2"%string) TileBinAdd None;
      TsHbmStore (hbm_var_ref 5%nat "V_out"%string) (tile_var_ref 5%nat "memo_1"%string) 128%nat 128%nat;
      (* p_new = p - 0.001 * m_new * rsqrt(v_new + 1e-8) *)
      TsElemScalar (tile_var_ref 7%nat "tmp_1"%string) (tile_var_ref 5%nat "memo_1"%string)
        TileBinAdd (TscSci 1 (-8)) None false None;
      TsElemLut (tile_var_ref 7%nat "tmp_1"%string) (tile_var_ref 7%nat "tmp_1"%string)
        TileLutRsqrt None None false None;
      TsElemBinary (tile_var_ref 6%nat "tmp_0"%string)
        (tile_var_ref 4%nat "memo_0"%string) (tile_var_ref 7%nat "tmp_1"%string) TileBinMul None;
      TsElemScalar (tile_var_ref 6%nat "tmp_0"%string) (tile_var_ref 6%nat "tmp_0"%string)
        TileBinMul (TscSci 1 (-3)) None false None;
      TsElemBinary (tile_var_ref 8%nat "tmp_2"%string)
        (tile_var_ref 0%nat "ld_0"%string) (tile_var_ref 6%nat "tmp_0"%string) TileBinSub None;
      TsHbmStore (hbm_var_ref 6%nat "P_out"%string) (tile_var_ref 8%nat "tmp_2"%string) 128%nat 128%nat;
      TsFreeTile 8%nat; TsFreeTile 7%nat; TsFreeTile 6%nat; TsFreeTile 5%nat;
      TsFreeTile 4%nat; TsFreeTile 3%nat; TsFreeTile 2%nat; TsFreeTile 1%nat; TsFreeTile 0%nat ].

Theorem reg13_fix4_slice_transpose_and_adamw_ok :
  let out_tr := pass_copy_slice_and_coalesce trn1_tile_target_caps reg13_slice_transpose_and_adamw in
  let out_aw := pass_copy_slice_and_coalesce trn1_tile_target_caps reg13_adamw_9_tiles in
  (* p_sub eliminated: 0 copies, 2 allocs (p_bf, p_t), transpose reads p_bf slice directly *)
  Nat.eqb (count_copies (tp_body out_tr)) 0%nat = true /\
  Nat.eqb (count_allocs (tp_body out_tr)) 2%nat = true /\
  Nat.eqb (count_stmts_matching
             (fun s => match s with
                       | TsTranspose _ _ _ src _ _ _ _ =>
                           match tr_id src, tr_slices src with
                           | TbrTile 0%nat _, [_; _] => true
                           | _, _ => false
                           end
                       | _ => false
                       end)
             (tp_body out_tr)) 1%nat = true /\
  is_some_opt (allocate_trn_tile_program TrnNCv2 out_tr) = true /\
  (* AdamW: 9 allocs -> 5 allocs, 0 copies, 0 redundant zeroed=true, allocator passes *)
  Nat.eqb (count_allocs (tp_body reg13_adamw_9_tiles)) 9%nat = true /\
  Nat.leb (count_allocs (tp_body out_aw)) 5%nat = true /\
  Nat.eqb (count_copies (tp_body out_aw)) 0%nat = true /\
  Nat.eqb (count_stmts_matching
             (fun s => match s with TsAllocTile _ _ _ _ _ true => true | _ => false end)
             (tp_body out_aw)) 0%nat = true /\
  is_some_opt (allocate_trn_tile_program TrnNCv2 out_aw) = true.
Proof.
  vm_compute. repeat split; reflexivity.
Qed.

(** *** 11.5 Fix 5: In-place [ActReduce(Exp)] (even when [ex] read later / skipping
            intervening ops to BF16 cast), scaled drain BF16 fold, and loop-post scale pushdown *)

Definition reg14_peephole_upgrades : tile_program :=
  mk_tp "nc_v2"%string 1 []
    [ TsAllocTile 0%nat "s_sbuf"%string 128%nat [512%nat] TileF32 false;
      TsAllocTile 1%nat "m_ref"%string 128%nat [1%nat] TileF32 false;
      TsAllocTile 2%nat "l_sum"%string 128%nat [1%nat] TileF32 false;
      TsAllocTile 3%nat "inv_l"%string 128%nat [1%nat] TileF32 false;
      TsAllocTile 4%nat "p_bf"%string 128%nat [512%nat] TileBF16 false;
      TsAllocTile 5%nat "s_live"%string 128%nat [512%nat] TileF32 false;
      TsAllocTile 6%nat "pv_tmp"%string 128%nat [512%nat] TileF32 false;
      TsAllocTile 7%nat "o_bf"%string 128%nat [512%nat] TileBF16 false;
      TsAllocTile 8%nat "q_t"%string 128%nat [128%nat] TileBF16 false;
      TsAllocTile 9%nat "k_t"%string 128%nat [128%nat] TileBF16 false;
      TsAllocAccum 0 "s_psum"%string 128%nat 128%nat;
      (* Rule (e3): loop-post scale pushdown into TsAccumDrain across TsFreeTile *)
      TsFor "sub_ni"%string (TixConst 0) (TixConst 4) (TixConst 1) TlkParallel
        [ TsLet "sub_n0"%string (TixMul (TixVar "sub_ni"%string) (TixConst 128));
          TsContraction 0 (accum_var_ref 0 "s_psum"%string)
            (tile_var_ref 8%nat "q_t"%string) (tile_var_ref 9%nat "k_t"%string)
            128%nat 128%nat 128%nat TileBF16 TamOverwrite false;
          TsAccumDrain
            (mk_tile_ref (TbrTile 0%nat "s_sbuf"%string)
               [TisRange (TixConst 0) (TixConst 128);
                TisRange (TixVar "sub_n0"%string) (TixAdd (TixVar "sub_n0"%string) (TixConst 128))])
            0 "s_psum"%string 128%nat 128%nat None false ];
      TsFreeTile 9%nat;
      TsElemScalar (tile_var_ref 0%nat "s_sbuf"%string) (tile_var_ref 0%nat "s_sbuf"%string)
        TileBinMul (TscRatio 1 8) None false None;
      (* Rule (b) skip-to-BF16-cast: in-place s_sbuf -> exp -> reduce -> recip(l_sum) -> cast p_bf *)
      TsElemScalar (tile_var_ref 0%nat "s_sbuf"%string) (tile_var_ref 0%nat "s_sbuf"%string)
        TileBinSub (TscRef (tile_var_ref 1%nat "m_ref"%string)) None false None;
      TsElemLut (tile_var_ref 0%nat "s_sbuf"%string) (tile_var_ref 0%nat "s_sbuf"%string)
        TileLutExp None None false None;
      TsRowReduce (tile_var_ref 2%nat "l_sum"%string) (tile_var_ref 0%nat "s_sbuf"%string)
        TileRedAdd 1%nat 128%nat 512%nat;
      TsElemLut (tile_var_ref 3%nat "inv_l"%string) (tile_var_ref 2%nat "l_sum"%string)
        TileLutRecip None None false None;
      TsElemUnaryExact (tile_var_ref 4%nat "p_bf"%string) (tile_var_ref 0%nat "s_sbuf"%string)
        (TileUnaryCast TileBF16) false None;
      (* Rule (b) in-place with live ex read later (fused_bmm_softmax pattern) *)
      TsElemScalar (tile_var_ref 5%nat "s_live"%string) (tile_var_ref 5%nat "s_live"%string)
        TileBinSub (TscRef (tile_var_ref 1%nat "m_ref"%string)) None false None;
      TsElemLut (tile_var_ref 5%nat "s_live"%string) (tile_var_ref 5%nat "s_live"%string)
        TileLutExp None None false None;
      TsRowReduce (tile_var_ref 2%nat "l_sum"%string) (tile_var_ref 5%nat "s_live"%string)
        TileRedAdd 1%nat 128%nat 512%nat;
      TsElemScalar (tile_var_ref 5%nat "s_live"%string) (tile_var_ref 5%nat "s_live"%string)
        TileBinMul (TscRef (tile_var_ref 3%nat "inv_l"%string)) None false None;
      (* Rule (e2): scaled PSUM drain + BF16 cast -> single scaled drain into o_bf *)
      TsAllocAccum 1 "pv_psum"%string 128%nat 512%nat;
      TsContraction 1 (accum_var_ref 1 "pv_psum"%string)
        (tile_var_ref 8%nat "q_t"%string) (tile_var_ref 4%nat "p_bf"%string)
        128%nat 128%nat 512%nat TileBF16 TamOverwrite false;
      TsAccumDrain (tile_var_ref 6%nat "pv_tmp"%string) 1 "pv_psum"%string 128%nat 512%nat
        (Some (TscRef (tile_var_ref 3%nat "inv_l"%string))) false;
      TsElemUnaryExact (tile_var_ref 7%nat "o_bf"%string) (tile_var_ref 6%nat "pv_tmp"%string)
        (TileUnaryCast TileBF16) false None;
      TsHbmStore (hbm_var_ref 0%nat "O"%string) (tile_var_ref 7%nat "o_bf"%string) 128%nat 512%nat;
      TsHbmStore (hbm_var_ref 1%nat "SM"%string) (tile_var_ref 5%nat "s_live"%string) 128%nat 512%nat;
      TsFreeTile 8%nat; TsFreeTile 7%nat; TsFreeTile 6%nat; TsFreeTile 5%nat;
      TsFreeTile 4%nat; TsFreeTile 3%nat; TsFreeTile 2%nat; TsFreeTile 1%nat; TsFreeTile 0%nat ].

Definition reg14_loop_drain_exact : tile_program :=
  mk_tp "nc_v2"%string 1 []
    [ TsAllocTile 0%nat "s_sbuf"%string 128%nat [512%nat] TileF32 false;
      TsAllocTile 2%nat "tmp"%string 128%nat [128%nat] TileBF16 false;
      TsAllocAccum 0 "s_psum"%string 128%nat 128%nat;
      TsFor "sub_ni"%string (TixConst 0) (TixConst 4) (TixConst 1) TlkParallel
        [ TsLet "sub_n0"%string (TixMul (TixVar "sub_ni"%string) (TixConst 128));
          TsAccumDrain
            (mk_tile_ref (TbrTile 0%nat "s_sbuf"%string)
               [TisRange (TixConst 0) (TixConst 128);
                TisRange (TixVar "sub_n0"%string) (TixAdd (TixVar "sub_n0"%string) (TixConst 128))])
            0 "s_psum"%string 128%nat 128%nat None false ];
      TsFreeTile 2%nat;
      TsElemScalar (tile_var_ref 0%nat "s_sbuf"%string) (tile_var_ref 0%nat "s_sbuf"%string)
        TileBinMul (TscRatio 1 8) None false None;
      TsFreeTile 0%nat ].

Theorem reg14_fix5_peephole_upgrades_ok :
  let out := pass_peephole_fuse trn1_tile_target_caps TilePolicyBounded default_tile_schedule_spec reg14_peephole_upgrades in
  let out_ex := pass_peephole_fuse trn1_tile_target_caps TilePolicyExact default_tile_schedule_spec reg14_loop_drain_exact in
  (* 2 scaled PSUM drains: QK^T pushed into sub_ni loop (e3) + PV cast-folded into o_bf (e2)! *)
  Nat.eqb (count_stmts_matching
             (fun s => match s with TsAccumDrain _ _ _ _ _ (Some _) false => true | _ => false end)
             (tp_body out)) 2%nat = true /\
  (* 0 remaining TileUnaryCast TileBF16 (both folded: p_bf into ActReduce, o_bf into AccumDrain!) *)
  Nat.eqb (count_stmts_matching
             (fun s => match s with TsElemUnaryExact _ _ (TileUnaryCast TileBF16) _ _ => true | _ => false end)
             (tp_body out)) 0%nat = true /\
  (* 2 TsActReduce(TactExp): one writing directly to p_bf (tid 4), one writing to live s_live (tid 5) *)
  Nat.eqb (count_act_reduce (tp_body out)) 2%nat = true /\
  Nat.eqb (count_stmts_matching
             (fun s => match s with
                       | TsActReduce dst _ TactExp (Some _) TileRedAdd _ =>
                           match tr_id dst with TbrTile 4%nat _ => true | _ => false end
                       | _ => false
                       end)
             (tp_body out)) 1%nat = true /\
  is_some_opt (allocate_trn_tile_program TrnNCv2 out) = true /\
  (* Exact policy: loop-post scale pushdown fires AND preserves TilePolicyExact! *)
  tile_program_policy_okb TilePolicyExact reg14_loop_drain_exact = true /\
  tile_program_policy_okb TilePolicyExact out_ex = true /\
  Nat.eqb (count_stmts_matching
             (fun s => match s with TsAccumDrain _ _ _ _ _ (Some _) false => true | _ => false end)
             (tp_body out_ex)) 1%nat = true.
Proof.
  vm_compute. repeat split; reflexivity.
Qed.

(** ** 12. Layer 1 Roofline Audit Optimization Regressions (P0-1 through P2-11c) *)

(** *** 12.1 P0-1: Scoped Transpose PSUM Allocation ([pass_scope_transpose_accums]) *)

Fixpoint count_scoped_transpose_pairs_fuel (fuel : nat) (stmts : list tile_stmt) {struct fuel} : nat :=
  match fuel with
  | 0%nat => 0%nat
  | S fuel' =>
      let fix go (xs : list tile_stmt) {struct xs} : nat :=
        match xs with
        | [] => 0%nat
        | TsAllocAccum b1 nm1 _ _ :: TsTranspose b2 nm2 _ _ _ _ _ _ :: rest =>
            ((if Z.eqb b1 b2 && String.eqb nm1 nm2 then 1%nat else 0%nat) + go rest)%nat
        | TsFor _ _ _ _ _ body :: rest =>
            (count_scoped_transpose_pairs_fuel fuel' body + go rest)%nat
        | TsIf _ tb eb :: rest =>
            (count_scoped_transpose_pairs_fuel fuel' tb +
             count_scoped_transpose_pairs_fuel fuel' eb + go rest)%nat
        | _ :: rest => go rest
        end in
      go stmts
  end.

Definition count_scoped_transpose_pairs (stmts : list tile_stmt) : nat :=
  count_scoped_transpose_pairs_fuel (S (tile_stmts_depth stmts)) stmts.

Definition reg15_transpose_accums_prog : tile_program :=
  mk_tp "nc_v2"%string 1 []
    [ TsAllocAccum 7 "t_psum"%string 128%nat 128%nat;
      TsAllocAccum 0 "c_psum"%string 128%nat 512%nat;
      TsAllocTile 0%nat "a_raw"%string 128%nat [128%nat] TileBF16 false;
      TsAllocTile 1%nat "a_t"%string 128%nat [128%nat] TileBF16 false;
      TsAllocTile 2%nat "b_tile"%string 128%nat [512%nat] TileBF16 false;
      TsAllocTile 3%nat "c_tile"%string 128%nat [512%nat] TileF32 false;
      TsFor "ki"%string (TixConst 0) (TixConst 2) (TixConst 1) TlkParallel
        [ TsHbmLoad (tile_var_ref 0%nat "a_raw"%string) (hbm_var_ref 0%nat "A"%string) 128%nat 128%nat false;
          TsTranspose 7 "t_psum"%string (tile_var_ref 1%nat "a_t"%string)
            (tile_var_ref 0%nat "a_raw"%string) 128%nat 128%nat TileBF16 false ];
      TsTranspose 7 "t_psum"%string (tile_var_ref 1%nat "a_t"%string)
        (tile_var_ref 0%nat "a_raw"%string) 128%nat 128%nat TileBF16 false;
      TsHbmLoad (tile_var_ref 2%nat "b_tile"%string) (hbm_var_ref 1%nat "B"%string) 128%nat 512%nat false;
      TsContraction 0 (accum_var_ref 0 "c_psum"%string)
        (tile_var_ref 1%nat "a_t"%string) (tile_var_ref 2%nat "b_tile"%string)
        128%nat 128%nat 512%nat TileBF16 TamOverwrite false;
      TsAccumDrain (tile_var_ref 3%nat "c_tile"%string) 0 "c_psum"%string 128%nat 512%nat None false;
      TsHbmStore (hbm_var_ref 2%nat "C"%string) (tile_var_ref 3%nat "c_tile"%string) 128%nat 512%nat;
      TsFreeTile 3%nat; TsFreeTile 2%nat; TsFreeTile 1%nat; TsFreeTile 0%nat ].

Theorem reg15_scope_transpose_accums_ok :
  let out_trn := pass_scope_transpose_accums trn1_tile_target_caps reg15_transpose_accums_prog in
  let out_tpu := pass_scope_transpose_accums tpu_v5e_tile_target_caps reg15_transpose_accums_prog in
  (* Outer t_psum removed, unique fresh t_psum_0 and t_psum_1 scoped before each TsTranspose *)
  has_accum_named "t_psum"%string (tp_body out_trn) = false /\
  has_accum_named "t_psum_0"%string (tp_body out_trn) = true /\
  has_accum_named "t_psum_1"%string (tp_body out_trn) = true /\
  Nat.eqb (count_scoped_transpose_pairs (tp_body out_trn)) 2%nat = true /\
  (* Contraction accumulator c_psum is untouched *)
  has_accum_named "c_psum"%string (tp_body out_trn) = true /\
  is_some_opt (allocate_trn_tile_program TrnNCv2 out_trn) = true /\
  (* TPU no-op: ttc_allow_scoped_allocs = false *)
  has_accum_named "t_psum"%string (tp_body out_tpu) = true /\
  has_accum_named "t_psum_0"%string (tp_body out_tpu) = false.
Proof.
  vm_compute. repeat split; reflexivity.
Qed.

(** *** 12.2 P0-2 / P1-5C / P1-8: Stationary-Outer Order, 2x4 Default, Row-Epilogue Guard,
            Coalesced Output Row Drain & Input Loads, and Odd-Trip Remainder Peeling *)

Fixpoint collect_contraction_lhs_slices_col0_stmt (st : tile_stmt) {struct st} : list Z :=
  let fix go (xs : list tile_stmt) {struct xs} : list Z :=
    match xs with
    | [] => []
    | s :: rest => collect_contraction_lhs_slices_col0_stmt s ++ go rest
    end in
  match st with
  | TsContraction _ _ lhs _ _ _ _ _ _ _ =>
      match tr_slices lhs with
      | [_; TisRange (TixConst lo) _] => [lo]
      | _ => []
      end
  | TsFor _ _ _ _ _ body => go body
  | TsIf _ tb eb => go tb ++ go eb
  | _ => []
  end.

Definition collect_contraction_lhs_slices_col0 (stmts : list tile_stmt) : list Z :=
  flat_map collect_contraction_lhs_slices_col0_stmt stmts.

(* N-outer (ni in 0..8, mi in 0..4, ki in 0..2), lhs=a_tile(mi), rhs=b_strip(ni):
   Expects 4(N)x2(M) superblock, stationary lhs held constant across 4 consecutive matmuls,
   coalesced 2x(128, 2048) output stores, and coalesced 1x(128, 256) streaming a_tile_blk load! *)
Definition reg16_n_outer_gemm : tile_program :=
  mk_tp "nc_v2"%string 1 []
    [ TsFor "ni"%string (TixConst 0) (TixConst 8) (TixConst 1) TlkParallel
        [ TsLet "n0"%string (TixMul (TixVar "ni"%string) (TixConst 512));
          TsAllocTile 0%nat "b_strip"%string 128%nat [2%nat; 512%nat] TileBF16 false;
          TsFor "ki"%string (TixConst 0) (TixConst 2) (TixConst 1) TlkParallel
            [ TsLet "k0"%string (TixMul (TixVar "ki"%string) (TixConst 128));
              TsHbmLoad
                (mk_tile_ref (TbrTile 0%nat "b_strip"%string)
                   [TisRange (TixConst 0) (TixConst 128);
                    TisIndex (TixVar "ki"%string);
                    TisRange (TixConst 0) (TixConst 512)])
                (mk_tile_ref (TbrHbm 1%nat "B"%string)
                   [TisRange (TixVar "k0"%string) (TixAdd (TixVar "k0"%string) (TixConst 128));
                    TisRange (TixVar "n0"%string) (TixAdd (TixVar "n0"%string) (TixConst 512))])
                128%nat 512%nat false ];
          TsFor "mi"%string (TixConst 0) (TixConst 4) (TixConst 1) TlkParallel
            [ TsLet "m0"%string (TixMul (TixVar "mi"%string) (TixConst 128));
              TsAllocAccum 0 "c_psum"%string 128%nat 512%nat;
              TsFor "ki"%string (TixConst 0) (TixConst 2) (TixConst 1) TlkReduce
                [ TsLet "k0"%string (TixMul (TixVar "ki"%string) (TixConst 128));
                  TsAllocTile 1%nat "a_tile"%string 128%nat [128%nat] TileBF16 false;
                  TsHbmLoad (tile_var_ref 1%nat "a_tile"%string)
                    (mk_tile_ref (TbrHbm 0%nat "A_T"%string)
                       [TisRange (TixVar "k0"%string) (TixAdd (TixVar "k0"%string) (TixConst 128));
                        TisRange (TixVar "m0"%string) (TixAdd (TixVar "m0"%string) (TixConst 128))])
                    128%nat 128%nat false;
                  TsContraction 0 (accum_var_ref 0 "c_psum"%string)
                    (tile_var_ref 1%nat "a_tile"%string)
                    (mk_tile_ref (TbrTile 0%nat "b_strip"%string)
                       [TisRange (TixConst 0) (TixConst 128);
                        TisIndex (TixVar "ki"%string);
                        TisRange (TixConst 0) (TixConst 512)])
                    128%nat 128%nat 512%nat TileBF16 (TamOnLoopIv "ki"%string) false;
                  TsFreeTile 1%nat ];
              TsAllocTile 2%nat "c_sbuf"%string 128%nat [512%nat] TileBF16 false;
              TsAccumDrain (tile_var_ref 2%nat "c_sbuf"%string) 0 "c_psum"%string 128%nat 512%nat None false;
              TsHbmStore
                (mk_tile_ref (TbrHbm 2%nat "C"%string)
                   [TisRange (TixVar "m0"%string) (TixAdd (TixVar "m0"%string) (TixConst 128));
                    TisRange (TixVar "n0"%string) (TixAdd (TixVar "n0"%string) (TixConst 512))])
                (tile_var_ref 2%nat "c_sbuf"%string) 128%nat 512%nat;
              TsFreeTile 2%nat ];
          TsFreeTile 0%nat ] ].

(* Row-epilogue SBUF guard: outer_post allocates s_all (128, 1024) FP32 (4096 B) ->
   caps outer unroll at <= 2 so N=1024 (t_i=2) picks 2x2 (4 banks), NOT 4x2 (8 banks). *)
Definition reg16_row_epilogue_guard : tile_program :=
  mk_tp "nc_v2"%string 1 []
    [ TsFor "mi"%string (TixConst 0) (TixConst 8) (TixConst 1) TlkParallel
        [ TsLet "m0"%string (TixMul (TixVar "mi"%string) (TixConst 128));
          TsAllocTile 0%nat "s_all"%string 128%nat [1024%nat] TileF32 false;
          TsFor "ni"%string (TixConst 0) (TixConst 2) (TixConst 1) TlkParallel
            [ TsLet "n0"%string (TixMul (TixVar "ni"%string) (TixConst 512));
              TsAllocAccum 0 "c_psum"%string 128%nat 512%nat;
              TsFor "ki"%string (TixConst 0) (TixConst 2) (TixConst 1) TlkReduce
                [ TsLet "k0"%string (TixMul (TixVar "ki"%string) (TixConst 128));
                  TsAllocTile 1%nat "a_t"%string 128%nat [128%nat] TileBF16 false;
                  TsAllocTile 2%nat "b_t"%string 128%nat [512%nat] TileBF16 false;
                  TsHbmLoad (tile_var_ref 1%nat "a_t"%string)
                    (mk_tile_ref (TbrHbm 0%nat "A"%string) [TisIndex (TixVar "m0"%string); TisIndex (TixVar "k0"%string)])
                    128%nat 128%nat false;
                  TsHbmLoad (tile_var_ref 2%nat "b_t"%string)
                    (mk_tile_ref (TbrHbm 1%nat "B"%string) [TisIndex (TixVar "k0"%string); TisIndex (TixVar "n0"%string)])
                    128%nat 512%nat false;
                  TsContraction 0 (accum_var_ref 0 "c_psum"%string)
                    (tile_var_ref 1%nat "a_t"%string) (tile_var_ref 2%nat "b_t"%string)
                    128%nat 128%nat 512%nat TileBF16 (TamOnLoopIv "ki"%string) false;
                  TsFreeTile 2%nat; TsFreeTile 1%nat ];
              TsAccumDrain
                (mk_tile_ref (TbrTile 0%nat "s_all"%string)
                   [TisRange (TixConst 0) (TixConst 128);
                    TisRange (TixVar "n0"%string) (TixAdd (TixVar "n0"%string) (TixConst 512))])
                0 "c_psum"%string 128%nat 512%nat None false ];
          TsHbmStore
            (mk_tile_ref (TbrHbm 2%nat "Out"%string)
               [TisRange (TixVar "m0"%string) (TixAdd (TixVar "m0"%string) (TixConst 128));
                TisRange (TixConst 0) (TixConst 1024)])
            (tile_var_ref 0%nat "s_all"%string) 128%nat 1024%nat;
          TsFreeTile 0%nat ] ].

(* Odd-trip remainder peeling: SwiGLU pattern with N_tiles=9 (odd), M_tiles=4, 2 accums ->
   main loop ni_g in 0..4 (2x2 = 8 banks) + peeled remainder ni=8 with fresh tids! *)
Definition reg16_odd_trip_swiglu : tile_program :=
  mk_tp "nc_v2"%string 1 []
    [ TsFor "ni"%string (TixConst 0) (TixConst 9) (TixConst 1) TlkParallel
        [ TsLet "n0"%string (TixMul (TixVar "ni"%string) (TixConst 512));
          TsFor "mi"%string (TixConst 0) (TixConst 4) (TixConst 1) TlkParallel
            [ TsLet "m0"%string (TixMul (TixVar "mi"%string) (TixConst 128));
              TsAllocAccum 0 "gate_psum"%string 128%nat 512%nat;
              TsAllocAccum 1 "up_psum"%string 128%nat 512%nat;
              TsFor "ki"%string (TixConst 0) (TixConst 2) (TixConst 1) TlkReduce
                [ TsLet "k0"%string (TixMul (TixVar "ki"%string) (TixConst 128));
                  TsAllocTile 0%nat "x_t"%string 128%nat [128%nat] TileBF16 false;
                  TsAllocTile 1%nat "wg"%string 128%nat [512%nat] TileBF16 false;
                  TsAllocTile 2%nat "wu"%string 128%nat [512%nat] TileBF16 false;
                  TsHbmLoad (tile_var_ref 0%nat "x_t"%string)
                    (mk_tile_ref (TbrHbm 0%nat "X"%string) [TisIndex (TixVar "k0"%string); TisIndex (TixVar "m0"%string)])
                    128%nat 128%nat false;
                  TsHbmLoad (tile_var_ref 1%nat "wg"%string)
                    (mk_tile_ref (TbrHbm 1%nat "WG"%string) [TisIndex (TixVar "k0"%string); TisIndex (TixVar "n0"%string)])
                    128%nat 512%nat false;
                  TsHbmLoad (tile_var_ref 2%nat "wu"%string)
                    (mk_tile_ref (TbrHbm 2%nat "WU"%string) [TisIndex (TixVar "k0"%string); TisIndex (TixVar "n0"%string)])
                    128%nat 512%nat false;
                  TsContraction 0 (accum_var_ref 0 "gate_psum"%string)
                    (tile_var_ref 0%nat "x_t"%string) (tile_var_ref 1%nat "wg"%string)
                    128%nat 128%nat 512%nat TileBF16 (TamOnLoopIv "ki"%string) false;
                  TsContraction 1 (accum_var_ref 1 "up_psum"%string)
                    (tile_var_ref 0%nat "x_t"%string) (tile_var_ref 2%nat "wu"%string)
                    128%nat 128%nat 512%nat TileBF16 (TamOnLoopIv "ki"%string) false;
                  TsFreeTile 2%nat; TsFreeTile 1%nat; TsFreeTile 0%nat ];
              TsAllocTile 3%nat "g_sbuf"%string 128%nat [512%nat] TileF32 false;
              TsAllocTile 4%nat "u_sbuf"%string 128%nat [512%nat] TileF32 false;
              TsAccumDrain (tile_var_ref 3%nat "g_sbuf"%string) 0 "gate_psum"%string 128%nat 512%nat None false;
              TsAccumDrain (tile_var_ref 4%nat "u_sbuf"%string) 1 "up_psum"%string 128%nat 512%nat None false;
              TsElemBinary (tile_var_ref 3%nat "g_sbuf"%string)
                (tile_var_ref 3%nat "g_sbuf"%string) (tile_var_ref 4%nat "u_sbuf"%string) TileBinMul None;
              TsHbmStore (hbm_var_ref 3%nat "Out"%string) (tile_var_ref 3%nat "g_sbuf"%string) 128%nat 512%nat;
              TsFreeTile 4%nat; TsFreeTile 3%nat ] ] ].

Theorem reg16_stationary_outer_and_superblock_ok :
  let out_no := pass_unroll_and_jam trn1_tile_target_caps default_tile_schedule_spec reg16_n_outer_gemm in
  let out_rg := pass_unroll_and_jam trn1_tile_target_caps default_tile_schedule_spec reg16_row_epilogue_guard in
  let out_od := pass_unroll_and_jam trn1_tile_target_caps default_tile_schedule_spec reg16_odd_trip_swiglu in
  (* N-outer GEMM: 8 banks (4x2), stationary lhs slice col0 is [0;0;0;0; 128;128;128;128] *)
  Nat.eqb (count_distinct_contraction_banks (tp_body out_no)) 8%nat = true /\
  collect_contraction_lhs_slices_col0 (tp_body out_no) =
    [0; 0; 0; 0; 128; 128; 128; 128] /\
  (* Coalesced b_strip_blk (128, 2, 2048) load, coalesced streaming a_tile_blk (128, 256) load,
     and coalesced 2x(128, 2048) output stores *)
  Nat.eqb (count_stmts_matching
             (fun s => match s with TsHbmLoad _ _ 128%nat 2048%nat false => true | _ => false end)
             (tp_body out_no)) 1%nat = true /\
  Nat.eqb (count_stmts_matching
             (fun s => match s with TsHbmLoad _ _ 128%nat 256%nat false => true | _ => false end)
             (tp_body out_no)) 1%nat = true /\
  Nat.eqb (count_stmts_matching
             (fun s => match s with TsHbmStore _ _ 128%nat 2048%nat => true | _ => false end)
             (tp_body out_no)) 2%nat = true /\
  is_some_opt (allocate_trn_tile_program TrnNCv2 out_no) = true /\
  (* Small row-epilogue guard (t_o<=8, t_i<=2): caps so=1 -> picks 1x2 (2 banks), allocator passes *)
  Nat.eqb (count_distinct_contraction_banks (tp_body out_rg)) 2%nat = true /\
  is_some_opt (allocate_trn_tile_program TrnNCv2 out_rg) = true /\
  (* Odd-trip N=9 SwiGLU: main loop ni_g (0..4, 8 banks) + peeled remainder, allocator passes *)
  Nat.eqb (count_stmts_matching
             (fun s => match s with
                       | TsFor iv (TixConst 0) (TixConst 4) (TixConst 1) TlkParallel _ =>
                           String.eqb iv "ni_g"%string
                       | _ => false
                       end)
             (tp_body out_od)) 1%nat = true /\
  Nat.eqb (count_distinct_contraction_banks (tp_body out_od)) 8%nat = true /\
  is_some_opt (allocate_trn_tile_program TrnNCv2 out_od) = true.
Proof.
  vm_compute. repeat split; reflexivity.
Qed.

(** *** 12.3 P0-3: Pass 7 Peephole — Direct BF16 Cast Fold, 2-Op [tensor_scalar] Fusion,
            and Causal 2-Sweep [ActReduce(Exp)] + BF16 Cast Unlock *)

Definition reg17_bf16_and_2op_prog : tile_program :=
  mk_tp "nc_v2"%string 1 []
    [ TsAllocTile 0%nat "a"%string 128%nat [128%nat] TileF32 false;
      TsAllocTile 1%nat "b"%string 128%nat [128%nat] TileF32 false;
      TsAllocTile 2%nat "tmp_bin"%string 128%nat [128%nat] TileF32 false;
      TsAllocTile 3%nat "out_bin_bf"%string 128%nat [128%nat] TileBF16 false;
      TsAllocTile 4%nat "tmp_sc"%string 128%nat [128%nat] TileF32 false;
      TsAllocTile 5%nat "out_sc_bf"%string 128%nat [128%nat] TileBF16 false;
      TsAllocTile 6%nat "tmp_lut"%string 128%nat [128%nat] TileF32 false;
      TsAllocTile 7%nat "out_lut_bf"%string 128%nat [128%nat] TileBF16 false;
      TsAllocTile 8%nat "v_hat"%string 128%nat [128%nat] TileF32 false;
      TsAllocTile 9%nat "neg_2ref"%string 128%nat [128%nat] TileF32 false;
      (* Rule (g) on TsElemBinary *)
      TsElemBinary (tile_var_ref 2%nat "tmp_bin"%string)
        (tile_var_ref 0%nat "a"%string) (tile_var_ref 1%nat "b"%string) TileBinAdd None;
      TsElemUnaryExact (tile_var_ref 3%nat "out_bin_bf"%string)
        (tile_var_ref 2%nat "tmp_bin"%string) (TileUnaryCast TileBF16) false None;
      (* Rule (g) on TsElemScalar *)
      TsElemScalar (tile_var_ref 4%nat "tmp_sc"%string) (tile_var_ref 0%nat "a"%string)
        TileBinAdd (TscInt 1) None false None;
      TsElemUnaryExact (tile_var_ref 5%nat "out_sc_bf"%string)
        (tile_var_ref 4%nat "tmp_sc"%string) (TileUnaryCast TileBF16) false None;
      (* Rule (g) on TsElemLut *)
      TsElemLut (tile_var_ref 6%nat "tmp_lut"%string) (tile_var_ref 0%nat "a"%string)
        TileLutSilu None None false None;
      TsElemUnaryExact (tile_var_ref 7%nat "out_lut_bf"%string)
        (tile_var_ref 6%nat "tmp_lut"%string) (TileUnaryCast TileBF16) false None;
      (* Rule (h) positive: v * inv_bc2 + eps -> single 2-op tensor_scalar *)
      TsElemScalar (tile_var_ref 8%nat "v_hat"%string) (tile_var_ref 1%nat "b"%string)
        TileBinMul (TscSci 1 (-3)) None false None;
      TsElemScalar (tile_var_ref 8%nat "v_hat"%string) (tile_var_ref 8%nat "v_hat"%string)
        TileBinAdd (TscSci 1 (-8)) None false None;
      (* Rule (h) negative control: two TscRef operands must NOT fuse! *)
      TsElemScalar (tile_var_ref 9%nat "neg_2ref"%string) (tile_var_ref 0%nat "a"%string)
        TileBinMul (TscRef (tile_var_ref 1%nat "b"%string)) None false None;
      TsElemScalar (tile_var_ref 9%nat "neg_2ref"%string) (tile_var_ref 9%nat "neg_2ref"%string)
        TileBinAdd (TscRef (tile_var_ref 8%nat "v_hat"%string)) None false None;
      TsHbmStore (hbm_var_ref 0%nat "O0"%string) (tile_var_ref 3%nat "out_bin_bf"%string) 128%nat 128%nat;
      TsHbmStore (hbm_var_ref 1%nat "O1"%string) (tile_var_ref 5%nat "out_sc_bf"%string) 128%nat 128%nat;
      TsHbmStore (hbm_var_ref 2%nat "O2"%string) (tile_var_ref 7%nat "out_lut_bf"%string) 128%nat 128%nat;
      TsHbmStore (hbm_var_ref 3%nat "O3"%string) (tile_var_ref 9%nat "neg_2ref"%string) 128%nat 128%nat;
      TsFreeTile 9%nat; TsFreeTile 8%nat; TsFreeTile 7%nat; TsFreeTile 6%nat; TsFreeTile 5%nat;
      TsFreeTile 4%nat; TsFreeTile 3%nat; TsFreeTile 2%nat; TsFreeTile 1%nat; TsFreeTile 0%nat ].

Definition reg17_causal_2sweep_prog : tile_program :=
  mk_tp "nc_v2"%string 1 []
    [ TsAllocTile 0%nat "s_tile"%string 128%nat [512%nat] TileF32 false;
      TsAllocTile 1%nat "m_ref"%string 128%nat [1%nat] TileF32 false;
      TsAllocTile 2%nat "l_sum"%string 128%nat [1%nat] TileF32 false;
      TsAllocTile 3%nat "p_bf"%string 128%nat [512%nat] TileBF16 false;
      TsIf (TcondCmp TcmpLe (TixVar "n0"%string) (TixVar "m0"%string))
        [ TsCausalMask (tile_var_ref 0%nat "s_tile"%string) (tile_var_ref 0%nat "s_tile"%string)
            512%nat (TixConst 0) (TscSci (-1) 30);
          TsRowReduce (tile_var_ref 1%nat "m_ref"%string) (tile_var_ref 0%nat "s_tile"%string)
            TileRedMax 1%nat 128%nat 512%nat;
          TsElemScalar (tile_var_ref 0%nat "s_tile"%string) (tile_var_ref 0%nat "s_tile"%string)
            TileBinSub (TscRef (tile_var_ref 1%nat "m_ref"%string)) None false None;
          TsElemLut (tile_var_ref 0%nat "s_tile"%string) (tile_var_ref 0%nat "s_tile"%string)
            TileLutExp None None false None;
          (* Redundant 0.0 causal mask between exp and reduce: deleted by pre-sweep! *)
          TsCausalMask (tile_var_ref 0%nat "s_tile"%string) (tile_var_ref 0%nat "s_tile"%string)
            512%nat (TixConst 0) (TscSci 0 0);
          TsRowReduce (tile_var_ref 2%nat "l_sum"%string) (tile_var_ref 0%nat "s_tile"%string)
            TileRedAdd 1%nat 128%nat 512%nat;
          TsElemUnaryExact (tile_var_ref 3%nat "p_bf"%string) (tile_var_ref 0%nat "s_tile"%string)
            (TileUnaryCast TileBF16) false None ]
        [];
      TsHbmStore (hbm_var_ref 0%nat "P"%string) (tile_var_ref 3%nat "p_bf"%string) 128%nat 512%nat;
      TsHbmStore (hbm_var_ref 1%nat "L"%string) (tile_var_ref 2%nat "l_sum"%string) 128%nat 1%nat;
      TsFreeTile 3%nat; TsFreeTile 2%nat; TsFreeTile 1%nat; TsFreeTile 0%nat ].

Theorem reg17_peephole_bf16_2op_causal_ok :
  let out_trn := pass_peephole_fuse trn1_tile_target_caps TilePolicyBounded default_tile_schedule_spec reg17_bf16_and_2op_prog in
  let out_tpu := pass_peephole_fuse tpu_v5e_tile_target_caps TilePolicyBounded default_tile_schedule_spec reg17_bf16_and_2op_prog in
  let out_cau := pass_peephole_fuse trn1_tile_target_caps TilePolicyBounded default_tile_schedule_spec reg17_causal_2sweep_prog in
  (* All 3 BF16 casts folded directly into Binary/Scalar/Lut; 3 dead FP32 temps dropped (10 -> 7 allocs) *)
  Nat.eqb (count_stmts_matching
             (fun s => match s with TsElemUnaryExact _ _ (TileUnaryCast TileBF16) _ _ => true | _ => false end)
             (tp_body out_trn)) 0%nat = true /\
  Nat.eqb (count_allocs (tp_body out_trn)) 7%nat = true /\
  (* Exactly 1 fused 2-op tensor_scalar (v_hat); 2-ref negative control stays 2 separate ops! *)
  Nat.eqb (count_stmts_matching
             (fun s => match s with TsElemScalar _ _ TileBinMul _ (Some (TileBinAdd, _)) false _ => true | _ => false end)
             (tp_body out_trn)) 1%nat = true /\
  Nat.eqb (count_stmts_matching
             (fun s => match s with TsElemScalar _ _ _ (TscRef _) None _ _ => true | _ => false end)
             (tp_body out_trn)) 2%nat = true /\
  is_some_opt (allocate_trn_tile_program TrnNCv2 out_trn) = true /\
  (* TPU: no BF16 cast fold and no 2-op fusion *)
  Nat.eqb (count_stmts_matching
             (fun s => match s with TsElemUnaryExact _ _ (TileUnaryCast TileBF16) _ _ => true | _ => false end)
             (tp_body out_tpu)) 3%nat = true /\
  (* Causal 2-sweep: redundant 0.0 mask deleted -> unlocks ActReduce(TactExp) writing directly to p_bf! *)
  Nat.eqb (count_stmts_matching
             (fun s => match s with TsCausalMask _ _ _ _ _ => true | _ => false end)
             (tp_body out_cau)) 1%nat = true /\
  Nat.eqb (count_act_reduce (tp_body out_cau)) 1%nat = true /\
  Nat.eqb (count_stmts_matching
             (fun s => match s with TsElemUnaryExact _ _ (TileUnaryCast TileBF16) _ _ => true | _ => false end)
             (tp_body out_cau)) 0%nat = true /\
  is_some_opt (allocate_trn_tile_program TrnNCv2 out_cau) = true.
Proof.
  vm_compute. repeat split; reflexivity.
Qed.

(** *** 12.4 P0-4a: [pass_tp_offload_ve_to_se] Fix + Self-Multiply -> [TileUnarySquare] *)

Definition reg18_ve_to_se_prog : tile_program :=
  mk_tp "nc_v2"%string 1 []
    [ TsAllocTile 0%nat "g"%string 128%nat [128%nat] TileF32 false;
      TsAllocTile 1%nat "h"%string 128%nat [128%nat] TileF32 false;
      TsAllocTile 2%nat "out"%string 128%nat [128%nat] TileF32 false;
      (* (1) Const scalar mul -> SE (use_se = true) *)
      TsElemScalar (tile_var_ref 2%nat "out"%string) (tile_var_ref 0%nat "g"%string)
        TileBinMul (TscSci 9 (-1)) None false None;
      (* (2) Self-multiply g * g -> TileUnarySquare on SE *)
      TsElemBinary (tile_var_ref 2%nat "out"%string)
        (tile_var_ref 0%nat "g"%string) (tile_var_ref 0%nat "g"%string) TileBinMul None;
      (* (3) Distinct binary mul g * h -> stays TsElemBinary *)
      TsElemBinary (tile_var_ref 2%nat "out"%string)
        (tile_var_ref 0%nat "g"%string) (tile_var_ref 1%nat "h"%string) TileBinMul None;
      (* (4) Add const -> stays VE (use_se = false) *)
      TsElemScalar (tile_var_ref 2%nat "out"%string) (tile_var_ref 0%nat "g"%string)
        TileBinAdd (TscSci 1 (-8)) None false None;
      (* (5) Tensor-ref mul -> stays VE (use_se = false) *)
      TsElemScalar (tile_var_ref 2%nat "out"%string) (tile_var_ref 0%nat "g"%string)
        TileBinMul (TscRef (tile_var_ref 1%nat "h"%string)) None false None;
      (* (6) Two-op scalar -> stays VE (use_se = false) *)
      TsElemScalar (tile_var_ref 2%nat "out"%string) (tile_var_ref 0%nat "g"%string)
        TileBinMul (TscSci 1 (-3)) (Some (TileBinAdd, TscSci 1 (-8))) false None;
      TsFreeTile 2%nat; TsFreeTile 1%nat; TsFreeTile 0%nat ].

Theorem reg18_ve_to_se_and_square_ok :
  let out := pass_tp_offload_ve_to_se reg18_ve_to_se_prog in
  (* Exactly 1 SE TsElemScalar (const mul) and 3 VE TsElemScalars (add, ref-mul, 2-op) *)
  Nat.eqb (count_stmts_matching
             (fun s => match s with TsElemScalar _ _ _ _ _ true _ => true | _ => false end)
             (tp_body out)) 1%nat = true /\
  Nat.eqb (count_stmts_matching
             (fun s => match s with TsElemScalar _ _ _ _ _ false _ => true | _ => false end)
             (tp_body out)) 3%nat = true /\
  (* Self-mul rewritten to TileUnarySquare (SE), distinct mul preserved *)
  Nat.eqb (count_stmts_matching
             (fun s => match s with TsElemUnaryExact _ _ TileUnarySquare true _ => true | _ => false end)
             (tp_body out)) 1%nat = true /\
  Nat.eqb (count_stmts_matching
             (fun s => match s with TsElemBinary _ _ _ TileBinMul _ => true | _ => false end)
             (tp_body out)) 1%nat = true /\
  (* Preserves TilePolicyExact and passes NCv2 allocator *)
  tile_program_policy_okb TilePolicyExact reg18_ve_to_se_prog = true /\
  tile_program_policy_okb TilePolicyExact out = true /\
  is_some_opt (allocate_trn_tile_program TrnNCv2 out) = true.
Proof.
  vm_compute. repeat split; reflexivity.
Qed.

(** *** 12.5 P1-5A & P1-5B: P4c Contiguous Wide Load & P4b Contiguous K-Strip Load Coalescing *)

(* Falcon BMM pattern: for mi in 0..4, for ni in 0..8, b_tile (64, 512) <- B[0:64, n0:n0+512] *)
Definition reg19_p4c_wide_bmm : tile_program :=
  mk_tp "nc_v2"%string 1 []
    [ TsFor "mi"%string (TixConst 0) (TixConst 4) (TixConst 1) TlkParallel
        [ TsLet "m0"%string (TixMul (TixVar "mi"%string) (TixConst 128));
          TsAllocTile 0%nat "a_t"%string 64%nat [128%nat] TileBF16 false;
          TsHbmLoad (tile_var_ref 0%nat "a_t"%string)
            (mk_tile_ref (TbrHbm 0%nat "A"%string)
               [TisRange (TixConst 0) (TixConst 64);
                TisRange (TixVar "m0"%string) (TixAdd (TixVar "m0"%string) (TixConst 128))])
            64%nat 128%nat false;
          TsFor "ni"%string (TixConst 0) (TixConst 8) (TixConst 1) TlkParallel
            [ TsLet "n0"%string (TixMul (TixVar "ni"%string) (TixConst 512));
              TsAllocTile 1%nat "b_tile"%string 64%nat [512%nat] TileBF16 false;
              TsHbmLoad (tile_var_ref 1%nat "b_tile"%string)
                (mk_tile_ref (TbrHbm 1%nat "B"%string)
                   [TisRange (TixConst 0) (TixConst 64);
                    TisRange (TixVar "n0"%string) (TixAdd (TixVar "n0"%string) (TixConst 512))])
                64%nat 512%nat false;
              TsAllocAccum 0 "c_psum"%string 128%nat 512%nat;
              TsContraction 0 (accum_var_ref 0 "c_psum"%string)
                (tile_var_ref 0%nat "a_t"%string) (tile_var_ref 1%nat "b_tile"%string)
                128%nat 64%nat 512%nat TileBF16 TamOverwrite false;
              TsFreeTile 1%nat;
              TsAllocTile 2%nat "c_tile"%string 128%nat [512%nat] TileBF16 false;
              TsAccumDrain (tile_var_ref 2%nat "c_tile"%string) 0 "c_psum"%string 128%nat 512%nat None false;
              TsHbmStore (hbm_var_ref 2%nat "C"%string) (tile_var_ref 2%nat "c_tile"%string) 128%nat 512%nat;
              TsFreeTile 2%nat ];
          TsFreeTile 0%nat ] ].

(* P4b contiguous a_row coalescing: for mi, for ni, for ki in 0..4,
   a_raw (128, 128) <- A[m0:m0+128, k0:k0+128] + TsTranspose -> 1 wide (128, 512) a_row DMA! *)
Definition reg19_p4b_arow_gemm : tile_program :=
  mk_tp "nc_v2"%string 1 []
    [ TsFor "mi"%string (TixConst 0) (TixConst 2) (TixConst 1) TlkParallel
        [ TsLet "m0"%string (TixMul (TixVar "mi"%string) (TixConst 128));
          TsFor "ni"%string (TixConst 0) (TixConst 2) (TixConst 1) TlkParallel
            [ TsLet "n0"%string (TixMul (TixVar "ni"%string) (TixConst 512));
              TsAllocAccum 0 "c_psum"%string 128%nat 512%nat;
              TsFor "ki"%string (TixConst 0) (TixConst 4) (TixConst 1) TlkReduce
                [ TsLet "k0"%string (TixMul (TixVar "ki"%string) (TixConst 128));
                  TsAllocTile 0%nat "a_raw"%string 128%nat [128%nat] TileBF16 false;
                  TsAllocTile 1%nat "a_t"%string 128%nat [128%nat] TileBF16 false;
                  TsAllocTile 2%nat "b_tile"%string 128%nat [512%nat] TileBF16 false;
                  TsAllocAccum 7 "t_psum"%string 128%nat 128%nat;
                  TsHbmLoad (tile_var_ref 0%nat "a_raw"%string)
                    (mk_tile_ref (TbrHbm 0%nat "A"%string)
                       [TisRange (TixVar "m0"%string) (TixAdd (TixVar "m0"%string) (TixConst 128));
                        TisRange (TixVar "k0"%string) (TixAdd (TixVar "k0"%string) (TixConst 128))])
                    128%nat 128%nat false;
                  TsTranspose 7 "t_psum"%string (tile_var_ref 1%nat "a_t"%string)
                    (tile_var_ref 0%nat "a_raw"%string) 128%nat 128%nat TileBF16 false;
                  TsHbmLoad (tile_var_ref 2%nat "b_tile"%string)
                    (mk_tile_ref (TbrHbm 1%nat "B"%string)
                       [TisRange (TixVar "k0"%string) (TixAdd (TixVar "k0"%string) (TixConst 128));
                        TisRange (TixVar "n0"%string) (TixAdd (TixVar "n0"%string) (TixConst 512))])
                    128%nat 512%nat false;
                  TsContraction 0 (accum_var_ref 0 "c_psum"%string)
                    (tile_var_ref 1%nat "a_t"%string) (tile_var_ref 2%nat "b_tile"%string)
                    128%nat 128%nat 512%nat TileBF16 (TamOnLoopIv "ki"%string) false;
                  TsFreeTile 2%nat; TsFreeTile 1%nat; TsFreeTile 0%nat ];
              TsAllocTile 3%nat "c_tile"%string 128%nat [512%nat] TileF32 false;
              TsAccumDrain (tile_var_ref 3%nat "c_tile"%string) 0 "c_psum"%string 128%nat 512%nat None false;
              TsHbmStore (hbm_var_ref 2%nat "C"%string) (tile_var_ref 3%nat "c_tile"%string) 128%nat 512%nat;
              TsFreeTile 3%nat ] ] ].

Theorem reg19_dma_coalescing_p4c_p4b_ok :
  let out_bmm := pass_hoist_readonly_and_strips trn1_tile_target_caps default_tile_schedule_spec reg19_p4c_wide_bmm in
  let out_gem := pass_hoist_readonly_and_strips trn1_tile_target_caps default_tile_schedule_spec reg19_p4b_arow_gemm in
  (* P4c: 8x(64, 512) DMAs collapsed into 1 wide (64, 4096) DMA *)
  Nat.eqb (count_stmts_matching
             (fun s => match s with TsHbmLoad _ _ 64%nat 4096%nat false => true | _ => false end)
             (tp_body out_bmm)) 1%nat = true /\
  Nat.eqb (count_stmts_matching
             (fun s => match s with TsHbmLoad _ _ 64%nat 512%nat false => true | _ => false end)
             (tp_body out_bmm)) 0%nat = true /\
  is_some_opt (allocate_trn_tile_program TrnNCv2 out_bmm) = true /\
  (* P4b: 4x(128, 128) a_raw DMAs collapsed into 1 wide (128, 512) a_row DMA,
     AND P4c 2D: 2x(128, 512) b_tile DMAs collapsed into 1 wide (128, 1024) b_tile_mat DMA! *)
  Nat.eqb (count_stmts_matching
             (fun s => match s with TsHbmLoad _ _ 128%nat 512%nat false => true | _ => false end)
             (tp_body out_gem)) 1%nat = true /\
  Nat.eqb (count_stmts_matching
             (fun s => match s with TsHbmLoad _ _ 128%nat 1024%nat false => true | _ => false end)
             (tp_body out_gem)) 1%nat = true /\
  Nat.eqb (count_stmts_matching
             (fun s => match s with TsHbmLoad _ _ 128%nat 128%nat false => true | _ => false end)
             (tp_body out_gem)) 0%nat = true /\
  is_some_opt (allocate_trn_tile_program TrnNCv2 out_gem) = true.
Proof.
  vm_compute. repeat split; reflexivity.
Qed.

(** *** 12.6 P1-8 & P1-9b: Cost-Model Loop Order Selection + Auto Dual-Engine PSUM Drain *)

(* Large non-transposed GEMM: M=2048 (m_tiles=16), N=4096 (n_tiles=8), K=2048 (k_tiles=16).
   Whole B = 128 KiB > P4c cap, B strip (16 KiB) fits in SBUF, M_tiles > N_tiles ->
   cost model swaps (mi, ni) -> (ni, mi)! *)
Definition reg20_large_nontransposed_gemm : tile_program :=
  mk_tp "nc_v2"%string 1 []
    [ TsFor "mi"%string (TixConst 0) (TixConst 16) (TixConst 1) TlkParallel
        [ TsLet "m0"%string (TixMul (TixVar "mi"%string) (TixConst 128));
          TsFor "ni"%string (TixConst 0) (TixConst 8) (TixConst 1) TlkParallel
            [ TsLet "n0"%string (TixMul (TixVar "ni"%string) (TixConst 512));
              TsAllocAccum 0 "c_psum"%string 128%nat 512%nat;
              TsFor "ki"%string (TixConst 0) (TixConst 16) (TixConst 1) TlkReduce
                [ TsLet "k0"%string (TixMul (TixVar "ki"%string) (TixConst 128));
                  TsAllocTile 0%nat "a_raw"%string 128%nat [128%nat] TileBF16 false;
                  TsAllocTile 1%nat "a_t"%string 128%nat [128%nat] TileBF16 false;
                  TsAllocTile 2%nat "b_tile"%string 128%nat [512%nat] TileBF16 false;
                  TsAllocAccum 7 "t_psum"%string 128%nat 128%nat;
                  TsHbmLoad (tile_var_ref 0%nat "a_raw"%string)
                    (mk_tile_ref (TbrHbm 0%nat "A"%string) [TisIndex (TixVar "m0"%string); TisIndex (TixVar "k0"%string)])
                    128%nat 128%nat false;
                  TsTranspose 7 "t_psum"%string (tile_var_ref 1%nat "a_t"%string)
                    (tile_var_ref 0%nat "a_raw"%string) 128%nat 128%nat TileBF16 false;
                  TsHbmLoad (tile_var_ref 2%nat "b_tile"%string)
                    (mk_tile_ref (TbrHbm 1%nat "B"%string) [TisIndex (TixVar "k0"%string); TisIndex (TixVar "n0"%string)])
                    128%nat 512%nat false;
                  TsContraction 0 (accum_var_ref 0 "c_psum"%string)
                    (tile_var_ref 1%nat "a_t"%string) (tile_var_ref 2%nat "b_tile"%string)
                    128%nat 128%nat 512%nat TileBF16 (TamOnLoopIv "ki"%string) false;
                  TsFreeTile 2%nat; TsFreeTile 1%nat; TsFreeTile 0%nat ];
              TsAllocTile 3%nat "c_tile"%string 128%nat [512%nat] TileBF16 false;
              TsAccumDrain (tile_var_ref 3%nat "c_tile"%string) 0 "c_psum"%string 128%nat 512%nat None false;
              TsHbmStore (hbm_var_ref 2%nat "C"%string) (tile_var_ref 3%nat "c_tile"%string) 128%nat 512%nat;
              TsFreeTile 3%nat ] ] ].

Definition reg20_auto_dual_drain_prog : tile_program :=
  mk_tp "nc_v2"%string 1 []
    [ TsAllocTile 0%nat "c0"%string 128%nat [512%nat] TileF32 false;
      TsAllocTile 1%nat "c1"%string 128%nat [512%nat] TileF32 false;
      TsAllocTile 2%nat "c2"%string 128%nat [512%nat] TileF32 false;
      TsAllocTile 3%nat "c3"%string 128%nat [512%nat] TileF32 false;
      TsAllocTile 4%nat "cs"%string 128%nat [512%nat] TileF32 false;
      TsAllocAccum 0 "p0"%string 128%nat 512%nat;
      TsAllocAccum 1 "p1"%string 128%nat 512%nat;
      TsAllocAccum 2 "p2"%string 128%nat 512%nat;
      TsAllocAccum 3 "p3"%string 128%nat 512%nat;
      TsAllocAccum 4 "ps"%string 128%nat 512%nat;
      TsAccumDrain (tile_var_ref 0%nat "c0"%string) 0 "p0"%string 128%nat 512%nat None false;
      TsAccumDrain (tile_var_ref 1%nat "c1"%string) 1 "p1"%string 128%nat 512%nat None false;
      TsAccumDrain (tile_var_ref 2%nat "c2"%string) 2 "p2"%string 128%nat 512%nat None false;
      TsAccumDrain (tile_var_ref 3%nat "c3"%string) 3 "p3"%string 128%nat 512%nat None false;
      (* Scaled drain must NEVER be given use_se = true *)
      TsAccumDrain (tile_var_ref 4%nat "cs"%string) 4 "ps"%string 128%nat 512%nat (Some (TscRatio 1 8)) false;
      TsFreeTile 4%nat; TsFreeTile 3%nat; TsFreeTile 2%nat; TsFreeTile 1%nat; TsFreeTile 0%nat ].

Theorem reg20_cost_model_and_auto_dual_drain_ok :
  let out_ord := pass_select_reuse_loop_order trn1_tile_target_caps reg20_large_nontransposed_gemm in
  let out_dr := pass_tp_auto_dual_engine_drain trn1_tile_target_caps reg20_auto_dual_drain_prog in
  let out_pipe := run_tile_opt_pipeline trn1_tile_target_caps TilePolicyBounded default_tile_schedule_spec reg20_auto_dual_drain_prog in
  let out_tpu := pass_tp_auto_dual_engine_drain tpu_v5e_tile_target_caps reg20_auto_dual_drain_prog in
  (* Large 2048x4096 non-transposed GEMM swapped to ni-outer, mi-inner *)
  outer_inner_loop_ivs (tp_body out_ord) = Some ("ni"%string, "mi"%string) /\
  (* Standalone auto dual-engine drain: 4 unscaled drains split 2 VE + 2 SE; scaled drain stays VE! *)
  Nat.eqb (count_stmts_matching
             (fun s => match s with TsAccumDrain _ _ _ _ _ None true => true | _ => false end)
             (tp_body out_dr)) 2%nat = true /\
  Nat.eqb (count_stmts_matching
             (fun s => match s with TsAccumDrain _ _ _ _ _ None false => true | _ => false end)
             (tp_body out_dr)) 2%nat = true /\
  Nat.eqb (count_stmts_matching
             (fun s => match s with TsAccumDrain _ _ _ _ _ (Some _) true => true | _ => false end)
             (tp_body out_dr)) 0%nat = true /\
  Nat.eqb (count_stmts_matching
             (fun s => match s with TsAccumDrain _ _ _ _ _ (Some _) false => true | _ => false end)
             (tp_body out_dr)) 1%nat = true /\
  (* Default pipeline (tss_dual_engine_split = None): VE-only drains (0 SE drains) *)
  Nat.eqb (count_stmts_matching
             (fun s => match s with TsAccumDrain _ _ _ _ _ _ true => true | _ => false end)
             (tp_body out_pipe)) 0%nat = true /\
  (* TPU: no auto dual-engine split *)
  Nat.eqb (count_stmts_matching
             (fun s => match s with TsAccumDrain _ _ _ _ _ _ true => true | _ => false end)
             (tp_body out_tpu)) 0%nat = true.
Proof.
  vm_compute. repeat split; reflexivity.
Qed.

(** *** 12.7 P2-11c: Generic LICM for Pure Loop-Invariant [TsElemBinary] ([pass_licm_pure_binary]) *)

(* Case 1: fresh loop-local single-write tile (tmp = delta * u) *)
Definition reg21_licm_fresh_prog : tile_program :=
  mk_tp "nc_v2"%string 1 []
    [ TsAllocTile 0%nat "delta"%string 128%nat [128%nat] TileF32 false;
      TsAllocTile 1%nat "u"%string 128%nat [128%nat] TileF32 false;
      TsAllocTile 2%nat "B_mat"%string 128%nat [128%nat] TileF32 false;
      TsAllocTile 3%nat "out"%string 128%nat [128%nat] TileF32 false;
      TsFor "si"%string (TixConst 0) (TixConst 16) (TixConst 1) TlkParallel
        [ TsAllocTile 4%nat "du"%string 128%nat [128%nat] TileF32 false;
          TsElemBinary (tile_var_ref 4%nat "du"%string)
            (tile_var_ref 0%nat "delta"%string) (tile_var_ref 1%nat "u"%string) TileBinMul None;
          TsElemBinary (tile_var_ref 3%nat "out"%string)
            (tile_var_ref 4%nat "du"%string) (tile_var_ref 2%nat "B_mat"%string) TileBinMul None;
          TsFreeTile 4%nat ];
      TsHbmStore (hbm_var_ref 0%nat "Y"%string) (tile_var_ref 3%nat "out"%string) 128%nat 128%nat;
      TsFreeTile 3%nat; TsFreeTile 2%nat; TsFreeTile 1%nat; TsFreeTile 0%nat ].

(* Case 2: Mamba pattern where scratch tile tmp_0 is reused inside the loop:
   tmp_0 = delta * u (invariant) -> dB = tmp_0 * B -> tmp_0 = scan * C (variant) *)
Definition reg21_licm_reused_scratch_prog : tile_program :=
  mk_tp "nc_v2"%string 1 []
    [ TsAllocTile 0%nat "delta"%string 128%nat [128%nat] TileF32 false;
      TsAllocTile 1%nat "u"%string 128%nat [128%nat] TileF32 false;
      TsAllocTile 2%nat "B_tile"%string 128%nat [128%nat] TileF32 false;
      TsAllocTile 3%nat "C_tile"%string 128%nat [128%nat] TileF32 false;
      TsAllocTile 4%nat "dB"%string 128%nat [128%nat] TileF32 false;
      TsAllocTile 5%nat "y_acc"%string 128%nat [128%nat] TileF32 true;
      TsAllocTile 6%nat "tmp_0"%string 128%nat [128%nat] TileF32 false;
      TsFor "si"%string (TixConst 0) (TixConst 16) (TixConst 1) TlkParallel
        [ TsHbmLoad (tile_var_ref 2%nat "B_tile"%string)
            (mk_tile_ref (TbrHbm 0%nat "B"%string) [TisIndex (TixVar "si"%string)]) 128%nat 128%nat false;
          TsHbmLoad (tile_var_ref 3%nat "C_tile"%string)
            (mk_tile_ref (TbrHbm 1%nat "C"%string) [TisIndex (TixVar "si"%string)]) 128%nat 128%nat false;
          (* Loop-invariant delta * u into reused tmp_0 *)
          TsElemBinary (tile_var_ref 6%nat "tmp_0"%string)
            (tile_var_ref 0%nat "delta"%string) (tile_var_ref 1%nat "u"%string) TileBinMul None;
          TsElemBinary (tile_var_ref 4%nat "dB"%string)
            (tile_var_ref 6%nat "tmp_0"%string) (tile_var_ref 2%nat "B_tile"%string) TileBinMul None;
          (* Loop-variant reuse of tmp_0 = dB * C_tile *)
          TsElemBinary (tile_var_ref 6%nat "tmp_0"%string)
            (tile_var_ref 4%nat "dB"%string) (tile_var_ref 3%nat "C_tile"%string) TileBinMul None;
          TsElemBinary (tile_var_ref 5%nat "y_acc"%string)
            (tile_var_ref 5%nat "y_acc"%string) (tile_var_ref 6%nat "tmp_0"%string) TileBinAdd None ];
      TsHbmStore (hbm_var_ref 2%nat "Y"%string) (tile_var_ref 5%nat "y_acc"%string) 128%nat 128%nat;
      TsFreeTile 6%nat; TsFreeTile 5%nat; TsFreeTile 4%nat;
      TsFreeTile 3%nat; TsFreeTile 2%nat; TsFreeTile 1%nat; TsFreeTile 0%nat ].

Fixpoint count_binaries_in_loops_stmt (in_loop : bool) (st : tile_stmt) {struct st} : nat :=
  let fix go (il : bool) (xs : list tile_stmt) {struct xs} : nat :=
    match xs with
    | [] => 0%nat
    | s :: rest => (count_binaries_in_loops_stmt il s + go il rest)%nat
    end in
  match st with
  | TsElemBinary _ _ _ _ _ => if in_loop then 1%nat else 0%nat
  | TsFor _ _ _ _ _ body => go true body
  | TsIf _ tb eb => (go in_loop tb + go in_loop eb)%nat
  | _ => 0%nat
  end.

Definition count_binaries_in_loops (in_loop : bool) (stmts : list tile_stmt) : nat :=
  fold_left (fun acc s => acc + count_binaries_in_loops_stmt in_loop s)%nat stmts 0%nat.

Theorem reg21_licm_pure_binary_ok :
  let out1 := pass_licm_pure_binary trn1_tile_target_caps reg21_licm_fresh_prog in
  let out2 := pass_licm_pure_binary trn1_tile_target_caps reg21_licm_reused_scratch_prog in
  let out_tpu := pass_licm_pure_binary tpu_v5e_tile_target_caps reg21_licm_fresh_prog in
  (* Case 1: 2 binaries inside loop -> 1 hoisted before loop, 1 remains inside loop *)
  Nat.eqb (count_binaries_in_loops false (tp_body out1)) 1%nat = true /\
  Nat.eqb (count_stmts_matching
             (fun s => match s with TsElemBinary _ _ _ TileBinMul _ => true | _ => false end)
             (tp_body out1)) 2%nat = true /\
  tile_program_policy_okb TilePolicyExact out1 = true /\
  is_some_opt (allocate_trn_tile_program TrnNCv2 out1) = true /\
  (* Case 2: Mamba reused scratch tmp_0: 4 binaries inside loop -> 1 hoisted (delta*u), 3 remain *)
  Nat.eqb (count_binaries_in_loops false (tp_body out2)) 3%nat = true /\
  Nat.eqb (count_stmts_matching
             (fun s => match s with TsElemBinary _ _ _ _ _ => true | _ => false end)
             (tp_body out2)) 4%nat = true /\
  tile_program_policy_okb TilePolicyExact out2 = true /\
  is_some_opt (allocate_trn_tile_program TrnNCv2 out2) = true /\
  (* TPU: no-op *)
  Nat.eqb (count_binaries_in_loops false (tp_body out_tpu)) 2%nat = true.
Proof.
  vm_compute. repeat split; reflexivity.
Qed.

(** *** 12.8 Polish Regressions: [fuse_exp_scale] Precedence, 8-Bank N-Outer GEMMs
            ([2048x4096] & [4096x4096]), and Associative Multiply LICM *)

Definition reg22_mamba_exp_scale_prec : tile_program :=
  mk_tp "nc_v2"%string 1 []
    [ TsAllocTile 0%nat "ld_0"%string 128%nat [128%nat] TileF32 false;
      TsAllocTile 1%nat "a_blk"%string 128%nat [1%nat] TileF32 false;
      TsAllocTile 2%nat "tmp_0"%string 128%nat [128%nat] TileF32 false;
      TsAllocTile 3%nat "dA"%string 128%nat [128%nat] TileF32 false;
      (* tmp_0 = ld_0 * a_blk; tmp_0 = tmp_0 * (-2); dA = exp(tmp_0) *)
      TsElemScalar (tile_var_ref 2%nat "tmp_0"%string) (tile_var_ref 0%nat "ld_0"%string)
        TileBinMul (TscRef (tile_var_ref 1%nat "a_blk"%string)) None false None;
      TsElemScalar (tile_var_ref 2%nat "tmp_0"%string) (tile_var_ref 2%nat "tmp_0"%string)
        TileBinMul (TscInt (-2)) None false None;
      TsElemLut (tile_var_ref 3%nat "dA"%string) (tile_var_ref 2%nat "tmp_0"%string)
        TileLutExp None None false None;
      TsHbmStore (hbm_var_ref 0%nat "Out"%string) (tile_var_ref 3%nat "dA"%string) 128%nat 128%nat;
      TsFreeTile 3%nat; TsFreeTile 2%nat; TsFreeTile 1%nat; TsFreeTile 0%nat ].

Definition mk_nontransposed_bf16_gemm (m_t k_t n_t : Z) : tile_program :=
  mk_tp "nc_v2"%string 1 []
    [ TsFor "mi"%string (TixConst 0) (TixConst m_t) (TixConst 1) TlkParallel
        [ TsLet "m0"%string (TixMul (TixVar "mi"%string) (TixConst 128));
          TsFor "ni"%string (TixConst 0) (TixConst n_t) (TixConst 1) TlkParallel
            [ TsLet "n0"%string (TixMul (TixVar "ni"%string) (TixConst 512));
              TsAllocAccum 0 "c_psum"%string 128%nat 512%nat;
              TsAllocAccum 7 "t_psum"%string 128%nat 128%nat;
              TsFor "ki"%string (TixConst 0) (TixConst k_t) (TixConst 1) TlkReduce
                [ TsLet "k0"%string (TixMul (TixVar "ki"%string) (TixConst 128));
                  TsAllocTile 0%nat "a_raw"%string 128%nat [128%nat] TileBF16 false;
                  TsAllocTile 1%nat "a_t"%string 128%nat [128%nat] TileBF16 false;
                  TsAllocTile 2%nat "b_tile"%string 128%nat [512%nat] TileBF16 false;
                  TsHbmLoad (tile_var_ref 0%nat "a_raw"%string)
                    (mk_tile_ref (TbrHbm 0%nat "A"%string)
                       [TisRange (TixVar "m0"%string) (TixAdd (TixVar "m0"%string) (TixConst 128));
                        TisRange (TixVar "k0"%string) (TixAdd (TixVar "k0"%string) (TixConst 128))])
                    128%nat 128%nat false;
                  TsTranspose 7 "t_psum"%string (tile_var_ref 1%nat "a_t"%string)
                    (tile_var_ref 0%nat "a_raw"%string) 128%nat 128%nat TileBF16 false;
                  TsHbmLoad (tile_var_ref 2%nat "b_tile"%string)
                    (mk_tile_ref (TbrHbm 1%nat "B"%string)
                       [TisRange (TixVar "k0"%string) (TixAdd (TixVar "k0"%string) (TixConst 128));
                        TisRange (TixVar "n0"%string) (TixAdd (TixVar "n0"%string) (TixConst 512))])
                    128%nat 512%nat false;
                  TsContraction 0 (accum_var_ref 0 "c_psum"%string)
                    (tile_var_ref 1%nat "a_t"%string) (tile_var_ref 2%nat "b_tile"%string)
                    128%nat 128%nat 512%nat TileBF16 (TamOnLoopIv "ki"%string) false;
                  TsFreeTile 2%nat; TsFreeTile 1%nat; TsFreeTile 0%nat ];
              TsAllocTile 3%nat "c_sbuf"%string 128%nat [512%nat] TileBF16 false;
              TsAccumDrain (tile_var_ref 3%nat "c_sbuf"%string) 0 "c_psum"%string 128%nat 512%nat None false;
              TsHbmStore
                (mk_tile_ref (TbrHbm 2%nat "C"%string)
                   [TisRange (TixVar "m0"%string) (TixAdd (TixVar "m0"%string) (TixConst 128));
                    TisRange (TixVar "n0"%string) (TixAdd (TixVar "n0"%string) (TixConst 512))])
                (tile_var_ref 3%nat "c_sbuf"%string) 128%nat 512%nat;
              TsFreeTile 3%nat ] ] ].

Definition reg22_mamba_assoc_licm : tile_program :=
  mk_tp "nc_v2"%string 1 []
    [ TsAllocTile 0%nat "ld_0"%string 128%nat [2048%nat] TileF32 false;
      TsAllocTile 1%nat "ld_1"%string 128%nat [2048%nat] TileF32 false;
      TsAllocTile 2%nat "ld_2"%string 128%nat [2048%nat] TileF32 false;
      TsFor "si_loc"%string (TixConst 0) (TixConst 16) (TixConst 1) TlkSequential
        [ TsHbmLoad (tile_var_ref 2%nat "ld_2"%string)
            (mk_tile_ref (TbrHbm 0%nat "B"%string) [TisIndex (TixVar "si_loc"%string)])
            128%nat 2048%nat false;
          (* Left-associated (delta * B) * u where delta=ld_0, u=ld_1 are invariant! *)
          TsElemBinary (tile_var_ref 2%nat "ld_2"%string)
            (tile_var_ref 0%nat "ld_0"%string) (tile_var_ref 2%nat "ld_2"%string) TileBinMul None;
          TsElemBinary (tile_var_ref 2%nat "ld_2"%string)
            (tile_var_ref 2%nat "ld_2"%string) (tile_var_ref 1%nat "ld_1"%string) TileBinMul None;
          TsHbmStore (hbm_var_ref 1%nat "Out"%string) (tile_var_ref 2%nat "ld_2"%string) 128%nat 2048%nat ];
      TsFreeTile 2%nat; TsFreeTile 1%nat; TsFreeTile 0%nat ].

Theorem reg22_polish_3_fixes_ok :
  let sched_exp :=
    {| tss_superblock_m := 1%nat; tss_superblock_n := 1%nat; tss_double_buffer := false;
       tss_psum_banks := 8%nat; tss_hoist_readonly := true; tss_dual_engine_split := None;
       tss_offload_ve_to_se := false; tss_pack_128 := false; tss_fuse_exp_scale := true;
       tss_spmd_lnc2 := false; tss_fp8_double_row := false; tss_sbuf_ssa_unpin := false |} in
  let out_exp := pass_peephole_fuse trn1_tile_target_caps TilePolicyBounded sched_exp reg22_mamba_exp_scale_prec in
  let out_2048x4096 := run_tile_opt_pipeline trn1_tile_target_caps TilePolicyBounded default_tile_schedule_spec
                         (mk_nontransposed_bf16_gemm 16 16 8) in
  let out_4096 := run_tile_opt_pipeline trn1_tile_target_caps TilePolicyBounded default_tile_schedule_spec
                    (mk_nontransposed_bf16_gemm 32 32 8) in
  let out_assoc_b := pass_peephole_fuse trn1_tile_target_caps TilePolicyBounded default_tile_schedule_spec
                       reg22_mamba_assoc_licm in
  let out_assoc_e := pass_peephole_fuse trn1_tile_target_caps TilePolicyExact default_tile_schedule_spec
                       reg22_mamba_assoc_licm in
  let out_assoc_tpu := pass_peephole_fuse tpu_v5e_tile_target_caps TilePolicyBounded default_tile_schedule_spec
                         reg22_mamba_assoc_licm in
  (* Fix 1: fuse_exp_scale takes precedence over 2-op tensor_scalar! *)
  Nat.eqb (count_stmts_matching
             (fun s => match s with TsElemLut _ _ TileLutExp (Some (TscInt (-2))) _ _ _ => true | _ => false end)
             (tp_body out_exp)) 1%nat = true /\
  Nat.eqb (count_stmts_matching
             (fun s => match s with TsElemScalar _ _ _ _ (Some _) _ _ => true | _ => false end)
             (tp_body out_exp)) 0%nat = true /\
  (* Fix 2a: bf16_gemm_2048x4096 (N>M -> N-outer 4x2): 8 PSUM banks,
     1 coalesced (128, 2048) b_strip_blk load + 2 coalesced (128, 2048) a_raw_row loads = 3,
     2 coalesced (128, 2048) output stores, VE-only drains by default, alloc OK *)
  Nat.eqb (count_distinct_contraction_banks (tp_body out_2048x4096)) 8%nat = true /\
  Nat.eqb (count_stmts_matching
             (fun s => match s with TsHbmLoad _ _ 128%nat 2048%nat false => true | _ => false end)
             (tp_body out_2048x4096)) 3%nat = true /\
  Nat.eqb (count_stmts_matching
             (fun s => match s with TsHbmStore _ _ 128%nat 2048%nat => true | _ => false end)
             (tp_body out_2048x4096)) 2%nat = true /\
  Nat.eqb (count_stmts_matching
             (fun s => match s with TsAccumDrain _ _ _ _ _ None true => true | _ => false end)
             (tp_body out_2048x4096)) 0%nat = true /\
  is_some_opt (allocate_trn_tile_program TrnNCv2 out_2048x4096) = true /\
  (* Fix 2b: bf16_gemm_4096 (M=N -> stays M-outer 4x2 with streamed B): 8 PSUM banks,
     4 coalesced (128, 4096) a_raw_row loads, 4 coalesced (128, 1024) output stores,
     VE-only drains by default, alloc OK *)
  Nat.eqb (count_distinct_contraction_banks (tp_body out_4096)) 8%nat = true /\
  Nat.eqb (count_stmts_matching
             (fun s => match s with TsHbmLoad _ _ 128%nat 4096%nat false => true | _ => false end)
             (tp_body out_4096)) 4%nat = true /\
  Nat.eqb (count_stmts_matching
             (fun s => match s with TsHbmStore _ _ 128%nat 1024%nat => true | _ => false end)
             (tp_body out_4096)) 4%nat = true /\
  Nat.eqb (count_stmts_matching
             (fun s => match s with TsAccumDrain _ _ _ _ _ None true => true | _ => false end)
             (tp_body out_4096)) 0%nat = true /\
  is_some_opt (allocate_trn_tile_program TrnNCv2 out_4096) = true /\
  (* Fix 3: Associative multiply LICM under Bounded (1 binary inside loop, 2 total, alloc OK),
     strictly untouched under TilePolicyExact and on TPU! *)
  Nat.eqb (count_binaries_in_loops false (tp_body out_assoc_b)) 1%nat = true /\
  Nat.eqb (count_stmts_matching
             (fun s => match s with TsElemBinary _ _ _ TileBinMul _ => true | _ => false end)
             (tp_body out_assoc_b)) 2%nat = true /\
  is_some_opt (allocate_trn_tile_program TrnNCv2 out_assoc_b) = true /\
  Nat.eqb (count_binaries_in_loops false (tp_body out_assoc_e)) 2%nat = true /\
  tile_program_policy_okb TilePolicyExact out_assoc_e = true /\
  Nat.eqb (count_binaries_in_loops false (tp_body out_assoc_tpu)) 2%nat = true.
Proof.
  vm_compute. repeat split; reflexivity.
Qed.

(** *** 12.9 Live TRN1 v3 Hardware Tweaks: Transpose-Matmul Combined P4b+P4c Cap +
            Coalesced [b_strip_blk], and Fused-LoRA [x_raw_row] + [4x2] Streamed-[W] *)

Definition reg23_transpose_matmul_2048x4096 : tile_program :=
  mk_tp "nc_v2"%string 1 []
    [ TsFor "mi"%string (TixConst 0) (TixConst 16) (TixConst 1) TlkParallel
        [ TsLet "m0"%string (TixMul (TixVar "mi"%string) (TixConst 128));
          TsFor "ni"%string (TixConst 0) (TixConst 8) (TixConst 1) TlkParallel
            [ TsLet "n0"%string (TixMul (TixVar "ni"%string) (TixConst 512));
              TsAllocAccum 0 "c_psum"%string 128%nat 512%nat;
              TsFor "ki"%string (TixConst 0) (TixConst 16) (TixConst 1) TlkReduce
                [ TsLet "k0"%string (TixMul (TixVar "ki"%string) (TixConst 128));
                  TsAllocTile 0%nat "a_t"%string 128%nat [128%nat] TileBF16 false;
                  TsAllocTile 1%nat "b_tile"%string 128%nat [512%nat] TileBF16 false;
                  TsHbmLoad (tile_var_ref 0%nat "a_t"%string)
                    (mk_tile_ref (TbrHbm 0%nat "A_T"%string)
                       [TisRange (TixVar "k0"%string) (TixAdd (TixVar "k0"%string) (TixConst 128));
                        TisRange (TixVar "m0"%string) (TixAdd (TixVar "m0"%string) (TixConst 128))])
                    128%nat 128%nat false;
                  TsHbmLoad (tile_var_ref 1%nat "b_tile"%string)
                    (mk_tile_ref (TbrHbm 1%nat "B"%string)
                       [TisRange (TixVar "k0"%string) (TixAdd (TixVar "k0"%string) (TixConst 128));
                        TisRange (TixVar "n0"%string) (TixAdd (TixVar "n0"%string) (TixConst 512))])
                    128%nat 512%nat false;
                  TsContraction 0 (accum_var_ref 0 "c_psum"%string)
                    (tile_var_ref 0%nat "a_t"%string) (tile_var_ref 1%nat "b_tile"%string)
                    128%nat 128%nat 512%nat TileBF16 (TamOnLoopIv "ki"%string) false;
                  TsFreeTile 1%nat; TsFreeTile 0%nat ];
              TsAllocTile 2%nat "c_sbuf"%string 128%nat [512%nat] TileBF16 false;
              TsAccumDrain (tile_var_ref 2%nat "c_sbuf"%string) 0 "c_psum"%string 128%nat 512%nat None false;
              TsHbmStore
                (mk_tile_ref (TbrHbm 2%nat "C"%string)
                   [TisRange (TixVar "m0"%string) (TixAdd (TixVar "m0"%string) (TixConst 128));
                    TisRange (TixVar "n0"%string) (TixAdd (TixVar "n0"%string) (TixConst 512))])
                (tile_var_ref 2%nat "c_sbuf"%string) 128%nat 512%nat;
              TsFreeTile 2%nat ] ] ].

Definition reg23_fused_lora_prog : tile_program :=
  mk_tp "nc_v2"%string 1 []
    [ TsAllocAccum 0 "h_psum"%string 128%nat 64%nat;
      TsAllocAccum 1 "y_psum"%string 128%nat 512%nat;
      TsAllocAccum 7 "t_psum"%string 128%nat 128%nat;
      TsFor "mi"%string (TixConst 0) (TixConst 16) (TixConst 1) TlkParallel
        [ TsLet "m0"%string (TixMul (TixVar "mi"%string) (TixConst 128));
          TsAllocTile 0%nat "x_t_strip"%string 128%nat [16%nat; 128%nat] TileBF16 false;
          TsAllocTile 1%nat "h_t"%string 64%nat [128%nat] TileBF16 false;
          TsAllocTile 2%nat "x_raw"%string 128%nat [128%nat] TileBF16 false;
          TsAllocTile 3%nat "a_tile"%string 128%nat [64%nat] TileBF16 false;
          TsFor "ki"%string (TixConst 0) (TixConst 16) (TixConst 1) TlkReduce
            [ TsLet "k0"%string (TixMul (TixVar "ki"%string) (TixConst 128));
              TsHbmLoad (tile_var_ref 2%nat "x_raw"%string)
                (mk_tile_ref (TbrHbm 0%nat "X"%string)
                   [TisRange (TixVar "m0"%string) (TixAdd (TixVar "m0"%string) (TixConst 128));
                    TisRange (TixVar "k0"%string) (TixAdd (TixVar "k0"%string) (TixConst 128))])
                128%nat 128%nat false;
              TsTranspose 7 "t_psum"%string
                (mk_tile_ref (TbrTile 0%nat "x_t_strip"%string)
                   [TisRange (TixConst 0) (TixConst 128);
                    TisIndex (TixVar "ki"%string);
                    TisRange (TixConst 0) (TixConst 128)])
                (tile_var_ref 2%nat "x_raw"%string) 128%nat 128%nat TileBF16 false;
              TsHbmLoad (tile_var_ref 3%nat "a_tile"%string)
                (mk_tile_ref (TbrHbm 2%nat "A"%string)
                   [TisRange (TixVar "k0"%string) (TixAdd (TixVar "k0"%string) (TixConst 128));
                    TisRange (TixConst 0) (TixConst 64)])
                128%nat 64%nat false;
              TsContraction 0 (accum_var_ref 0 "h_psum"%string)
                (mk_tile_ref (TbrTile 0%nat "x_t_strip"%string)
                   [TisRange (TixConst 0) (TixConst 128);
                    TisIndex (TixVar "ki"%string);
                    TisRange (TixConst 0) (TixConst 128)])
                (tile_var_ref 3%nat "a_tile"%string)
                128%nat 128%nat 64%nat TileBF16 (TamOnLoopIv "ki"%string) false ];
          TsFreeTile 3%nat; TsFreeTile 2%nat;
          TsAllocTile 4%nat "h_sbuf"%string 128%nat [64%nat] TileBF16 false;
          TsAccumDrain (tile_var_ref 4%nat "h_sbuf"%string) 0 "h_psum"%string 128%nat 64%nat None false;
          TsTranspose 7 "t_psum"%string (tile_var_ref 1%nat "h_t"%string)
            (tile_var_ref 4%nat "h_sbuf"%string) 128%nat 64%nat TileBF16 false;
          TsFreeTile 4%nat;
          TsFor "ni"%string (TixConst 0) (TixConst 8) (TixConst 1) TlkParallel
            [ TsLet "n0"%string (TixMul (TixVar "ni"%string) (TixConst 512));
              TsAllocTile 5%nat "b_tile"%string 64%nat [512%nat] TileBF16 false;
              TsHbmLoad (tile_var_ref 5%nat "b_tile"%string)
                (mk_tile_ref (TbrHbm 3%nat "B"%string)
                   [TisRange (TixConst 0) (TixConst 64);
                    TisRange (TixVar "n0"%string) (TixAdd (TixVar "n0"%string) (TixConst 512))])
                64%nat 512%nat false;
              TsContraction 1 (accum_var_ref 1 "y_psum"%string)
                (tile_var_ref 1%nat "h_t"%string) (tile_var_ref 5%nat "b_tile"%string)
                128%nat 64%nat 512%nat TileBF16 TamOverwrite false;
              TsFreeTile 5%nat;
              TsAllocTile 6%nat "w_tile"%string 128%nat [512%nat] TileBF16 false;
              TsFor "ki"%string (TixConst 0) (TixConst 16) (TixConst 1) TlkReduce
                [ TsLet "k0"%string (TixMul (TixVar "ki"%string) (TixConst 128));
                  TsHbmLoad (tile_var_ref 6%nat "w_tile"%string)
                    (mk_tile_ref (TbrHbm 1%nat "W"%string)
                       [TisRange (TixVar "k0"%string) (TixAdd (TixVar "k0"%string) (TixConst 128));
                        TisRange (TixVar "n0"%string) (TixAdd (TixVar "n0"%string) (TixConst 512))])
                    128%nat 512%nat false;
                  TsContraction 1 (accum_var_ref 1 "y_psum"%string)
                    (mk_tile_ref (TbrTile 0%nat "x_t_strip"%string)
                       [TisRange (TixConst 0) (TixConst 128);
                        TisIndex (TixVar "ki"%string);
                        TisRange (TixConst 0) (TixConst 128)])
                    (tile_var_ref 6%nat "w_tile"%string)
                    128%nat 128%nat 512%nat TileBF16 TamAccum false ];
              TsFreeTile 6%nat;
              TsAllocTile 7%nat "out_sbuf"%string 128%nat [512%nat] TileBF16 false;
              TsAccumDrain (tile_var_ref 7%nat "out_sbuf"%string) 1 "y_psum"%string 128%nat 512%nat None false;
              TsHbmStore
                (mk_tile_ref (TbrHbm 4%nat "Out"%string)
                   [TisRange (TixVar "m0"%string) (TixAdd (TixVar "m0"%string) (TixConst 128));
                    TisRange (TixVar "n0"%string) (TixAdd (TixVar "n0"%string) (TixConst 512))])
                (tile_var_ref 7%nat "out_sbuf"%string) 128%nat 512%nat;
              TsFreeTile 7%nat ];
          TsFreeTile 1%nat; TsFreeTile 0%nat ] ].

Theorem reg23_trn1_v3_hardware_tweaks_ok :
  let out_tm := run_tile_opt_pipeline trn1_tile_target_caps TilePolicyBounded default_tile_schedule_spec
                  reg23_transpose_matmul_2048x4096 in
  let out_lo := run_tile_opt_pipeline trn1_tile_target_caps TilePolicyBounded default_tile_schedule_spec
                  reg23_fused_lora_prog in
  (* Transpose-Matmul: ONLY 1 3D (128, [16; 2048]) strip (b_tile_strip_blk; NO 64KiB a_t_mat!),
     8 PSUM banks, 1 coalesced (128, 2048) load, 2 coalesced (128, 2048) stores, 0 SE drains, alloc OK *)
  Nat.eqb (count_stmts_matching
             (fun s => match s with TsAllocTile _ _ 128%nat [16%nat; 2048%nat] TileBF16 _ => true | _ => false end)
             (tp_body out_tm)) 1%nat = true /\
  Nat.eqb (count_distinct_contraction_banks (tp_body out_tm)) 8%nat = true /\
  Nat.eqb (count_stmts_matching
             (fun s => match s with TsHbmLoad _ _ 128%nat 2048%nat false => true | _ => false end)
             (tp_body out_tm)) 1%nat = true /\
  Nat.eqb (count_stmts_matching
             (fun s => match s with TsHbmStore _ _ 128%nat 2048%nat => true | _ => false end)
             (tp_body out_tm)) 2%nat = true /\
  Nat.eqb (count_stmts_matching
             (fun s => match s with TsAccumDrain _ _ _ _ _ None true => true | _ => false end)
             (tp_body out_tm)) 0%nat = true /\
  is_some_opt (allocate_trn_tile_program TrnNCv2 out_tm) = true /\
  (* Fused LoRA: x_raw coalesced into 4x (128, 2048) x_raw_row loads (0 narrow 128x128 loads!),
     picks 4x2 (8 PSUM banks, 4 coalesced (128, 1024) output stores), alloc OK! *)
  Nat.eqb (count_stmts_matching
             (fun s => match s with TsHbmLoad _ _ 128%nat 128%nat false => true | _ => false end)
             (tp_body out_lo)) 0%nat = true /\
  Nat.eqb (count_stmts_matching
             (fun s => match s with TsHbmLoad _ _ 128%nat 2048%nat false => true | _ => false end)
             (tp_body out_lo)) 4%nat = true /\
  Nat.eqb (count_distinct_contraction_banks (tp_body out_lo)) 8%nat = true /\
  Nat.eqb (count_stmts_matching
             (fun s => match s with TsHbmStore _ _ 128%nat 1024%nat => true | _ => false end)
             (tp_body out_lo)) 4%nat = true /\
  is_some_opt (allocate_trn_tile_program TrnNCv2 out_lo) = true.
Proof.
  vm_compute. repeat split; reflexivity.
Qed.

(** ** 18. Regression 24: PR #33 Soundness Guards (Blockers #1-#2, High #5-#6, Medium #11) *)

(** (a1) Strictly upper-triangular guard [m0 + 128 <= k0]: MUST NOT delete post-exp 0.0 mask. *)
Definition reg24_a_upper_tri : tile_program :=
  mk_tp "nc_v2"%string 1 []
    [ TsLet "m0"%string (TixMul (TixProgramId 0%nat) (TixConst 128));
      TsLet "k0"%string (TixMul (TixProgramId 1%nat) (TixConst 128));
      TsAllocTile 0%nat "s"%string 128%nat [128%nat] TileF32 false;
      TsIf (TcondCmp TcmpLe (TixAdd (TixVar "m0"%string) (TixConst 128)) (TixVar "k0"%string))
        [ TsCausalMask (tile_var_ref 0%nat "s"%string) (tile_var_ref 0%nat "s"%string)
            128%nat (TixSub (TixVar "m0"%string) (TixVar "k0"%string)) (TscSci (-1) 30);
          TsElemLut (tile_var_ref 0%nat "s"%string) (tile_var_ref 0%nat "s"%string)
            TileLutExp None None false None;
          TsCausalMask (tile_var_ref 0%nat "s"%string) (tile_var_ref 0%nat "s"%string)
            128%nat (TixSub (TixVar "m0"%string) (TixVar "k0"%string)) (TscSci 0 0) ]
        [];
      TsFreeTile 0%nat ].

(** (a2) Dataflow invalidation: post-exp [+ 1] overwrites upper-triangle 0.0 -> MUST NOT delete 0.0 mask. *)
Definition reg24_a_dataflow_clobber : tile_program :=
  mk_tp "nc_v2"%string 1 []
    [ TsAllocTile 0%nat "s"%string 128%nat [128%nat] TileF32 false;
      TsCausalMask (tile_var_ref 0%nat "s"%string) (tile_var_ref 0%nat "s"%string)
        128%nat (TixConst 0) (TscSci (-1) 30);
      TsElemLut (tile_var_ref 0%nat "s"%string) (tile_var_ref 0%nat "s"%string)
        TileLutExp None None false None;
      TsElemScalar (tile_var_ref 0%nat "s"%string) (tile_var_ref 0%nat "s"%string)
        TileBinAdd (TscInt 1) None false None;
      TsCausalMask (tile_var_ref 0%nat "s"%string) (tile_var_ref 0%nat "s"%string)
        128%nat (TixConst 0) (TscSci 0 0);
      TsFreeTile 0%nat ].

(** (a3) Positive control: diagonal-inclusive 128-aligned guard [k0 <= m0 + 127] with max-shift + exp
    DOES eliminate the redundant post-exp 0.0 mask. *)
Definition reg24_a_diag_inclusive_pos : tile_program :=
  mk_tp "nc_v2"%string 1 []
    [ TsAllocTile 0%nat "s"%string 128%nat [128%nat] TileF32 false;
      TsAllocTile 1%nat "m_ref"%string 128%nat [1%nat] TileF32 false;
      TsFor "qi"%string (TixConst 0) (TixConst 4) (TixConst 1) TlkParallel
        [ TsLet "q0"%string (TixMul (TixVar "qi"%string) (TixConst 128));
          TsFor "ki"%string (TixConst 0) (TixConst 4) (TixConst 1) TlkSequential
            [ TsLet "k0"%string (TixMul (TixVar "ki"%string) (TixConst 128));
              TsIf (TcondCmp TcmpLe (TixVar "k0"%string) (TixAdd (TixVar "q0"%string) (TixConst 127)))
                [ TsCausalMask (tile_var_ref 0%nat "s"%string) (tile_var_ref 0%nat "s"%string)
                    128%nat (TixSub (TixVar "q0"%string) (TixVar "k0"%string)) (TscSci (-1) 30);
                  TsRowReduce (tile_var_ref 1%nat "m_ref"%string) (tile_var_ref 0%nat "s"%string)
                    TileRedMax 1%nat 128%nat 128%nat;
                  TsElemScalar (tile_var_ref 0%nat "s"%string) (tile_var_ref 0%nat "s"%string)
                    TileBinSub (TscRef (tile_var_ref 1%nat "m_ref"%string)) None false None;
                  TsElemLut (tile_var_ref 0%nat "s"%string) (tile_var_ref 0%nat "s"%string)
                    TileLutExp None None false None;
                  TsCausalMask (tile_var_ref 0%nat "s"%string) (tile_var_ref 0%nat "s"%string)
                    128%nat (TixSub (TixVar "q0"%string) (TixVar "k0"%string)) (TscSci 0 0) ]
                [] ] ];
      TsFreeTile 1%nat; TsFreeTile 0%nat ].

(** (b1) Outer-allocated tile written inside [TsIf] and read after [TsIf]: P6 MUST NOT eliminate write. *)
Definition reg24_b_if_live_p6 : tile_program :=
  mk_tp "nc_v2"%string 1 []
    [ TsAllocTile 0%nat "x"%string 128%nat [128%nat] TileF32 false;
      TsAllocTile 1%nat "y"%string 128%nat [128%nat] TileF32 false;
      TsAllocTile 2%nat "tmp"%string 128%nat [128%nat] TileF32 false;
      TsAllocTile 3%nat "dst"%string 128%nat [128%nat] TileF32 false;
      TsIf (TcondCmp TcmpLe (TixProgramId 0%nat) (TixConst 0))
        [ TsElemBinary (tile_var_ref 2%nat "tmp"%string)
            (tile_var_ref 0%nat "x"%string) (tile_var_ref 1%nat "y"%string) TileBinAdd None;
          TsElemUnaryExact (tile_var_ref 3%nat "dst"%string)
            (tile_var_ref 2%nat "tmp"%string) TileUnaryCopy false None ]
        [];
      TsHbmStore (hbm_var_ref 0%nat "O_tmp"%string) (tile_var_ref 2%nat "tmp"%string) 128%nat 128%nat;
      TsHbmStore (hbm_var_ref 1%nat "O_dst"%string) (tile_var_ref 3%nat "dst"%string) 128%nat 128%nat;
      TsFreeTile 3%nat; TsFreeTile 2%nat; TsFreeTile 1%nat; TsFreeTile 0%nat ].

(** (b2) Outer-allocated tile written inside [TsIf] and read after [TsIf]: P7 Rule (g) MUST NOT fold cast. *)
Definition reg24_b_if_live_p7 : tile_program :=
  mk_tp "nc_v2"%string 1 []
    [ TsAllocTile 0%nat "x"%string 128%nat [128%nat] TileF32 false;
      TsAllocTile 1%nat "y"%string 128%nat [128%nat] TileF32 false;
      TsAllocTile 2%nat "tmp"%string 128%nat [128%nat] TileF32 false;
      TsAllocTile 3%nat "dst_bf"%string 128%nat [128%nat] TileBF16 false;
      TsIf (TcondCmp TcmpLe (TixProgramId 0%nat) (TixConst 0))
        [ TsElemBinary (tile_var_ref 2%nat "tmp"%string)
            (tile_var_ref 0%nat "x"%string) (tile_var_ref 1%nat "y"%string) TileBinAdd None;
          TsElemUnaryExact (tile_var_ref 3%nat "dst_bf"%string)
            (tile_var_ref 2%nat "tmp"%string) (TileUnaryCast TileBF16) false None ]
        [];
      TsHbmStore (hbm_var_ref 0%nat "O_tmp"%string) (tile_var_ref 2%nat "tmp"%string) 128%nat 128%nat;
      TsHbmStore (hbm_var_ref 1%nat "O_bf"%string) (tile_var_ref 3%nat "dst_bf"%string) 128%nat 128%nat;
      TsFreeTile 3%nat; TsFreeTile 2%nat; TsFreeTile 1%nat; TsFreeTile 0%nat ].

(** (b3) Outer-allocated tile written inside [TsFor] and read after [TsFor]:
    [licm_pure_binary] Case 2 MUST NOT drop the write to [out] (tid 2). *)
Definition reg24_b_loop_live_licm : tile_program :=
  mk_tp "nc_v2"%string 1 []
    [ TsAllocTile 0%nat "a"%string 128%nat [128%nat] TileF32 false;
      TsAllocTile 1%nat "b"%string 128%nat [128%nat] TileF32 false;
      TsAllocTile 2%nat "out"%string 128%nat [128%nat] TileF32 false;
      TsAllocTile 3%nat "acc"%string 128%nat [128%nat] TileF32 false;
      TsFor "ki"%string (TixConst 0) (TixConst 4) (TixConst 1) TlkSequential
        [ TsElemBinary (tile_var_ref 2%nat "out"%string)
            (tile_var_ref 0%nat "a"%string) (tile_var_ref 1%nat "b"%string) TileBinMul None;
          TsElemBinary (tile_var_ref 3%nat "acc"%string)
            (tile_var_ref 3%nat "acc"%string) (tile_var_ref 2%nat "out"%string) TileBinAdd None ];
      TsHbmStore (hbm_var_ref 0%nat "O_out"%string) (tile_var_ref 2%nat "out"%string) 128%nat 128%nat;
      TsHbmStore (hbm_var_ref 1%nat "O_acc"%string) (tile_var_ref 3%nat "acc"%string) 128%nat 128%nat;
      TsFreeTile 3%nat; TsFreeTile 2%nat; TsFreeTile 1%nat; TsFreeTile 0%nat ].

(** (c1) HBM store-aliasing in P4a: [TsHbmLoad] and [TsHbmStore] touch the SAME HBM buffer 0. *)
Definition reg24_c_hbm_alias_p4a : tile_program :=
  mk_tp "nc_v2"%string 1
    [ mk_tile_hbm_decl 0%nat "BUF"%string [TixConst 128; TixConst 128] [128%nat; 128%nat] TileBF16 true false ]
    [ TsFor "ni"%string (TixConst 0) (TixConst 4) (TixConst 1) TlkParallel
        [ TsAllocTile 0%nat "t"%string 128%nat [128%nat] TileBF16 false;
          TsHbmLoad (tile_var_ref 0%nat "t"%string)
            (mk_tile_ref (TbrHbm 0%nat "BUF"%string)
               [TisRange (TixConst 0) (TixConst 128); TisRange (TixConst 0) (TixConst 128)])
            128%nat 128%nat false;
          TsHbmStore
            (mk_tile_ref (TbrHbm 0%nat "BUF"%string)
               [TisRange (TixConst 0) (TixConst 128); TisRange (TixConst 0) (TixConst 128)])
            (tile_var_ref 0%nat "t"%string) 128%nat 128%nat;
          TsFreeTile 0%nat ] ].

(** (c2) HBM store-aliasing in P4b: inner K-loop loads AND stores HBM buffer 0. *)
Definition reg24_c_hbm_alias_p4b : tile_program :=
  mk_tp "nc_v2"%string 1
    [ mk_tile_hbm_decl 0%nat "BUF"%string [TixConst 512; TixConst 128] [512%nat; 128%nat] TileBF16 true false ]
    [ TsFor "mi"%string (TixConst 0) (TixConst 4) (TixConst 1) TlkParallel
        [ TsFor "ki"%string (TixConst 0) (TixConst 4) (TixConst 1) TlkReduce
            [ TsLet "k0"%string (TixMul (TixVar "ki"%string) (TixConst 128));
              TsAllocTile 0%nat "a"%string 128%nat [128%nat] TileBF16 false;
              TsHbmLoad (tile_var_ref 0%nat "a"%string)
                (mk_tile_ref (TbrHbm 0%nat "BUF"%string)
                   [TisRange (TixVar "k0"%string) (TixAdd (TixVar "k0"%string) (TixConst 128));
                    TisRange (TixConst 0) (TixConst 128)])
                128%nat 128%nat false;
              TsHbmStore
                (mk_tile_ref (TbrHbm 0%nat "BUF"%string)
                   [TisRange (TixVar "k0"%string) (TixAdd (TixVar "k0"%string) (TixConst 128));
                    TisRange (TixConst 0) (TixConst 128)])
                (tile_var_ref 0%nat "a"%string) 128%nat 128%nat;
              TsFreeTile 0%nat ] ] ].

(** (c3) HBM store-aliasing in P4c (1D and 2D): inner loops load AND store HBM buffer 0,
    with matching non-aliasing positive controls storing buffer 1. *)
Definition reg24_c_hbm_alias_p4c : tile_program :=
  mk_tp "nc_v2"%string 1
    [ mk_tile_hbm_decl 0%nat "BUF"%string [TixConst 128; TixConst 512] [128%nat; 512%nat] TileBF16 true false ]
    [ TsFor "mi"%string (TixConst 0) (TixConst 4) (TixConst 1) TlkParallel
        [ TsFor "ni"%string (TixConst 0) (TixConst 4) (TixConst 1) TlkParallel
            [ TsLet "n0"%string (TixMul (TixVar "ni"%string) (TixConst 128));
              TsAllocTile 0%nat "b"%string 128%nat [128%nat] TileBF16 false;
              TsHbmLoad (tile_var_ref 0%nat "b"%string)
                (mk_tile_ref (TbrHbm 0%nat "BUF"%string)
                   [TisRange (TixConst 0) (TixConst 128);
                    TisRange (TixVar "n0"%string) (TixAdd (TixVar "n0"%string) (TixConst 128))])
                128%nat 128%nat false;
              TsHbmStore
                (mk_tile_ref (TbrHbm 0%nat "BUF"%string)
                   [TisRange (TixConst 0) (TixConst 128);
                    TisRange (TixVar "n0"%string) (TixAdd (TixVar "n0"%string) (TixConst 128))])
                (tile_var_ref 0%nat "b"%string) 128%nat 128%nat;
              TsFreeTile 0%nat ] ] ].

Definition reg24_c_hbm_alias_p4c_pos : tile_program :=
  mk_tp "nc_v2"%string 1
    [ mk_tile_hbm_decl 0%nat "BUF"%string [TixConst 128; TixConst 512] [128%nat; 512%nat] TileBF16 false false;
      mk_tile_hbm_decl 1%nat "OUT"%string [TixConst 128; TixConst 512] [128%nat; 512%nat] TileBF16 true false ]
    [ TsFor "mi"%string (TixConst 0) (TixConst 4) (TixConst 1) TlkParallel
        [ TsFor "ni"%string (TixConst 0) (TixConst 4) (TixConst 1) TlkParallel
            [ TsLet "n0"%string (TixMul (TixVar "ni"%string) (TixConst 128));
              TsAllocTile 0%nat "b"%string 128%nat [128%nat] TileBF16 false;
              TsHbmLoad (tile_var_ref 0%nat "b"%string)
                (mk_tile_ref (TbrHbm 0%nat "BUF"%string)
                   [TisRange (TixConst 0) (TixConst 128);
                    TisRange (TixVar "n0"%string) (TixAdd (TixVar "n0"%string) (TixConst 128))])
                128%nat 128%nat false;
              TsHbmStore
                (mk_tile_ref (TbrHbm 1%nat "OUT"%string)
                   [TisRange (TixConst 0) (TixConst 128);
                    TisRange (TixVar "n0"%string) (TixAdd (TixVar "n0"%string) (TixConst 128))])
                (tile_var_ref 0%nat "b"%string) 128%nat 128%nat;
              TsFreeTile 0%nat ] ] ].

Definition reg24_c_hbm_alias_p4c_2d : tile_program :=
  mk_tp "nc_v2"%string 1
    [ mk_tile_hbm_decl 0%nat "BUF"%string [TixConst 512; TixConst 512] [512%nat; 512%nat] TileBF16 true false ]
    [ TsFor "mi"%string (TixConst 0) (TixConst 4) (TixConst 1) TlkParallel
        [ TsFor "ni"%string (TixConst 0) (TixConst 4) (TixConst 1) TlkParallel
            [ TsLet "n0"%string (TixMul (TixVar "ni"%string) (TixConst 128));
              TsFor "ki"%string (TixConst 0) (TixConst 4) (TixConst 1) TlkReduce
                [ TsLet "k0"%string (TixMul (TixVar "ki"%string) (TixConst 128));
                  TsAllocTile 0%nat "b"%string 128%nat [128%nat] TileBF16 false;
                  TsHbmLoad (tile_var_ref 0%nat "b"%string)
                    (mk_tile_ref (TbrHbm 0%nat "BUF"%string)
                       [TisRange (TixVar "k0"%string) (TixAdd (TixVar "k0"%string) (TixConst 128));
                        TisRange (TixVar "n0"%string) (TixAdd (TixVar "n0"%string) (TixConst 128))])
                    128%nat 128%nat false;
                  TsHbmStore
                    (mk_tile_ref (TbrHbm 0%nat "BUF"%string)
                       [TisRange (TixVar "k0"%string) (TixAdd (TixVar "k0"%string) (TixConst 128));
                        TisRange (TixVar "n0"%string) (TixAdd (TixVar "n0"%string) (TixConst 128))])
                    (tile_var_ref 0%nat "b"%string) 128%nat 128%nat;
                  TsFreeTile 0%nat ] ] ] ].

Definition reg24_c_hbm_alias_p4c_2d_pos : tile_program :=
  mk_tp "nc_v2"%string 1
    [ mk_tile_hbm_decl 0%nat "BUF"%string [TixConst 512; TixConst 512] [512%nat; 512%nat] TileBF16 false false;
      mk_tile_hbm_decl 1%nat "OUT"%string [TixConst 512; TixConst 512] [512%nat; 512%nat] TileBF16 true false ]
    [ TsFor "mi"%string (TixConst 0) (TixConst 4) (TixConst 1) TlkParallel
        [ TsFor "ni"%string (TixConst 0) (TixConst 4) (TixConst 1) TlkParallel
            [ TsLet "n0"%string (TixMul (TixVar "ni"%string) (TixConst 128));
              TsFor "ki"%string (TixConst 0) (TixConst 4) (TixConst 1) TlkReduce
                [ TsLet "k0"%string (TixMul (TixVar "ki"%string) (TixConst 128));
                  TsAllocTile 0%nat "b"%string 128%nat [128%nat] TileBF16 false;
                  TsHbmLoad (tile_var_ref 0%nat "b"%string)
                    (mk_tile_ref (TbrHbm 0%nat "BUF"%string)
                       [TisRange (TixVar "k0"%string) (TixAdd (TixVar "k0"%string) (TixConst 128));
                        TisRange (TixVar "n0"%string) (TixAdd (TixVar "n0"%string) (TixConst 128))])
                    128%nat 128%nat false;
                  TsHbmStore
                    (mk_tile_ref (TbrHbm 1%nat "OUT"%string)
                       [TisRange (TixVar "k0"%string) (TixAdd (TixVar "k0"%string) (TixConst 128));
                        TisRange (TixVar "n0"%string) (TixAdd (TixVar "n0"%string) (TixConst 128))])
                    (tile_var_ref 0%nat "b"%string) 128%nat 128%nat;
                  TsFreeTile 0%nat ] ] ] ].

(** (d) Dynamic unknown loop bound [TixVar "N"]: P4a MUST NOT speculatively hoist [TsHbmLoad]. *)
Definition reg24_d_dyn_loop : tile_program :=
  mk_tp "nc_v2"%string 1
    [ mk_tile_hbm_decl 0%nat "A"%string [TixConst 128; TixConst 128] [128%nat; 128%nat] TileBF16 false false;
      mk_tile_hbm_decl 1%nat "O"%string [TixConst 128; TixConst 128] [128%nat; 128%nat] TileBF16 true false ]
    [ TsFor "ni"%string (TixConst 0) (TixVar "N"%string) (TixConst 1) TlkParallel
        [ TsAllocTile 0%nat "a"%string 128%nat [128%nat] TileBF16 false;
          TsHbmLoad (tile_var_ref 0%nat "a"%string)
            (mk_tile_ref (TbrHbm 0%nat "A"%string)
               [TisRange (TixConst 0) (TixConst 128); TisRange (TixConst 0) (TixConst 128)])
            128%nat 128%nat false;
          TsHbmStore (hbm_var_ref 1%nat "O"%string) (tile_var_ref 0%nat "a"%string) 128%nat 128%nat;
          TsFreeTile 0%nat ] ].

(** (e) Under [TilePolicyExact], P7 Rule (g) MUST NOT fold [f32_op -> bf16_cast]. *)
Definition reg24_e_exact_bf16 : tile_program :=
  mk_tp "nc_v2"%string 1 []
    [ TsAllocTile 0%nat "x"%string 128%nat [128%nat] TileF32 false;
      TsAllocTile 1%nat "y"%string 128%nat [128%nat] TileF32 false;
      TsAllocTile 2%nat "tmp_f32"%string 128%nat [128%nat] TileF32 false;
      TsAllocTile 3%nat "out_bf"%string 128%nat [128%nat] TileBF16 false;
      TsElemBinary (tile_var_ref 2%nat "tmp_f32"%string)
        (tile_var_ref 0%nat "x"%string) (tile_var_ref 1%nat "y"%string) TileBinAdd None;
      TsElemUnaryExact (tile_var_ref 3%nat "out_bf"%string)
        (tile_var_ref 2%nat "tmp_f32"%string) (TileUnaryCast TileBF16) false None;
      TsHbmStore (hbm_var_ref 0%nat "O"%string) (tile_var_ref 3%nat "out_bf"%string) 128%nat 128%nat;
      TsFreeTile 3%nat; TsFreeTile 2%nat; TsFreeTile 1%nat; TsFreeTile 0%nat ].

(** (f) [licm_pure_binary] Case 3 MUST NOT demote an FP32 intermediate [d1] to BF16 when
    [inv1, inv2] are BF16 and [d1] is FP32. *)
Definition reg24_f_case3_dtype : tile_program :=
  mk_tp "nc_v2"%string 1 []
    [ TsAllocTile 0%nat "inv1"%string 128%nat [128%nat] TileBF16 false;
      TsAllocTile 1%nat "inv2"%string 128%nat [128%nat] TileBF16 false;
      TsAllocTile 2%nat "v1"%string 128%nat [128%nat] TileF32 false;
      TsAllocTile 3%nat "d1"%string 128%nat [128%nat] TileF32 false;
      TsAllocTile 4%nat "d2"%string 128%nat [128%nat] TileF32 false;
      TsFor "ki"%string (TixConst 0) (TixConst 4) (TixConst 1) TlkSequential
        [ TsHbmLoad (tile_var_ref 2%nat "v1"%string)
            (mk_tile_ref (TbrHbm 0%nat "V"%string)
               [TisIndex (TixVar "ki"%string); TisRange (TixConst 0) (TixConst 128)])
            128%nat 128%nat false;
          TsElemBinary (tile_var_ref 3%nat "d1"%string)
            (tile_var_ref 0%nat "inv1"%string) (tile_var_ref 2%nat "v1"%string) TileBinMul None;
          TsElemBinary (tile_var_ref 4%nat "d2"%string)
            (tile_var_ref 3%nat "d1"%string) (tile_var_ref 1%nat "inv2"%string) TileBinMul None;
          TsHbmStore (hbm_var_ref 1%nat "O"%string) (tile_var_ref 4%nat "d2"%string) 128%nat 128%nat ];
      TsFreeTile 4%nat; TsFreeTile 3%nat; TsFreeTile 2%nat; TsFreeTile 1%nat; TsFreeTile 0%nat ].

(** (g) Bonus: P4b MUST NOT emit sliced [TsHbmLoad ... true], and P5 Mode B MUST reject
    outer scratch tile clobbering inside [per_q_kv]. *)
Definition reg24_g_zp_p4b : tile_program :=
  mk_tp "nc_v2"%string 1
    [ mk_tile_hbm_decl 0%nat "A"%string [TixConst 512; TixConst 128] [512%nat; 128%nat] TileBF16 false false ]
    [ TsFor "mi"%string (TixConst 0) (TixConst 4) (TixConst 1) TlkParallel
        [ TsFor "ki"%string (TixConst 0) (TixConst 4) (TixConst 1) TlkReduce
            [ TsLet "k0"%string (TixMul (TixVar "ki"%string) (TixConst 128));
              TsAllocTile 0%nat "a"%string 128%nat [128%nat] TileBF16 false;
              TsHbmLoad (tile_var_ref 0%nat "a"%string)
                (mk_tile_ref (TbrHbm 0%nat "A"%string)
                   [TisRange (TixVar "k0"%string) (TixAdd (TixVar "k0"%string) (TixConst 128));
                    TisRange (TixConst 0) (TixConst 128)])
                128%nat 128%nat true;
              TsFreeTile 0%nat ] ] ].

Definition reg24_g_mode_b_outer_write : list tile_stmt :=
  [ TsFor "kvi"%string (TixConst 0) (TixConst 4) (TixConst 1) TlkSequential
      [ TsAllocTile 1%nat "kv_shared"%string 128%nat [128%nat] TileBF16 false;
        TsHbmLoad (tile_var_ref 1%nat "kv_shared"%string)
          (mk_tile_ref (TbrHbm 0%nat "K"%string) [TisIndex (TixVar "kvi"%string)])
          128%nat 128%nat false;
        (* Writes outer scratch tile tid 99 not allocated inside q_body! *)
        TsElemBinary (tile_var_ref 99%nat "outer_scratch"%string)
          (tile_var_ref 1%nat "kv_shared"%string) (tile_var_ref 1%nat "kv_shared"%string)
          TileBinAdd None;
        TsFreeTile 1%nat ] ].

Fixpoint no_dup_strs (xs : list string) : bool :=
  match xs with
  | [] => true
  | s :: rest => negb (existsb (String.eqb s) rest) && no_dup_strs rest
  end.

(** (h1) High #1: [licm_pure_binary] Case 3 MUST NOT fire when [v1 = d1] (loop-carried alias). *)
Definition reg24_h1_case3_loop_carried : tile_program :=
  mk_tp "nc_v2"%string 1 []
    [ TsAllocTile 0%nat "inv1"%string 128%nat [128%nat] TileF32 false;
      TsAllocTile 1%nat "inv2"%string 128%nat [128%nat] TileF32 false;
      TsAllocTile 2%nat "d1"%string 128%nat [128%nat] TileF32 false;
      TsAllocTile 3%nat "d2"%string 128%nat [128%nat] TileF32 false;
      TsFillScalar (tile_var_ref 2%nat "d1"%string) (TscInt 1) None;
      TsFor "ki"%string (TixConst 0) (TixConst 4) (TixConst 1) TlkSequential
        [ TsElemBinary (tile_var_ref 2%nat "d1"%string)
            (tile_var_ref 0%nat "inv1"%string) (tile_var_ref 2%nat "d1"%string) TileBinMul None;
          TsElemBinary (tile_var_ref 3%nat "d2"%string)
            (tile_var_ref 2%nat "d1"%string) (tile_var_ref 1%nat "inv2"%string) TileBinMul None;
          TsHbmStore (hbm_var_ref 0%nat "O"%string) (tile_var_ref 3%nat "d2"%string) 128%nat 128%nat ];
      TsFreeTile 3%nat; TsFreeTile 2%nat; TsFreeTile 1%nat; TsFreeTile 0%nat ].

(** (h2) High #2: [licm_pure_binary] Case 2 & Case 3 generate distinct variable names
    when hoisting 2 expressions in the same loop. *)
Definition reg24_h2_case2_two_hoists : tile_program :=
  mk_tp "nc_v2"%string 1 []
    [ TsAllocTile 0%nat "a"%string 128%nat [128%nat] TileF32 false;
      TsAllocTile 1%nat "b"%string 128%nat [128%nat] TileF32 false;
      TsAllocTile 2%nat "c"%string 128%nat [128%nat] TileF32 false;
      TsAllocTile 3%nat "d"%string 128%nat [128%nat] TileF32 false;
      TsAllocTile 4%nat "tmp"%string 128%nat [128%nat] TileF32 false;
      TsAllocTile 5%nat "acc1"%string 128%nat [128%nat] TileF32 false;
      TsAllocTile 6%nat "acc2"%string 128%nat [128%nat] TileF32 false;
      TsFor "ki"%string (TixConst 0) (TixConst 4) (TixConst 1) TlkSequential
        [ TsElemBinary (tile_var_ref 4%nat "tmp"%string)
            (tile_var_ref 0%nat "a"%string) (tile_var_ref 1%nat "b"%string) TileBinMul None;
          TsElemBinary (tile_var_ref 5%nat "acc1"%string)
            (tile_var_ref 5%nat "acc1"%string) (tile_var_ref 4%nat "tmp"%string) TileBinAdd None;
          TsElemBinary (tile_var_ref 4%nat "tmp"%string)
            (tile_var_ref 2%nat "c"%string) (tile_var_ref 3%nat "d"%string) TileBinMul None;
          TsElemBinary (tile_var_ref 6%nat "acc2"%string)
            (tile_var_ref 6%nat "acc2"%string) (tile_var_ref 4%nat "tmp"%string) TileBinAdd None ];
      TsHbmStore (hbm_var_ref 0%nat "O1"%string) (tile_var_ref 5%nat "acc1"%string) 128%nat 128%nat;
      TsHbmStore (hbm_var_ref 1%nat "O2"%string) (tile_var_ref 6%nat "acc2"%string) 128%nat 128%nat;
      TsFreeTile 6%nat; TsFreeTile 5%nat; TsFreeTile 4%nat;
      TsFreeTile 3%nat; TsFreeTile 2%nat; TsFreeTile 1%nat; TsFreeTile 0%nat ].

Definition reg24_h2_case3_two_hoists : tile_program :=
  mk_tp "nc_v2"%string 1 []
    [ TsAllocTile 0%nat "inv1"%string 128%nat [128%nat] TileF32 false;
      TsAllocTile 1%nat "inv2"%string 128%nat [128%nat] TileF32 false;
      TsAllocTile 2%nat "inv3"%string 128%nat [128%nat] TileF32 false;
      TsAllocTile 3%nat "v1"%string 128%nat [128%nat] TileF32 false;
      TsAllocTile 4%nat "v2"%string 128%nat [128%nat] TileF32 false;
      TsAllocTile 5%nat "d1"%string 128%nat [128%nat] TileF32 false;
      TsAllocTile 6%nat "d2"%string 128%nat [128%nat] TileF32 false;
      TsAllocTile 7%nat "d3"%string 128%nat [128%nat] TileF32 false;
      TsAllocTile 8%nat "d4"%string 128%nat [128%nat] TileF32 false;
      TsFor "ki"%string (TixConst 0) (TixConst 4) (TixConst 1) TlkSequential
        [ TsHbmLoad (tile_var_ref 3%nat "v1"%string)
            (mk_tile_ref (TbrHbm 0%nat "V1"%string) [TisIndex (TixVar "ki"%string)]) 128%nat 128%nat false;
          TsHbmLoad (tile_var_ref 4%nat "v2"%string)
            (mk_tile_ref (TbrHbm 1%nat "V2"%string) [TisIndex (TixVar "ki"%string)]) 128%nat 128%nat false;
          TsElemBinary (tile_var_ref 5%nat "d1"%string)
            (tile_var_ref 0%nat "inv1"%string) (tile_var_ref 3%nat "v1"%string) TileBinMul None;
          TsElemBinary (tile_var_ref 6%nat "d2"%string)
            (tile_var_ref 5%nat "d1"%string) (tile_var_ref 1%nat "inv2"%string) TileBinMul None;
          TsElemBinary (tile_var_ref 7%nat "d3"%string)
            (tile_var_ref 0%nat "inv1"%string) (tile_var_ref 4%nat "v2"%string) TileBinMul None;
          TsElemBinary (tile_var_ref 8%nat "d4"%string)
            (tile_var_ref 7%nat "d3"%string) (tile_var_ref 2%nat "inv3"%string) TileBinMul None;
          TsHbmStore (hbm_var_ref 2%nat "O1"%string) (tile_var_ref 6%nat "d2"%string) 128%nat 128%nat;
          TsHbmStore (hbm_var_ref 3%nat "O2"%string) (tile_var_ref 8%nat "d4"%string) 128%nat 128%nat ];
      TsFreeTile 8%nat; TsFreeTile 7%nat; TsFreeTile 6%nat; TsFreeTile 5%nat;
      TsFreeTile 4%nat; TsFreeTile 3%nat; TsFreeTile 2%nat; TsFreeTile 1%nat; TsFreeTile 0%nat ].

(** (h3) High #3: Variable-capture shadowing & negative loop step MUST NOT delete 0.0 causal mask. *)
Definition reg24_h3_let_shadow_capture : tile_program :=
  mk_tp "nc_v2"%string 1 []
    [ TsAllocTile 0%nat "s"%string 128%nat [128%nat] TileF32 false;
      TsLet "q0"%string (TixVar "x"%string);
      TsLet "x"%string (TixConst 128);
      TsLet "k0"%string (TixVar "x"%string);
      TsLet "off"%string (TixSub (TixVar "q0"%string) (TixVar "k0"%string));
      TsCausalMask (tile_var_ref 0%nat "s"%string) (tile_var_ref 0%nat "s"%string)
        128%nat (TixVar "off"%string) (TscSci (-1) 30);
      TsElemLut (tile_var_ref 0%nat "s"%string) (tile_var_ref 0%nat "s"%string)
        TileLutExp None None false None;
      TsCausalMask (tile_var_ref 0%nat "s"%string) (tile_var_ref 0%nat "s"%string)
        128%nat (TixVar "off"%string) (TscSci 0 0);
      TsFreeTile 0%nat ].

Definition reg24_h3_neg_step_loop : tile_program :=
  mk_tp "nc_v2"%string 1 []
    [ TsAllocTile 0%nat "s"%string 128%nat [128%nat] TileF32 false;
      TsFor "qi"%string (TixConst 4) (TixConst 0) (TixConst (-1)) TlkParallel
        [ TsCausalMask (tile_var_ref 0%nat "s"%string) (tile_var_ref 0%nat "s"%string)
            128%nat (TixVar "qi"%string) (TscSci (-1) 30);
          TsElemLut (tile_var_ref 0%nat "s"%string) (tile_var_ref 0%nat "s"%string)
            TileLutExp None None false None;
          TsCausalMask (tile_var_ref 0%nat "s"%string) (tile_var_ref 0%nat "s"%string)
            128%nat (TixVar "qi"%string) (TscSci 0 0) ];
      TsFreeTile 0%nat ].

(** (h4) High #4: P5 Mode A and Mode B reject outer-allocated tile writes in [outer_pre]/[q_pre]
    and undrained contractions in [q_pre]. *)
Definition reg24_h4_mode_a_inner : list tile_stmt :=
  [ TsLet "n0"%string (TixMul (TixVar "ni"%string) (TixConst 512));
    TsAllocAccum 0 "acc"%string 128%nat 512%nat;
    TsFor "ki"%string (TixConst 0) (TixConst 4) (TixConst 1) TlkReduce
      [ TsLet "k0"%string (TixMul (TixVar "ki"%string) (TixConst 128));
        TsAllocTile 0%nat "a_t"%string 128%nat [128%nat] TileBF16 false;
        TsHbmLoad (tile_var_ref 0%nat "a_t"%string)
          (mk_tile_ref (TbrHbm 0%nat "A_t"%string) [TisIndex (TixVar "k0"%string); TisIndex (TixVar "m0"%string)])
          128%nat 128%nat false;
        TsAllocTile 1%nat "b_tile"%string 128%nat [512%nat] TileBF16 false;
        TsHbmLoad (tile_var_ref 1%nat "b_tile"%string)
          (mk_tile_ref (TbrHbm 1%nat "B"%string) [TisIndex (TixVar "k0"%string); TisIndex (TixVar "n0"%string)])
          128%nat 512%nat false;
        TsContraction 0 (accum_var_ref 0 "acc"%string)
          (tile_var_ref 0%nat "a_t"%string) (tile_var_ref 1%nat "b_tile"%string)
          128%nat 128%nat 512%nat TileBF16 (TamOnLoopIv "ki"%string) false;
        TsFreeTile 1%nat; TsFreeTile 0%nat ];
    TsAllocTile 2%nat "c_tile"%string 128%nat [512%nat] TileF32 false;
    TsAccumDrain (tile_var_ref 2%nat "c_tile"%string) 0 "acc"%string 128%nat 512%nat None false;
    TsHbmStore (mk_tile_ref (TbrHbm 2%nat "C"%string) [TisIndex (TixVar "m0"%string); TisIndex (TixVar "n0"%string)])
      (tile_var_ref 2%nat "c_tile"%string) 128%nat 512%nat;
    TsFreeTile 2%nat ].

Definition reg24_h4_mode_b_base_q_body : list tile_stmt :=
  [ TsLet "q0"%string (TixMul (TixVar "qi"%string) (TixConst 128));
    TsAllocTile 0%nat "q_tile"%string 128%nat [128%nat] TileBF16 false;
    TsHbmLoad (tile_var_ref 0%nat "q_tile"%string)
      (mk_tile_ref (TbrHbm 0%nat "Q"%string) [TisIndex (TixVar "q0"%string)])
      128%nat 128%nat false;
    TsFor "kvi"%string (TixConst 0) (TixConst 4) (TixConst 1) TlkSequential
      [ TsLet "kv0"%string (TixMul (TixVar "kvi"%string) (TixConst 512));
        TsAllocTile 2%nat "k_blk"%string 128%nat [512%nat] TileBF16 false;
        TsHbmLoad (tile_var_ref 2%nat "k_blk"%string)
          (mk_tile_ref (TbrHbm 1%nat "K"%string) [TisIndex (TixVar "kv0"%string)])
          128%nat 512%nat false;
        TsAllocAccum 0 "s_psum"%string 128%nat 512%nat;
        TsContraction 0 (accum_var_ref 0 "s_psum"%string)
          (tile_var_ref 0%nat "q_tile"%string) (tile_var_ref 2%nat "k_blk"%string)
          128%nat 128%nat 512%nat TileBF16 TamOverwrite false;
        TsAllocTile 3%nat "s_tile"%string 128%nat [512%nat] TileF32 false;
        TsAccumDrain (tile_var_ref 3%nat "s_tile"%string) 0 "s_psum"%string 128%nat 512%nat None false;
        TsFreeTile 3%nat; TsFreeTile 2%nat ];
    TsFreeTile 0%nat ].

Definition reg24_h4_mode_b_q_pre_write : list tile_stmt :=
  TsFillScalar (tile_var_ref 99%nat "outer_scratch"%string) (TscInt 0) None ::
  reg24_h4_mode_b_base_q_body.

Definition reg24_h4_mode_b_q_pre_undrained : list tile_stmt :=
  TsContraction 2 (accum_var_ref 2 "pre_psum"%string)
    (tile_var_ref 0%nat "q_tile"%string) (tile_var_ref 0%nat "q_tile"%string)
    128%nat 128%nat 128%nat TileBF16 TamOverwrite false ::
  reg24_h4_mode_b_base_q_body.

(** (m5) Medium #5: Pre-exp [+1e30], [*1e-30], scaled [TileLutExp], arbitrary non-row-max
    subtraction, and arbitrary [TsActReduce] bias MUST NOT delete 0.0 causal mask;
    online row-max [m_new = max(m_run, row_max(s))] DOES still allow elimination. *)
Definition reg24_m5_pre_exp_add : tile_program :=
  mk_tp "nc_v2"%string 1 []
    [ TsAllocTile 0%nat "s"%string 128%nat [128%nat] TileF32 false;
      TsCausalMask (tile_var_ref 0%nat "s"%string) (tile_var_ref 0%nat "s"%string)
        128%nat (TixConst 0) (TscSci (-1) 30);
      TsElemScalar (tile_var_ref 0%nat "s"%string) (tile_var_ref 0%nat "s"%string)
        TileBinAdd (TscSci 1 30) None false None;
      TsElemLut (tile_var_ref 0%nat "s"%string) (tile_var_ref 0%nat "s"%string)
        TileLutExp None None false None;
      TsCausalMask (tile_var_ref 0%nat "s"%string) (tile_var_ref 0%nat "s"%string)
        128%nat (TixConst 0) (TscSci 0 0);
      TsFreeTile 0%nat ].

Definition reg24_m5_pre_exp_mul : tile_program :=
  mk_tp "nc_v2"%string 1 []
    [ TsAllocTile 0%nat "s"%string 128%nat [128%nat] TileF32 false;
      TsCausalMask (tile_var_ref 0%nat "s"%string) (tile_var_ref 0%nat "s"%string)
        128%nat (TixConst 0) (TscSci (-1) 30);
      TsElemScalar (tile_var_ref 0%nat "s"%string) (tile_var_ref 0%nat "s"%string)
        TileBinMul (TscSci 1 (-30)) None false None;
      TsElemLut (tile_var_ref 0%nat "s"%string) (tile_var_ref 0%nat "s"%string)
        TileLutExp None None false None;
      TsCausalMask (tile_var_ref 0%nat "s"%string) (tile_var_ref 0%nat "s"%string)
        128%nat (TixConst 0) (TscSci 0 0);
      TsFreeTile 0%nat ].

Definition reg24_m5_pre_exp_lut_scale : tile_program :=
  mk_tp "nc_v2"%string 1 []
    [ TsAllocTile 0%nat "s"%string 128%nat [128%nat] TileF32 false;
      TsCausalMask (tile_var_ref 0%nat "s"%string) (tile_var_ref 0%nat "s"%string)
        128%nat (TixConst 0) (TscSci (-1) 30);
      TsElemLut (tile_var_ref 0%nat "s"%string) (tile_var_ref 0%nat "s"%string)
        TileLutExp (Some (TscSci 1 (-30))) None false None;
      TsCausalMask (tile_var_ref 0%nat "s"%string) (tile_var_ref 0%nat "s"%string)
        128%nat (TixConst 0) (TscSci 0 0);
      TsFreeTile 0%nat ].

Definition reg24_m5_pre_exp_arb_sub : tile_program :=
  mk_tp "nc_v2"%string 1 []
    [ TsAllocTile 0%nat "s"%string 128%nat [128%nat] TileF32 false;
      TsAllocTile 1%nat "arb_bias"%string 128%nat [1%nat] TileF32 false;
      TsCausalMask (tile_var_ref 0%nat "s"%string) (tile_var_ref 0%nat "s"%string)
        128%nat (TixConst 0) (TscSci (-1) 30);
      TsElemScalar (tile_var_ref 0%nat "s"%string) (tile_var_ref 0%nat "s"%string)
        TileBinSub (TscRef (tile_var_ref 1%nat "arb_bias"%string)) None false None;
      TsElemLut (tile_var_ref 0%nat "s"%string) (tile_var_ref 0%nat "s"%string)
        TileLutExp None None false None;
      TsCausalMask (tile_var_ref 0%nat "s"%string) (tile_var_ref 0%nat "s"%string)
        128%nat (TixConst 0) (TscSci 0 0);
      TsFreeTile 1%nat; TsFreeTile 0%nat ].

Definition reg24_m5_pre_exp_arb_act_reduce : tile_program :=
  mk_tp "nc_v2"%string 1 []
    [ TsAllocTile 0%nat "s"%string 128%nat [128%nat] TileF32 false;
      TsAllocTile 1%nat "arb_bias"%string 128%nat [1%nat] TileF32 false;
      TsAllocTile 2%nat "l_sum"%string 128%nat [1%nat] TileF32 false;
      TsCausalMask (tile_var_ref 0%nat "s"%string) (tile_var_ref 0%nat "s"%string)
        128%nat (TixConst 0) (TscSci (-1) 30);
      TsActReduce (tile_var_ref 0%nat "s"%string) (tile_var_ref 0%nat "s"%string)
        TactExp (Some (tile_var_ref 1%nat "arb_bias"%string)) TileRedAdd
        (tile_var_ref 2%nat "l_sum"%string);
      TsCausalMask (tile_var_ref 0%nat "s"%string) (tile_var_ref 0%nat "s"%string)
        128%nat (TixConst 0) (TscSci 0 0);
      TsFreeTile 2%nat; TsFreeTile 1%nat; TsFreeTile 0%nat ].

Definition reg24_m5_online_row_max_pos : tile_program :=
  mk_tp "nc_v2"%string 1 []
    [ TsAllocTile 0%nat "s"%string 128%nat [128%nat] TileF32 false;
      TsAllocTile 1%nat "m_tile"%string 128%nat [1%nat] TileF32 false;
      TsAllocTile 2%nat "m_run"%string 128%nat [1%nat] TileF32 false;
      TsAllocTile 3%nat "m_new"%string 128%nat [1%nat] TileF32 false;
      TsCausalMask (tile_var_ref 0%nat "s"%string) (tile_var_ref 0%nat "s"%string)
        128%nat (TixConst 0) (TscSci (-1) 30);
      TsRowReduce (tile_var_ref 1%nat "m_tile"%string) (tile_var_ref 0%nat "s"%string)
        TileRedMax 1%nat 128%nat 128%nat;
      TsElemBinary (tile_var_ref 3%nat "m_new"%string)
        (tile_var_ref 2%nat "m_run"%string) (tile_var_ref 1%nat "m_tile"%string) TileBinMax None;
      TsElemScalar (tile_var_ref 0%nat "s"%string) (tile_var_ref 0%nat "s"%string)
        TileBinSub (TscRef (tile_var_ref 3%nat "m_new"%string)) None false None;
      TsElemLut (tile_var_ref 0%nat "s"%string) (tile_var_ref 0%nat "s"%string)
        TileLutExp None None false None;
      TsCausalMask (tile_var_ref 0%nat "s"%string) (tile_var_ref 0%nat "s"%string)
        128%nat (TixConst 0) (TscSci 0 0);
      TsFreeTile 3%nat; TsFreeTile 2%nat; TsFreeTile 1%nat; TsFreeTile 0%nat ].

Theorem reg24_pr33_soundness_guards_ok :
  let out_a1 := pass_peephole_fuse trn1_tile_target_caps TilePolicyBounded default_tile_schedule_spec reg24_a_upper_tri in
  let out_a2 := pass_peephole_fuse trn1_tile_target_caps TilePolicyBounded default_tile_schedule_spec reg24_a_dataflow_clobber in
  let out_a3 := pass_peephole_fuse trn1_tile_target_caps TilePolicyBounded default_tile_schedule_spec reg24_a_diag_inclusive_pos in
  let out_b1 := pass_copy_slice_and_coalesce trn1_tile_target_caps reg24_b_if_live_p6 in
  let out_b2 := pass_peephole_fuse trn1_tile_target_caps TilePolicyBounded default_tile_schedule_spec reg24_b_if_live_p7 in
  let out_b3 := pass_licm_pure_binary trn1_tile_target_caps reg24_b_loop_live_licm in
  let out_c1 := pass_hoist_readonly_and_strips trn1_tile_target_caps default_tile_schedule_spec reg24_c_hbm_alias_p4a in
  let out_c2 := pass_hoist_readonly_and_strips trn1_tile_target_caps default_tile_schedule_spec reg24_c_hbm_alias_p4b in
  let out_c3 := pass_hoist_readonly_and_strips trn1_tile_target_caps default_tile_schedule_spec reg24_c_hbm_alias_p4c in
  let out_c3_pos := pass_hoist_readonly_and_strips trn1_tile_target_caps default_tile_schedule_spec reg24_c_hbm_alias_p4c_pos in
  let out_c3_2d := pass_hoist_readonly_and_strips trn1_tile_target_caps default_tile_schedule_spec reg24_c_hbm_alias_p4c_2d in
  let out_c3_2d_pos := pass_hoist_readonly_and_strips trn1_tile_target_caps default_tile_schedule_spec reg24_c_hbm_alias_p4c_2d_pos in
  let out_d  := pass_hoist_readonly_and_strips trn1_tile_target_caps default_tile_schedule_spec reg24_d_dyn_loop in
  let out_e_ex := pass_peephole_fuse trn1_tile_target_caps TilePolicyExact default_tile_schedule_spec reg24_e_exact_bf16 in
  let out_e_bd := pass_peephole_fuse trn1_tile_target_caps TilePolicyBounded default_tile_schedule_spec reg24_e_exact_bf16 in
  let out_f  := pass_licm_pure_binary_pol trn1_tile_target_caps TilePolicyBounded reg24_f_case3_dtype in
  let out_g1 := pass_hoist_readonly_and_strips trn1_tile_target_caps default_tile_schedule_spec reg24_g_zp_p4b in
  let out_h1 := pass_licm_pure_binary_pol trn1_tile_target_caps TilePolicyBounded reg24_h1_case3_loop_carried in
  let out_h2_c2 := pass_licm_pure_binary trn1_tile_target_caps reg24_h2_case2_two_hoists in
  let out_h2_c3 := pass_licm_pure_binary_pol trn1_tile_target_caps TilePolicyBounded reg24_h2_case3_two_hoists in
  let out_h3_let := pass_peephole_fuse trn1_tile_target_caps TilePolicyBounded default_tile_schedule_spec reg24_h3_let_shadow_capture in
  let out_h3_step := pass_peephole_fuse trn1_tile_target_caps TilePolicyBounded default_tile_schedule_spec reg24_h3_neg_step_loop in
  let out_m5_add := pass_peephole_fuse trn1_tile_target_caps TilePolicyBounded default_tile_schedule_spec reg24_m5_pre_exp_add in
  let out_m5_mul := pass_peephole_fuse trn1_tile_target_caps TilePolicyBounded default_tile_schedule_spec reg24_m5_pre_exp_mul in
  let out_m5_lsc := pass_peephole_fuse trn1_tile_target_caps TilePolicyBounded default_tile_schedule_spec reg24_m5_pre_exp_lut_scale in
  let out_m5_sub := pass_peephole_fuse trn1_tile_target_caps TilePolicyBounded default_tile_schedule_spec reg24_m5_pre_exp_arb_sub in
  let out_m5_ar  := pass_peephole_fuse trn1_tile_target_caps TilePolicyBounded default_tile_schedule_spec reg24_m5_pre_exp_arb_act_reduce in
  let out_m5_pos := pass_peephole_fuse trn1_tile_target_caps TilePolicyBounded default_tile_schedule_spec reg24_m5_online_row_max_pos in
  (* (a) Causal mask guards & dataflow tracking *)
  Nat.eqb (count_causal_masks (tp_body out_a1)) 2%nat = true /\
  Nat.eqb (count_causal_masks (tp_body out_a2)) 2%nat = true /\
  Nat.eqb (count_causal_masks (tp_body out_a3)) 1%nat = true /\
  (* (b) Enclosing live_after preserves writes across TsIf (P6/P7) and TsFor (LICM) *)
  Nat.eqb (count_stmts_matching
             (fun s => match s with TsElemBinary d _ _ _ _ => tile_ref_uses_tid 2%nat d | _ => false end)
             (tp_body out_b1)) 1%nat = true /\
  Nat.eqb (count_stmts_matching
             (fun s => match s with TsElemUnaryExact d _ TileUnaryCopy _ _ => tile_ref_uses_tid 3%nat d | _ => false end)
             (tp_body out_b1)) 1%nat = true /\
  Nat.eqb (count_stmts_matching
             (fun s => match s with TsElemBinary d _ _ _ _ => tile_ref_uses_tid 2%nat d | _ => false end)
             (tp_body out_b2)) 1%nat = true /\
  Nat.eqb (count_stmts_matching
             (fun s => match s with TsElemUnaryExact _ _ (TileUnaryCast TileBF16) _ _ => true | _ => false end)
             (tp_body out_b2)) 1%nat = true /\
  Nat.eqb (count_stmts_matching
             (fun s => match s with TsElemBinary d _ _ TileBinMul _ => tile_ref_uses_tid 2%nat d | _ => false end)
             (tp_body out_b3)) 1%nat = true /\
  (* (c) HBM store-aliasing prevents hoisting in P4a, P4b, and P4c (1D & 2D, non-vacuous!) *)
  Nat.eqb (length (filter (fun s => match s with TsHbmLoad _ _ _ _ _ => true | _ => false end) (tp_body out_c1))) 0%nat = true /\
  Nat.eqb (count_stmts_matching
             (fun s => match s with TsAllocTile _ _ 128%nat [4%nat; 128%nat] _ _ => true | _ => false end)
             (tp_body out_c2)) 0%nat = true /\
  Nat.eqb (count_stmts_matching
             (fun s => match s with TsAllocTile _ _ 128%nat [512%nat] _ _ => true | _ => false end)
             (tp_body out_c3)) 0%nat = true /\
  Nat.eqb (length (filter (fun s => match s with TsHbmLoad _ _ _ _ _ => true | _ => false end) (tp_body out_c3))) 0%nat = true /\
  Nat.eqb (count_stmts_matching
             (fun s => match s with TsAllocTile _ _ 128%nat [512%nat] _ _ => true | _ => false end)
             (tp_body out_c3_pos)) 1%nat = true /\
  Nat.eqb (length (filter (fun s => match s with TsHbmLoad _ _ _ _ _ => true | _ => false end) (tp_body out_c3_pos))) 1%nat = true /\
  Nat.eqb (count_stmts_matching
             (fun s => match s with TsAllocTile _ _ 128%nat [4%nat; 512%nat] _ _ => true | _ => false end)
             (tp_body out_c3_2d)) 0%nat = true /\
  Nat.eqb (count_stmts_matching
             (fun s => match s with TsAllocTile _ _ 128%nat [4%nat; 512%nat] _ _ => true | _ => false end)
             (tp_body out_c3_2d_pos)) 1%nat = true /\
  (* (d) Dynamic unknown loop bounds fail-closed in loop_not_zero_trip & P4a *)
  loop_not_zero_trip (TixConst 0) (TixVar "N"%string) (TixConst 1) = false /\
  loop_not_zero_trip (TixConst 0) (TixConst 4) (TixConst 1) = true /\
  Nat.eqb (length (filter (fun s => match s with TsHbmLoad _ _ _ _ _ => true | _ => false end) (tp_body out_d))) 0%nat = true /\
  (* (e) TilePolicyExact prevents P7 Rule (g) BF16 cast fold; Bounded allows it *)
  tile_program_policy_okb TilePolicyExact out_e_ex = true /\
  Nat.eqb (count_stmts_matching
             (fun s => match s with TsElemUnaryExact _ _ (TileUnaryCast TileBF16) _ _ => true | _ => false end)
             (tp_body out_e_ex)) 1%nat = true /\
  Nat.eqb (count_stmts_matching
             (fun s => match s with TsElemUnaryExact _ _ (TileUnaryCast TileBF16) _ _ => true | _ => false end)
             (tp_body out_e_bd)) 0%nat = true /\
  (* (f) licm_pure_binary Case 3 does NOT demote FP32 destination to BF16 *)
  Nat.eqb (count_stmts_matching
             (fun s => match s with TsAllocTile _ _ _ _ TileBF16 _ => true | _ => false end)
             (tp_body out_f)) 2%nat = true /\
  (* (g) No sliced zero_pad=true load in P4b, Mode B rejects outer scratch write,
         and partial slice write in TlkParallel is NOT a full-tile overwrite *)
  Nat.eqb (count_stmts_matching
             (fun s => match s with
                       | TsHbmLoad dst _ _ _ true =>
                           match tr_slices dst with _ :: _ => true | [] => false end
                       | _ => false
                       end)
             (tp_body out_g1)) 0%nat = true /\
  is_some_opt (apply_mode_b_q_unroll 100%nat "qi"%string 2 reg24_g_mode_b_outer_write) = false /\
  tile_first_use_is_full_write 0%nat
    [ TsFor "i"%string (TixConst 0) (TixConst 2) (TixConst 1) TlkParallel
        [ TsHbmLoad
            (mk_tile_ref (TbrTile 0%nat "t"%string)
               [TisRange (TixConst 0) (TixConst 64); TisRange (TixConst 0) (TixConst 128)])
            (hbm_var_ref 0%nat "A"%string) 64%nat 128%nat false ] ] = false /\
  (* (h1) High #1: licm_pure_binary Case 3 does NOT fire when v1 = d1 (loop-carried preserved) *)
  Nat.eqb (count_binaries_in_loops false (tp_body out_h1)) 2%nat = true /\
  Nat.eqb (count_stmts_matching
             (fun s => match s with TsElemBinary d _ _ TileBinMul _ => tile_ref_uses_tid 2%nat d | _ => false end)
             (tp_body out_h1)) 1%nat = true /\
  (* (h2) High #2: Case 2 & Case 3 generate distinct variable names on multi-hoist + allocate OK *)
  Nat.eqb (count_binaries_in_loops false (tp_body out_h2_c2)) 2%nat = true /\
  no_dup_strs (collect_alloc_names_stmts (tp_body out_h2_c2)) = true /\
  is_some_opt (allocate_trn_tile_program TrnNCv2 out_h2_c2) = true /\
  Nat.eqb (count_binaries_in_loops false (tp_body out_h2_c3)) 2%nat = true /\
  no_dup_strs (collect_alloc_names_stmts (tp_body out_h2_c3)) = true /\
  is_some_opt (allocate_trn_tile_program TrnNCv2 out_h2_c3) = true /\
  (* (h3) High #3: Variable-capture shadowing & negative loop step preserve both causal masks *)
  Nat.eqb (count_causal_masks (tp_body out_h3_let)) 2%nat = true /\
  Nat.eqb (count_causal_masks (tp_body out_h3_step)) 2%nat = true /\
  (* (h4) High #4: P5 Mode A and Mode B reject outer-allocated writes in outer_pre / q_pre
          and undrained contractions in q_pre (with positive non-vacuous controls!) *)
  is_some_opt (apply_mode_a_superblock trn1_tile_target_caps [] default_tile_schedule_spec
                 1 0 100%nat "mi"%string 4 [TsLet "m0"%string (TixMul (TixVar "mi"%string) (TixConst 128))]
                 "ni"%string 2 reg24_h4_mode_a_inner []) = true /\
  is_some_opt (apply_mode_a_superblock trn1_tile_target_caps [] default_tile_schedule_spec
                 1 0 100%nat "mi"%string 4
                 [TsLet "m0"%string (TixMul (TixVar "mi"%string) (TixConst 128));
                  TsFillScalar (tile_var_ref 99%nat "outer_scratch"%string) (TscInt 0) None]
                 "ni"%string 2 reg24_h4_mode_a_inner []) = false /\
  is_some_opt (apply_mode_b_q_unroll 100%nat "qi"%string 4 reg24_h4_mode_b_base_q_body) = true /\
  is_some_opt (apply_mode_b_q_unroll 100%nat "qi"%string 4 reg24_h4_mode_b_q_pre_write) = false /\
  is_some_opt (apply_mode_b_q_unroll 100%nat "qi"%string 4 reg24_h4_mode_b_q_pre_undrained) = false /\
  (* (m5) Medium #5: Pre-exp +1e30, *1e-30, scaled exp, arbitrary sub/bias preserve 0.0 mask;
          online row-max [max(m_run, row_max(s))] still eliminates redundant 0.0 mask *)
  Nat.eqb (count_causal_masks (tp_body out_m5_add)) 2%nat = true /\
  Nat.eqb (count_causal_masks (tp_body out_m5_mul)) 2%nat = true /\
  Nat.eqb (count_causal_masks (tp_body out_m5_lsc)) 2%nat = true /\
  Nat.eqb (count_causal_masks (tp_body out_m5_sub)) 2%nat = true /\
  Nat.eqb (count_causal_masks (tp_body out_m5_ar))  2%nat = true /\
  Nat.eqb (count_causal_masks (tp_body out_m5_pos)) 1%nat = true /\
  (* (m7) Medium #7: Layer 1 tile_stmt_exact_okb rejects TileBinDiv & non-dyadic TscRatio 1 3,
          and accepts dyadic TscRatio 1 8 *)
  tile_stmt_exact_okb
    (TsElemBinary (tile_var_ref 0%nat "d"%string)
       (tile_var_ref 1%nat "a"%string) (tile_var_ref 2%nat "b"%string) TileBinDiv None) = false /\
  tile_stmt_exact_okb
    (TsElemScalar (tile_var_ref 0%nat "d"%string) (tile_var_ref 1%nat "a"%string)
       TileBinDiv (TscInt 2) None false None) = false /\
  tile_stmt_exact_okb
    (TsElemScalar (tile_var_ref 0%nat "d"%string) (tile_var_ref 1%nat "a"%string)
       TileBinMul (TscRatio 1 3) None false None) = false /\
  tile_stmt_exact_okb
    (TsFillScalar (tile_var_ref 0%nat "d"%string) (TscRatio 1 3) None) = false /\
  tile_stmt_exact_okb
    (TsAccumDrain (tile_var_ref 0%nat "d"%string) 0 "acc"%string 128%nat 128%nat
       (Some (TscRatio 1 3)) false) = false /\
  tile_stmt_exact_okb
    (TsElemScalar (tile_var_ref 0%nat "d"%string) (tile_var_ref 1%nat "a"%string)
       TileBinMul (TscRatio 1 8) None false None) = true /\
  tile_stmt_exact_okb
    (TsFillScalar (tile_var_ref 0%nat "d"%string) (TscRatio 1 8) None) = true /\
  tile_stmt_exact_okb
    (TsAccumDrain (tile_var_ref 0%nat "d"%string) 0 "acc"%string 128%nat 128%nat
       (Some (TscRatio 1 8)) false) = true /\
  (* Low Nits 3 & 4 guards: no TsAllocAccum sink into TlkReduce; no sliced-alias forward fold *)
  is_some_opt
    (forward_fold_consumer 0%nat (tile_var_ref 0%nat "d"%string) (tile_var_ref 1%nat "s"%string)
       (TsElemBinary (tile_var_ref 0%nat "d"%string) (tile_var_ref 0%nat "d"%string)
          (mk_tile_ref (TbrTile 0%nat "d"%string)
             [TisRange (TixConst 0) (TixConst 128); TisRange (TixConst 0) (TixConst 64)])
          TileBinAdd None)) = false.
Proof.
  vm_compute. repeat split; reflexivity.
Qed.
