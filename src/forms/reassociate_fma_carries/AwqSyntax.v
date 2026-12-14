(** * Decoded shapes for serial AWQ 8-nibble FP32 FMA -> 32-carry FP16 reassociation.
    The serial source computes each output column with a single sequential
    [scf.for %word = 0 to W step 1 iter_args(%acc = 0.0) -> (f32)] loop over
    packed 8-nibble weight words, groupwise 4-bit zero points and FP16 scales,
    followed by [arith.truncf : f32 to f16] and an FP16 store.
    The candidate splits the accumulator into 32 interleaved FP32 carries over
    full 1024-element tiles, an optional static tail for remaining 32-element
    lanes, and the descending 16, 8, 4, 2, 1 XOR join tree. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ScalarOps FloatingBits FloatingMode FloatingCompute FloatingOps RuntimeBinding StructuredIR.
From Kcert.Analyses.execution Require Import StructuredEquality.
From Kcert.Forms.reassociate_fma_carries Require Import Syntax.
Import ListNotations.
Open Scope nat_scope.

Definition awq_idx_bin (op:binary_opcode) (props:list scalar_property) : scalar_operation :=
  {|scalar_instruction:=Binary op;scalar_operands:=[Index;Index];scalar_result:=Index;scalar_properties:=props|}.
Definition awq_i32_bin (op:binary_opcode) : scalar_operation :=
  {|scalar_instruction:=Binary op;scalar_operands:=[Integer W32;Integer W32];scalar_result:=Integer W32;scalar_properties:=[]|}.
Definition awq_idx_const (v:Z) : scalar_operation :=
  {|scalar_instruction:=Constant v;scalar_operands:=[];scalar_result:=Index;scalar_properties:=[]|}.
Definition awq_idx_to_i32 : scalar_operation :=
  {|scalar_instruction:=Cast IndexCastU;scalar_operands:=[Index];scalar_result:=Integer W32;scalar_properties:=[]|}.
Definition awq_f32_add := FloatBinary Binary32 NearestEven ComputeAdd.
Definition awq_f32_mul := FloatBinary Binary32 NearestEven ComputeMultiply.
Definition awq_sitofp := FloatFromInteger true W32 Binary32 NearestEven.
Definition awq_truncf := FloatTruncate NearestEven.

(** The 8-nibble unpack + 8-FMA suffix shared by both the serial word loop and
    each candidate lane's inner 4-word loop. *)
Record awq_eight_fmas := {
  ef_k:nat;
  ef_packed:nat;
  ef_scale:nat;
  ef_neg_zp:nat;
  ef_acc_in:nat;
  ef_activation:nat;
  ef_mask:nat;
  ef_shifts:list nat;        (* length 8: shift0..shift7 *)
  ef_shifted:list nat;       (* length 8 *)
  ef_nibble:list nat;        (* length 8 *)
  ef_q:list nat;             (* length 8, in logical order 0..7 *)
  ef_diff:list nat;          (* length 8 *)
  ef_dequant:list nat;       (* length 8 *)
  ef_offsets:list nat;       (* length 7: for j = 1..7 *)
  ef_indices:list nat;       (* length 7: for j = 1..7 *)
  ef_x16:list nat;           (* length 8 *)
  ef_x:list nat;             (* length 8 *)
  ef_sum:list nat;           (* length 8 *)
  ef_add_props:list scalar_property
}.

Definition awq_unpack_one (ef:awq_eight_fmas) (j:nat) : list structured_instruction :=
  [ScalarInstruction (nth j (ef_shifted ef) 0) (awq_i32_bin ShiftRightU) [ef_packed ef; nth j (ef_shifts ef) 0];
   ScalarInstruction (nth j (ef_nibble ef) 0) (awq_i32_bin And) [nth j (ef_shifted ef) 0; ef_mask ef]].

Definition awq_sitofp_order : list nat := [0;4;1;5;2;6;3;7].

Definition awq_sitofp_one (ef:awq_eight_fmas) (j:nat) : structured_instruction :=
  FloatingInstruction (nth j (ef_q ef) 0) awq_sitofp [nth j (ef_nibble ef) 0].

Definition awq_fma_step_insns (ef:awq_eight_fmas) (j:nat) : list structured_instruction :=
  let acc := match j with O => ef_acc_in ef | S p => nth p (ef_sum ef) 0 end in
  let addr := match j with
    | O => []
    | S p =>
        [ScalarInstruction (nth p (ef_offsets ef) 0) (awq_idx_const (Z.of_nat j)) [];
         ScalarInstruction (nth p (ef_indices ef) 0) (awq_idx_bin Add (ef_add_props ef)) [ef_k ef; nth p (ef_offsets ef) 0]]
    end in
  let x_idx := match j with O => ef_k ef | S p => nth p (ef_indices ef) 0 end in
  [FloatingInstruction (nth j (ef_diff ef) 0) awq_f32_add [nth j (ef_q ef) 0; ef_neg_zp ef];
   FloatingInstruction (nth j (ef_dequant ef) 0) awq_f32_mul [ef_scale ef; nth j (ef_diff ef) 0]] ++
  addr ++
  [LoadInstruction (nth j (ef_x16 ef) 0) (ef_activation ef) [x_idx];
   FloatingInstruction (nth j (ef_x ef) 0) FloatExtend [nth j (ef_x16 ef) 0];
   FloatingInstruction (nth j (ef_sum ef) 0) fma_fma [nth j (ef_dequant ef) 0; nth j (ef_x ef) 0; acc]].

Definition render_awq_eight_fmas (ef:awq_eight_fmas) : list structured_instruction :=
  flat_map (awq_unpack_one ef) (seq 0 8) ++
  map (awq_sitofp_one ef) awq_sitofp_order ++
  flat_map (awq_fma_step_insns ef) (seq 0 8).

(** ** Serial AWQ source shape *)
Record awq_source_shape := {
  awq_prefix:list structured_instruction;
  awq_outer:fma_loop_header;
  awq_outer_setup:list structured_instruction;
  awq_row:fma_loop_header;
  awq_row_setup:list structured_instruction;
  (* Root constants referenced in the word loop *)
  awq_zero_const:nat;
  awq_one_const:nat;
  awq_four_const:nat;
  awq_eight_const:nat;
  awq_sixteen_const:nat;
  awq_weight_width:nat;
  awq_initial:nat;
  awq_neg_one:nat;
  (* Buffer parameters and per-column bases *)
  awq_qweight:nat;
  awq_qzeros:nat;
  awq_scales:nat;
  awq_weight_base:nat;
  awq_zero_base:nat;
  awq_scale_base:nat;
  (* Fold loop *)
  awq_word_ind:nat;
  awq_fold_carry:nat;
  awq_fold_result:nat;
  (* Header inside word loop *)
  awq_mul_props:list scalar_property;
  awq_add_props:list scalar_property;
  awq_s_group:nat;
  awq_s_zero_chunk:nat;
  awq_s_zero_index:nat;
  awq_s_zero_word:nat;
  awq_s_zero_lane:nat;
  awq_s_zero_shift_idx:nat;
  awq_s_zero_shift:nat;
  awq_s_zp_shifted:nat;
  awq_s_zp:nat;
  awq_s_zp32:nat;
  awq_s_scale_index:nat;
  awq_s_scale16:nat;
  awq_s_weight_index:nat;
  awq_s_eight:awq_eight_fmas;
  (* Row post: truncf + output_index + store *)
  awq_trunc_result:nat;
  awq_row_post_after_trunc:list structured_instruction;
  awq_store_view:nat;
  awq_store_indices:list nat
}.

Definition render_awq_serial_word_body (s:awq_source_shape) : structured_region :=
  let ef := awq_s_eight s in
  let header := [
    ScalarInstruction (ef_k ef) (awq_idx_bin Mul (awq_mul_props s)) [awq_word_ind s; awq_eight_const s];
    ScalarInstruction (awq_s_group s) (awq_idx_bin DivU []) [awq_word_ind s; awq_sixteen_const s];
    ScalarInstruction (awq_s_zero_chunk s) (awq_idx_bin DivU []) [awq_s_group s; awq_eight_const s];
    ScalarInstruction (awq_s_zero_index s) (awq_idx_bin Add (awq_add_props s)) [awq_zero_base s; awq_s_zero_chunk s];
    LoadInstruction (awq_s_zero_word s) (awq_qzeros s) [awq_s_zero_index s];
    ScalarInstruction (awq_s_zero_lane s) (awq_idx_bin RemU []) [awq_s_group s; awq_eight_const s];
    ScalarInstruction (awq_s_zero_shift_idx s) (awq_idx_bin Mul (awq_mul_props s)) [awq_s_zero_lane s; awq_four_const s];
    ScalarInstruction (awq_s_zero_shift s) awq_idx_to_i32 [awq_s_zero_shift_idx s];
    ScalarInstruction (awq_s_zp_shifted s) (awq_i32_bin ShiftRightU) [awq_s_zero_word s; awq_s_zero_shift s];
    ScalarInstruction (awq_s_zp s) (awq_i32_bin And) [awq_s_zp_shifted s; ef_mask ef];
    FloatingInstruction (awq_s_zp32 s) awq_sitofp [awq_s_zp s];
    FloatingInstruction (ef_neg_zp ef) awq_f32_mul [awq_s_zp32 s; awq_neg_one s];
    ScalarInstruction (awq_s_scale_index s) (awq_idx_bin Add (awq_add_props s)) [awq_scale_base s; awq_s_group s];
    LoadInstruction (awq_s_scale16 s) (awq_scales s) [awq_s_scale_index s];
    FloatingInstruction (ef_scale ef) FloatExtend [awq_s_scale16 s];
    ScalarInstruction (awq_s_weight_index s) (awq_idx_bin Add (awq_add_props s)) [awq_weight_base s; awq_word_ind s];
    LoadInstruction (ef_packed ef) (awq_qweight s) [awq_s_weight_index s]
  ] in
  fma_region_of (header ++ render_awq_eight_fmas ef) YieldExit [nth 7 (ef_sum ef) 0].

Definition render_awq_serial_fold (s:awq_source_shape) : structured_instruction :=
  ForInstruction (awq_zero_const s) (awq_weight_width s) (awq_one_const s) (awq_word_ind s)
    [awq_fold_carry s] [awq_initial s] [awq_fold_result s] [fma_f32]
    (render_awq_serial_word_body s).

Definition render_awq_row_body (s:awq_source_shape) (fold:list structured_instruction) : structured_region :=
  fma_region_of
    (awq_row_setup s ++ fold ++
     [FloatingInstruction (awq_trunc_result s) awq_truncf [awq_fold_result s]] ++
     awq_row_post_after_trunc s ++
     [StoreInstruction (awq_store_view s) (awq_trunc_result s) (awq_store_indices s)])
    YieldExit [].

Definition render_awq_kernel (s:awq_source_shape) (extra fold:list structured_instruction) : structured_region :=
  fma_region_of
    (awq_prefix s ++ extra ++
     [render_void_loop (awq_outer s)
        (fma_region_of
           (awq_outer_setup s ++
            [render_void_loop (awq_row s) (render_awq_row_body s fold)])
           YieldExit [])])
    ReturnExit [].

Definition render_awq_source (s:awq_source_shape) : structured_region :=
  render_awq_kernel s [] [render_awq_serial_fold s].

(** ** Candidate 32-carry + tail + XOR-tree shape *)
Record awq_lane_fold := {
  lf_chunk_operand:nat;       (* %chunk in main loop, or %full_tiles in tail *)
  lf_carry_in:nat;
  lf_result:nat;
  lf_lane_k_const:nat;
  lf_lane_group_const:nat;
  lf_zero_shift_const:nat;
  lf_tile_k:nat;
  lf_lane_k:nat;
  lf_zero_index:nat;
  lf_zero_word:nat;
  lf_zp_shifted:nat;
  lf_zp:nat;
  lf_zp32:nat;
  lf_group_base:nat;
  lf_group:nat;
  lf_scale_index:nat;
  lf_scale16:nat;
  (* Inner 4-word loop *)
  lf_word_ind:nat;
  lf_word_k:nat;
  lf_packed_k:nat;
  lf_weight_index:nat;
  lf_eight:awq_eight_fmas
}.

Definition render_awq_lane_fold (s:awq_source_shape) (tile_k_const:nat) (lf:awq_lane_fold) : list structured_instruction :=
  let ef := lf_eight lf in
  let inner_body := fma_region_of ([
    ScalarInstruction (lf_word_k lf) (awq_idx_bin Mul (awq_mul_props s)) [lf_word_ind lf; awq_eight_const s];
    ScalarInstruction (ef_k ef) (awq_idx_bin Add (awq_add_props s)) [lf_lane_k lf; lf_word_k lf];
    ScalarInstruction (lf_packed_k lf) (awq_idx_bin DivU []) [ef_k ef; awq_eight_const s];
    ScalarInstruction (lf_weight_index lf) (awq_idx_bin Add (awq_add_props s)) [awq_weight_base s; lf_packed_k lf];
    LoadInstruction (ef_packed ef) (awq_qweight s) [lf_weight_index lf]
  ] ++ render_awq_eight_fmas ef) YieldExit [nth 7 (ef_sum ef) 0] in
  [
    ScalarInstruction (lf_tile_k lf) (awq_idx_bin Mul (awq_mul_props s)) [lf_chunk_operand lf; tile_k_const];
    ScalarInstruction (lf_lane_k lf) (awq_idx_bin Add (awq_add_props s)) [lf_tile_k lf; lf_lane_k_const lf];
    ScalarInstruction (lf_zero_index lf) (awq_idx_bin Add (awq_add_props s)) [awq_zero_base s; lf_chunk_operand lf];
    LoadInstruction (lf_zero_word lf) (awq_qzeros s) [lf_zero_index lf];
    ScalarInstruction (lf_zp_shifted lf) (awq_i32_bin ShiftRightU) [lf_zero_word lf; lf_zero_shift_const lf];
    ScalarInstruction (lf_zp lf) (awq_i32_bin And) [lf_zp_shifted lf; ef_mask ef];
    FloatingInstruction (lf_zp32 lf) awq_sitofp [lf_zp lf];
    FloatingInstruction (ef_neg_zp ef) awq_f32_mul [lf_zp32 lf; awq_neg_one s];
    ScalarInstruction (lf_group_base lf) (awq_idx_bin Mul (awq_mul_props s)) [lf_chunk_operand lf; awq_eight_const s];
    ScalarInstruction (lf_group lf) (awq_idx_bin Add (awq_add_props s)) [lf_group_base lf; lf_lane_group_const lf];
    ScalarInstruction (lf_scale_index lf) (awq_idx_bin Add (awq_add_props s)) [awq_scale_base s; lf_group lf];
    LoadInstruction (lf_scale16 lf) (awq_scales s) [lf_scale_index lf];
    FloatingInstruction (ef_scale ef) FloatExtend [lf_scale16 lf];
    ForInstruction (awq_zero_const s) (awq_four_const s) (awq_one_const s) (lf_word_ind lf)
      [ef_acc_in ef] [lf_carry_in lf] [lf_result lf] [fma_f32] inner_body
  ].

Record awq_candidate_shape := {
  ac_extra:list structured_instruction;
  ac_tile_k_const:nat;
  ac_full_tiles_const:nat;
  ac_chunk_ind:nat;
  ac_lanes:list awq_lane_fold;     (* length 32 *)
  ac_partials:list nat;            (* length 32 *)
  ac_tails:list awq_lane_fold;     (* length tail_lanes < 32 *)
  ac_tree:list structured_instruction
}.

Definition awq_final_lane_ids (c:awq_candidate_shape) : list nat :=
  map lf_result (ac_tails c) ++ skipn (length (ac_tails c)) (ac_partials c).

Definition render_awq_candidate_tile (s:awq_source_shape) (c:awq_candidate_shape) : structured_instruction :=
  ForInstruction (awq_zero_const s) (ac_full_tiles_const c) (awq_one_const s) (ac_chunk_ind c)
    (map lf_carry_in (ac_lanes c)) (repeat (awq_initial s) (length (ac_lanes c)))
    (ac_partials c) (repeat fma_f32 (length (ac_lanes c)))
    (fma_region_of (flat_map (render_awq_lane_fold s (ac_tile_k_const c)) (ac_lanes c))
       YieldExit (map lf_result (ac_lanes c))).

Definition render_awq_candidate (s:awq_source_shape) (c:awq_candidate_shape) : structured_region :=
  render_awq_kernel s (ac_extra c)
    (render_awq_candidate_tile s c ::
     flat_map (render_awq_lane_fold s (ac_tile_k_const c)) (ac_tails c) ++
     ac_tree c).

(** ** Decoders (checked by exact structural equality against rendered bodies) *)
Fixpoint awq_split_at {A} (n:nat) (xs:list A) : option (list A * list A) :=
  match n, xs with
  | O, _ => Some ([], xs)
  | S r, h :: t => match awq_split_at r t with Some (a, b) => Some (h :: a, b) | None => None end
  | S _, [] => None
  end.

Definition propose_eight_fmas (k_id packed_id scale_id neg_zp_id acc_in:nat) (insns:list structured_instruction)
  : option awq_eight_fmas :=
  match awq_split_at 16 insns with
  | Some (unpack_insns, rest1) =>
    match awq_split_at 8 rest1 with
    | Some (sitofp_insns, fma_insns) =>
      let fix parse_unpack (u:list structured_instruction) : option (list nat * list nat * list nat * nat) :=
        match u with
        | [] => Some ([], [], [], 0)
        | ScalarInstruction sh _ [_; shift_c] :: ScalarInstruction nib _ [_; mask_c] :: t =>
          match parse_unpack t with
          | Some (shs, nibs, shifts, _) => Some (sh :: shs, nib :: nibs, shift_c :: shifts, mask_c)
          | None => None end
        | _ => None end in
      match parse_unpack unpack_insns with
      | Some (shifted, nibble, shifts, mask_id) =>
        match sitofp_insns with
        | [FloatingInstruction q0 _ _; FloatingInstruction q4 _ _;
           FloatingInstruction q1 _ _; FloatingInstruction q5 _ _;
           FloatingInstruction q2 _ _; FloatingInstruction q6 _ _;
           FloatingInstruction q3 _ _; FloatingInstruction q7 _ _] =>
          let qs := [q0;q1;q2;q3;q4;q5;q6;q7] in
          match fma_insns with
          | FloatingInstruction d0 _ _ :: FloatingInstruction dq0 _ _ ::
            LoadInstruction x16_0 act_id _ :: FloatingInstruction x0 _ _ :: FloatingInstruction s0 _ _ ::
            rest_f =>
            let fix parse_rest (f:list structured_instruction)
              : option (list nat * list nat * list nat * list nat * list nat * list nat * list nat * list scalar_property) :=
              match f with
              | [] => Some ([], [], [], [], [], [], [], [])
              | FloatingInstruction dj _ _ :: FloatingInstruction dqj _ _ ::
                ScalarInstruction offj _ _ :: ScalarInstruction idxj op_add _ ::
                LoadInstruction x16j _ _ :: FloatingInstruction xj _ _ :: FloatingInstruction sj _ _ :: t =>
                match parse_rest t with
                | Some (ds, dqs, offs, idxs, x16s, xs, ss, _) =>
                  Some (dj :: ds, dqj :: dqs, offj :: offs, idxj :: idxs, x16j :: x16s, xj :: xs, sj :: ss, scalar_properties op_add)
                | None => None end
              | _ => None end in
            match parse_rest rest_f with
            | Some (ds, dqs, offs, idxs, x16s, xs, ss, add_props) =>
              Some {| ef_k:=k_id; ef_packed:=packed_id; ef_scale:=scale_id; ef_neg_zp:=neg_zp_id;
                      ef_acc_in:=acc_in; ef_activation:=act_id; ef_mask:=mask_id;
                      ef_shifts:=shifts; ef_shifted:=shifted; ef_nibble:=nibble; ef_q:=qs;
                      ef_diff:=d0::ds; ef_dequant:=dq0::dqs; ef_offsets:=offs; ef_indices:=idxs;
                      ef_x16:=x16_0::x16s; ef_x:=x0::xs; ef_sum:=s0::ss; ef_add_props:=add_props |}
            | None => None end
          | _ => None end
        | _ => None end
      | None => None end
    | None => None end
  | None => None end.

Definition propose_awq_source (body:structured_region) : option awq_source_shape :=
  match fma_region_spine body with
  | (root, ReturnExit, []) =>
    match fma_split_last root with
    | Some (prefix, outer_loop) =>
      match fma_void_loop outer_loop with
      | Some (outer, outer_body) =>
        match fma_region_spine outer_body with
        | (outer_insns, YieldExit, []) =>
          match fma_split_last outer_insns with
          | Some (outer_setup, row_loop) =>
            match fma_void_loop row_loop with
            | Some (row, row_body) =>
              match fma_region_spine row_body with
              | (row_insns, YieldExit, []) =>
                match fma_split_last row_insns with
                | Some (row_before, StoreInstruction store_view stored store_indices) =>
                  match fma_split_fold row_before with
                  | Some (row_setup, fold_loop, FloatingInstruction trunc_res _ _ :: post_after) =>
                    match fma_carried_loop fold_loop with
                    | Some (fold_hdr, fold_carry, fold_init, fold_res, word_body) =>
                      match fma_region_spine word_body with
                      | (word_insns, YieldExit, [_]) =>
                        match awq_split_at 17 word_insns with
                        | Some ([
                            ScalarInstruction k_id mul_op [_; eight_c];
                            ScalarInstruction grp _ [_; sixteen_c];
                            ScalarInstruction zc _ [_; _];
                            ScalarInstruction zi add_op [zbase; _];
                            LoadInstruction zw qz [_];
                            ScalarInstruction zl _ [_; _];
                            ScalarInstruction zsi _ [_; four_c];
                            ScalarInstruction zs _ [_];
                            ScalarInstruction zpsh _ [_; _];
                            ScalarInstruction zp _ [_; _];
                            FloatingInstruction zp32 _ [_];
                            FloatingInstruction neg_zp _ [_; neg_one];
                            ScalarInstruction si _ [sbase; _];
                            LoadInstruction s16 sc [_];
                            FloatingInstruction scale_id _ [_];
                            ScalarInstruction wi _ [wbase; _];
                            LoadInstruction packed_id qw [_]
                          ], ef_insns) =>
                          match propose_eight_fmas k_id packed_id scale_id neg_zp fold_carry ef_insns with
                          | Some ef =>
                            Some {|
                              awq_prefix:=prefix; awq_outer:=outer; awq_outer_setup:=outer_setup;
                              awq_row:=row; awq_row_setup:=row_setup;
                              awq_zero_const:=loop_lower fold_hdr; awq_one_const:=loop_step fold_hdr;
                              awq_four_const:=four_c; awq_eight_const:=eight_c; awq_sixteen_const:=sixteen_c;
                              awq_weight_width:=loop_upper fold_hdr; awq_initial:=fold_init; awq_neg_one:=neg_one;
                              awq_qweight:=qw; awq_qzeros:=qz; awq_scales:=sc;
                              awq_weight_base:=wbase; awq_zero_base:=zbase; awq_scale_base:=sbase;
                              awq_word_ind:=loop_induction fold_hdr; awq_fold_carry:=fold_carry; awq_fold_result:=fold_res;
                              awq_mul_props:=scalar_properties mul_op; awq_add_props:=scalar_properties add_op;
                              awq_s_group:=grp; awq_s_zero_chunk:=zc; awq_s_zero_index:=zi; awq_s_zero_word:=zw;
                              awq_s_zero_lane:=zl; awq_s_zero_shift_idx:=zsi; awq_s_zero_shift:=zs;
                              awq_s_zp_shifted:=zpsh; awq_s_zp:=zp; awq_s_zp32:=zp32;
                              awq_s_scale_index:=si; awq_s_scale16:=s16; awq_s_weight_index:=wi;
                              awq_s_eight:=ef;
                              awq_trunc_result:=trunc_res; awq_row_post_after_trunc:=post_after;
                              awq_store_view:=store_view; awq_store_indices:=store_indices
                            |}
                          | None => None end
                        | _ => None end
                      | _ => None end
                    | None => None end
                  | _ => None end
                | _ => None end
              | _ => None end
            | None => None end
          | None => None end
        | _ => None end
      | None => None end
    | None => None end
  | _ => None end.

Definition describe_awq_source (body:structured_region) : option awq_source_shape :=
  match propose_awq_source body with
  | Some s => if structured_region_equalb (render_awq_source s) body then Some s else None
  | None => None
  end.

Theorem describe_awq_source_sound : forall body s,
  describe_awq_source body = Some s -> body = render_awq_source s.
Proof.
  intros body s H;unfold describe_awq_source in H.
  destruct (propose_awq_source body) as [p|];[|discriminate].
  destruct (structured_region_equalb (render_awq_source p) body) eqn:E;[|discriminate].
  injection H as <-;apply structured_region_equalb_spec in E;symmetry;exact E.
Qed.

Definition propose_awq_lane_fold (insns:list structured_instruction) : option awq_lane_fold :=
  match insns with
  | [ ScalarInstruction tile_k _ [chunk_op; _];
      ScalarInstruction lane_k _ [_; lane_k_c];
      ScalarInstruction zi _ [_; _];
      LoadInstruction zw _ [_];
      ScalarInstruction zpsh _ [_; zshift_c];
      ScalarInstruction zp _ [_; _];
      FloatingInstruction zp32 _ [_];
      FloatingInstruction neg_zp _ [_; _];
      ScalarInstruction gb _ [_; _];
      ScalarInstruction grp _ [_; lg_c];
      ScalarInstruction si _ [_; _];
      LoadInstruction s16 _ [_];
      FloatingInstruction scale_id _ [_];
      ForInstruction _ _ _ word_ind [acc_in] [carry_in] [res] [_] inner_body ] =>
    match fma_region_spine inner_body with
    | (inner_insns, YieldExit, [_]) =>
      match awq_split_at 5 inner_insns with
      | Some ([ ScalarInstruction word_k _ [_; _];
                ScalarInstruction k_id _ [_; _];
                ScalarInstruction packed_k _ [_; _];
                ScalarInstruction wi _ [_; _];
                LoadInstruction packed_id _ [_] ], ef_insns) =>
        match propose_eight_fmas k_id packed_id scale_id neg_zp acc_in ef_insns with
        | Some ef =>
          Some {| lf_chunk_operand:=chunk_op; lf_carry_in:=carry_in; lf_result:=res;
                  lf_lane_k_const:=lane_k_c; lf_lane_group_const:=lg_c; lf_zero_shift_const:=zshift_c;
                  lf_tile_k:=tile_k; lf_lane_k:=lane_k; lf_zero_index:=zi; lf_zero_word:=zw;
                  lf_zp_shifted:=zpsh; lf_zp:=zp; lf_zp32:=zp32; lf_group_base:=gb; lf_group:=grp;
                  lf_scale_index:=si; lf_scale16:=s16; lf_word_ind:=word_ind; lf_word_k:=word_k;
                  lf_packed_k:=packed_k; lf_weight_index:=wi; lf_eight:=ef |}
        | None => None end
      | _ => None end
    | _ => None end
  | _ => None end.

Fixpoint propose_awq_lanes (fuel:nat) (insns:list structured_instruction) : option (list awq_lane_fold * list structured_instruction) :=
  match fuel with
  | O => Some ([], insns)
  | S r =>
    match awq_split_at 14 insns with
    | Some (chunk, rest) =>
      match propose_awq_lane_fold chunk with
      | Some lf =>
        match propose_awq_lanes r rest with
        | Some (lfs, rem) => Some (lf :: lfs, rem)
        | None => None end
      | None => Some ([], insns) end
    | None => Some ([], insns) end
  end.

Definition propose_awq_candidate (s:awq_source_shape) (body:structured_region) : option awq_candidate_shape :=
  let '(root, _, _) := fma_region_spine body in
  match awq_split_at (length (awq_prefix s)) root with
  | Some (_, rest) =>
    match fma_split_last rest with
    | Some (extra, outer) =>
      match fma_void_loop outer with
      | Some (_, outer_body) =>
        let '(outer_insns, _, _) := fma_region_spine outer_body in
        match fma_split_last outer_insns with
        | Some (_, row) =>
          match fma_void_loop row with
          | Some (_, row_body) =>
            let '(row_insns, _, _) := fma_region_spine row_body in
            match awq_split_at (length (awq_row_setup s)) row_insns with
            | Some (_, ForInstruction _ full_tiles _ chunk_ind _ _ partials _ tile_body :: after_tile) =>
              let '(tile_insns, _, _) := fma_region_spine tile_body in
              match tile_insns with
              | ScalarInstruction _ _ [_; tile_k_c] :: _ =>
                match propose_awq_lanes 32 tile_insns with
                | Some (lanes, []) =>
                  let tail_and_tree_len := length after_tile - length (awq_row_post_after_trunc s) - 2 in
                  match awq_split_at tail_and_tree_len after_tile with
                  | Some (tail_and_tree, _) =>
                    match propose_awq_lanes 31 tail_and_tree with
                    | Some (tails, tree) =>
                      Some {| ac_extra:=extra; ac_tile_k_const:=tile_k_c; ac_full_tiles_const:=full_tiles;
                              ac_chunk_ind:=chunk_ind; ac_lanes:=lanes; ac_partials:=partials;
                              ac_tails:=tails; ac_tree:=tree |}
                    | None => None end
                  | None => None end
                | _ => None end
              | _ => None end
            | _ => None end
          | None => None end
        | None => None end
      | None => None end
    | None => None end
  | None => None end.

Definition describe_awq_candidate (s:awq_source_shape) (body:structured_region) : option awq_candidate_shape :=
  match propose_awq_candidate s body with
  | Some c => if structured_region_equalb (render_awq_candidate s c) body then Some c else None
  | None => None
  end.

Theorem describe_awq_candidate_sound : forall s body c,
  describe_awq_candidate s body = Some c -> body = render_awq_candidate s c.
Proof.
  intros s body c H;unfold describe_awq_candidate in H.
  destruct (propose_awq_candidate s body) as [p|];[|discriminate].
  destruct (structured_region_equalb (render_awq_candidate s p) body) eqn:E;[|discriminate].
  injection H as <-;apply structured_region_equalb_spec in E;symmetry;exact E.
Qed.
