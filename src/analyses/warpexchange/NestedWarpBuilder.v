(** * Monadic builder for checked [nested_warp_program] IR (#1701 Wave 5)

    Constructs typed [normalized_module] + [list nwp_exchange] + [dynamic_smem_arena]
    with strictly increasing fresh SSA IDs, canonical top-level shuffle constants
    ([mask], [clamp=31], and per-delta [arith.constant : i32]), and zero raw
    synchronization strings outside [NestedWarpProgramPrinter.v]. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith NArith.NArith Bool.Bool Arith.PeanoNat.
From Kcert.Spec.ir Require Import Scalar ScalarOps FloatingValue FloatingConversions FloatingMode FloatingUnary
  FloatingSoftware FloatingHardware NormalizedTypes NormalizedPrimitive NormalizedFloating
  NormalizedVector NormalizedStructured NormalizedDeclarations WarpProgram DynamicSmem NestedWarpProgram.
From Kcert.Spec.target Require Import Vector PtxShflSync.
From Kcert.Spec.machine Require Import Memref LaunchContext TypedStorage VectorTransport.
Import ListNotations.
Open Scope nat_scope.
Open Scope string_scope.

Record nwb_state := {
  nwb_next : nat;
  nwb_rev_items : list (normalized_body -> normalized_body);
  nwb_rev_exchanges : list nwp_exchange;
}.

Definition nwb_init (first_id : nat) : nwb_state :=
  {| nwb_next := first_id; nwb_rev_items := []; nwb_rev_exchanges := [] |}.

Definition NWB (A : Type) := nwb_state -> A * nwb_state.

Definition nwb_ret {A : Type} (x : A) : NWB A := fun st => (x, st).
Definition nwb_bind {A B : Type} (m : NWB A) (f : A -> NWB B) : NWB B :=
  fun st => let '(a, st1) := m st in f a st1.

Notation "x <- m ;; k" := (nwb_bind m (fun x => k)) (at level 61, m at next level, right associativity).
Notation "m ;;; k" := (nwb_bind m (fun _ => k)) (at level 61, right associativity).

Fixpoint nwb_mapM {A B : Type} (f : A -> NWB B) (xs : list A) : NWB (list B) :=
  match xs with
  | [] => nwb_ret []
  | x :: rest => y <- f x ;; ys <- nwb_mapM f rest ;; nwb_ret (y :: ys)
  end.

Fixpoint nwb_forM_ {A : Type} (xs : list A) (f : A -> NWB unit) : NWB unit :=
  match xs with
  | [] => nwb_ret tt
  | x :: rest => f x ;;; nwb_forM_ rest f
  end.

Fixpoint nwb_foldM {A B : Type} (f : B -> A -> NWB B) (acc : B) (xs : list A) : NWB B :=
  match xs with
  | [] => nwb_ret acc
  | x :: rest => acc' <- f acc x ;; nwb_foldM f acc' rest
  end.

Definition nwb_fresh : NWB nat :=
  fun st => (nwb_next st, {| nwb_next := S (nwb_next st);
                             nwb_rev_items := nwb_rev_items st;
                             nwb_rev_exchanges := nwb_rev_exchanges st |}).

Definition nwb_fresh_n (k : nat) : NWB nat :=
  fun st => (nwb_next st, {| nwb_next := nwb_next st + k;
                             nwb_rev_items := nwb_rev_items st;
                             nwb_rev_exchanges := nwb_rev_exchanges st |}).

Definition nwb_emit (step : normalized_body -> normalized_body) : NWB unit :=
  fun st => (tt, {| nwb_next := nwb_next st;
                    nwb_rev_items := step :: nwb_rev_items st;
                    nwb_rev_exchanges := nwb_rev_exchanges st |}).

Definition nwb_record_exchange (ex : nwp_exchange) : NWB unit :=
  fun st => (tt, {| nwb_next := nwb_next st;
                    nwb_rev_items := nwb_rev_items st;
                    nwb_rev_exchanges := ex :: nwb_rev_exchanges st |}).

Definition nwb_prim (name : string) (ops res : list (nat * normalized_type))
    (attrs : list (string * normalized_attribute)) (regs : nat) : normalized_primitive :=
  {| primitive_name := name; primitive_operands := ops; primitive_results := res;
     primitive_attributes := attrs; primitive_region_count := regs; primitive_static_site := 0%N |}.

Definition nwb_emit_instr (instr : normalized_instruction) : NWB unit :=
  nwb_emit (NormalizedDo instr).

Definition nwb_emit_prim (p : normalized_primitive) : NWB unit :=
  nwb_emit_instr (NormalizedPrimitiveInstruction p).

Definition nwb_finalize (steps : list (normalized_body -> normalized_body)) (end_op : normalized_primitive)
    : normalized_body :=
  fold_left (fun acc step => step acc) steps (NormalizedEnd end_op).

Definition nwb_subregion {A : Type} (m : NWB A) (end_fn : A -> normalized_primitive)
    (block_args : list (nat * normalized_type)) : NWB (A * normalized_region) :=
  fun st =>
    let st0 := {| nwb_next := nwb_next st; nwb_rev_items := []; nwb_rev_exchanges := nwb_rev_exchanges st |} in
    let '(a, st1) := m st0 in
    let body := nwb_finalize (nwb_rev_items st1) (end_fn a) in
    let hdr := {| normalized_block_count := 1; normalized_block_arguments := block_args;
                  normalized_region_attributes := [] |} in
    ((a, NormalizedRegion hdr body),
     {| nwb_next := nwb_next st1; nwb_rev_items := nwb_rev_items st;
        nwb_rev_exchanges := nwb_rev_exchanges st1 |}).

(** ** Common types *)
Definition nwb_idx : normalized_type := NormalizedIndex.
Definition nwb_i1 : normalized_type := NormalizedInteger 1 Signless.
Definition nwb_i32 : normalized_type := NormalizedInteger 32 Signless.
Definition nwb_i64 : normalized_type := NormalizedInteger 64 Signless.
Definition nwb_f32 : normalized_type := NormalizedFloating Binary32.
Definition nwb_bf16 : normalized_type := NormalizedFloating BFloat16.
Definition nwb_mem_f32 (words : Z) : normalized_type :=
  NormalizedFloatingMemref Binary32 GlobalSpace [Some words] NormalizedIdentity.
Definition nwb_mem_bf16 (words : Z) : normalized_type :=
  NormalizedFloatingMemref BFloat16 GlobalSpace [Some words] NormalizedIdentity.
Definition nwb_smem_f32 (words : Z) : normalized_type :=
  NormalizedFloatingMemref Binary32 WorkgroupSpace [Some words] NormalizedIdentity.

(** ** Primitive emitters *)
Definition nwb_op1 (name : string) (ty : normalized_type) (ops : list (nat * normalized_type))
    (attrs : list (string * normalized_attribute)) : NWB nat :=
  r <- nwb_fresh ;;
  nwb_emit_prim (nwb_prim name ops [(r, ty)] attrs 0) ;;;
  nwb_ret r.

Definition nwb_const_idx (v : Z) : NWB nat :=
  nwb_op1 "arith.constant" nwb_idx [] [("value", IntegerLiteral v nwb_idx)].

Definition nwb_const_i32 (v : Z) : NWB nat :=
  nwb_op1 "arith.constant" nwb_i32 [] [("value", IntegerLiteral v nwb_i32)].

Definition nwb_const_f32 (bits : Z) : NWB nat :=
  nwb_op1 "arith.constant" nwb_f32 [] [("value", FloatingAttribute (FloatingLiteral bits nwb_f32))].

Definition nwb_block_id : NWB nat :=
  nwb_op1 "gpu.block_id" nwb_idx [] [("dimension", DimensionAttribute AxisX)].

Definition nwb_thread_id : NWB nat :=
  nwb_op1 "gpu.thread_id" nwb_idx [] [("dimension", DimensionAttribute AxisX)].

Definition nwb_idx_bin (name : string) (a b : nat) : NWB nat :=
  nwb_op1 name nwb_idx [(a, nwb_idx); (b, nwb_idx)] [].

Definition nwb_i32_bin (name : string) (a b : nat) : NWB nat :=
  nwb_op1 name nwb_i32 [(a, nwb_i32); (b, nwb_i32)] [].

Definition nwb_f32_bin (name : string) (a b : nat) : NWB nat :=
  nwb_op1 name nwb_f32 [(a, nwb_f32); (b, nwb_f32)] [].

Definition nwb_fma_f32 (a b c : nat) : NWB nat :=
  nwb_op1 "math.fma" nwb_f32 [(a, nwb_f32); (b, nwb_f32); (c, nwb_f32)] [].

Definition nwb_sqrt_f32 (x : nat) : NWB nat :=
  nwb_op1 "math.sqrt" nwb_f32 [(x, nwb_f32)] [].

Definition nwb_sw_unary (op_name : string) (alg : floating_software_algorithm) (x : nat) : NWB nat :=
  nwb_op1 op_name nwb_f32 [(x, nwb_f32)]
    [("kcert.arithmetic", FloatingAttribute (FloatingSoftwareProfile (floating_software_profile alg)))].

Definition nwb_sw_diva (a b : nat) : NWB nat :=
  nwb_op1 "arith.divf" nwb_f32 [(a, nwb_f32); (b, nwb_f32)]
    [("kcert.arithmetic", FloatingAttribute (FloatingSoftwareProfile (floating_software_binary_profile SoftwareFP32DivApproxV1)))].

Definition nwb_hw_exp (x : nat) : NWB nat :=
  nwb_op1 "math.exp" nwb_f32 [(x, nwb_f32)]
    [("kcert.arithmetic", FloatingAttribute (FloatingSoftwareProfile (floating_hardware_profile HardwareFP32ExpV1)))].

Definition nwb_hw_div (a b : nat) : NWB nat :=
  nwb_op1 "arith.divf" nwb_f32 [(a, nwb_f32); (b, nwb_f32)]
    [("kcert.arithmetic", FloatingAttribute (FloatingSoftwareProfile (floating_hardware_binary_profile HardwareFP32DivV1)))].

Definition nwb_cmpi (pred : integer_predicate) (ty : normalized_type) (a b : nat) : NWB nat :=
  nwb_op1 "arith.cmpi" nwb_i1 [(a, ty); (b, ty)] [("predicate", ComparisonPredicate pred)].

Definition nwb_cmpf (pred : floating_predicate) (a b : nat) : NWB nat :=
  nwb_op1 "arith.cmpf" nwb_i1 [(a, nwb_f32); (b, nwb_f32)]
    [("predicate", FloatingAttribute (FloatingPredicate pred))].

Definition nwb_select (ty : normalized_type) (cond a b : nat) : NWB nat :=
  nwb_op1 "arith.select" ty [(cond, nwb_i1); (a, ty); (b, ty)] [].

Definition nwb_cast (name : string) (src_ty dst_ty : normalized_type) (a : nat) : NWB nat :=
  nwb_op1 name dst_ty [(a, src_ty)] [].

Definition nwb_load (view : nat) (view_ty elem_ty : normalized_type) (idx : nat) : NWB nat :=
  nwb_op1 "memref.load" elem_ty [(view, view_ty); (idx, nwb_idx)] [].

Definition nwb_store (val : nat) (elem_ty : normalized_type) (view : nat) (view_ty : normalized_type) (idx : nat) : NWB unit :=
  nwb_emit_prim (nwb_prim "memref.store" [(val, elem_ty); (view, view_ty); (idx, nwb_idx)] [] [] 0).

Definition nwb_barrier : NWB unit :=
  nwb_emit_prim (nwb_prim "gpu.barrier" [] [] [] 0).

(** Four-lane global [f32] vector load/store through [NormalizedVectorDo]. *)
Definition nwb_vec_load4 (view : nat) (view_ty : normalized_type) (idx : nat) : NWB (nat * nat * nat * nat) :=
  base <- nwb_fresh_n 6 ;;
  l0 <- nwb_fresh ;; l1 <- nwb_fresh ;; l2 <- nwb_fresh ;; l3 <- nwb_fresh ;;
  let transport := {| normalized_vector_mode := NormalizedVectorLoad;
                      normalized_vector_kind := FloatingStorage Binary32;
                      normalized_vector_view := view;
                      normalized_vector_view_type := view_ty;
                      normalized_vector_index := idx;
                      normalized_vector_lanes := {| lane_zero := l0; lane_one := l1; lane_two := l2; lane_three := l3 |};
                      normalized_vector_fresh_base := base |} in
  nwb_emit (NormalizedVectorDo transport) ;;;
  nwb_ret (l0, l1, l2, l3).

Definition nwb_vec_store4 (view : nat) (view_ty : normalized_type) (idx l0 l1 l2 l3 : nat) : NWB unit :=
  base <- nwb_fresh_n 6 ;;
  let transport := {| normalized_vector_mode := NormalizedVectorStore;
                      normalized_vector_kind := FloatingStorage Binary32;
                      normalized_vector_view := view;
                      normalized_vector_view_type := view_ty;
                      normalized_vector_index := idx;
                      normalized_vector_lanes := {| lane_zero := l0; lane_one := l1; lane_two := l2; lane_three := l3 |};
                      normalized_vector_fresh_base := base |} in
  nwb_emit (NormalizedVectorDo transport).

(** ** Structured control flow *)
Definition nwb_if_void (cond : nat) (yes_m : NWB unit) (no_m : NWB unit) : NWB unit :=
  p1 <- nwb_subregion yes_m (fun _ => nwb_prim "scf.yield" [] [] [] 0) [] ;;
  p2 <- nwb_subregion no_m (fun _ => nwb_prim "scf.yield" [] [] [] 0) [] ;;
  nwb_emit_instr (NormalizedIfInstruction (nwb_prim "scf.if" [(cond, nwb_i1)] [] [] 2) (snd p1) (snd p2)).

Definition nwb_if_val (cond : nat) (ty : normalized_type) (yes_m no_m : NWB nat) : NWB nat :=
  r <- nwb_fresh ;;
  p1 <- nwb_subregion yes_m (fun v => nwb_prim "scf.yield" [(v, ty)] [] [] 0) [] ;;
  p2 <- nwb_subregion no_m (fun v => nwb_prim "scf.yield" [(v, ty)] [] [] 0) [] ;;
  nwb_emit_instr (NormalizedIfInstruction (nwb_prim "scf.if" [(cond, nwb_i1)] [(r, ty)] [] 2) (snd p1) (snd p2)) ;;;
  nwb_ret r.

Definition nwb_if_val2 (cond : nat) (ty0 ty1 : normalized_type) (yes_m no_m : NWB (nat * nat)) : NWB (nat * nat) :=
  r0 <- nwb_fresh ;; r1 <- nwb_fresh ;;
  p1 <- nwb_subregion yes_m (fun p => nwb_prim "scf.yield" [(fst p, ty0); (snd p, ty1)] [] [] 0) [] ;;
  p2 <- nwb_subregion no_m (fun p => nwb_prim "scf.yield" [(fst p, ty0); (snd p, ty1)] [] [] 0) [] ;;
  nwb_emit_instr (NormalizedIfInstruction (nwb_prim "scf.if" [(cond, nwb_i1)] [(r0, ty0); (r1, ty1)] [] 2) (snd p1) (snd p2)) ;;;
  nwb_ret (r0, r1).

Definition nwb_for_void (lo hi step : nat) (body_fn : nat -> NWB unit) : NWB unit :=
  iv <- nwb_fresh ;;
  p <- nwb_subregion (body_fn iv) (fun _ => nwb_prim "scf.yield" [] [] [] 0) [(iv, nwb_idx)] ;;
  nwb_emit_instr (NormalizedForInstruction
    (nwb_prim "scf.for" [(lo, nwb_idx); (hi, nwb_idx); (step, nwb_idx)] [] [] 1) (snd p)).

Definition nwb_for_1 (lo hi step init : nat) (ty : normalized_type) (body_fn : nat -> nat -> NWB nat) : NWB nat :=
  iv <- nwb_fresh ;; carry <- nwb_fresh ;; res <- nwb_fresh ;;
  p <- nwb_subregion (body_fn iv carry) (fun v => nwb_prim "scf.yield" [(v, ty)] [] [] 0)
    [(iv, nwb_idx); (carry, ty)] ;;
  nwb_emit_instr (NormalizedForInstruction
    (nwb_prim "scf.for" [(lo, nwb_idx); (hi, nwb_idx); (step, nwb_idx); (init, ty)] [(res, ty)] [] 1) (snd p)) ;;;
  nwb_ret res.

Definition nwb_for_2 (lo hi step init0 init1 : nat) (ty0 ty1 : normalized_type)
    (body_fn : nat -> nat -> nat -> NWB (nat * nat)) : NWB (nat * nat) :=
  iv <- nwb_fresh ;; c0 <- nwb_fresh ;; c1 <- nwb_fresh ;; r0 <- nwb_fresh ;; r1 <- nwb_fresh ;;
  p <- nwb_subregion (body_fn iv c0 c1)
    (fun q => nwb_prim "scf.yield" [(fst q, ty0); (snd q, ty1)] [] [] 0)
    [(iv, nwb_idx); (c0, ty0); (c1, ty1)] ;;
  nwb_emit_instr (NormalizedForInstruction
    (nwb_prim "scf.for" [(lo, nwb_idx); (hi, nwb_idx); (step, nwb_idx); (init0, ty0); (init1, ty1)]
      [(r0, ty0); (r1, ty1)] [] 1) (snd p)) ;;;
  nwb_ret (r0, r1).

(** ** Checked top-level shuffle constants & butterfly emitters *)
Record nwb_shfl_consts := {
  nsc_scope : wpx_scope;
  nsc_mask_id : nat;
  nsc_clamp_id : nat;
  nsc_deltas : list (nat * nat); (* (delta, const_id) *)
}.

Definition nwb_init_shfl_consts (scope : wpx_scope) (deltas : list nat) : NWB nwb_shfl_consts :=
  let mask_val := match scope with WpxFull => (-1)%Z | WpxPartial k => shfl_partial_mask k end in
  mask_id <- nwb_const_i32 mask_val ;;
  clamp_id <- nwb_const_i32 31%Z ;;
  delta_pairs <- nwb_mapM (fun d => cid <- nwb_const_i32 (Z.of_nat d) ;; nwb_ret (d, cid)) deltas ;;
  nwb_ret {| nsc_scope := scope; nsc_mask_id := mask_id; nsc_clamp_id := clamp_id; nsc_deltas := delta_pairs |}.

Definition nwb_lookup_delta (sc : nwb_shfl_consts) (d : nat) : nat :=
  match find (fun p => Nat.eqb (fst p) d) (nsc_deltas sc) with
  | Some (_, cid) => cid
  | None => 0
  end.

Definition nwb_shfl_bfly (sc : nwb_shfl_consts) (kind : wpx_kind) (word : nat) (delta : nat) : NWB nat :=
  r <- nwb_fresh ;;
  let ex := {| nwpx_result := r; nwpx_word := word; nwpx_delta := delta;
               nwpx_kind := kind; nwpx_scope := nsc_scope sc;
               nwpx_mask_id := nsc_mask_id sc;
               nwpx_delta_id := nwb_lookup_delta sc delta;
               nwpx_clamp_id := nsc_clamp_id sc |} in
  nwb_emit_prim (nwp_placeholder ex) ;;;
  nwb_record_exchange ex ;;;
  nwb_ret r.

(** ** Build a complete [nested_warp_program] *)
Definition nwb_env_hdr (name : string) : normalized_envelope_header :=
  {| envelope_operation := name; envelope_region_count := 1; envelope_block_count := 1;
     envelope_block_arguments := []; envelope_operands := []; envelope_results := [];
     envelope_extra_fields := [] |}.

Definition nwb_empty_arena : dynamic_smem_arena :=
  {| dsa_bytes := 0%Z; dsa_views := [] |}.

Definition nwb_build_program (symbol : string) (params : list (nat * normalized_type))
    (grid block : Z) (arena : dynamic_smem_arena) (first_id : nat) (body_m : NWB unit)
    : nested_warp_program :=
  let '(_, st) := body_m (nwb_init first_id) in
  let body := nwb_finalize (nwb_rev_items st) (nwb_prim "gpu.return" [] [] [] 0) in
  let fn := {| function_operation := "gpu.func";
               function_symbol := symbol;
               function_parameters := params;
               function_returns := [];
               function_workgroup := [];
               function_private := [];
               function_attributes := [("gpu.kernel", UnitDeclaration);
                                       ("known_block_size", I32DimensionsDeclaration [block; 1%Z; 1%Z]);
                                       ("known_grid_size", I32DimensionsDeclaration [grid; 1%Z; 1%Z])];
               function_region_count := 1;
               function_extra_fields := [];
               function_operands := [];
               function_results := [];
               function_body := NormalizedRegion
                 {| normalized_block_count := 1;
                    normalized_block_arguments := params;
                    normalized_region_attributes := [] |} body |} in
  let modu := {| module_header := nwb_env_hdr "builtin.module";
                 module_symbol := None;
                 module_attributes := [("gpu.container_module", UnitDeclaration)];
                 module_items := [GpuModuleItem
                   {| gpu_module_header := nwb_env_hdr "gpu.module";
                      gpu_module_symbol := "device";
                      gpu_module_attributes := [];
                      gpu_module_functions := [fn] |}] |} in
  {| nwp_shell := modu;
     nwp_exchanges := rev (nwb_rev_exchanges st);
     nwp_dynamic_smem := arena |}.
