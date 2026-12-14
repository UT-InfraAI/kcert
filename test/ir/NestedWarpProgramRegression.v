(** * Regression tests for G1/G2/G3 nested warp programs (#1701, Review 049)

    Exercises:
    1. Nested [WpxF32] + [WpxPartial 2] (4-thread block, mask 15, delta 1)
       inside [scf.for] (2 iterations, verifying [ResumeLoop] fresh binding
       across iterations) + G3 dynamic SMEM arena ([kcert.dynamic_smem_bytes]).
    2. Review 049 Fix #3 refusal: a 36-thread block whose warp 1 has 4 lanes
       is refused by [wxs_exchange_warp] ([Unsupported "incomplete partial warp block"]).
    3. Review 049 Fix #4 refusals: wrong mask constant or shadowed constant ID
       is refused by [nwp_checkb].
    4. Review 049 Fix #5 (G3) refusals: overlapping, unaligned, or out-of-bounds
       dynamic SMEM views are refused by [check_dynamic_smem_arena]. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith NArith.NArith Bool.Bool Arith.PeanoNat.
From Kcert.Spec.ir Require Import Scalar FloatingValue FloatingMode FloatingCompute FloatingOps ExecutionOutcome RuntimeBinding StructuredIR
  NormalizedTypes NormalizedPrimitive NormalizedStructured NormalizedDeclarations WarpProgram
  DynamicSmem NestedWarpProgram.
From Kcert.Spec.target Require Import Launch Baseline Resources PtxShflSync.
From Kcert.Spec.profiles.a100_v0 Require Import Baseline.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory FiniteMemory Memref LaunchContext
  ThreadStep Interleaving Barrier Trace StaticScratch StaticAttributions NormalizedInvocation WarpExchange.
From Kcert.Emit Require Import NestedWarpProgramPrinter.
Import ListNotations.
Open Scope nat_scope.
Open Scope string_scope.

Definition nwt_env_hdr (name : string) : normalized_envelope_header :=
  {| envelope_operation := name; envelope_region_count := 1; envelope_block_count := 1;
     envelope_block_arguments := []; envelope_operands := []; envelope_results := [];
     envelope_extra_fields := [] |}.

Definition nwt_blk_hdr (args : list (nat * normalized_type)) : normalized_block_header :=
  {| normalized_block_count := 1; normalized_block_arguments := args;
     normalized_region_attributes := [] |}.

Definition nwt_prim (name : string) (ops res : list (nat * normalized_type))
    (attrs : list (string * normalized_attribute)) (regs : nat) : normalized_primitive :=
  {| primitive_name := name; primitive_operands := ops; primitive_results := res;
     primitive_attributes := attrs; primitive_region_count := regs; primitive_static_site := 0%N |}.

Definition nwt_i32_const (id : nat) (val : Z) : normalized_instruction :=
  NormalizedPrimitiveInstruction (nwt_prim "arith.constant" [] [(id, wp_i32)]
    [("value", IntegerLiteral val wp_i32)] 0).

Definition nwt_idx_const (id : nat) (val : Z) : normalized_instruction :=
  NormalizedPrimitiveInstruction (nwt_prim "arith.constant" [] [(id, NormalizedIndex)]
    [("value", IntegerLiteral val NormalizedIndex)] 0).

Definition nwt_global_f32 := NormalizedFloatingMemref Binary32 GlobalSpace [Some 4%Z] NormalizedIdentity.
Definition nwt_smem_f32 := NormalizedFloatingMemref Binary32 WorkgroupSpace [Some 4%Z] NormalizedIdentity.

(** A 4-thread partial-warp ([k = 2], mask = 15, delta = 1) kernel with an [f32]
    butterfly shuffle inside a 2-iteration [scf.for] loop and a 16-byte G3 dynamic SMEM view. *)
Definition nwt_ex_f32 : nwp_exchange :=
  {| nwpx_result := 22; nwpx_word := 21; nwpx_delta := 1;
     nwpx_kind := WpxF32; nwpx_scope := WpxPartial 2;
     nwpx_mask_id := 10; nwpx_delta_id := 11; nwpx_clamp_id := 12 |}.

Definition nwt_arena : dynamic_smem_arena :=
  single_dynamic_smem_arena 1 Store32 (Some Binary32) 4%Z.

Definition nwt_loop_body : normalized_body :=
  NormalizedDo (NormalizedPrimitiveInstruction (nwt_prim "memref.load" [(1, nwt_smem_f32); (2, NormalizedIndex)] [(21, nwp_f32)] [] 0))
  (NormalizedDo (NormalizedPrimitiveInstruction (nwp_placeholder nwt_ex_f32))
  (NormalizedDo (NormalizedPrimitiveInstruction (nwt_prim "memref.store" [(22, nwp_f32); (1, nwt_smem_f32); (2, NormalizedIndex)] [] [] 0))
  (NormalizedDo (NormalizedPrimitiveInstruction (nwt_prim "gpu.barrier" [] [] [] 0))
  (NormalizedEnd (nwt_prim "scf.yield" [] [] [] 0))))).

Definition nwt_body : normalized_body :=
  NormalizedDo (nwt_i32_const 10 15%Z)
  (NormalizedDo (nwt_i32_const 11 1%Z)
  (NormalizedDo (nwt_i32_const 12 31%Z)
  (NormalizedDo (nwt_idx_const 13 0%Z)
  (NormalizedDo (nwt_idx_const 14 2%Z)
  (NormalizedDo (nwt_idx_const 15 1%Z)
  (NormalizedDo (NormalizedPrimitiveInstruction (nwt_prim "gpu.thread_id" [] [(2, NormalizedIndex)] [("dimension", DimensionAttribute AxisX)] 0))
  (NormalizedDo (NormalizedPrimitiveInstruction (nwt_prim "memref.load" [(0, nwt_global_f32); (2, NormalizedIndex)] [(16, nwp_f32)] [] 0))
  (NormalizedDo (NormalizedPrimitiveInstruction (nwt_prim "memref.store" [(16, nwp_f32); (1, nwt_smem_f32); (2, NormalizedIndex)] [] [] 0))
  (NormalizedDo (NormalizedPrimitiveInstruction (nwt_prim "gpu.barrier" [] [] [] 0))
  (NormalizedDo (NormalizedForInstruction (nwt_prim "scf.for" [(13, NormalizedIndex); (14, NormalizedIndex); (15, NormalizedIndex)] [] [] 1)
                  (NormalizedRegion (nwt_blk_hdr [(20, NormalizedIndex)]) nwt_loop_body))
  (NormalizedDo (NormalizedPrimitiveInstruction (nwt_prim "memref.load" [(1, nwt_smem_f32); (2, NormalizedIndex)] [(23, nwp_f32)] [] 0))
  (NormalizedDo (NormalizedPrimitiveInstruction (nwt_prim "memref.store" [(23, nwp_f32); (0, nwt_global_f32); (2, NormalizedIndex)] [] [] 0))
  (NormalizedEnd (nwt_prim "gpu.return" [] [] [] 0)))))))))))))).

Definition nwt_func : normalized_function :=
  {| function_operation := "gpu.func"; function_symbol := "partial_f32_loop";
     function_parameters := [(0, nwt_global_f32)];
     function_returns := []; function_workgroup := []; function_private := [];
     function_attributes := [("gpu.kernel", UnitDeclaration);
                             ("known_block_size", I32DimensionsDeclaration [4; 1; 1]%Z);
                             ("known_grid_size", I32DimensionsDeclaration [1; 1; 1]%Z)];
     function_region_count := 1; function_extra_fields := []; function_operands := []; function_results := [];
     function_body := NormalizedRegion (nwt_blk_hdr [(0, nwt_global_f32)]) nwt_body |}.

Definition nwt_module (fn : normalized_function) : normalized_module :=
  {| module_header := nwt_env_hdr "builtin.module"; module_symbol := None;
     module_attributes := [("gpu.container_module", UnitDeclaration)];
     module_items := [GpuModuleItem {| gpu_module_header := nwt_env_hdr "gpu.module";
       gpu_module_symbol := "device"; gpu_module_attributes := [];
       gpu_module_functions := [fn] |}] |}.

Definition nwt_program : nested_warp_program :=
  {| nwp_shell := nwt_module nwt_func; nwp_exchanges := [nwt_ex_f32]; nwp_dynamic_smem := nwt_arena |}.

Example nwt_checks_and_prints :
  nwp_checkb nwt_program = true /\
  match nwp_print_module 64 None true [false] "" nwt_program with Some _ => true | None => false end = true.
Proof. split; vm_compute; reflexivity. Qed.

(** Review 049 Fix #4 negative test: wrong mask constant value (e.g. -1 instead of 15 for k = 2) is refused. *)
Definition nwt_bad_mask_body : normalized_body :=
  NormalizedDo (nwt_i32_const 10 (-1)%Z)
  (match nwt_body with NormalizedDo _ rest => rest | _ => nwt_body end).

Definition nwt_bad_mask_func : normalized_function :=
  {| function_operation := function_operation nwt_func; function_symbol := function_symbol nwt_func;
     function_parameters := function_parameters nwt_func; function_returns := [];
     function_workgroup := []; function_private := [];
     function_attributes := function_attributes nwt_func;
     function_region_count := 1; function_extra_fields := []; function_operands := []; function_results := [];
     function_body := NormalizedRegion (nwt_blk_hdr [(0, nwt_global_f32)]) nwt_bad_mask_body |}.

Example nwt_wrong_mask_refused :
  nwp_checkb {| nwp_shell := nwt_module nwt_bad_mask_func; nwp_exchanges := [nwt_ex_f32]; nwp_dynamic_smem := nwt_arena |} = false.
Proof. vm_compute; reflexivity. Qed.

(** Review 049 Fix #4 negative test: shadowed mask constant inside the loop is refused. *)
Definition nwt_shadow_loop_body : normalized_body :=
  NormalizedDo (nwt_i32_const 10 15%Z) nwt_loop_body.

Definition nwt_shadow_body : normalized_body :=
  NormalizedDo (nwt_i32_const 10 15%Z)
  (NormalizedDo (nwt_i32_const 11 1%Z)
  (NormalizedDo (nwt_i32_const 12 31%Z)
  (NormalizedDo (nwt_idx_const 13 0%Z)
  (NormalizedDo (nwt_idx_const 14 2%Z)
  (NormalizedDo (nwt_idx_const 15 1%Z)
  (NormalizedDo (NormalizedPrimitiveInstruction (nwt_prim "gpu.thread_id" [] [(2, NormalizedIndex)] [("dimension", DimensionAttribute AxisX)] 0))
  (NormalizedDo (NormalizedForInstruction (nwt_prim "scf.for" [(13, NormalizedIndex); (14, NormalizedIndex); (15, NormalizedIndex)] [] [] 1)
                  (NormalizedRegion (nwt_blk_hdr [(20, NormalizedIndex)]) nwt_shadow_loop_body))
  (NormalizedEnd (nwt_prim "gpu.return" [] [] [] 0))))))))).

Definition nwt_shadow_func : normalized_function :=
  {| function_operation := function_operation nwt_func; function_symbol := function_symbol nwt_func;
     function_parameters := function_parameters nwt_func; function_returns := [];
     function_workgroup := []; function_private := [];
     function_attributes := function_attributes nwt_func;
     function_region_count := 1; function_extra_fields := []; function_operands := []; function_results := [];
     function_body := NormalizedRegion (nwt_blk_hdr [(0, nwt_global_f32)]) nwt_shadow_body |}.

Example nwt_shadowed_const_refused :
  nwp_checkb {| nwp_shell := nwt_module nwt_shadow_func; nwp_exchanges := [nwt_ex_f32]; nwp_dynamic_smem := nwt_arena |} = false.
Proof. vm_compute; reflexivity. Qed.

(** Review 049 Fix #5 (G3) negative tests: overlapping, unaligned, and out-of-bounds views are refused. *)
Definition nwt_v0 := {| dsv_identity := 1; dsv_byte_offset := 0%Z; dsv_element := Store32; dsv_format := Some Binary32; dsv_extent := 4%Z |}.
Definition nwt_v1_ok := {| dsv_identity := 2; dsv_byte_offset := 16%Z; dsv_element := Store32; dsv_format := Some Binary32; dsv_extent := 4%Z |}.
Definition nwt_v1_overlap := {| dsv_identity := 2; dsv_byte_offset := 12%Z; dsv_element := Store32; dsv_format := Some Binary32; dsv_extent := 4%Z |}.
Definition nwt_v1_unaligned := {| dsv_identity := 2; dsv_byte_offset := 18%Z; dsv_element := Store32; dsv_format := Some Binary32; dsv_extent := 4%Z |}.

Example nwt_g3_disjoint_and_refusals :
  (check_dynamic_smem_arena {| dsa_bytes := 32%Z; dsa_views := [nwt_v0; nwt_v1_ok] |},
   check_dynamic_smem_arena {| dsa_bytes := 32%Z; dsa_views := [nwt_v0; nwt_v1_overlap] |},
   check_dynamic_smem_arena {| dsa_bytes := 64%Z; dsa_views := [nwt_v0; nwt_v1_unaligned] |},
   check_dynamic_smem_arena {| dsa_bytes := 28%Z; dsa_views := [nwt_v0; nwt_v1_ok] |}) =
  (true, false, false, false).
Proof. vm_compute; reflexivity. Qed.

(** Review 049 Fix #3 negative test: 36-thread block where warp 1 has 4 lanes is refused in partial mode [k = 2]. *)
Definition nwt_device : shfl_device := fun call lane => Some (shc_words call (Nat.lxor lane (shc_delta call))).
Definition nwt_shape36 : launch_shape :=
  {| launch_grid := {| dim_x := 1; dim_y := 1; dim_z := 1 |};
     launch_block := {| dim_x := 36; dim_y := 1; dim_z := 1 |} |}.
Definition nwt_f32_env : runtime_environment :=
  fun id => if Nat.eqb id 21 then Some (FloatingBinding (FloatBits Binary32 1065353216%Z)) else None.
Definition nwt_at_ex_region : structured_region :=
  RegionDo (FloatingInstruction 22 (FloatBinary Binary32 NearestEven ComputeAdd) [21; 21]) (RegionEnd ReturnExit []).
Definition nwt_thread36 (tid : nat) : barrier_thread :=
  {| collective_thread :=
       {| thread_context :=
            {| context_launch := nwt_shape36;
               context_block_coordinates := {| dim_x := 0; dim_y := 0; dim_z := 0 |};
               context_thread_coordinates := {| dim_x := Z.of_nat tid; dim_y := 0; dim_z := 0 |} |};
          thread_state := ThreadRunning ReturnExit [] nwt_at_ex_region nwt_f32_env FinishThread |};
     collective_generation := 0%N; collective_wait := None |}.
Definition nwt_state36 : barrier_state :=
  {| collective_settings := baseline_settings (a100_floating_default_target "formal-test") nwt_shape36;
     collective_capabilities := baseline_barriers (selected_contract (a100_floating_default_target "formal-test"));
     collective_threads := map nwt_thread36 (seq 0 36);
     collective_memory := fun _ => None;
     collective_publications := [] |}.

Example nwt_partial_36_thread_block_refused :
  wxs_exchange_warp nwt_device [wx_of_nwp nwt_ex_f32] 32 nwt_state36 =
  Unsupported "incomplete partial warp block".
Proof. vm_compute; reflexivity. Qed.
