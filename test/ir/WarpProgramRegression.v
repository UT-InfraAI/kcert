(** The subgroup warp program of a small load-sum kernel, launched on the
    general machine with the exchange action (#1701). 128 threads, 2 columns,
    3 words per output, initial value -1, scales 1. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR NormalizedTypes NormalizedPrimitive
 NormalizedStructured NormalizedDeclarations NormalizedTernaryDot NormalizedMacro FloatingBits WarpProgram.
From Kcert.Spec.target Require Import Launch Baseline Resources PtxShflSync.
From Kcert.Spec.profiles.a100_v0 Require Import Baseline.
From Kcert.Spec.machine Require Import ByteMemory FiniteMemory Memref LaunchContext ThreadStep Interleaving Barrier Trace
 NormalizedInvocation WarpExchange.
From Kcert.Spec.machine Require Import ByteEncoding.
From Kcert.Analyses.integer Require Import NormalizedI32Subgroup.
From Kcert.Emit Require Import WarpProgramPrinter.
From Kcert.Forms.warp_exchange Require Import SubgroupProgram SubgroupBody.
From Kcert.Test.ir Require Import I32SubgroupNativeRegression.
Import ListNotations.
Open Scope string_scope.

Definition wt_function := sg_test_function true 128%Z.
Definition wt_envelope name : normalized_envelope_header := {|envelope_operation:=name;envelope_region_count:=1;
  envelope_block_count:=1;envelope_block_arguments:=[];envelope_operands:=[];envelope_results:=[];envelope_extra_fields:=[]|}.
Definition wt_source function : normalized_module := {|module_header:=wt_envelope "builtin.module";module_symbol:=None;
  module_attributes:=[("gpu.container_module",UnitDeclaration)];module_items:=[GpuModuleItem {|gpu_module_header:=wt_envelope "gpu.module";
    gpu_module_symbol:="device";gpu_module_attributes:=[];gpu_module_functions:=[function]|}]|}.
Definition wt_program := option_map (wsg_program (wt_source wt_function) wt_function) (subgroup_check_function true wt_function).
Definition wt_text := match wt_program with
  | Some program=>wp_print_module 64 None true [false;false;false;true;false] "" program | None=>None end.
Example wt_prints : match wt_text with Some _=>true | None=>false end=true.
Proof. vm_compute;reflexivity. Qed.

(** ** One launch *)
Definition wt_device : shfl_device := fun call lane=>Some (shc_words call (Nat.lxor lane (shc_delta call))).
Example wt_device_meets_the_premise : ptx_shfl_sync_bfly wt_device.
Proof. intros delta words lane _ _;reflexivity. Qed.
Definition wt_shape : launch_shape := {|launch_grid:={|dim_x:=1;dim_y:=1;dim_z:=1|};launch_block:={|dim_x:=128;dim_y:=1;dim_z:=1|}|}.
Definition wt_contexts := map (fun tid=>{|context_launch:=wt_shape;context_block_coordinates:={|dim_x:=0;dim_y:=0;dim_z:=0|};
  context_thread_coordinates:={|dim_x:=Z.of_nat tid;dim_y:=0;dim_z:=0|}|}) (seq 0 128).
Definition wt_cells words address := option_map (fun word=>(word/2^(8*(address mod 4))) mod 256)%Z
  (nth_error words (Z.to_nat (address/4))).
Definition wt_entry identity size cells : allocation_entry := let base:=(4096*(1+Z.of_nat identity))%Z in
  {|entry_identity:=identity;entry_allocation:={|allocation_domain:=GlobalDomain;allocation_base:=base;allocation_size:=size;
    allocation_live:=true;allocation_readable:=true;allocation_writable:=true;allocation_cells:=cells|};entry_virtual_base:=base|}.
Definition wt_one := 1065353216%Z.
Definition wt_entries := [wt_entry 0 48 (fun _=>Some 0%Z);wt_entry 1 48 (wt_cells [1;2;3;4;5;6;7;8;9;10;11;12]%Z);
  wt_entry 2 8 (wt_cells [wt_one;wt_one]);wt_entry 3 16 (wt_cells [0;0;0;0]%Z)].
Definition wt_view identity element extent : memref_descriptor :=
  {|view_allocation:=identity;view_element:=element;view_space:=GlobalSpace;view_offset:=0;view_extents:=[extent];view_strides:=[1%Z]|}.
Definition wt_values groups := [MemrefBinding (wt_view 0 Store8 48);MemrefBinding (wt_view 1 Store32 12);
  FloatingMemrefBinding Binary32 (wt_view 2 Store32 2);FloatingMemrefBinding Binary32 (wt_view 3 Store32 4);
  ScalarBinding (Bits Index groups)].
Definition wt_input groups := {|input_shape:=wt_shape;input_contexts:=wt_contexts;input_values:=wt_values groups;
  input_caller:=wt_entries;input_instances:=[]|}.
Definition wt_receipt : resource_receipt :=
  {|receipt_selection:=a100_floating_selection "formal-test";receipt_function:="sum";receipt_binary_digest:="formal-fixture";
    receipt_usage:={|binary_registers_thread:=8;binary_allocated_registers_block:=1024;binary_static_workgroup_bytes:=0;
      binary_local_bytes_thread:=0;binary_stack_bytes_thread:=0;binary_maximum_block_threads:=1024|}|}.
Definition wt_prepare groups := match wt_program with
  | Some program=>match wp_typing_module program with
    | Some typed=>bind_execution (prepare_normalized_invocation (a100_floating_default_target "formal-test") typed
        {|selector_module:="device";selector_function:="sum"|} (wt_input groups) 0 "formal-fixture" wt_receipt)
        (fun invocation=>Returned (wp_exchanges program,prepared_initial invocation))
    | None=>Unsupported "typing module" end
  | None=>Unsupported "plan" end.

(** Every thread in turn runs until it is blocked; then every warp exchanges. *)
Fixpoint wt_advance fuel exchanges index state := match fuel with O=>state | S fuel=>
  match wx_action wt_device exchanges (GeneralAction (AdvanceThread index)) state with
  | Returned (next,_)=>wt_advance fuel exchanges index next | _=>state end end.
Definition wt_round exchanges state :=
  let stopped:=fold_left (fun state index=>wt_advance 200 exchanges index state) (seq 0 128) state in
  fold_left (fun state index=>match wx_action wt_device exchanges (WarpExchangeAction index) state with
    | Returned (next,_)=>next | _=>state end) [0;32;64;96]%nat stopped.
Definition wt_finishedb state := forallb (fun t=>match thread_state (collective_thread t) with
  | ThreadFinished=>true | _=>false end) (collective_threads state).
Definition wt_word state index := match collective_memory state 3%nat with
  | Some allocation=>fold_right (fun k sum=>match allocation_cells allocation (4*index+k) with
      | Some byte=>(byte*2^(8*k)+sum)%Z | None=>sum end) 0%Z [0;1;2;3]%Z
  | None=>0%Z end.
Definition wt_run rounds groups := bind_execution (wt_prepare groups) (fun '(exchanges,state)=>
  let final:=Nat.iter rounds (wt_round exchanges) state in Returned (wt_finishedb final,map (wt_word final) [0;1;2;3]%Z)).

(** 5.0, 14.0, 23.0 and 32.0: the sums 6, 15, 24 and 33 plus the initial -1. *)
Example wt_four_warps : wt_run 6 2=Returned (true,[1084227584;1096810496;1102577664;1107296256]%Z).
Proof. vm_compute;reflexivity. Qed.
(** Two warps have no output: they exchange zeros and store nothing. *)
Example wt_inactive_warps : wt_run 6 1=Returned (true,[1084227584;1096810496;0;0]%Z).
Proof. vm_compute;reflexivity. Qed.
(** Five rounds leave the threads past the last exchange but not finished. *)
Example wt_five_rounds_do_not_finish : wt_run 5 2=Returned (false,[0;0;0;0]%Z).
Proof. vm_compute;reflexivity. Qed.

(** ** Refusals *)
(** A whole warp at the exchange, but thread 5 has [tid.y = 1]. *)
Definition wt_move_thread_five state := with_collective state (map (fun t=>
    let context:=thread_context (collective_thread t) in
    if Z.eqb (dim_x (context_thread_coordinates context)) 5 then
      {|collective_thread:={|thread_context:={|context_launch:=context_launch context;
          context_block_coordinates:=context_block_coordinates context;context_thread_coordinates:={|dim_x:=5;dim_y:=1;dim_z:=0|}|};
        thread_state:=thread_state (collective_thread t)|};
        collective_generation:=collective_generation t;collective_wait:=collective_wait t|}
    else t) (collective_threads state)) (collective_memory state) (collective_publications state).
Example wt_two_dimensional_block_is_refused : bind_execution (wt_prepare 2) (fun '(exchanges,state)=>
  bind_execution (wx_action wt_device exchanges (WarpExchangeAction 0) (wt_move_thread_five
    (fold_left (fun state index=>wt_advance 200 exchanges index state) (seq 0 32) state))) (fun _=>Returned tt))=
  Unsupported "exchange in a multidimensional block".
Proof. vm_compute;reflexivity. Qed.
(** Two exchanges with one result: the machine could not tell them apart. *)
Definition wt_duplicate program := match wp_segments program with
  | first::(items,second)::rest=>{|wp_shell:=wp_shell program;wp_tail:=wp_tail program;wp_segments:=
      first::(items,{|wpx_result:=wpx_result (snd first);wpx_word:=wpx_word second;wpx_delta:=wpx_delta second|})::rest|}
  | _=>program end.
Example wt_duplicate_result_is_refused : option_map (fun program=>(wp_checkb program,wp_checkb (wt_duplicate program),
  wp_print_module 64 None true [false;false;false;true;false] "" (wt_duplicate program))) wt_program=Some (true,false,None).
Proof. vm_compute;reflexivity. Qed.
Definition wt_first_exchange advanced := bind_execution (wt_prepare 2) (fun '(exchanges,state)=>
  bind_execution (wx_action wt_device exchanges (WarpExchangeAction 0)
    (fold_left (fun state index=>wt_advance 200 exchanges index state) (seq 0 advanced) state)) (fun _=>Returned tt)).
Example wt_missing_lane_blocks : wt_first_exchange 31=Blocked "warp not at the exchange".
Proof. vm_compute;reflexivity. Qed.
Example wt_one_whole_warp_is_enough : wt_first_exchange 32=Returned tt.
Proof. vm_compute;reflexivity. Qed.
Definition wt_block x y := wp_whole_warpsb {|function_operation:="gpu.func";function_symbol:="f";function_parameters:=[];
  function_returns:=[];function_workgroup:=[];function_private:=[];
  function_attributes:=[("known_block_size",I32DimensionsDeclaration [x;y;1%Z])];function_region_count:=1;function_extra_fields:=[];
  function_operands:=[];function_results:=[];function_body:=function_body wt_function|}.
Example wt_block_shapes : map (fun '(x,y)=>wt_block x y) [(128,1);(32,1);(16,1);(48,1);(0,1);(32,2)]%Z=
  [true;true;false;false;false;false].
Proof. vm_compute;reflexivity. Qed.

Open Scope list_scope.
Open Scope nat_scope.
(** ** A packed ternary kernel
    16 columns and rows, 3 words per output, and the empty overflow flags that MLIR prints. *)
Definition wd_activation := NormalizedMemref 8 GlobalSpace [Some 48%Z] NormalizedIdentity.
Definition wd_weights := NormalizedMemref 32 GlobalSpace [Some 48%Z] NormalizedIdentity.
Definition wd_output := NormalizedFloatingMemref Binary32 GlobalSpace [Some 16%Z] NormalizedIdentity.
Definition wd_parameters := [(0,wd_activation);(1,wd_weights);(2,sg_test_scales);(3,wd_output);(4,NormalizedIndex)].
Definition wd_binary name ty a b out := if existsb (String.eqb name) ["arith.addi";"arith.subi";"arith.muli"] then
  wp_primitive name [(a,ty);(b,ty)] [(out,ty)] [("overflowFlags",IntegerOverflowFlags false false)] 0 else dot_binary name ty a b out.
Definition wd_flags operation := match primitive_operands operation,primitive_results operation with
  | [(a,ty);(b,other)],[(out,_)]=>if existsb (String.eqb (primitive_name operation)) ["arith.addi";"arith.subi";"arith.muli"] then
      wd_binary (primitive_name operation) ty a b out else operation
  | _,_=>operation end.
Definition wd_inputs : ternary_dot_inputs := {|dot_view:=0;dot_view_type:=wd_activation;dot_index:=23;dot_word:=22;dot_mask:=11;dot_bias:=12;dot_accumulator:=20|}.
Definition wd_lane offset : ternary_dot_lane := let base:=100+10*offset in
  {|dot_lane_index_constant:=base;dot_lane_shift_constant:=base+1;dot_lane_index:=base+2;dot_lane_byte:=base+3;dot_lane_wide:=base+4;
    dot_lane_shifted:=base+5;dot_lane_code:=base+6;dot_lane_signed:=base+7;dot_lane_product:=base+8;dot_lane_sum:=base+9|}.
Definition wd_dot : normalized_ternary_dot := {|ternary_dot_fresh_base:=300;ternary_dot_body:=map wd_flags (flat_map (fun offset=>
  dot_lane_expansion wd_inputs (match offset with O=>20 | S earlier=>dot_lane_sum (wd_lane earlier) end) offset (wd_lane offset)) (seq 0 16))|}.
Definition wd_primitives instructions := sg_test_primitives (map wd_flags instructions).
Definition wd_word := NormalizedDo (NormalizedForInstruction
  (subgroup_loop_header [(5,NormalizedIndex);(8,NormalizedIndex);(6,NormalizedIndex);(10,dot_i32)] [(24,dot_i32)])
  (NormalizedRegion (sg_test_header [(19,NormalizedIndex);(20,dot_i32)]) (wd_primitives [dot_binary "arith.addi" NormalizedIndex 18 19 21;
    dot_primitive "memref.load" [(1,wd_weights);(21,NormalizedIndex)] [(22,dot_i32)] [];dot_binary "arith.muli" NormalizedIndex 19 7 23]
    (NormalizedMacroDo (NormalizedTernaryDotMacro wd_dot) (sg_test_yield [(dot_lane_sum (wd_lane 15),dot_i32)]))))).
Definition wd_epilogue := wd_primitives [
  dot_primitive "memref.load" [(2,sg_test_scales);(5,NormalizedIndex)] [(25,sg_test_fp32)] [];
  dot_primitive "memref.load" [(2,sg_test_scales);(6,NormalizedIndex)] [(26,sg_test_fp32)] [];
  dot_primitive "arith.sitofp" [(24,dot_i32)] [(27,sg_test_fp32)] [];
  dot_binary "arith.mulf" sg_test_fp32 27 25 28;dot_binary "arith.mulf" sg_test_fp32 28 26 29;dot_binary "arith.addi" NormalizedIndex 15 16 30;
  dot_primitive "memref.store" [(29,sg_test_fp32);(3,wd_output);(30,NormalizedIndex)] [] []] (sg_test_yield []).
Definition wd_row := wd_primitives [dot_binary "arith.muli" NormalizedIndex 13 9 14;dot_binary "arith.muli" NormalizedIndex 13 7 15]
  (NormalizedDo (NormalizedForInstruction (subgroup_loop_header [(42,NormalizedIndex);(7,NormalizedIndex);(43,NormalizedIndex)] [])
    (NormalizedRegion (sg_test_header [(16,NormalizedIndex)]) (wd_primitives [dot_binary "arith.muli" NormalizedIndex 16 8 17;
      dot_binary "arith.addi" NormalizedIndex 14 17 18] (wd_word wd_epilogue)))) (sg_test_yield [])).
Definition wd_body := sg_test_primitives [dot_constant 5 NormalizedIndex 0;dot_constant 6 NormalizedIndex 1;dot_constant 7 NormalizedIndex 16;
    dot_constant 8 NormalizedIndex 3;dot_constant 9 NormalizedIndex 48;dot_constant 10 dot_i32 4294967295;dot_constant 11 dot_i32 3;
    dot_constant 12 dot_i32 2;subgroup_gpu_query "gpu.block_id" 40;subgroup_gpu_query "gpu.grid_dim" 41;
    subgroup_gpu_query "gpu.thread_id" 42;subgroup_gpu_query "gpu.block_dim" 43]
  (NormalizedDo (NormalizedForInstruction (subgroup_loop_header [(40,NormalizedIndex);(4,NormalizedIndex);(41,NormalizedIndex)] [])
    (NormalizedRegion (sg_test_header [(13,NormalizedIndex)]) wd_row)) (NormalizedEnd (dot_primitive "gpu.return" [] [] []))).
Definition wd_function : normalized_function := {|function_operation:="gpu.func";function_symbol:="sum";function_parameters:=wd_parameters;
  function_returns:=[];function_workgroup:=[];function_private:=[];function_attributes:=[("gpu.kernel",UnitDeclaration);
    ("known_block_size",I32DimensionsDeclaration [128;1;1]%Z);("known_grid_size",I32DimensionsDeclaration [4;1;1]%Z)];
  function_region_count:=1;function_extra_fields:=[];function_operands:=[];function_results:=[];
  function_body:=NormalizedRegion (sg_test_header wd_parameters) wd_body|}.
Definition wt_checked function := option_map (fun plan=>match wp_typing_module (wsg_program (wt_source function) function plan) with
  | Some typed=>wsb_checkb function plan typed | None=>false end) (subgroup_check_function true function).
Example wt_bodies_are_checked : (wt_checked wt_function,wt_checked wd_function)=(Some true,Some true).
Proof. vm_compute;reflexivity. Qed.
