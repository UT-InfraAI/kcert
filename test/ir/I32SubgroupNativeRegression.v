(** Execute native source matching and immutable-origin refusal checks on a
    complete, independently constructed readonly load-sum kernel. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar NormalizedTypes NormalizedPrimitive NormalizedStructured NormalizedDeclarations
 NormalizedTernaryDot StructuredIR.
From Kcert.Spec.machine Require Import Memref.
From Kcert.Analyses Require Import integer.NormalizedI32Subgroup integer.SubgroupNativeRecipe
 integer.SubgroupNativeOrigin integer.SubgroupSourceRecipe.
From Kcert.Analyses.integer Require Import SubgroupNativePlan.
Import ListNotations.
Open Scope string_scope.
Definition sg_test_header arguments:={|normalized_block_count:=1;normalized_block_arguments:=arguments;normalized_region_attributes:=[]|}.
Definition sg_test_activation:=NormalizedMemref 8 GlobalSpace[Some 48%Z]NormalizedIdentity.
Definition sg_test_weights:=NormalizedMemref 32 GlobalSpace[Some 12%Z]NormalizedIdentity.
Definition sg_test_scales:=NormalizedFloatingMemref Binary32 GlobalSpace[Some 2%Z]NormalizedIdentity.
Definition sg_test_output:=NormalizedFloatingMemref Binary32 GlobalSpace[Some 4%Z]NormalizedIdentity.
Definition sg_test_fp32:=NormalizedFloating Binary32.
Definition sg_test_parameters:=[(0%nat,sg_test_activation);(1%nat,sg_test_weights);(2%nat,sg_test_scales);(3%nat,sg_test_output);(4%nat,NormalizedIndex)].
Definition sg_test_primitives instructions following:=fold_right(fun instruction next=>NormalizedDo(NormalizedPrimitiveInstruction instruction)next)following instructions.
Definition sg_test_yield operands:=NormalizedEnd(dot_primitive "scf.yield"operands[][]).
Definition sg_test_word:=NormalizedDo(NormalizedForInstruction
 (subgroup_loop_header[(5%nat,NormalizedIndex);(8%nat,NormalizedIndex);(6%nat,NormalizedIndex);(10%nat,dot_i32)][(24%nat,dot_i32)])
 (NormalizedRegion(sg_test_header[(19%nat,NormalizedIndex);(20%nat,dot_i32)])
 (sg_test_primitives[dot_binary "arith.addi"NormalizedIndex 18 19 21;
  dot_primitive "memref.load"[(1%nat,sg_test_weights);(21%nat,NormalizedIndex)][(22%nat,dot_i32)][];
  dot_binary "arith.addi"dot_i32 20 22 23](sg_test_yield[(23%nat,dot_i32)])))).
Definition sg_test_epilogue:=sg_test_primitives[
 dot_primitive "memref.load"[(2%nat,sg_test_scales);(5%nat,NormalizedIndex)][(25%nat,sg_test_fp32)][];
 dot_primitive "memref.load"[(2%nat,sg_test_scales);(6%nat,NormalizedIndex)][(26%nat,sg_test_fp32)][];
 dot_primitive "arith.sitofp"[(24%nat,dot_i32)][(27%nat,sg_test_fp32)][];
 dot_binary "arith.mulf"sg_test_fp32 27 25 28;dot_binary "arith.mulf"sg_test_fp32 28 26 29;
 dot_binary "arith.addi"NormalizedIndex 15 16 30;
 dot_primitive "memref.store"[(29%nat,sg_test_fp32);(3%nat,sg_test_output);(30%nat,NormalizedIndex)][][]](sg_test_yield[]).
Definition sg_test_column:=sg_test_primitives[
 dot_binary "arith.muli"NormalizedIndex 16 8 17;dot_binary "arith.addi"NormalizedIndex 14 17 18](sg_test_word sg_test_epilogue).
Definition sg_test_row lower step:=sg_test_primitives[
 dot_binary "arith.muli"NormalizedIndex 13 9 14;dot_binary "arith.muli"NormalizedIndex 13 7 15]
 (NormalizedDo(NormalizedForInstruction(subgroup_loop_header[(lower,NormalizedIndex);(7%nat,NormalizedIndex);(step,NormalizedIndex)][])
 (NormalizedRegion(sg_test_header[(16%nat,NormalizedIndex)])sg_test_column))(sg_test_yield[])).
Definition sg_test_roots:=[dot_constant 5 NormalizedIndex 0%Z;dot_constant 6 NormalizedIndex 1%Z;
 dot_constant 7 NormalizedIndex 2%Z;dot_constant 8 NormalizedIndex 3%Z;dot_constant 9 NormalizedIndex 6%Z;
 dot_constant 10 dot_i32 4294967295%Z].
Definition sg_test_body(mapped:bool):=sg_test_primitives(sg_test_roots++if mapped then[
 subgroup_gpu_query "gpu.block_id" 40;subgroup_gpu_query "gpu.grid_dim" 41;
 subgroup_gpu_query "gpu.thread_id" 42;subgroup_gpu_query "gpu.block_dim" 43]else[])
 (NormalizedDo(NormalizedForInstruction(subgroup_loop_header[
 (if mapped then 40%nat else 5%nat,NormalizedIndex);(4%nat,NormalizedIndex);(if mapped then 41%nat else 6%nat,NormalizedIndex)][])
 (NormalizedRegion(sg_test_header[(13%nat,NormalizedIndex)])(sg_test_row(if mapped then 42%nat else 5%nat)(if mapped then 43%nat else 6%nat))))
 (NormalizedEnd(dot_primitive "gpu.return"[][][]))).
Definition sg_test_function(mapped:bool)block:normalized_function:={|function_operation:="gpu.func";function_symbol:="sum";
 function_parameters:=sg_test_parameters;function_returns:=[];function_workgroup:=[];function_private:=[];
 function_attributes:=[("gpu.kernel",UnitDeclaration);("known_block_size",I32DimensionsDeclaration[block;1%Z;1%Z]);
 ("known_grid_size",I32DimensionsDeclaration[1%Z;1%Z;1%Z])];function_region_count:=1;function_extra_fields:=[];
 function_operands:=[];function_results:=[];function_body:=NormalizedRegion(sg_test_header sg_test_parameters)(sg_test_body mapped)|}.
Definition sg_test_recipe:=match subgroup_check_function true(sg_test_function true 128%Z)with
 |Some plan=>subgroup_check_native_recipe(sg_test_function true 128%Z)plan|None=>None end.
Definition sg_test_original:=match decode_normalized_function Index64(sg_test_function false 1%Z)with
 |Some decoded=>Some{|subgroup_origin_index:=Index64;subgroup_origin_parameters:=decoded_function_parameters decoded;
 subgroup_origin_body:=decoded_body(decoded_function_region decoded);subgroup_origin_workgroup_bytes:=49152;subgroup_origin_optin_workgroup_bytes:=0|}|None=>None end.
Example sg_actual_function_decodes:
 match decode_normalized_function Index64(sg_test_function true 128%Z)with Some _=>true|None=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Example sg_native_recipe_accepts_independent_body:
 match sg_test_recipe with Some _=>true|None=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Example sg_native_origin_matches_actual_serial_source:
 match sg_test_original,sg_test_recipe with Some original,Some recipe=>subgroup_origin_matchesb original recipe|_,_=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Example sg_bad_native_block_refuses:subgroup_check_function true(sg_test_function true 64%Z)=None.
Proof. vm_compute;reflexivity. Qed.
Example sg_bad_native_serial_header_refuses:subgroup_check_function true(sg_test_function false 128%Z)=None.
Proof. vm_compute;reflexivity. Qed.
Example sg_unadmitted_empty_original_refuses:
 match sg_test_recipe with Some recipe=>subgroup_origin_matchesb{|subgroup_origin_index:=Index64;
 subgroup_origin_parameters:=decoded_function_parameters(subgroup_recipe_decoded recipe);
 subgroup_origin_body:=RegionEnd ReturnExit[];subgroup_origin_workgroup_bytes:=49152;subgroup_origin_optin_workgroup_bytes:=0|}recipe|None=>true end=false.
Proof. vm_compute;reflexivity. Qed.
Example sg_different_original_parameters_refuse:
 match sg_test_original,sg_test_recipe with Some original,Some recipe=>subgroup_origin_matchesb{|
 subgroup_origin_index:=Index64;subgroup_origin_parameters:=[];subgroup_origin_body:=subgroup_origin_body original;subgroup_origin_workgroup_bytes:=subgroup_origin_workgroup_bytes original;subgroup_origin_optin_workgroup_bytes:=0|}recipe|_,_=>true end=false.
Proof. vm_compute;reflexivity. Qed.
Example sg_index32_original_refuses:
 match sg_test_original,sg_test_recipe with Some original,Some recipe=>subgroup_origin_matchesb{|
 subgroup_origin_index:=Index32;subgroup_origin_parameters:=subgroup_origin_parameters original;subgroup_origin_body:=subgroup_origin_body original;subgroup_origin_workgroup_bytes:=subgroup_origin_workgroup_bytes original;subgroup_origin_optin_workgroup_bytes:=0|}recipe|_,_=>true end=false.
Proof. vm_compute;reflexivity. Qed.
Example sg_missing_origin_cannot_select:forall bits capabilities enabled flags sites function,
 subgroup_selected_native_plan None bits capabilities enabled flags sites function=None.
Proof. reflexivity. Qed.
