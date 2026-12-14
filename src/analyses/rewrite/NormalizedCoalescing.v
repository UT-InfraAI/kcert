(** Normalized proposal for coalescing direct 32-bit owned scratch slices.
    The stage constructor must check its decoded body and prove execution transport. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import FloatingBits NormalizedTypes NormalizedPrimitive NormalizedPacket NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Spec.target Require Import Launch.
From Kcert.Analyses Require Import rewrite.NormalizedSourceRewrite coalesce.CoalescedLaunch.
Import ListNotations.
Open Scope string_scope.
Open Scope Z_scope.
Open Scope list_scope.
Definition cw_scratch_type groups ty:=match ty with
 |NormalizedMemref 32 WorkgroupSpace[Some extent]NormalizedIdentity=>
   Some(NormalizedMemref 32 WorkgroupSpace[Some(extent*groups)]NormalizedIdentity)
 |NormalizedFloatingMemref Binary32 WorkgroupSpace[Some extent]NormalizedIdentity=>
   Some(NormalizedFloatingMemref Binary32 WorkgroupSpace[Some(extent*groups)]NormalizedIdentity)
 |_=>None end.
Fixpoint cw_scratch_types groups (declarations:list(nat*normalized_type)):=match declarations with
 |[]=>Some[]|(id,ty)::rest=>match cw_scratch_type groups ty,cw_scratch_types groups rest with
 |Some changed,Some following=>Some((id,changed)::following)|_,_=>None end end.
Fixpoint cw_type_lookup (id:nat)(table:list(nat*normalized_type)):=match table with
 |[]=>None|(key,ty)::rest=>if Nat.eqb id key then Some ty else cw_type_lookup id rest end.
Definition cw_value_type table value:=match cw_type_lookup(fst value)table with
 |Some ty=>(fst value,ty)|None=>value end.
Definition cw_operation_types table operation:normalized_primitive:=
 {|primitive_name:=primitive_name operation;primitive_operands:=map(cw_value_type table)(primitive_operands operation);
 primitive_results:=map(cw_value_type table)(primitive_results operation);primitive_attributes:=primitive_attributes operation;
 primitive_region_count:=primitive_region_count operation;primitive_static_site:=primitive_static_site operation|}.
Definition cw_operation_operands table operation operands:normalized_primitive:=
 {|primitive_name:=primitive_name operation;primitive_operands:=map(cw_value_type table)operands;
 primitive_results:=map(cw_value_type table)(primitive_results operation);primitive_attributes:=primitive_attributes operation;
 primitive_region_count:=primitive_region_count operation;primitive_static_site:=primitive_static_site operation|}.
Definition cw_index_constant id value:=NormalizedPrimitiveInstruction
 {|primitive_name:="arith.constant";primitive_operands:=[];primitive_results:=[(id,NormalizedIndex)];
 primitive_attributes:=[("value",IntegerLiteral value NormalizedIndex)];primitive_region_count:=0;primitive_static_site:=N.of_nat id|}.
Definition cw_indices setup fresh index:=
 [normalized_rewrite_index_binary "arith.muli" fresh index setup;
 normalized_rewrite_index_binary "arith.addi"(fresh+1)%nat fresh(setup+2)%nat].
Definition cw_scratch_id table id:=match cw_type_lookup id table with Some _=>true|None=>false end.
Definition cw_primitive original table setup fresh operation:option(list normalized_instruction*nat):=
 let unchanged:=Some([NormalizedPrimitiveInstruction(cw_operation_types table operation)],fresh)in
 let name:=primitive_name operation in
 match primitive_operands operation,primitive_results operation,primitive_attributes operation with
 |[],[(result,NormalizedIndex)],[(key,DimensionAttribute AxisX)]=>
 if String.eqb key "dimension"then
 if String.eqb name "gpu.thread_id"then
 Some([normalized_rewrite_index_binary "arith.divui" result(setup+1)%nat setup],fresh)
 else if String.eqb name "gpu.block_id"then
 Some([normalized_rewrite_gpu_query "gpu.block_id" fresh;
 normalized_rewrite_index_binary "arith.muli"(fresh+1)%nat fresh setup;
 normalized_rewrite_index_binary "arith.addi" result(fresh+1)%nat(setup+2)%nat],(fresh+2)%nat)
 else if String.eqb name "gpu.block_dim"then
 Some([cw_index_constant result(dim_x(launch_block original))],fresh)
 else if String.eqb name "gpu.grid_dim"then
 Some([cw_index_constant result(dim_x(launch_grid original))],fresh)
 else unchanged else unchanged
 |[(view,ty);(index,NormalizedIndex)],_,_=>
 if String.eqb name "memref.load"&&cw_scratch_id table view then Some(cw_indices setup fresh index++
 [NormalizedPrimitiveInstruction(cw_operation_operands table operation[(view,ty);((fresh+1)%nat,NormalizedIndex)])],(fresh+2)%nat)
 else unchanged
 |[value;(view,ty);(index,NormalizedIndex)],_,_=>
 if String.eqb name "memref.store"&&cw_scratch_id table view then Some(cw_indices setup fresh index++
 [NormalizedPrimitiveInstruction(cw_operation_operands table operation[value;(view,ty);((fresh+1)%nat,NormalizedIndex)])],(fresh+2)%nat)
 else unchanged
 |_,_,_=>unchanged end.
Definition cw_header table header:normalized_block_header:=
 {|normalized_block_count:=normalized_block_count header;
 normalized_block_arguments:=map(cw_value_type table)(normalized_block_arguments header);
 normalized_region_attributes:=normalized_region_attributes header|}.
Definition cw_instructions items tail:=fold_right NormalizedDo tail items.
Fixpoint cw_region original table setup fresh(region:normalized_region){struct region}:option(normalized_region*nat):=
 match region with NormalizedRegion header body=>match cw_body original table setup fresh body with
 |Some(changed,last)=>Some(NormalizedRegion(cw_header table header)changed,last)|None=>None end end
with cw_body original table setup fresh(body:normalized_body){struct body}:option(normalized_body*nat):=
 match body with
 |NormalizedEnd operation=>Some(NormalizedEnd(cw_operation_types table operation),fresh)
 |NormalizedDo instruction following=>match cw_instruction original table setup fresh instruction with
 |Some(items,next)=>match cw_body original table setup next following with
 |Some(tail,last)=>Some(cw_instructions items tail,last)|None=>None end|None=>None end
 |NormalizedMacroDo macro_value following=>match cw_body original table setup fresh following with
 |Some(tail,last)=>Some(NormalizedMacroDo macro_value tail,last)|None=>None end
 |NormalizedPacketDo packet following=>if cw_scratch_id table(fp16_packet_view packet)then None else
  match cw_body original table setup fresh following with
  |Some(tail,last)=>Some(NormalizedPacketDo packet tail,last)|None=>None end
 |_=>None end
with cw_instruction original table setup fresh(instruction:normalized_instruction){struct instruction}:option(list normalized_instruction*nat):=
 match instruction with
 |NormalizedPrimitiveInstruction operation=>cw_primitive original table setup fresh operation
 |NormalizedForInstruction operation region=>match cw_region original table setup fresh region with
 |Some(changed,last)=>Some([NormalizedForInstruction(cw_operation_types table operation)changed],last)|None=>None end
 |NormalizedIfInstruction operation yes no=>match cw_region original table setup fresh yes with
 |Some(changed_yes,next)=>match cw_region original table setup next no with
 |Some(changed_no,last)=>Some([NormalizedIfInstruction(cw_operation_types table operation)changed_yes changed_no],last)
 |None=>None end|None=>None end
 |_=>None end.
Definition cw_function groups original function:=match function_private function with
 |[]=>match cw_scratch_types groups(function_workgroup function)with
 |Some table=>let setup:=normalized_rewrite_fresh_base function in
 match function_body function with NormalizedRegion header body=>
 match cw_body original table setup(setup+3)%nat body with
 |Some(changed,last)=>Some
 {|function_operation:=function_operation function;function_symbol:=function_symbol function;
 function_parameters:=function_parameters function;function_returns:=function_returns function;
 function_workgroup:=table;function_private:=[];
 function_attributes:=normalized_rewrite_launch_attributes(coalesced_launch groups original)(function_attributes function);
 function_region_count:=function_region_count function;function_extra_fields:=function_extra_fields function;
 function_operands:=function_operands function;function_results:=function_results function;
 function_body:=NormalizedRegion(cw_header table header)(cw_instructions
 [cw_index_constant setup groups;normalized_rewrite_gpu_query "gpu.thread_id"(setup+1)%nat;
 normalized_rewrite_index_binary "arith.remui"(setup+2)%nat(setup+1)%nat setup]changed)|}
 |None=>None end end
 |None=>None end
 |_=>None end.
Definition cw_source groups original source:=match module_items source with
 |[GpuModuleItem gpu]=>match gpu_module_functions gpu with
 |[function]=>match cw_function groups original function with
 |Some changed=>Some{|module_header:=module_header source;module_symbol:=module_symbol source;
 module_attributes:=module_attributes source;module_items:=[GpuModuleItem
 {|gpu_module_header:=gpu_module_header gpu;gpu_module_symbol:=gpu_module_symbol gpu;
 gpu_module_attributes:=gpu_module_attributes gpu;gpu_module_functions:=[changed]|}]|}
 |None=>None end|_=>None end
 |_=>None end.

Definition cw_single_function source:=match module_items source with
 |[GpuModuleItem gpu]=>match gpu_module_functions gpu with[function]=>Some function|_=>None end
 |_=>None end.
Theorem cw_function_preserves_signature:forall groups original function changed,
 cw_function groups original function=Some changed->
 function_parameters changed=function_parameters function /\
 function_returns changed=function_returns function /\function_symbol changed=function_symbol function.
Proof.
 intros groups original function changed Rewrite;unfold cw_function in Rewrite.
 destruct(function_private function);[|discriminate].
 destruct(cw_scratch_types groups(function_workgroup function));[|discriminate].
 destruct(function_body function)as[header body].
 destruct(cw_body original l(normalized_rewrite_fresh_base function)(normalized_rewrite_fresh_base function+3)%nat body)as[[next last]|];[|discriminate].
 inversion Rewrite;subst changed;repeat split;reflexivity.
Qed.
