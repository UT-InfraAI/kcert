(** Experimental normalized loop fusion. No refinement certificate is supplied.
    Equal loop controls are checked at runtime; the unfused branch is retained.
    The public verified pass catalog does not expose this proposal. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ScalarOps NormalizedTypes NormalizedPrimitive NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.target Require Import Launch.
From Kcert.Analyses Require Import rewrite.NormalizedSourceRewrite coarsen.CoarsenedLaunch coarsen.CoarsenedNormalizedRewrite halfdot.ParallelHalfDotRewrite.
From Kcert.Emit Require Import NormalizedPrinter.
Import ListNotations.
Open Scope string_scope.
Open Scope Z_scope.
Open Scope list_scope.

Definition experimental_result_if truth results yes fallback:=NormalizedIfInstruction
 (coarsened_normalized_primitive truth "scf.if"[(truth,NormalizedInteger 1 Signless)]results[]2)
 (coarsened_normalized_region yes)(coarsened_normalized_region fallback).
Definition experimental_yield operands:=NormalizedEnd(coarsened_normalized_primitive 0 "scf.yield"operands[][]0).
Definition experimental_bindings base (types:list normalized_type):=combine(seq base(List.length types))types.
Definition experimental_prefix_bindings prefix:=flat_map(fun instruction=>match instruction with
 |NormalizedPrimitiveInstruction operation=>primitive_results operation|_=>[]end)prefix.
Fixpoint experimental_export_lookup(original:list(nat*normalized_type))(exported:list(nat*normalized_type))id ty:=
 match original,exported with
 |(key,_)::rest,value::tail=>if Nat.eqb id key then value else experimental_export_lookup rest tail id ty
 |_,_=>(id,ty)end.
Definition experimental_export_values original exported values:=map(fun '(id,ty)=>experimental_export_lookup original exported id ty)values.
Definition experimental_alias truth originals values:=experimental_result_if truth originals(experimental_yield values)(experimental_yield values).
Definition experimental_member_setup factor original bound member prefix exported:=
 let values:=experimental_prefix_bindings prefix in
 let body:=fold_right NormalizedDo(experimental_yield values)
 ([coarsened_normalized_constant(bound+1)%nat NormalizedIndex factor;
 coarsened_normalized_constant(bound+2)%nat NormalizedIndex(Z.of_nat member);
 normalized_rewrite_gpu_query "gpu.thread_id"(bound+3)%nat;
 normalized_rewrite_index_binary "arith.muli"(bound+4)%nat(bound+3)%nat(bound+1)%nat;
 normalized_rewrite_index_binary "arith.addi"(bound+5)%nat(bound+4)%nat(bound+2)%nat;
 coarsened_normalized_constant(bound+6)%nat NormalizedIndex 0]++
 map(coarsened_normalized_query original(bound+5)%nat(bound+6)%nat)prefix)in
 experimental_result_if bound exported body body.
Definition experimental_member_exports base prefix member:=
 experimental_bindings(base+member*List.length(experimental_prefix_bindings prefix))%nat(map snd(experimental_prefix_bindings prefix)).
Definition experimental_control_checks truth base (first:list(nat*normalized_type)) (others:list(list(nat*normalized_type))):=
 let pairs:=flat_map(fun values=>combine first values)others in
 let checks:=map(fun '(position,((lhs,_),(rhs,_)))=>
 pd_compare(base+2*position)%nat Eq NormalizedIndex lhs rhs)(combine(seq 0(List.length pairs))pairs)in
 let conjunctions:=map(fun position=>pd_and(base+2*position+1)%nat 1
 (if Nat.eqb position 0 then truth else(base+2*position-1)%nat)(base+2*position)%nat)(seq 0(List.length pairs))in
 let instructions:=flat_map(fun '(check,conjunction)=>[check;conjunction])(combine checks conjunctions)in
 (instructions,match List.length pairs with O=>truth|S last=>(base+2*last+1)%nat end).

Definition experimental_fused_phase factor original bound prefix loop_header loop_region suffix barrier after:option normalized_body:=
 match loop_region,primitive_operands loop_header with
 |NormalizedRegion header body,(lower,NormalizedIndex)::(upper,NormalizedIndex)::(step,NormalizedIndex)::initial=>
 match normalized_block_arguments header with
 |(induction,NormalizedIndex)::arguments=>
 if String.eqb(primitive_name loop_header)"scf.for"&&normalized_readonly_regionb loop_region&&
 Nat.eqb(List.length arguments)(List.length initial)&&Nat.eqb(List.length arguments)(List.length(primitive_results loop_header))&&
 (2<=?factor)&&(factor<=?8)
 then
 let members:=seq 0(Z.to_nat factor)in
 let source_values:=experimental_prefix_bindings prefix in
 let export_base:=(bound+16)%nat in
 let exports:=experimental_member_exports export_base prefix in
 let carry_types:=map snd arguments in
 let count:=List.length arguments in
 let induction_id:=(export_base+Z.to_nat factor*List.length source_values)%nat in
 let argument_base:=S induction_id in
 let result_base:=(argument_base+Z.to_nat factor*count)%nat in
 let yield_base:=(result_base+Z.to_nat factor*count)%nat in
 let check_base:=(yield_base+Z.to_nat factor*count)%nat in
 let carries:=fun member=>experimental_bindings(argument_base+member*count)%nat carry_types in
 let results:=fun member=>experimental_bindings(result_base+member*count)%nat carry_types in
 let yields:=fun member=>experimental_bindings(yield_base+member*count)%nat carry_types in
 let controls:=fun member=>experimental_export_values source_values(exports member)
 [(lower,NormalizedIndex);(upper,NormalizedIndex);(step,NormalizedIndex)]in
 let '(checks,condition):=experimental_control_checks bound check_base(controls 0%nat)(map controls(seq 1(Z.to_nat factor-1)))in
 let control:=controls 0%nat in
 let joint_body:=fold_right NormalizedDo(experimental_yield(flat_map yields members))
 (map(fun member=>experimental_result_if bound(yields member)
 (NormalizedDo(experimental_alias bound(source_values++(induction,NormalizedIndex)::arguments)
 (exports member++(induction_id,NormalizedIndex)::carries member))body)
 (experimental_yield(carries member)))members)in
 let joint_header:=coarsened_normalized_primitive induction_id "scf.for"
 (control++flat_map(fun member=>experimental_export_values source_values(exports member)initial)members)
 (flat_map results members)(primitive_attributes loop_header)1 in
 let joint_loop:=NormalizedForInstruction joint_header
 (NormalizedRegion{|normalized_block_count:=1;
 normalized_block_arguments:=(induction_id,NormalizedIndex)::flat_map carries members;normalized_region_attributes:=[]|}joint_body)in
 let publish:=map(fun member=>coarsened_normalized_scope bound
 (NormalizedDo(experimental_alias bound(source_values++primitive_results loop_header)(exports member++results member))
 (fold_right NormalizedDo coarsened_normalized_yield suffix)))members in
 let fast:=NormalizedDo joint_loop(fold_right NormalizedDo coarsened_normalized_yield publish)in
 let slow:=fold_right NormalizedDo coarsened_normalized_yield
 (map(fun member=>coarsened_normalized_member factor original bound member prefix
 (NormalizedDo(NormalizedForInstruction loop_header loop_region)(fold_right NormalizedDo coarsened_normalized_yield suffix)))members)in
 Some(NormalizedDo(coarsened_normalized_constant bound(NormalizedInteger 1 Signless)1)
 (fold_right NormalizedDo
 (NormalizedDo(experimental_result_if condition[]fast slow)
 (NormalizedDo(NormalizedPrimitiveInstruction barrier)
 (fold_right NormalizedDo coarsened_normalized_return
 (map(fun member=>coarsened_normalized_member factor original bound member prefix(coarsened_normalized_local_exit after))members))))
 (map(fun member=>experimental_member_setup factor original bound member prefix(exports member))members++checks)))
 else None|_=>None end|_,_=>None end.
Definition experimental_fused_function factor original function:option normalized_function:=
 match function_private function,function_body function with
 |[],NormalizedRegion header body=>let '(prefix,remaining):=coarsened_normalized_split_setup body in
 match coarsened_normalized_split_barrier remaining with
 |Some(NormalizedForInstruction operation region::suffix,barrier,after)=>
 match experimental_fused_phase factor original(normalized_rewrite_fresh_base function)prefix operation region suffix barrier after with
 |Some next=>Some(normalized_rewrite_replace_function function(coarsened_launch factor original)(NormalizedRegion header next))|None=>None end
 |_=>None end|_,_=>None end.
Definition experimental_fused_source factor original source:option normalized_module:=match module_items source with
 |[GpuModuleItem gpu]=>match gpu_module_functions gpu with
 |[function]=>match experimental_fused_function factor original function with
 |Some next=>Some{|module_header:=module_header source;module_symbol:=module_symbol source;module_attributes:=module_attributes source;
 module_items:=[GpuModuleItem{|gpu_module_header:=gpu_module_header gpu;gpu_module_symbol:=gpu_module_symbol gpu;
 gpu_module_attributes:=gpu_module_attributes gpu;gpu_module_functions:=[next]|}]|}
 |None=>None end|_=>None end|_=>None end.

(** A strided virtual assignment keeps complete workgroup coverage. This
    experimental geometry also needs collective refinement before registration. *)
Definition experimental_strided_primitive factor original bound operation:=
 match primitive_results operation with
 |[(id,NormalizedIndex)]=>
 if Nat.eqb id(bound+1)%nat then
 coarsened_normalized_primitive id "arith.constant"[][(id,NormalizedIndex)]
 [("value",IntegerLiteral(dim_x(launch_block original)/factor)NormalizedIndex)]0
 else if Nat.eqb id(bound+4)%nat then
 coarsened_normalized_primitive id "arith.muli"
 [((bound+2)%nat,NormalizedIndex);((bound+1)%nat,NormalizedIndex)][(id,NormalizedIndex)][]0
 else if Nat.eqb id(bound+5)%nat then
 coarsened_normalized_primitive id "arith.addi"
 [((bound+3)%nat,NormalizedIndex);((bound+4)%nat,NormalizedIndex)][(id,NormalizedIndex)][]0
 else operation
 |_=>operation end.
Fixpoint experimental_strided_region factor original bound region {struct region}:normalized_region:=
 match region with NormalizedRegion header body=>
 NormalizedRegion header(experimental_strided_body factor original bound body)end
with experimental_strided_body factor original bound body {struct body}:normalized_body:=
 match body with
 |NormalizedEnd operation=>NormalizedEnd operation
 |NormalizedDo instruction tail=>NormalizedDo(experimental_strided_instruction factor original bound instruction)
 (experimental_strided_body factor original bound tail)
 |NormalizedVectorDo transport tail=>NormalizedVectorDo transport(experimental_strided_body factor original bound tail)
 |NormalizedPacketDo packet tail=>NormalizedPacketDo packet(experimental_strided_body factor original bound tail)
 |NormalizedMacroDo packet tail=>NormalizedMacroDo packet(experimental_strided_body factor original bound tail)
end
with experimental_strided_instruction factor original bound instruction {struct instruction}:normalized_instruction:=
 match instruction with
 |NormalizedPrimitiveInstruction operation=>NormalizedPrimitiveInstruction(experimental_strided_primitive factor original bound operation)
 |NormalizedForInstruction operation region=>NormalizedForInstruction operation(experimental_strided_region factor original bound region)
 |NormalizedIfInstruction operation yes no=>NormalizedIfInstruction operation
 (experimental_strided_region factor original bound yes)(experimental_strided_region factor original bound no)
 |UnsupportedStructuredInstruction text=>UnsupportedStructuredInstruction text end.
Definition experimental_strided_source factor original source candidate:option normalized_module:=
 match module_items source,module_items candidate with
 |[GpuModuleItem old_gpu],[GpuModuleItem gpu]=>
 match gpu_module_functions old_gpu,gpu_module_functions gpu with
 |[old_function],[function]=>
 let next:=normalized_rewrite_replace_function function(coarsened_launch factor original)
 (experimental_strided_region factor original(normalized_rewrite_fresh_base old_function)(function_body function))in
 Some{|module_header:=module_header candidate;module_symbol:=module_symbol candidate;module_attributes:=module_attributes candidate;
 module_items:=[GpuModuleItem{|gpu_module_header:=gpu_module_header gpu;gpu_module_symbol:=gpu_module_symbol gpu;
 gpu_module_attributes:=gpu_module_attributes gpu;gpu_module_functions:=[next]|}]|}
 |_,_=>None end|_,_=>None end.
