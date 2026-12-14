(** Normalized candidate construction for a balanced join of published partials.
    The finite tree entry checks the decoded candidate before registration. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ScalarOps StructuredIR FloatingOps FloatingCompute NormalizedTypes NormalizedPrimitive NormalizedStructured NormalizedDeclarations.
From Kcert.Analyses Require Import rewrite.NormalizedSourceRewrite halfdot.ParallelHalfDotRewrite.
From Kcert.Domains.halfdot Require Import PublishedReductionTree.
From Kcert.Spec.numerics Require Import ParameterizedProductGuards.
Import ListNotations.
Open Scope string_scope.
Open Scope Z_scope.
Definition tree_normalized_instruction lanes instruction:option normalized_instruction:=
 match instruction with
 |ScalarInstruction id operation []=>match scalar_instruction operation,scalar_result operation,scalar_properties operation with
 |Constant value,Index,[]=>Some(pd_integer id NormalizedIndex value)|_,_,_=>None end
 |LoadInstruction id view [index]=>Some(pd_do(pd_primitive id "memref.load"
 [(view,pd_partial_type lanes);(index,NormalizedIndex)][(id,NormalizedFloating Binary32)][]0))
 |FloatingInstruction id(FloatBinary Binary32 NearestEven ComputeAdd)[lhs;rhs]=>
 Some(pd_do(pd_primitive id "arith.addf"[(lhs,NormalizedFloating Binary32);(rhs,NormalizedFloating Binary32)]
 [(id,NormalizedFloating Binary32)][]0))
 |_=>None end.
Fixpoint tree_normalized_instructions lanes instructions:option(list normalized_instruction):=
 match instructions with
 |[]=>Some[]
 |head::rest=>match tree_normalized_instruction lanes head,tree_normalized_instructions lanes rest with
 |Some item,Some tail=>Some(item::tail)|_,_=>None end end.
Definition tree_normalized_fast_region base lanes fresh:option normalized_region:=
 match compile_published_tree base fresh(Z.to_nat lanes)with
 |Some program=>match tree_normalized_instructions lanes(published_tree_instructions program)with
 |Some prefix=>let half:=(base+31)%nat in
 Some(pd_region[](pd_instructions prefix(NormalizedDo(pd_do(pd_primitive half "arith.truncf"
 [(published_tree_result program,NormalizedFloating Binary32)][(half,NormalizedFloating Binary16)][]0))
 (pd_yield half[(half,NormalizedFloating Binary16)]))))
 |None=>None end|None=>None end.
Fixpoint tree_replace_region condition replacement region {struct region}:normalized_region:=
 match region with NormalizedRegion header body=>NormalizedRegion header(tree_replace_body condition replacement body)end
with tree_replace_body condition replacement body {struct body}:normalized_body:=
 match body with
 |NormalizedEnd operation=>NormalizedEnd operation
 |NormalizedDo instruction tail=>NormalizedDo(tree_replace_instruction condition replacement instruction)(tree_replace_body condition replacement tail)
 |NormalizedVectorDo transport tail=>NormalizedVectorDo transport(tree_replace_body condition replacement tail)
 |NormalizedPacketDo packet tail=>NormalizedPacketDo packet(tree_replace_body condition replacement tail)
 |NormalizedMacroDo packet tail=>NormalizedMacroDo packet(tree_replace_body condition replacement tail)
end
with tree_replace_instruction condition replacement instruction {struct instruction}:normalized_instruction:=
 match instruction with
 |NormalizedPrimitiveInstruction operation=>NormalizedPrimitiveInstruction operation
 |NormalizedForInstruction operation region=>NormalizedForInstruction operation(tree_replace_region condition replacement region)
 |NormalizedIfInstruction operation yes no=>NormalizedIfInstruction operation
 (if String.eqb(primitive_name operation)"scf.if"&&
 match primitive_operands operation with[(id,NormalizedInteger 1 Signless)]=>Nat.eqb id condition|_=>false end
 then replacement else tree_replace_region condition replacement yes)(tree_replace_region condition replacement no)
 |UnsupportedStructuredInstruction name=>UnsupportedStructuredInstruction name end.
Definition tree_function_body function body:normalized_function:=
 {|function_operation:=function_operation function;function_symbol:=function_symbol function;
 function_parameters:=function_parameters function;function_returns:=function_returns function;
 function_workgroup:=function_workgroup function;function_private:=function_private function;
 function_attributes:=function_attributes function;function_region_count:=function_region_count function;
 function_extra_fields:=function_extra_fields function;function_operands:=function_operands function;
 function_results:=function_results function;function_body:=body|}.
Definition tree_rewrite_parallel_source base lanes source:option(normalized_module*nat):=
 match module_items source with
 |[GpuModuleItem gpu]=>match gpu_module_functions gpu with
 |[function]=>let fresh:=normalized_rewrite_fresh_base function in
 match tree_normalized_fast_region base lanes fresh with
 |Some replacement=>Some
 ({|module_header:=module_header source;module_symbol:=module_symbol source;module_attributes:=module_attributes source;
 module_items:=[GpuModuleItem{|gpu_module_header:=gpu_module_header gpu;gpu_module_symbol:=gpu_module_symbol gpu;
 gpu_module_attributes:=gpu_module_attributes gpu;
 gpu_module_functions:=[tree_function_body function(tree_replace_region(base+25)%nat replacement(function_body function))]|}]|},fresh)
 |None=>None end|_=>None end|_=>None end.
Definition balanced_half_dot_source{product_cap:half_product_cap}lanes columns rows path source:option(normalized_module*nat):=
 match module_items source with
 |[GpuModuleItem gpu]=>match gpu_module_functions gpu with
 |[function]=>match pd_source(product_cap:=product_cap)lanes columns rows path source with
 |Some parallel=>tree_rewrite_parallel_source(normalized_rewrite_fresh_base function)lanes parallel
 |None=>None end|_=>None end|_=>None end.
Theorem tree_function_signature_preserved:forall function body,
 function_parameters(tree_function_body function body)=function_parameters function/\
 function_returns(tree_function_body function body)=function_returns function/\
 function_symbol(tree_function_body function body)=function_symbol function/\
 function_workgroup(tree_function_body function body)=function_workgroup function.
Proof. intros;repeat split;reflexivity. Qed.
