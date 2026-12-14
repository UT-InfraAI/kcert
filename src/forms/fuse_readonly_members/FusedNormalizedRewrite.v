(** Build guarded normalized fusion from the current coarsened members.
    The verified consumer checks its exact decoded body against the typed plan. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ScalarOps NormalizedTypes NormalizedPrimitive NormalizedStructured NormalizedDeclarations.
From Kcert.Analyses Require Import rewrite.NormalizedSourceRewrite coarsen.CoarsenedNormalizedRewrite halfdot.ParallelHalfDotRewrite.
From Kcert.Analyses Require Import fusion.FusedPhaseProgram.
Import ListNotations.
Open Scope string_scope.
Open Scope list_scope.
Record fusion_normalized_member := {
 fnm_outer_setup:list normalized_instruction;fnm_inner_setup:list normalized_instruction;
 fnm_loop:normalized_primitive;fnm_region:normalized_region;fnm_suffix:normalized_body
}.
Definition decode_fusion_normalized_member instruction:option fusion_normalized_member := match instruction with
 |NormalizedIfInstruction _ (NormalizedRegion _ outer) _=>
 let '(outer_setup,outer_tail):=coarsened_normalized_split_setup outer in
 match outer_tail with
 |NormalizedDo(NormalizedIfInstruction _ (NormalizedRegion _ inner) _) _=>
 let '(inner_setup,inner_tail):=coarsened_normalized_split_setup inner in
 match inner_tail with
 |NormalizedDo(NormalizedForInstruction header region)suffix=>
 Some{|fnm_outer_setup:=outer_setup;fnm_inner_setup:=inner_setup;fnm_loop:=header;fnm_region:=region;fnm_suffix:=suffix|}
 |_=>None end|_=>None end|_=>None end.
Definition fusion_normalized_result_if condition results yes no := NormalizedIfInstruction
 (coarsened_normalized_primitive condition "scf.if"[(condition,NormalizedInteger 1 Signless)]results[]2)
 (coarsened_normalized_region yes)(coarsened_normalized_region no).
Definition fusion_normalized_yield operands := NormalizedEnd(coarsened_normalized_primitive 0 "scf.yield"operands[][]0).
Definition fusion_normalized_bindings(ids:list nat)(types:list normalized_type) := combine ids types.
Definition fusion_normalized_setup member := fnm_outer_setup member++fnm_inner_setup member.
Definition fusion_normalized_captures member := flat_map(fun instruction=>match instruction with
 |NormalizedPrimitiveInstruction operation=>primitive_results operation|_=>[]end)(fusion_normalized_setup member).
Definition fusion_normalized_export_values member exported(values:list(nat*normalized_type)) := map(fun '(id,ty)=>
 (fusion_exported_id(map fst(fusion_normalized_captures member))exported id,ty))values.
Definition fusion_normalized_export truth member exported := let captures:=fusion_normalized_captures member in
 let body:=fold_right NormalizedDo(fusion_normalized_yield captures)(fusion_normalized_setup member)in
 fusion_normalized_result_if truth(fusion_normalized_bindings exported(map snd captures))body body.
Definition fusion_normalized_alias truth arguments operands := fusion_normalized_result_if truth arguments
 (fusion_normalized_yield operands)(fusion_normalized_yield operands).
Definition fusion_normalized_application truth arguments operands results body fallback :=
 fusion_normalized_result_if truth results(NormalizedDo(fusion_normalized_alias truth arguments operands)body)
 (fusion_normalized_yield fallback).
Fixpoint fusion_normalized_guard previous base pairs := match pairs with
 |[] =>([],previous)
 |(first,second)::tail=>let '(following,output):=fusion_normalized_guard(S base)(S(S base))tail in
 (pd_compare base Eq NormalizedIndex first second::pd_and(S base)1 previous base::following,output)end.
Definition fusion_normalized_phase bound truth first_instruction second_instruction barrier after:option normalized_body :=
 match decode_fusion_normalized_member first_instruction,decode_fusion_normalized_member second_instruction with
 |Some first,Some second=>match fnm_region first,fnm_region second with
 |NormalizedRegion first_header first_body,NormalizedRegion second_header second_body=>
 match normalized_block_arguments first_header,normalized_block_arguments second_header,
 primitive_operands(fnm_loop first),primitive_operands(fnm_loop second)with
 |(first_iv,NormalizedIndex)::first_arguments,(second_iv,NormalizedIndex)::second_arguments,
 (lower,NormalizedIndex)::(upper,NormalizedIndex)::(step,NormalizedIndex)::first_initial,
 (second_lower,NormalizedIndex)::(second_upper,NormalizedIndex)::(second_step,NormalizedIndex)::second_initial=>
 let first_captures:=fusion_normalized_captures first in let second_captures:=fusion_normalized_captures second in
 let ids:=allocate_fusion_program_ids bound(List.length first_captures)(List.length second_captures)
 (List.length first_arguments)(List.length second_arguments)in
 let first_exports:=fusion_normalized_bindings(fusion_ids_first_exports ids)(map snd first_captures)in
 let second_exports:=fusion_normalized_bindings(fusion_ids_second_exports ids)(map snd second_captures)in
 let first_carries:=fusion_normalized_bindings(fusion_ids_first_arguments ids)(map snd first_arguments)in
 let second_carries:=fusion_normalized_bindings(fusion_ids_second_arguments ids)(map snd second_arguments)in
 let first_results:=fusion_normalized_bindings(fusion_ids_first_results ids)(map snd first_arguments)in
 let second_results:=fusion_normalized_bindings(fusion_ids_second_results ids)(map snd second_arguments)in
 let first_yields:=fusion_normalized_bindings(fusion_ids_first_yields ids)(map snd first_arguments)in
 let second_yields:=fusion_normalized_bindings(fusion_ids_second_yields ids)(map snd second_arguments)in
 let first_controls:=fusion_normalized_export_values first(fusion_ids_first_exports ids)
 [(lower,NormalizedIndex);(upper,NormalizedIndex);(step,NormalizedIndex)]in
 let second_controls:=fusion_normalized_export_values second(fusion_ids_second_exports ids)
 [(second_lower,NormalizedIndex);(second_upper,NormalizedIndex);(second_step,NormalizedIndex)]in
 let '(checks,condition):=fusion_normalized_guard(fusion_ids_truth ids)(fusion_ids_guard_base ids)
 (combine(map fst first_controls)(map fst second_controls))in
 let joint_body:=NormalizedDo
 (fusion_normalized_application(fusion_ids_truth ids)(first_captures++(first_iv,NormalizedIndex)::first_arguments)
 (first_exports++(fusion_ids_induction ids,NormalizedIndex)::first_carries)first_yields first_body first_carries)
 (NormalizedDo
 (fusion_normalized_application(fusion_ids_truth ids)(second_captures++(second_iv,NormalizedIndex)::second_arguments)
 (second_exports++(fusion_ids_induction ids,NormalizedIndex)::second_carries)second_yields second_body second_carries)
 (fusion_normalized_yield(first_yields++second_yields)))in
 let joint_loop:=NormalizedForInstruction
 (coarsened_normalized_primitive(fusion_ids_induction ids)"scf.for"
 (first_controls++fusion_normalized_export_values first(fusion_ids_first_exports ids)first_initial++
 fusion_normalized_export_values second(fusion_ids_second_exports ids)second_initial)
 (first_results++second_results)(primitive_attributes(fnm_loop first))1)
 (NormalizedRegion{|normalized_block_count:=1;normalized_block_arguments:=(fusion_ids_induction ids,NormalizedIndex)::first_carries++second_carries;
 normalized_region_attributes:=[]|}joint_body)in
 let publications:=
 [fusion_normalized_application truth(first_captures++primitive_results(fnm_loop first))(first_exports++first_results)[]
 (fnm_suffix first)[];
 fusion_normalized_application truth(second_captures++primitive_results(fnm_loop second))(second_exports++second_results)[]
 (fnm_suffix second)[]]in
 let fast:=NormalizedDo joint_loop(fold_right NormalizedDo coarsened_normalized_yield publications)in
 let fallback:=NormalizedDo first_instruction(NormalizedDo second_instruction coarsened_normalized_yield)in
 let setup:=[coarsened_normalized_constant(fusion_ids_truth ids)(NormalizedInteger 1 Signless)1;
 fusion_normalized_export truth first(fusion_ids_first_exports ids);
 fusion_normalized_export truth second(fusion_ids_second_exports ids)]++checks in
 Some(NormalizedDo(coarsened_normalized_scope truth(fold_right NormalizedDo
 (NormalizedDo(fusion_normalized_result_if condition[]fast fallback)coarsened_normalized_yield)setup))
 (NormalizedDo(NormalizedPrimitiveInstruction barrier)after))
 |_,_,_,_=>None end end|_,_=>None end.
Definition fusion_normalized_function function:option normalized_function := match function_body function with
 |NormalizedRegion header(NormalizedDo(NormalizedPrimitiveInstruction seed)
 (NormalizedDo first(NormalizedDo second(NormalizedDo(NormalizedPrimitiveInstruction barrier)after))))=>
 match primitive_results seed with
 |[(truth,NormalizedInteger 1 Signless)]=>
 match fusion_normalized_phase(normalized_rewrite_fresh_base function)truth first second barrier after with
 |Some candidate=>Some{|function_operation:=function_operation function;function_symbol:=function_symbol function;
 function_parameters:=function_parameters function;function_returns:=function_returns function;
 function_region_count:=function_region_count function;function_extra_fields:=function_extra_fields function;
 function_operands:=function_operands function;function_results:=function_results function;
 function_workgroup:=function_workgroup function;function_private:=function_private function;
 function_attributes:=function_attributes function;function_body:=NormalizedRegion header(NormalizedDo(NormalizedPrimitiveInstruction seed)candidate)|}
 |None=>None end|_=>None end|_=>None end.
Definition fusion_normalized_source source:option normalized_module := match module_items source with
 |[GpuModuleItem gpu]=>match gpu_module_functions gpu with
 |[function]=>match fusion_normalized_function function with
 |Some candidate=>Some{|module_header:=module_header source;module_symbol:=module_symbol source;module_attributes:=module_attributes source;
 module_items:=[GpuModuleItem{|gpu_module_header:=gpu_module_header gpu;gpu_module_symbol:=gpu_module_symbol gpu;
 gpu_module_attributes:=gpu_module_attributes gpu;gpu_module_functions:=[candidate]|}]|}
 |None=>None end|_=>None end|_=>None end.
