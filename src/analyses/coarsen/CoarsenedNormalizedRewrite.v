(** Normalized syntax proposal for exact virtual-participant coarsening.
    A registered consumer must check the actual decoded candidate against the
    source-derived phase program and construct its collective certificate. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar NormalizedTypes NormalizedPrimitive NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.target Require Import Launch.
From Kcert.Analyses Require Import rewrite.NormalizedSourceRewrite coarsen.CoarsenedLaunch.
Import ListNotations.
Open Scope string_scope.
Open Scope Z_scope.
Open Scope list_scope.

Definition coarsened_normalized_primitive site name operands results attributes regions:normalized_primitive:=
 {|primitive_name:=name;primitive_operands:=operands;primitive_results:=results;primitive_attributes:=attributes;
 primitive_region_count:=regions;primitive_static_site:=N.of_nat site|}.
Definition coarsened_normalized_constant id typ value:=NormalizedPrimitiveInstruction
 (coarsened_normalized_primitive id "arith.constant"[][(id,typ)][("value",IntegerLiteral value typ)]0).
Definition coarsened_normalized_yield:=NormalizedEnd(coarsened_normalized_primitive 0 "scf.yield"[][][]0).
Definition coarsened_normalized_return:=NormalizedEnd(coarsened_normalized_primitive 0 "gpu.return"[][][]0).
Definition coarsened_normalized_region body:=NormalizedRegion
 {|normalized_block_count:=1;normalized_block_arguments:=[];normalized_region_attributes:=[]|}body.
Definition coarsened_normalized_scope truth body:=NormalizedIfInstruction
 (coarsened_normalized_primitive truth "scf.if"[(truth,NormalizedInteger 1 Signless)][][]2)
 (coarsened_normalized_region body)(coarsened_normalized_region coarsened_normalized_yield).
Definition coarsened_normalized_pure operation:=
 existsb(String.eqb(primitive_name operation))
 ["arith.constant";"arith.addi";"arith.subi";"arith.muli";"arith.divui";"arith.remui";
 "arith.andi";"arith.ori";"arith.xori";"arith.shli";"arith.shrui";"arith.shrsi";
 "arith.cmpi";"arith.select";"arith.index_castui";"arith.index_cast";"arith.extui";
 "arith.extsi";"arith.trunci";"arith.sitofp";"arith.uitofp";
 "arith.extf";"arith.truncf";"arith.addf";"arith.subf";"arith.mulf";"arith.divf";
 "arith.cmpf";"math.fma";"gpu.thread_id";"gpu.block_id";"gpu.block_dim";"gpu.grid_dim"].
Fixpoint coarsened_normalized_split_setup body:=match body with
 |NormalizedDo(NormalizedPrimitiveInstruction operation)tail=>if coarsened_normalized_pure operation then
 let '(prefix,following):=coarsened_normalized_split_setup tail in
 (NormalizedPrimitiveInstruction operation::prefix,following)else([],body)
 |_ =>([],body)end.
Fixpoint coarsened_normalized_split_barrier body:option(list normalized_instruction*normalized_primitive*normalized_body):=
 match body with
 |NormalizedDo(NormalizedPrimitiveInstruction operation)tail=>
 if String.eqb(primitive_name operation)"gpu.barrier"then Some([],operation,tail)
 else match coarsened_normalized_split_barrier tail with
 |Some(prefix,barrier,following)=>Some(NormalizedPrimitiveInstruction operation::prefix,barrier,following)|None=>None end
 |NormalizedDo instruction tail=>match coarsened_normalized_split_barrier tail with
 |Some(prefix,barrier,following)=>Some(instruction::prefix,barrier,following)|None=>None end
 |_=>None end.
Fixpoint coarsened_normalized_local_exit body:=match body with
 |NormalizedEnd _=>coarsened_normalized_yield
 |NormalizedDo instruction next=>NormalizedDo instruction(coarsened_normalized_local_exit next)
 |NormalizedVectorDo transport next=>NormalizedVectorDo transport(coarsened_normalized_local_exit next)
 |NormalizedPacketDo packet next=>NormalizedPacketDo packet(coarsened_normalized_local_exit next)
 |NormalizedMacroDo packet next=>NormalizedMacroDo packet(coarsened_normalized_local_exit next)
end.
Definition coarsened_normalized_query original virtual zero instruction:=match instruction with
 |NormalizedPrimitiveInstruction operation=>match primitive_results operation,primitive_attributes operation with
 |[(id,NormalizedIndex)],[(dimension,DimensionAttribute AxisX)]=>
 if String.eqb dimension "dimension"then
 if String.eqb(primitive_name operation)"gpu.thread_id"then
 normalized_rewrite_index_binary "arith.addi"id virtual zero
 else if String.eqb(primitive_name operation)"gpu.block_dim"then
 coarsened_normalized_constant id NormalizedIndex(dim_x(launch_block original))else instruction
 else instruction
 |_,_=>instruction end|_=>instruction end.
Definition coarsened_normalized_member factor original bound member prefix body:=
 coarsened_normalized_scope bound
 (fold_right NormalizedDo
 (NormalizedDo(coarsened_normalized_scope bound
 (fold_right NormalizedDo body(map(coarsened_normalized_query original(bound+5)%nat(bound+6)%nat)prefix)))
 coarsened_normalized_yield)
 [coarsened_normalized_constant(bound+1)%nat NormalizedIndex factor;
 coarsened_normalized_constant(bound+2)%nat NormalizedIndex(Z.of_nat member);
 normalized_rewrite_gpu_query "gpu.thread_id"(bound+3)%nat;
 normalized_rewrite_index_binary "arith.muli"(bound+4)%nat(bound+3)%nat(bound+1)%nat;
 normalized_rewrite_index_binary "arith.addi"(bound+5)%nat(bound+4)%nat(bound+2)%nat;
 coarsened_normalized_constant(bound+6)%nat NormalizedIndex 0]).
Definition coarsened_normalized_phase factor original bound prefix before barrier after:=
 NormalizedDo(coarsened_normalized_constant bound(NormalizedInteger 1 Signless)1)
 (fold_right NormalizedDo
 (NormalizedDo(NormalizedPrimitiveInstruction barrier)
 (fold_right NormalizedDo coarsened_normalized_return
 (map(fun member=>coarsened_normalized_member factor original bound member prefix(coarsened_normalized_local_exit after))
 (seq 0(Z.to_nat factor)))))
 (map(fun member=>coarsened_normalized_member factor original bound member prefix
 (fold_right NormalizedDo coarsened_normalized_yield before))(seq 0(Z.to_nat factor)))).
Definition coarsened_normalized_function factor original function:option normalized_function:=
 match function_private function,function_body function with
 |[],NormalizedRegion header body=>
 let '(prefix,rest):=coarsened_normalized_split_setup body in
 match coarsened_normalized_split_barrier rest with
 |Some(before,barrier,after)=>Some(normalized_rewrite_replace_function function(coarsened_launch factor original)
 (NormalizedRegion header(coarsened_normalized_phase factor original(normalized_rewrite_fresh_base function)
 prefix before barrier after)))|None=>None end
 |_,_=>None end.
Definition coarsened_normalized_source factor original source:option normalized_module:=match module_items source with
 |[GpuModuleItem gpu]=>match gpu_module_functions gpu with
 |[function]=>match coarsened_normalized_function factor original function with
 |Some candidate=>Some{|module_header:=module_header source;module_symbol:=module_symbol source;
 module_attributes:=module_attributes source;module_items:=[GpuModuleItem
 {|gpu_module_header:=gpu_module_header gpu;gpu_module_symbol:=gpu_module_symbol gpu;
 gpu_module_attributes:=gpu_module_attributes gpu;gpu_module_functions:=[candidate]|}]|}
 |None=>None end|_=>None end|_=>None end.

Theorem coarsened_normalized_function_interface:forall factor original function candidate,
 coarsened_normalized_function factor original function=Some candidate->
 function_parameters candidate=function_parameters function/\function_returns candidate=function_returns function/\
 function_symbol candidate=function_symbol function/\function_workgroup candidate=function_workgroup function/\
 function_private candidate=[]/\function_private function=[].
Proof.
 intros factor original function candidate Proposed;unfold coarsened_normalized_function in Proposed.
 destruct(function_private function)as[|private rest]eqn:Private;[|discriminate].
 destruct(function_body function)as[header body].
 destruct(coarsened_normalized_split_setup body)as[prefix remaining].
 destruct(coarsened_normalized_split_barrier remaining)as[[[before barrier]after]|];[|discriminate].
 injection Proposed as <-;cbn[normalized_rewrite_replace_function];repeat split;assumption||reflexivity.
Qed.
Theorem coarsened_normalized_member_is_scoped:forall factor original bound member prefix body,
 exists yes no,coarsened_normalized_member factor original bound member prefix body=
 NormalizedIfInstruction(coarsened_normalized_primitive bound "scf.if"[(bound,NormalizedInteger 1 Signless)][][]2)yes no.
Proof. intros;repeat eexists. Qed.
