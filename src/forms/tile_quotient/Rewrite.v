(** Propose quotient factoring in a canonical ordered tile. Decoded equality
    and the finite local checker certify every accepted proposal. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar NormalizedTypes NormalizedPrimitive NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.problem Require Import PassInterface.
From Kcert.Analyses Require Import rewrite.NormalizedSourceRewrite.
From Kcert.Forms.integer_operands Require Import Rewrite.
Import ListNotations.
Open Scope string_scope.
Open Scope Z_scope.
Open Scope list_scope.
Definition quotient_normalized_primitive row divisor group zero operation:=
 match primitive_operands operation,primitive_results operation with
 |[(first,NormalizedIndex);(second,NormalizedIndex)],[(result,NormalizedIndex)]=>
 if String.eqb(primitive_name operation)"arith.divui"&&Nat.eqb first row&&Nat.eqb second divisor&&
 no_attributes(primitive_attributes operation)&&Nat.eqb(primitive_region_count operation)0
 then match normalized_rewrite_index_binary "arith.addi" result group zero with
 |NormalizedPrimitiveInstruction next=>next|_=>operation end else operation
 |_,_=>operation end.
Fixpoint quotient_normalized_flat row divisor group zero body:=match body with
 |NormalizedEnd operation=>NormalizedEnd operation
 |NormalizedDo(NormalizedPrimitiveInstruction operation)following=>
 NormalizedDo(NormalizedPrimitiveInstruction(quotient_normalized_primitive row divisor group zero operation))
 (quotient_normalized_flat row divisor group zero following)
 |_=>body end.
Fixpoint quotient_under_prefix count(row divisor group zero:nat)body:option normalized_body:=match count,body with
 |O,_=>Some(quotient_normalized_flat row divisor group zero body)
 |S count,NormalizedDo instruction following=>match quotient_under_prefix count row divisor group zero following with
 |Some next=>Some(NormalizedDo instruction next)|None=>None end|_,_=>None end.
Definition quotient_inner base divisor row instruction:=match instruction with
 |NormalizedForInstruction operation(NormalizedRegion header body)=>
 match quotient_under_prefix 4 row divisor(base+11)%nat base body with
 |Some next=>Some(NormalizedForInstruction operation(NormalizedRegion header next))|None=>None end
 |_=>None end.
Definition quotient_group base divisor row instruction:=match instruction with
 |NormalizedForInstruction operation(NormalizedRegion header(NormalizedDo inner following))=>
 match quotient_inner base divisor row inner with
 |Some next=>Some(NormalizedForInstruction operation(NormalizedRegion header(NormalizedDo next following)))|None=>None end
 |_=>None end.
Definition quotient_groups_tail base divisor body:=match body with
 |NormalizedDo groups(NormalizedDo(NormalizedForInstruction tail_operation(NormalizedRegion tail_header tail_body))following)=>
 match normalized_block_arguments tail_header with
 |(row,NormalizedIndex)::_=>match quotient_group base divisor row groups with
 |Some next=>Some(NormalizedDo next(NormalizedDo(NormalizedForInstruction tail_operation(NormalizedRegion tail_header tail_body))following))
 |None=>None end|_=>None end
 |_=>None end.
Fixpoint quotient_control_prefix count base divisor body:=match count,body with
 |O,_=>quotient_groups_tail base divisor body
 |S count,NormalizedDo instruction following=>match quotient_control_prefix count base divisor following with
 |Some next=>Some(NormalizedDo instruction next)|None=>None end|_,_=>None end.
Definition quotient_selected divisor operation region following:=match region with
 |NormalizedRegion header body=>match normalized_block_arguments header with
 |(wrapper,NormalizedIndex)::_=>if Nat.leb 10 wrapper then
 match quotient_control_prefix 7(wrapper-10)%nat divisor body with
 |Some next=>Some(NormalizedDo(NormalizedForInstruction operation(NormalizedRegion header next))following)
 |None=>None end else None
 |_=>None end end.
Fixpoint quotient_region divisor path(region:normalized_region){struct region}:option normalized_region:=
 match region with NormalizedRegion header body=>match quotient_body divisor path body with
 |Some next=>Some(NormalizedRegion header next)|None=>None end end
with quotient_body divisor path(body:normalized_body){struct body}:option normalized_body:=
 match body,path with
 |NormalizedDo(NormalizedForInstruction operation region)following,[0%nat]=>
  quotient_selected divisor operation region following
 |NormalizedDo instruction following,0%nat::rest=>match quotient_instruction divisor rest instruction with
  |Some next=>Some(NormalizedDo next following)|None=>None end
 |NormalizedDo instruction following,S position::rest=>match quotient_body divisor(position::rest)following with
  |Some next=>Some(NormalizedDo instruction next)|None=>None end
 |_,_=>None end
with quotient_instruction divisor path(instruction:normalized_instruction){struct instruction}:option normalized_instruction:=
 match instruction,path with
 |NormalizedForInstruction operation body,_::_=>match quotient_region divisor path body with
  |Some next=>Some(NormalizedForInstruction operation next)|None=>None end
 |NormalizedIfInstruction operation yes no,0%nat::rest=>match quotient_region divisor rest yes with
  |Some next=>Some(NormalizedIfInstruction operation next no)|None=>None end
 |NormalizedIfInstruction operation yes no,1%nat::rest=>match quotient_region divisor rest no with
  |Some next=>Some(NormalizedIfInstruction operation yes next)|None=>None end
 |_,_=>None end.
Definition tile_quotient_source parameters source:=
 match parameter_integers parameters,parameter_strings parameters,module_items source with
 |[width;stride;divisor],[],[GpuModuleItem gpu]=>if (0<=?divisor)then match gpu_module_functions gpu with
 |[function]=>match quotient_region(Z.to_nat divisor)(parameter_sites parameters)(function_body function)with
 |Some body=>Some{|module_header:=module_header source;module_symbol:=module_symbol source;module_attributes:=module_attributes source;
 module_items:=[GpuModuleItem{|gpu_module_header:=gpu_module_header gpu;gpu_module_symbol:=gpu_module_symbol gpu;
 gpu_module_attributes:=gpu_module_attributes gpu;gpu_module_functions:=[operand_function_body function body]|}]|}
 |None=>None end|_=>None end else None
 |_,_,_=>None end.
