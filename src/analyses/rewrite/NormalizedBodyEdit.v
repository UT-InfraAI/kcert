(** Finite body edits use scalar-expansion positions and keep atomic macros. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From Kcert.Spec.ir Require Import NormalizedPrimitive NormalizedVector NormalizedPacket NormalizedMacro NormalizedStructured NormalizedDeclarations.
From Kcert.Analyses Require Import rewrite.NormalizedFunctionBody.
Import ListNotations.

Fixpoint normalized_edit_region(edit:normalized_body->option normalized_body)(path:list nat)(region:normalized_region){struct region}:option normalized_region:=
 match region with NormalizedRegion header body=>match normalized_edit_body edit path body with
 |Some next=>Some(NormalizedRegion header next)|None=>None end end
with normalized_edit_body(edit:normalized_body->option normalized_body)(path:list nat)(body:normalized_body){struct body}:option normalized_body:=
 match path,body with
 |[0%nat],_=>edit body
 |0%nat::rest,NormalizedDo instruction following=>match normalized_edit_instruction edit rest instruction with
  |Some next=>Some(NormalizedDo next following)|None=>None end
 |S position::rest,NormalizedDo instruction following=>match normalized_edit_body edit(position::rest)following with
  |Some next=>Some(NormalizedDo instruction next)|None=>None end
 |position::rest,NormalizedVectorDo transport following=>let count:=List.length(normalized_vector_expansion transport)in
  if Nat.leb count position then match normalized_edit_body edit((position-count)%nat::rest)following with
   |Some next=>Some(NormalizedVectorDo transport next)|None=>None end else None
 |position::rest,NormalizedPacketDo packet following=>let count:=List.length(fp16_packet_expansion packet)in
  if Nat.leb count position then match normalized_edit_body edit((position-count)%nat::rest)following with
   |Some next=>Some(NormalizedPacketDo packet next)|None=>None end else None
 |position::rest,NormalizedMacroDo macro following=>let count:=List.length(normalized_macro_expansion macro)in
  if Nat.leb count position then match normalized_edit_body edit((position-count)%nat::rest)following with
   |Some next=>Some(NormalizedMacroDo macro next)|None=>None end else None
 |_,_=>None end
with normalized_edit_instruction(edit:normalized_body->option normalized_body)(path:list nat)(instruction:normalized_instruction){struct instruction}:option normalized_instruction:=
 match instruction,path with
 |NormalizedForInstruction operation body,_::_=>match normalized_edit_region edit path body with
  |Some next=>Some(NormalizedForInstruction operation next)|None=>None end
 |NormalizedIfInstruction operation yes no,0%nat::rest=>match normalized_edit_region edit rest yes with
  |Some next=>Some(NormalizedIfInstruction operation next no)|None=>None end
 |NormalizedIfInstruction operation yes no,1%nat::rest=>match normalized_edit_region edit rest no with
  |Some next=>Some(NormalizedIfInstruction operation yes next)|None=>None end
 |_,_=>None end.
Definition normalized_edit_source(edit:normalized_function->normalized_body->option normalized_body)path source:=match module_items source with
 |[GpuModuleItem gpu]=>match gpu_module_functions gpu with
 |[function]=>match normalized_edit_region(edit function)path(function_body function)with
  |Some body=>Some{|module_header:=module_header source;module_symbol:=module_symbol source;module_attributes:=module_attributes source;
    module_items:=[GpuModuleItem{|gpu_module_header:=gpu_module_header gpu;gpu_module_symbol:=gpu_module_symbol gpu;
     gpu_module_attributes:=gpu_module_attributes gpu;gpu_module_functions:=[operand_function_body function body]|}]|}
  |None=>None end|_=>None end|_=>None end.
