(** Candidate construction for [loop.reindex] mode [coalesce] (issue #1640).
    A carry-free perfect nest [for i0 { for i1 { body } }] becomes a one-trip
    wrapper holding [t = A*B] and the flat loop
    [for i = lo to t step s { i0 = i / B; i1 = i mod B; body }].
    The construction is untrusted: the extension decodes the result and checks
    it against [coalesce_runtime_instruction]. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar NormalizedTypes NormalizedPrimitive NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.problem Require Import PassInterface.
From Kcert.Analyses Require Import rewrite.NormalizedSourceRewrite.
From Kcert.Forms.integer_operands Require Import Rewrite.
From Kcert.Forms.loop_tile_ordered Require Import Rewrite.
Import ListNotations.
Open Scope string_scope.
Open Scope list_scope.

Definition reindex_plain_loop (operation:normalized_primitive) header :=
 String.eqb(primitive_name operation)"scf.for"&&Nat.eqb(primitive_region_count operation)1&&
 no_attributes(primitive_attributes operation)&&Nat.eqb(normalized_block_count header)1&&
 no_attributes(normalized_region_attributes header)&&
 match primitive_results operation with []=>true|_=>false end.
Definition reindex_coalesce_selected (base:nat) operation region following : option normalized_body:=
 match primitive_operands operation,region with
 |[(lower,NormalizedIndex);(upper,NormalizedIndex);(step,NormalizedIndex)],NormalizedRegion header body=>
  match normalized_block_arguments header,body with
  |[(outer,NormalizedIndex)],NormalizedDo(NormalizedForInstruction inner_operation(NormalizedRegion inner_header inner_body))(NormalizedEnd _)=>
   match primitive_operands inner_operation,normalized_block_arguments inner_header with
   |[(_,NormalizedIndex);(inner_upper,NormalizedIndex);(_,NormalizedIndex)],[(inner,NormalizedIndex)]=>
    if reindex_plain_loop operation header&&reindex_plain_loop inner_operation inner_header then
     let flat:=NormalizedForInstruction
      (ordered_tile_header lower base step[][])
      (NormalizedRegion(ordered_tile_block[((base+1)%nat,NormalizedIndex)])
       (fold_right NormalizedDo inner_body
        [normalized_rewrite_index_binary "arith.divui" outer(base+1)%nat inner_upper;
         normalized_rewrite_index_binary "arith.remui" inner(base+1)%nat inner_upper]))in
     let wrapper:=NormalizedForInstruction
      (ordered_tile_header lower step step[][])
      (NormalizedRegion(ordered_tile_block[((base+2)%nat,NormalizedIndex)])
       (NormalizedDo(normalized_rewrite_index_binary "arith.muli" base upper inner_upper)
        (NormalizedDo flat(ordered_tile_yield[]))))in
     Some(NormalizedDo wrapper following)
    else None
   |_,_=>None end
  |_,_=>None end
 |_,_=>None end.

(** Apply a loop selection at a structured path (as for mode [split]). *)
Section At.
Context(select:normalized_primitive->normalized_region->normalized_body->option normalized_body).
Fixpoint reindex_at_region path(region:normalized_region){struct region}:option normalized_region:=
 match region with NormalizedRegion header body=>match reindex_at_body path body with
 |Some next=>Some(NormalizedRegion header next)|None=>None end end
with reindex_at_body path(body:normalized_body){struct body}:option normalized_body:=
 match body,path with
 |NormalizedDo(NormalizedForInstruction operation region)following,[0%nat]=>select operation region following
 |NormalizedDo instruction following,0%nat::rest=>match reindex_at_instruction rest instruction with
  |Some next=>Some(NormalizedDo next following)|None=>None end
 |NormalizedDo instruction following,S position::rest=>match reindex_at_body(position::rest)following with
  |Some next=>Some(NormalizedDo instruction next)|None=>None end
 |_,_=>None end
with reindex_at_instruction path(instruction:normalized_instruction){struct instruction}:option normalized_instruction:=
 match instruction,path with
 |NormalizedForInstruction operation body,_::_=>match reindex_at_region path body with
  |Some next=>Some(NormalizedForInstruction operation next)|None=>None end
 |NormalizedIfInstruction operation yes no,0%nat::rest=>match reindex_at_region rest yes with
  |Some next=>Some(NormalizedIfInstruction operation next no)|None=>None end
 |NormalizedIfInstruction operation yes no,1%nat::rest=>match reindex_at_region rest no with
  |Some next=>Some(NormalizedIfInstruction operation yes next)|None=>None end
 |_,_=>None end.
End At.

Definition reindex_at_source(select:nat->normalized_primitive->normalized_region->normalized_body->option normalized_body)
 parameters source:=
 match module_items source with
 |[GpuModuleItem gpu]=>match gpu_module_functions gpu with
 |[function]=>match reindex_at_region(select(normalized_rewrite_fresh_base function))(parameter_sites parameters)(function_body function)with
 |Some body=>Some{|module_header:=module_header source;module_symbol:=module_symbol source;module_attributes:=module_attributes source;
 module_items:=[GpuModuleItem{|gpu_module_header:=gpu_module_header gpu;gpu_module_symbol:=gpu_module_symbol gpu;
 gpu_module_attributes:=gpu_module_attributes gpu;gpu_module_functions:=[operand_function_body function body]|}]|}
 |None=>None end
 |_=>None end
 |_=>None end.
Definition reindex_coalesce_source parameters source:=
 match parameter_integers parameters,parameter_strings parameters with
 |[2%Z],[]=>reindex_at_source reindex_coalesce_selected parameters source
 |_,_=>None end.
