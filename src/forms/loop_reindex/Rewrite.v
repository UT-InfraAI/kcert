(** Candidate construction for [loop.reindex] mode [split] (issue #1640).
    The candidate is the proved ordered-tile construction of [loop.tile_ordered]
    with the width policy raised from 64 to [reindex_split_width_limit]. The
    shared tiling proof needs only [0 < width] and the index-range side
    conditions that the source checker establishes. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar NormalizedTypes NormalizedPrimitive NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.problem Require Import PassInterface.
From Kcert.Analyses Require Import rewrite.NormalizedSourceRewrite rewrite.NormalizedMacroFreshening.
From Kcert.Forms.integer_operands Require Import Rewrite.
From Kcert.Forms.loop_tile_ordered Require Import Rewrite.
Import ListNotations.
Open Scope string_scope.
Open Scope Z_scope.
Open Scope list_scope.
(** Widest accepted group. L2_3 needs 128, 1024 and 8192. *)
Definition reindex_split_width_limit : Z := 1048576.
Definition reindex_split_selected (constants:list(nat*Z)) base width stride operation region following : option normalized_body:=
 match primitive_operands operation,region with
 |(lower,NormalizedIndex)::(upper,NormalizedIndex)::(step,NormalizedIndex)::initial,
  NormalizedRegion header body=>match normalized_block_arguments header with
  |(induction,NormalizedIndex)::arguments=>
   if String.eqb(primitive_name operation)"scf.for" && Nat.eqb(primitive_region_count operation)1 &&
    no_attributes(primitive_attributes operation) && Nat.eqb(normalized_block_count header)1 &&
    no_attributes(normalized_region_attributes header) &&
    Nat.eqb(List.length initial)(List.length arguments) &&
    Nat.eqb(List.length(primitive_results operation))(List.length arguments) &&
    (2<=?width) && (width<=?reindex_split_width_limit) &&(0<?stride)
   then
    let n:=List.length arguments in
    let types:=map snd arguments in
    let outer_args:=ordered_tile_bindings(base+16)%nat types in
    let group_args:=ordered_tile_bindings(base+16+n)%nat types in
    let group_results:=ordered_tile_bindings(base+16+2*n)%nat types in
    let inner_results:=ordered_tile_bindings(base+16+3*n)%nat types in
    let tail_results:=ordered_tile_bindings(base+16+4*n)%nat types in
    let inner_body:=fold_right NormalizedDo(fst(freshen_normalized_macro_body(base+16+5*n)%nat body))
     [normalized_rewrite_index_binary "arith.muli"(base+7)%nat(base+11)%nat(base+3)%nat;
      normalized_rewrite_index_binary "arith.addi"(base+8)%nat lower(base+7)%nat;
      normalized_rewrite_index_binary "arith.muli"(base+9)%nat(base+12)%nat step;
      normalized_rewrite_index_binary "arith.addi" induction(base+8)%nat(base+9)%nat]in
    let inner:=NormalizedForInstruction
     (ordered_tile_header base(base+2)%nat(base+1)%nat group_args inner_results)
     (NormalizedRegion(ordered_tile_block(((base+12)%nat,NormalizedIndex)::arguments))inner_body)in
    let groups:=NormalizedForInstruction
     (ordered_tile_header base(base+4)%nat(base+1)%nat outer_args group_results)
     (NormalizedRegion(ordered_tile_block(((base+11)%nat,NormalizedIndex)::group_args))
      (NormalizedDo inner(ordered_tile_yield inner_results)))in
    let tail:=NormalizedForInstruction
     (ordered_tile_header(base+6)%nat upper step group_results tail_results)
     (NormalizedRegion header body)in
    let controls:=
     [ordered_tile_constant base 0;ordered_tile_constant(base+1)%nat 1;
      ordered_tile_constant(base+2)%nat width;ordered_tile_constant(base+3)%nat(width*stride);
      normalized_rewrite_index_binary "arith.divui"(base+4)%nat upper(base+3)%nat;
      normalized_rewrite_index_binary "arith.muli"(base+13)%nat(base+4)%nat(base+3)%nat;
      normalized_rewrite_index_binary "arith.addi"(base+6)%nat lower(base+13)%nat]in
    let wrapper:=NormalizedForInstruction
     (ordered_tile_header lower step step initial(primitive_results operation))
     (NormalizedRegion(ordered_tile_block(((base+10)%nat,NormalizedIndex)::outer_args))
      (fold_right NormalizedDo(NormalizedDo groups(NormalizedDo tail(ordered_tile_yield tail_results)))controls))in
    Some(NormalizedDo wrapper following)

   else None
  |_=>None end
 |_,_=>None end.
Fixpoint reindex_split_region base width stride constants path(region:normalized_region){struct region}:option normalized_region:=
 match region with NormalizedRegion header body=>match reindex_split_body base width stride constants path body with
 |Some next=>Some(NormalizedRegion header next)|None=>None end end
with reindex_split_body base width stride constants path(body:normalized_body){struct body}:option normalized_body:=
 match body,path with
 |NormalizedDo(NormalizedForInstruction operation region)following,[0%nat]=>
  reindex_split_selected constants base width stride operation region following
 |NormalizedDo instruction following,0%nat::rest=>match reindex_split_instruction base width stride constants rest instruction with
  |Some next=>Some(NormalizedDo next following)|None=>None end
 |NormalizedDo instruction following,S position::rest=>match reindex_split_body base width stride
   (match instruction with NormalizedPrimitiveInstruction operation=>match normalized_rewrite_index_constant operation with Some binding=>binding::constants|None=>constants end|_=>constants end)
   (position::rest)following with
  |Some next=>Some(NormalizedDo instruction next)|None=>None end
 |_,_=>None end
with reindex_split_instruction base width stride constants path(instruction:normalized_instruction){struct instruction}:option normalized_instruction:=
 match instruction,path with
 |NormalizedForInstruction operation body,_::_=>match reindex_split_region base width stride constants path body with
  |Some next=>Some(NormalizedForInstruction operation next)|None=>None end
 |NormalizedIfInstruction operation yes no,0%nat::rest=>match reindex_split_region base width stride constants rest yes with
  |Some next=>Some(NormalizedIfInstruction operation next no)|None=>None end
 |NormalizedIfInstruction operation yes no,1%nat::rest=>match reindex_split_region base width stride constants rest no with
  |Some next=>Some(NormalizedIfInstruction operation yes next)|None=>None end
 |_,_=>None end.
Definition reindex_split_source parameters source:=
 match parameter_integers parameters,parameter_strings parameters,module_items source with
 |[0;width;stride],[],[GpuModuleItem gpu]=>match gpu_module_functions gpu with
 |[function]=>match reindex_split_region(normalized_rewrite_fresh_base function)width stride[](parameter_sites parameters)(function_body function)with
 |Some body=>Some{|module_header:=module_header source;module_symbol:=module_symbol source;module_attributes:=module_attributes source;
 module_items:=[GpuModuleItem{|gpu_module_header:=gpu_module_header gpu;gpu_module_symbol:=gpu_module_symbol gpu;
 gpu_module_attributes:=gpu_module_attributes gpu;gpu_module_functions:=[operand_function_body function body]|}]|}
 |None=>None end
 |_=>None end
 |_,_,_=>None end.
