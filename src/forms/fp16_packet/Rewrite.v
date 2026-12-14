(** * Propose canonical scalar packet packing at a normalized source path.
    The source-step checker proves the decoded computation is unchanged.
    Paths count decoded scalar instructions, including existing transport expansions.
    This rewrite does not move instructions or generate new scalar work. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import FloatingValue NormalizedTypes NormalizedPrimitive NormalizedVector
  NormalizedPacket NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.problem Require Import PassInterface.
From Kcert.Forms.integer_operands Require Import Rewrite.
From Kcert.Spec.ir Require Import NormalizedMacro.
Import ListNotations.
Open Scope string_scope.

Fixpoint packet_take_primitives count body := match count with
  | O=>Some ([],body)
  | S rest=>match body with
    | NormalizedDo (NormalizedPrimitiveInstruction operation) next=>
        match packet_take_primitives rest next with Some (operations,last)=>Some (operation::operations,last) | None=>None end
    | _=>None end end.
Definition packet_scalar_lane mode operation := match mode,primitive_name operation,primitive_operands operation,primitive_results operation with
  | NormalizedVectorLoad,name,[(_,ty);(_,NormalizedIndex)],[(value,NormalizedFloating format)]=>
      if String.eqb name "memref.load" && floating_format_eqb format (fp16_packet_format ty) then Some value else None
  | NormalizedVectorStore,name,[(value,NormalizedFloating format);(_,ty);(_,NormalizedIndex)],[]=>
      if String.eqb name "memref.store" && floating_format_eqb format (fp16_packet_format ty) then Some value else None
  | _,_,_,_=>None end.
Fixpoint packet_scalar_lanes mode operations := match operations with
  | []=>Some []
  | operation::rest=>match packet_scalar_lane mode operation,packet_scalar_lanes mode rest with
    | Some value,Some values=>Some (value::values) | _,_=>None end end.
Definition packet_from_primitives operations := match operations with
  | first::_=>match primitive_results first,skipn 14 operations with
    | [(fresh,NormalizedIndex)],memory::rest=>
        let mode:=if String.eqb (primitive_name memory) "memref.load" then NormalizedVectorLoad else NormalizedVectorStore in
        let operands:=match mode with NormalizedVectorLoad=>primitive_operands memory | NormalizedVectorStore=>tl (primitive_operands memory) end in
        match operands,packet_scalar_lanes mode (memory::rest) with
        | [(view,ty);(index,NormalizedIndex)],Some lanes=>
            let packet:={|fp16_packet_mode:=mode;fp16_packet_view:=view;fp16_packet_view_type:=ty;
              fp16_packet_index:=index;fp16_packet_lanes:=lanes;fp16_packet_fresh_base:=fresh|} in
            if fp16_packet_shapeb packet then Some packet else None
        | _,_=>None end
    | _,_=>None end
  | _=>None end.
Definition pack_scalar_packet body := match packet_take_primitives 22 body with
  | Some (operations,next)=>match packet_from_primitives operations with
    | Some packet=>Some (NormalizedPacketDo packet next) | None=>None end
  | None=>None end.
Fixpoint packet_rewrite_region path (region:normalized_region) {struct region} : option normalized_region :=
  match region with NormalizedRegion header body=>match packet_rewrite_body path body with
    | Some next=>Some (NormalizedRegion header next) | None=>None end end
with packet_rewrite_body path (body:normalized_body) {struct body} : option normalized_body := match path,body with
  | [0%nat],_=>pack_scalar_packet body
  | 0%nat::position::rest,NormalizedDo (NormalizedForInstruction operation region) next=>
      match packet_rewrite_region (position::rest) region with Some body=>Some (NormalizedDo (NormalizedForInstruction operation body) next) | None=>None end
  | S position::rest,NormalizedDo instruction next=>
      match packet_rewrite_body (position::rest) next with Some following=>Some (NormalizedDo instruction following) | None=>None end
  | position::rest,NormalizedVectorDo transport next=>
      let count:=List.length (normalized_vector_expansion transport) in
      if Nat.leb count position then
        match packet_rewrite_body ((position-count)%nat::rest) next with Some following=>Some (NormalizedVectorDo transport following) | None=>None end
      else None
  | position::rest,NormalizedPacketDo packet next=>
      let count:=List.length (fp16_packet_expansion packet) in
      if Nat.leb count position then
        match packet_rewrite_body ((position-count)%nat::rest) next with Some following=>Some (NormalizedPacketDo packet following) | None=>None end
      else None
  | position::rest,NormalizedMacroDo packet next=>
      let count:=List.length (normalized_macro_expansion packet) in
      if Nat.leb count position then
        match packet_rewrite_body ((position-count)%nat::rest) next with Some following=>Some (NormalizedMacroDo packet following) | None=>None end
      else None
  | _,_=>None end.
Definition packet_rewrite_source parameters source := match parameter_integers parameters,parameter_strings parameters,module_items source with
  | [width],[],[GpuModuleItem gpu]=>if Z.eqb width 8 then match gpu_module_functions gpu with
    | [function]=>match packet_rewrite_region (parameter_sites parameters) (function_body function) with
      | Some body=>Some {|module_header:=module_header source;module_symbol:=module_symbol source;
          module_attributes:=module_attributes source;module_items:=[GpuModuleItem
            {|gpu_module_header:=gpu_module_header gpu;gpu_module_symbol:=gpu_module_symbol gpu;
              gpu_module_attributes:=gpu_module_attributes gpu;
              gpu_module_functions:=[operand_function_body function body]|}]|}
      | None=>None end
    | _=>None end else None
  | _,_,_=>None end.
