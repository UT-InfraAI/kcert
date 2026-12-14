(** * Propose one adjacent store move without changing SSA operands.
    Paths count decoded scalar instructions. Existing transport nodes stay
    intact. A separate checked consumer supplies all semantic premises. *)
From Stdlib Require Import Lists.List Strings.String.
From Kcert.Spec.ir Require Import NormalizedPrimitive NormalizedVector NormalizedPacket NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.problem Require Import PassInterface.
From Kcert.Forms.integer_operands Require Import Rewrite.
From Kcert.Spec.ir Require Import NormalizedMacro.
Import ListNotations.
Open Scope string_scope.
Definition swap_scalar_store body := match body with
  | NormalizedDo (NormalizedPrimitiveInstruction store) (NormalizedDo (NormalizedPrimitiveInstruction following) next)=>
      if String.eqb (primitive_name store) "memref.store" then
        Some (NormalizedDo (NormalizedPrimitiveInstruction following) (NormalizedDo (NormalizedPrimitiveInstruction store) next))
      else None
  | _=>None end.
Fixpoint store_rewrite_region path (region:normalized_region) {struct region} : option normalized_region :=
  match region with NormalizedRegion header body=>match store_rewrite_body path body with
    | Some next=>Some (NormalizedRegion header next) | None=>None end end
with store_rewrite_body path (body:normalized_body) {struct body} : option normalized_body := match path,body with
  | [0%nat],_=>swap_scalar_store body
  | 0%nat::position::rest,NormalizedDo (NormalizedForInstruction operation region) next=>
      match store_rewrite_region (position::rest) region with Some body=>Some (NormalizedDo (NormalizedForInstruction operation body) next) | None=>None end
  | S position::rest,NormalizedDo instruction next=>
      match store_rewrite_body (position::rest) next with Some following=>Some (NormalizedDo instruction following) | None=>None end
  | position::rest,NormalizedVectorDo transport next=>
      let count:=List.length (normalized_vector_expansion transport) in
      if Nat.leb count position then
        match store_rewrite_body ((position-count)%nat::rest) next with Some following=>Some (NormalizedVectorDo transport following) | None=>None end
      else None
  | position::rest,NormalizedPacketDo packet next=>
      let count:=List.length (fp16_packet_expansion packet) in
      if Nat.leb count position then
        match store_rewrite_body ((position-count)%nat::rest) next with Some following=>Some (NormalizedPacketDo packet following) | None=>None end
      else None
  | position::rest,NormalizedMacroDo packet next=>
      let count:=List.length (normalized_macro_expansion packet) in
      if Nat.leb count position then
        match store_rewrite_body ((position-count)%nat::rest) next with Some following=>Some (NormalizedMacroDo packet following) | None=>None end
      else None
  | _,_=>None end.
Definition store_rewrite_source parameters source :=
  match parameter_integers parameters,parameter_strings parameters,module_items source with
  | [],[],[GpuModuleItem gpu]=>match gpu_module_functions gpu with [function]=>
      match store_rewrite_region (parameter_sites parameters) (function_body function) with
      | Some body=>Some {|module_header:=module_header source;module_symbol:=module_symbol source;
          module_attributes:=module_attributes source;module_items:=[GpuModuleItem
            {|gpu_module_header:=gpu_module_header gpu;gpu_module_symbol:=gpu_module_symbol gpu;
              gpu_module_attributes:=gpu_module_attributes gpu;
              gpu_module_functions:=[operand_function_body function body]|}]|}
      | None=>None end | _=>None end
  | _,_,_=>None end.
