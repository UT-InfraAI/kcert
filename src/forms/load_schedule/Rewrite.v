(** * Propose one adjacent load move without changing SSA operands.
    Paths count decoded scalar instructions. Existing transport nodes stay
    intact. The checked consumer supplies SSA independence and refinement. *)
From Stdlib Require Import Lists.List Strings.String.
From Kcert.Spec.ir Require Import NormalizedPrimitive NormalizedVector NormalizedPacket NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.problem Require Import PassInterface.
From Kcert.Forms.integer_operands Require Import Rewrite.
From Kcert.Spec.ir Require Import NormalizedMacro.
Import ListNotations.
Open Scope string_scope.
Definition swap_scalar_readonly (load_only:bool) body := match body with
  | NormalizedDo (NormalizedPrimitiveInstruction previous) (NormalizedDo (NormalizedPrimitiveInstruction following) next)=>
      if (if load_only then String.eqb (primitive_name following) "memref.load" else true) then
        Some (NormalizedDo (NormalizedPrimitiveInstruction following) (NormalizedDo (NormalizedPrimitiveInstruction previous) next))
      else None
  | _=>None end.
Fixpoint readonly_rewrite_region load_only path (region:normalized_region) {struct region} : option normalized_region :=
  match region with NormalizedRegion header body=>match readonly_rewrite_body load_only path body with
    | Some next=>Some (NormalizedRegion header next) | None=>None end end
with readonly_rewrite_body load_only path (body:normalized_body) {struct body} : option normalized_body := match path,body with
  | [0%nat],_=>swap_scalar_readonly load_only body
  | 0%nat::position::rest,NormalizedDo (NormalizedForInstruction operation region) next=>
      match readonly_rewrite_region load_only (position::rest) region with Some body=>Some (NormalizedDo (NormalizedForInstruction operation body) next) | None=>None end
  | 0%nat::0%nat::rest,NormalizedDo(NormalizedIfInstruction operation yes no)next=>
      match readonly_rewrite_region load_only rest yes with
      |Some changed=>Some(NormalizedDo(NormalizedIfInstruction operation changed no)next)|None=>None end
  | 0%nat::1%nat::rest,NormalizedDo(NormalizedIfInstruction operation yes no)next=>
      match readonly_rewrite_region load_only rest no with
      |Some changed=>Some(NormalizedDo(NormalizedIfInstruction operation yes changed)next)|None=>None end
  | S position::rest,NormalizedDo instruction next=>
      match readonly_rewrite_body load_only (position::rest) next with Some following=>Some (NormalizedDo instruction following) | None=>None end
  | position::rest,NormalizedVectorDo transport next=>
      let count:=List.length (normalized_vector_expansion transport) in
      if Nat.leb count position then
        match readonly_rewrite_body load_only ((position-count)%nat::rest) next with Some following=>Some (NormalizedVectorDo transport following) | None=>None end
      else None
  | position::rest,NormalizedPacketDo packet next=>
      let count:=List.length (fp16_packet_expansion packet) in
      if Nat.leb count position then
        match readonly_rewrite_body load_only ((position-count)%nat::rest) next with Some following=>Some (NormalizedPacketDo packet following) | None=>None end
      else None
  | position::rest,NormalizedMacroDo packet next=>
      let count:=List.length (normalized_macro_expansion packet) in
      if Nat.leb count position then
        match readonly_rewrite_body load_only ((position-count)%nat::rest) next with Some following=>Some (NormalizedMacroDo packet following) | None=>None end
      else None
  | _,_=>None end.
Definition readonly_rewrite_source load_only parameters source :=
  match parameter_integers parameters,parameter_strings parameters,module_items source with
  | [],[],[GpuModuleItem gpu]=>match gpu_module_functions gpu with [function]=>
      match readonly_rewrite_region load_only (parameter_sites parameters) (function_body function) with
      | Some body=>Some {|module_header:=module_header source;module_symbol:=module_symbol source;
          module_attributes:=module_attributes source;module_items:=[GpuModuleItem
            {|gpu_module_header:=gpu_module_header gpu;gpu_module_symbol:=gpu_module_symbol gpu;
              gpu_module_attributes:=gpu_module_attributes gpu;
              gpu_module_functions:=[operand_function_body function body]|}]|}
      | None=>None end | _=>None end
  | _,_,_=>None end.

Definition load_rewrite_source := readonly_rewrite_source true.
Definition sequence_rewrite_source := readonly_rewrite_source false.
