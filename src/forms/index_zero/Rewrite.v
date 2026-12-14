(** * Propose a rank-one memory index replacement by an existing SSA value.
    The semantic consumer derives exact equality from the source prefix.
    Paths retain decoded positions across existing transport expansions. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From Kcert.Spec.ir Require Import NormalizedPrimitive NormalizedVector NormalizedPacket NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.problem Require Import PassInterface.
From Kcert.Forms.integer_operands Require Import Rewrite.
From Kcert.Spec.ir Require Import NormalizedMacro.
Import ListNotations.
Open Scope string_scope.
Definition index_primitive_operands primitive operands :=
  {|primitive_name:=primitive_name primitive;primitive_operands:=operands;
    primitive_results:=primitive_results primitive;primitive_attributes:=primitive_attributes primitive;
    primitive_region_count:=primitive_region_count primitive;primitive_static_site:=primitive_static_site primitive|}.
Definition replace_zero_memory_index replacement body := match body with
  | NormalizedDo (NormalizedPrimitiveInstruction primitive) next=>
      match primitive_name primitive,primitive_operands primitive with
      | "memref.load",[view;(index,ty)]=>if Nat.eqb index replacement then None else
          Some (NormalizedDo (NormalizedPrimitiveInstruction (index_primitive_operands primitive [view;(replacement,ty)])) next)
      | "memref.store",[value;view;(index,ty)]=>if Nat.eqb index replacement then None else
          Some (NormalizedDo (NormalizedPrimitiveInstruction (index_primitive_operands primitive [value;view;(replacement,ty)])) next)
      | _,_=>None end
  | _=>None end.
Fixpoint zero_index_rewrite_region replacement path (region:normalized_region) {struct region} : option normalized_region :=
  match region with NormalizedRegion header body=>match zero_index_rewrite_body replacement path body with
    | Some next=>Some (NormalizedRegion header next) | None=>None end end
with zero_index_rewrite_body replacement path (body:normalized_body) {struct body} : option normalized_body := match path,body with
  | [0%nat],_=>replace_zero_memory_index replacement body
  | 0%nat::position::rest,NormalizedDo (NormalizedForInstruction operation region) next=>
      match zero_index_rewrite_region replacement (position::rest) region with
        Some body=>Some (NormalizedDo (NormalizedForInstruction operation body) next) | None=>None end
  | S position::rest,NormalizedDo instruction next=>
      match zero_index_rewrite_body replacement (position::rest) next with
        Some following=>Some (NormalizedDo instruction following) | None=>None end
  | position::rest,NormalizedVectorDo transport next=>
      let count:=List.length (normalized_vector_expansion transport) in
      if Nat.leb count position then
        match zero_index_rewrite_body replacement ((position-count)%nat::rest) next with
          Some following=>Some (NormalizedVectorDo transport following) | None=>None end else None
  | position::rest,NormalizedPacketDo packet next=>
      let count:=List.length (fp16_packet_expansion packet) in
      if Nat.leb count position then
        match zero_index_rewrite_body replacement ((position-count)%nat::rest) next with
          Some following=>Some (NormalizedPacketDo packet following) | None=>None end else None
  | position::rest,NormalizedMacroDo packet next=>
      let count:=List.length (normalized_macro_expansion packet) in
      if Nat.leb count position then
        match zero_index_rewrite_body replacement ((position-count)%nat::rest) next with
          Some following=>Some (NormalizedMacroDo packet following) | None=>None end else None
  | _,_=>None end.
Definition zero_index_rewrite_source parameters source :=
  match parameter_integers parameters,parameter_strings parameters,module_items source with
  | [replacement],[],[GpuModuleItem gpu]=>if (replacement <? 0)%Z then None else
      match gpu_module_functions gpu with [function]=>
        match zero_index_rewrite_region (Z.to_nat replacement) (parameter_sites parameters) (function_body function) with
        | Some body=>Some {|module_header:=module_header source;module_symbol:=module_symbol source;
            module_attributes:=module_attributes source;module_items:=[GpuModuleItem
              {|gpu_module_header:=gpu_module_header gpu;gpu_module_symbol:=gpu_module_symbol gpu;
                gpu_module_attributes:=gpu_module_attributes gpu;
                gpu_module_functions:=[operand_function_body function body]|}]|}
        | None=>None end | _=>None end
  | _,_,_=>None end.
