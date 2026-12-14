(** * Structural operand rewrites at deterministic instruction paths.
    Paths count instructions from zero and descend into a loop body.
    Unsupported paths and instructions have no rewrite. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From Kcert.Spec.ir Require Import NormalizedPrimitive NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.problem Require Import PassInterface.
From Kcert.Analyses Require Export rewrite.NormalizedFunctionBody.
Import ListNotations.
Open Scope string_scope.
Definition swap_primitive opcode operation :=
  if String.eqb (primitive_name operation) opcode then
    match primitive_operands operation with [lhs;rhs]=>
      if Nat.eqb (fst lhs) (fst rhs) then None else
      Some {|primitive_name:=primitive_name operation;primitive_operands:=[rhs;lhs];
        primitive_results:=primitive_results operation;primitive_attributes:=primitive_attributes operation;
        primitive_region_count:=primitive_region_count operation;primitive_static_site:=primitive_static_site operation|}
    | _=>None end else None.
Fixpoint rewrite_operand_region opcode path (region:normalized_region) {struct region} : option normalized_region :=
  match region with NormalizedRegion header body=>
    match rewrite_operand_body opcode path body with Some next=>Some (NormalizedRegion header next) | None=>None end end
with rewrite_operand_body opcode path (body:normalized_body) {struct body} : option normalized_body :=
  match body,path with
  | NormalizedDo instruction following,0::rest=>
      match rewrite_operand_instruction opcode rest instruction with
      | Some next=>Some (NormalizedDo next following) | None=>None end
  | NormalizedDo instruction following,S index::rest=>
      match rewrite_operand_body opcode (index::rest) following with
      | Some next=>Some (NormalizedDo instruction next) | None=>None end
  | _,_=>None end
with rewrite_operand_instruction opcode path (instruction:normalized_instruction) {struct instruction} : option normalized_instruction :=
  match instruction,path with
  | NormalizedPrimitiveInstruction operation,[]=>
      match swap_primitive opcode operation with Some next=>Some (NormalizedPrimitiveInstruction next) | None=>None end
  | NormalizedForInstruction operation body,_::_=>
      match rewrite_operand_region opcode path body with Some next=>Some (NormalizedForInstruction operation next) | None=>None end
  | NormalizedIfInstruction operation yes no,0::rest=>
      match rewrite_operand_region opcode rest yes with Some next=>Some(NormalizedIfInstruction operation next no)|None=>None end
  | NormalizedIfInstruction operation yes no,1::rest=>
      match rewrite_operand_region opcode rest no with Some next=>Some(NormalizedIfInstruction operation yes next)|None=>None end
  | _,_=>None end.
Definition rewrite_operand_source opcode parameters source :=
  match parameter_integers parameters,parameter_strings parameters,module_items source with
  | [],[],[GpuModuleItem gpu]=>match gpu_module_functions gpu with [function]=>
      match rewrite_operand_region opcode (parameter_sites parameters) (function_body function) with
      | Some body=>Some {|module_header:=module_header source;module_symbol:=module_symbol source;
          module_attributes:=module_attributes source;module_items:=[GpuModuleItem
            {|gpu_module_header:=gpu_module_header gpu;gpu_module_symbol:=gpu_module_symbol gpu;
              gpu_module_attributes:=gpu_module_attributes gpu;
              gpu_module_functions:=[operand_function_body function body]|}]|}
      | None=>None end | _=>None end
  | _,_,_=>None end.
