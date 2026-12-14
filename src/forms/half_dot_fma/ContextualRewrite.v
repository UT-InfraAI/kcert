(** * Structural operand rewrites at deterministic instruction paths.
    Paths count instructions from zero and descend into a loop body.
    Unsupported paths and instructions have no rewrite. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar FloatingValue NormalizedTypes NormalizedPrimitive NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.problem Require Import PassInterface.
From Kcert.Analyses Require Import halfdot.HalfDotForm.
From Kcert.Forms.integer_operands Require Import Rewrite.
Import ListNotations.
Open Scope string_scope.
Definition contextual_fma_primitive tail operation:=
 if String.eqb(primitive_name operation)"arith.addf"then
 Some{|primitive_name:="math.fma";
 primitive_operands:=map(fun id=>(id,NormalizedFloating Binary32))(half_dot_multiply_operands tail++[half_dot_carry tail]);
 primitive_results:=primitive_results operation;primitive_attributes:=[];
 primitive_region_count:=0;primitive_static_site:=primitive_static_site operation|}else None.
Fixpoint rewrite_contextual_fma_region tail (path:list nat) (region:normalized_region) {struct region} : option normalized_region :=
  match region with NormalizedRegion header body=>
    match rewrite_contextual_fma_body tail path body with Some next=>Some (NormalizedRegion header next) | None=>None end end
with rewrite_contextual_fma_body tail (path:list nat) (body:normalized_body) {struct body} : option normalized_body :=
  match body,path with
  | NormalizedDo instruction following,0%nat::rest=>
      match rewrite_contextual_fma_instruction tail rest instruction with
      | Some next=>Some (NormalizedDo next following) | None=>None end
  | NormalizedDo instruction following,S index::rest=>
      match rewrite_contextual_fma_body tail (index::rest) following with
      | Some next=>Some (NormalizedDo instruction next) | None=>None end
  | _,_=>None end
with rewrite_contextual_fma_instruction tail (path:list nat) (instruction:normalized_instruction) {struct instruction} : option normalized_instruction :=
  match instruction,path with
  | NormalizedPrimitiveInstruction operation,[]=>
      match contextual_fma_primitive tail operation with Some next=>Some (NormalizedPrimitiveInstruction next) | None=>None end
  | NormalizedForInstruction operation body,_::_=>
      match rewrite_contextual_fma_region tail path body with Some next=>Some (NormalizedForInstruction operation next) | None=>None end
  | NormalizedIfInstruction operation yes no,0%nat::rest=>
      match rewrite_contextual_fma_region tail rest yes with Some next=>Some(NormalizedIfInstruction operation next no)|None=>None end
  | NormalizedIfInstruction operation yes no,1%nat::rest=>
      match rewrite_contextual_fma_region tail rest no with Some next=>Some(NormalizedIfInstruction operation yes next)|None=>None end
  | _,_=>None end.
Definition rewrite_contextual_fma_source tail parameters source :=
  match parameter_integers parameters,parameter_strings parameters,module_items source with
  | [],[],[GpuModuleItem gpu]=>match gpu_module_functions gpu with [function]=>
      match rewrite_contextual_fma_region tail (parameter_sites parameters) (function_body function) with
      | Some body=>Some {|module_header:=module_header source;module_symbol:=module_symbol source;
          module_attributes:=module_attributes source;module_items:=[GpuModuleItem
            {|gpu_module_header:=gpu_module_header gpu;gpu_module_symbol:=gpu_module_symbol gpu;
              gpu_module_attributes:=gpu_module_attributes gpu;
              gpu_module_functions:=[operand_function_body function body]|}]|}
      | None=>None end | _=>None end
  | _,_,_=>None end.
