(** * Propose exact fusion of a widened FP16 product and its FP32 add.
    The original extensions and multiply remain in the normalized source.
    Decoded source checks and reintake validate the proposal. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool.
From Kcert.Spec.ir Require Import Scalar FloatingValue NormalizedTypes NormalizedPrimitive NormalizedVector NormalizedPacket NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.problem Require Import PassInterface.
From Kcert.Forms.integer_operands Require Import Rewrite.
From Kcert.Spec.ir Require Import NormalizedMacro.
Import ListNotations.
Open Scope string_scope.
Definition half_dot_fma_primitive carry multiply add :=
  {|primitive_name:="math.fma";
    primitive_operands:=primitive_operands multiply++[(carry,NormalizedFloating Binary32)];
    primitive_results:=primitive_results add;primitive_attributes:=[];
    primitive_region_count:=0;primitive_static_site:=primitive_static_site add|}.
Definition half_dot_fma_suffix carry body := match body with
  | NormalizedDo (NormalizedPrimitiveInstruction extended_left)
      (NormalizedDo (NormalizedPrimitiveInstruction extended_right)
        (NormalizedDo (NormalizedPrimitiveInstruction multiply)
          (NormalizedDo (NormalizedPrimitiveInstruction add) (NormalizedEnd yield))))=>
      if String.eqb (primitive_name extended_left) "arith.extf" && String.eqb (primitive_name extended_right) "arith.extf" &&
        String.eqb (primitive_name multiply) "arith.mulf" && String.eqb (primitive_name add) "arith.addf"
      then Some (NormalizedDo (NormalizedPrimitiveInstruction extended_left)
        (NormalizedDo (NormalizedPrimitiveInstruction extended_right)
          (NormalizedDo (NormalizedPrimitiveInstruction multiply)
            (NormalizedDo (NormalizedPrimitiveInstruction (half_dot_fma_primitive carry multiply add))
              (NormalizedEnd yield))))) else None
  | _=>None end.
Fixpoint half_dot_fma_body carry body := match half_dot_fma_suffix carry body with
  | Some changed=>Some changed
  | None=>match body with
    | NormalizedDo instruction next=>match half_dot_fma_body carry next with
      | Some following=>Some (NormalizedDo instruction following) | None=>None end
    | NormalizedVectorDo transport next=>match half_dot_fma_body carry next with
      | Some following=>Some (NormalizedVectorDo transport following) | None=>None end
    | NormalizedPacketDo packet next=>match half_dot_fma_body carry next with
      | Some following=>Some (NormalizedPacketDo packet following) | None=>None end
    | NormalizedMacroDo packet next=>match half_dot_fma_body carry next with
      | Some following=>Some (NormalizedMacroDo packet following) | None=>None end
    | _=>None end end.
Definition half_dot_fma_loop body := match body with
  | NormalizedDo (NormalizedForInstruction operation (NormalizedRegion header region)) following=>
      match normalized_block_arguments header with
      | [(_,NormalizedIndex);(carry,NormalizedFloating Binary32)]=>
          match half_dot_fma_body carry region with
          | Some next=>Some (NormalizedDo (NormalizedForInstruction operation (NormalizedRegion header next)) following)
          | None=>None end
      | _=>None end
  | _=>None end.
Fixpoint half_dot_fma_rewrite_region path (region:normalized_region) {struct region} : option normalized_region :=
  match region with NormalizedRegion header body=>match half_dot_fma_rewrite_body path body with
    | Some next=>Some (NormalizedRegion header next) | None=>None end end
with half_dot_fma_rewrite_body path (body:normalized_body) {struct body} : option normalized_body := match path,body with
  | [0%nat],_=>half_dot_fma_loop body
  | 0%nat::position::rest,NormalizedDo (NormalizedForInstruction operation region) next=>
      match half_dot_fma_rewrite_region (position::rest) region with
      | Some body=>Some (NormalizedDo (NormalizedForInstruction operation body) next) | None=>None end
  | S position::rest,NormalizedDo instruction next=>
      match half_dot_fma_rewrite_body (position::rest) next with
      | Some following=>Some (NormalizedDo instruction following) | None=>None end
  | position::rest,NormalizedVectorDo transport next=>
      let count:=List.length (normalized_vector_expansion transport) in
      if Nat.leb count position then
        match half_dot_fma_rewrite_body ((position-count)%nat::rest) next with
        | Some following=>Some (NormalizedVectorDo transport following) | None=>None end
      else None
  | position::rest,NormalizedPacketDo packet next=>
      let count:=List.length (fp16_packet_expansion packet) in
      if Nat.leb count position then
        match half_dot_fma_rewrite_body ((position-count)%nat::rest) next with
        | Some following=>Some (NormalizedPacketDo packet following) | None=>None end
      else None
  | position::rest,NormalizedMacroDo packet next=>
      let count:=List.length (normalized_macro_expansion packet) in
      if Nat.leb count position then
        match half_dot_fma_rewrite_body ((position-count)%nat::rest) next with
        | Some following=>Some (NormalizedMacroDo packet following) | None=>None end
      else None
  | _,_=>None end.
Definition half_dot_fma_rewrite_source parameters source :=
  match parameter_integers parameters,parameter_strings parameters,module_items source with
  | [],[],[GpuModuleItem gpu]=>match gpu_module_functions gpu with [function]=>
      match half_dot_fma_rewrite_region (parameter_sites parameters) (function_body function) with
      | Some body=>Some {|module_header:=module_header source;module_symbol:=module_symbol source;
          module_attributes:=module_attributes source;module_items:=[GpuModuleItem
            {|gpu_module_header:=gpu_module_header gpu;gpu_module_symbol:=gpu_module_symbol gpu;
              gpu_module_attributes:=gpu_module_attributes gpu;
              gpu_module_functions:=[operand_function_body function body]|}]|}
      | None=>None end | _=>None end
  | _,_,_=>None end.
