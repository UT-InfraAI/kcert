(** * Propose local unsigned i32 arithmetic while retaining original index SSA.
    The independent consumer derives bounds, reintakes and certifies the body. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar NormalizedTypes NormalizedPrimitive NormalizedVector NormalizedPacket
  NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.problem Require Import PassInterface.
From Kcert.Forms.integer_operands Require Import Rewrite.
From Kcert.Spec.ir Require Import NormalizedMacro.
Import ListNotations.
Open Scope string_scope.
Open Scope list_scope.

Definition narrow_index_u32 := NormalizedInteger 32 Signless.
Definition narrow_index_cast result source from_type to_type :=
  NormalizedPrimitiveInstruction {|primitive_name:="arith.index_castui";
    primitive_operands:=[(source,from_type)];primitive_results:=[(result,to_type)];
    primitive_attributes:=[];primitive_region_count:=0;primitive_static_site:=N.of_nat result|}.
Definition narrow_index_binary operation result first second :=
  NormalizedPrimitiveInstruction {|primitive_name:=primitive_name operation;
    primitive_operands:=[(first,narrow_index_u32);(second,narrow_index_u32)];
    primitive_results:=[(result,narrow_index_u32)];primitive_attributes:=[];
    primitive_region_count:=0;primitive_static_site:=N.of_nat result|}.
Definition narrow_index_supported_primitive operation :=
  existsb (String.eqb (primitive_name operation)) ["arith.addi";"arith.muli";"arith.divui";"arith.remui"].
(** With [sums=false] (the [wide_sums] request) additions keep their original index
    type: each sum is formed after widening its narrowed terms, so a loop-variant
    address stays an index-typed base plus loop-variant terms that LLVM can fold
    into one base and constant offsets after unrolling. *)
Definition narrow_index_selected_primitive sums operation :=
  narrow_index_supported_primitive operation &&
  (sums || negb (String.eqb (primitive_name operation) "arith.addi")).
Definition narrow_index_primitive_prefix sums fresh operation :=
  match primitive_operands operation,primitive_results operation with
  | [(first,NormalizedIndex);(second,NormalizedIndex)],[(result,NormalizedIndex)]=>
      if narrow_index_selected_primitive sums operation then Some
        [narrow_index_cast fresh first NormalizedIndex narrow_index_u32;
         narrow_index_cast (fresh+1)%nat second NormalizedIndex narrow_index_u32;
         narrow_index_binary operation (fresh+2)%nat fresh (fresh+1)%nat;
         narrow_index_cast result (fresh+2)%nat narrow_index_u32 NormalizedIndex]
      else None
  | _,_=>None end.
Fixpoint narrow_readonly_body sums fresh body := match body with
  | NormalizedEnd final=>Some (NormalizedEnd final,fresh)
  | NormalizedDo (NormalizedPrimitiveInstruction operation) following=>
      match narrow_index_primitive_prefix sums fresh operation with
      | Some prefix=>match narrow_readonly_body sums (fresh+3)%nat following with
          | Some (next,last)=>Some (fold_right NormalizedDo next prefix,last) | None=>None end
      | None=>match narrow_readonly_body sums fresh following with
          | Some (next,last)=>Some (NormalizedDo (NormalizedPrimitiveInstruction operation) next,last) | None=>None end end
  | _=>None end.
Definition narrow_readonly_loop sums fresh body := match body with
  | NormalizedDo (NormalizedForInstruction operation (NormalizedRegion header region)) following=>
      match narrow_readonly_body sums fresh region with
      | Some (next,last)=>if Nat.ltb fresh last then
          Some (NormalizedDo (NormalizedForInstruction operation (NormalizedRegion header next)) following) else None
      | None=>None end
  | _=>None end.
Fixpoint narrow_index_region sums fresh path (region:normalized_region) {struct region} : option normalized_region :=
  match region with NormalizedRegion header body=>match narrow_index_body sums fresh path body with
    | Some next=>Some (NormalizedRegion header next) | None=>None end end
with narrow_index_body sums fresh path (body:normalized_body) {struct body} : option normalized_body := match path,body with
  | [0%nat],_=>narrow_readonly_loop sums fresh body
  | 0%nat::position::rest,NormalizedDo (NormalizedForInstruction operation region) following=>
      match narrow_index_region sums fresh (position::rest) region with
      | Some next=>Some (NormalizedDo (NormalizedForInstruction operation next) following) | None=>None end
  | S position::rest,NormalizedDo instruction following=>match narrow_index_body sums fresh (position::rest) following with
      | Some next=>Some (NormalizedDo instruction next) | None=>None end
  | position::rest,NormalizedVectorDo transport following=>
      let count:=List.length (normalized_vector_expansion transport) in
      if Nat.leb count position then match narrow_index_body sums fresh ((position-count)%nat::rest) following with
        | Some next=>Some (NormalizedVectorDo transport next) | None=>None end else None
  | position::rest,NormalizedPacketDo packet following=>
      let count:=List.length (fp16_packet_expansion packet) in
      if Nat.leb count position then match narrow_index_body sums fresh ((position-count)%nat::rest) following with
        | Some next=>Some (NormalizedPacketDo packet next) | None=>None end else None
  | position::rest,NormalizedMacroDo packet following=>
      let count:=List.length (normalized_macro_expansion packet) in
      if Nat.leb count position then match narrow_index_body sums fresh ((position-count)%nat::rest) following with
        | Some next=>Some (NormalizedMacroDo packet next) | None=>None end else None
  | _,_=>None end.
(** No strings narrows every supported operation; [["wide_sums"]] keeps additions wide. *)
Definition narrow_index_sum_mode strings := match strings with
  | []=>Some true
  | [mode]=>if String.eqb mode "wide_sums" then Some false else None
  | _=>None end.
Definition narrow_index_source fresh parameters source :=
  match parameter_integers parameters,narrow_index_sum_mode (parameter_strings parameters),module_items source with
  | [width],Some sums,[GpuModuleItem gpu]=>if Z.eqb width 32 then
      match gpu_module_functions gpu with [function]=>
        match narrow_index_region sums fresh (parameter_sites parameters) (function_body function) with
        | Some body=>Some {|module_header:=module_header source;module_symbol:=module_symbol source;
            module_attributes:=module_attributes source;module_items:=[GpuModuleItem
              {|gpu_module_header:=gpu_module_header gpu;gpu_module_symbol:=gpu_module_symbol gpu;
                gpu_module_attributes:=gpu_module_attributes gpu;
                gpu_module_functions:=[operand_function_body function body]|}]|}
        | None=>None end | _=>None end
      else None
  | _,_,_=>None end.
