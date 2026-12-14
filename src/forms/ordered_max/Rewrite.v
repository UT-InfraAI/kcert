(** * Propose the shared exact ordered-max suffix simplification.
    Candidate reintake and decoded graph checks validate all source details. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool.
From Kcert.Spec.ir Require Import Scalar FloatingValue FloatingConversions NormalizedTypes
  NormalizedFloating NormalizedPrimitive NormalizedVector NormalizedPacket NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.problem Require Import PassInterface.
From Kcert.Forms.integer_operands Require Import Rewrite.
From Kcert.Spec.ir Require Import NormalizedMacro.
Import ListNotations.
Open Scope string_scope.

Definition max_compare_primitive old result left right predicate :=
  {|primitive_name:="arith.cmpf";
    primitive_operands:=[(left,NormalizedFloating Binary32);(right,NormalizedFloating Binary32)];
    primitive_results:=[(result,NormalizedInteger 1 Signless)];
    primitive_attributes:=[("predicate",FloatingAttribute (FloatingPredicate predicate))];
    primitive_region_count:=0;primitive_static_site:=primitive_static_site old|}.
Definition max_choose_primitive old result unordered greater :=
  {|primitive_name:="arith.select";
    primitive_operands:=[(unordered,NormalizedInteger 1 Signless);(unordered,NormalizedInteger 1 Signless);(greater,NormalizedInteger 1 Signless)];
    primitive_results:=[(result,NormalizedInteger 1 Signless)];primitive_attributes:=[];
    primitive_region_count:=0;primitive_static_site:=primitive_static_site old|}.
Definition max_select_primitive old condition x acc :=
  {|primitive_name:="arith.select";
    primitive_operands:=[(condition,NormalizedInteger 1 Signless);(x,NormalizedFloating Binary32);(acc,NormalizedFloating Binary32)];
    primitive_results:=primitive_results old;primitive_attributes:=[];
    primitive_region_count:=0;primitive_static_site:=primitive_static_site old|}.
Definition max_rewrite_suffix acc body := match body with
  | NormalizedDo (NormalizedPrimitiveInstruction aord)
    (NormalizedDo (NormalizedPrimitiveInstruction keep)
    (NormalizedDo (NormalizedPrimitiveInstruction picked)
    (NormalizedDo (NormalizedPrimitiveInstruction retain)
    (NormalizedDo (NormalizedPrimitiveInstruction xord)
    (NormalizedDo (NormalizedPrimitiveInstruction next) (NormalizedEnd yield))))))=>
      match primitive_operands keep,primitive_results picked,primitive_results retain,primitive_results xord with
      | [(x,NormalizedFloating Binary32);(_,NormalizedFloating Binary32)],[(greater,_)],[(unordered,_)],[(choose,_)]=>
        Some (NormalizedDo (NormalizedPrimitiveInstruction aord)
          (NormalizedDo (NormalizedPrimitiveInstruction keep)
          (NormalizedDo (NormalizedPrimitiveInstruction (max_compare_primitive picked greater x acc FloatOrderedGreater))
          (NormalizedDo (NormalizedPrimitiveInstruction (max_compare_primitive retain unordered x x FloatUnordered))
          (NormalizedDo (NormalizedPrimitiveInstruction (max_choose_primitive xord choose unordered greater))
          (NormalizedDo (NormalizedPrimitiveInstruction (max_select_primitive next choose x acc)) (NormalizedEnd yield)))))))
      | _,_,_,_=>None end
  | _=>None end.
Fixpoint max_rewrite_body_suffix acc body := match max_rewrite_suffix acc body with
  | Some changed=>Some changed
  | None=>match body with
    | NormalizedDo instruction next=>match max_rewrite_body_suffix acc next with
      | Some following=>Some (NormalizedDo instruction following) | None=>None end
    | NormalizedVectorDo transport next=>match max_rewrite_body_suffix acc next with
      | Some following=>Some (NormalizedVectorDo transport following) | None=>None end
    | NormalizedPacketDo packet next=>match max_rewrite_body_suffix acc next with
      | Some following=>Some (NormalizedPacketDo packet following) | None=>None end
    | NormalizedMacroDo packet next=>match max_rewrite_body_suffix acc next with
      | Some following=>Some (NormalizedMacroDo packet following) | None=>None end
    | _=>None end end.
Definition max_rewrite_loop body := match body with
  | NormalizedDo (NormalizedForInstruction operation (NormalizedRegion header region)) following=>
      match normalized_block_arguments header with
      | [(_,NormalizedIndex);(acc,NormalizedFloating Binary32)]=>
          match max_rewrite_body_suffix acc region with
          | Some next=>Some (NormalizedDo (NormalizedForInstruction operation (NormalizedRegion header next)) following)
          | None=>None end
      | _=>None end
  | _=>None end.
Fixpoint max_rewrite_region path (region:normalized_region) {struct region} : option normalized_region :=
  match region with NormalizedRegion header body=>match max_rewrite_body path body with
    | Some next=>Some (NormalizedRegion header next) | None=>None end end
with max_rewrite_body path (body:normalized_body) {struct body} : option normalized_body := match path,body with
  | [0%nat],_=>max_rewrite_loop body
  | 0%nat::position::rest,NormalizedDo (NormalizedForInstruction operation region) next=>
      match max_rewrite_region (position::rest) region with
      | Some body=>Some (NormalizedDo (NormalizedForInstruction operation body) next) | None=>None end
  | S position::rest,NormalizedDo instruction next=>
      match max_rewrite_body (position::rest) next with
      | Some following=>Some (NormalizedDo instruction following) | None=>None end
  | position::rest,NormalizedVectorDo transport next=>
      let count:=List.length (normalized_vector_expansion transport) in
      if Nat.leb count position then match max_rewrite_body ((position-count)%nat::rest) next with
        | Some following=>Some (NormalizedVectorDo transport following) | None=>None end else None
  | position::rest,NormalizedPacketDo packet next=>
      let count:=List.length (fp16_packet_expansion packet) in
      if Nat.leb count position then match max_rewrite_body ((position-count)%nat::rest) next with
        | Some following=>Some (NormalizedPacketDo packet following) | None=>None end else None
  | position::rest,NormalizedMacroDo packet next=>
      let count:=List.length (normalized_macro_expansion packet) in
      if Nat.leb count position then match max_rewrite_body ((position-count)%nat::rest) next with
        | Some following=>Some (NormalizedMacroDo packet following) | None=>None end else None
  | _,_=>None end.
Definition max_rewrite_source parameters source :=
  match parameter_integers parameters,parameter_strings parameters,module_items source with
  | [],[],[GpuModuleItem gpu]=>match gpu_module_functions gpu with [function]=>
      match max_rewrite_region (parameter_sites parameters) (function_body function) with
      | Some body=>Some {|module_header:=module_header source;module_symbol:=module_symbol source;
          module_attributes:=module_attributes source;module_items:=[GpuModuleItem
            {|gpu_module_header:=gpu_module_header gpu;gpu_module_symbol:=gpu_module_symbol gpu;
              gpu_module_attributes:=gpu_module_attributes gpu;
              gpu_module_functions:=[operand_function_body function body]|}]|}
      | None=>None end | _=>None end
  | _,_,_=>None end.
