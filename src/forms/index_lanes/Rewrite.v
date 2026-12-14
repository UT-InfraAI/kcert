(** * Prepare eight adjacent scalar memory operations for packet packing.
    The proposal retains existing definitions and inserts canonical index
    work. The semantic consumer checks each replay and memory replacement. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import NormalizedTypes NormalizedPrimitive NormalizedVector NormalizedPacket NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.problem Require Import PassInterface.
From Kcert.Forms.integer_operands Require Import Rewrite.
From Kcert.Forms.index_zero Require Import Rewrite.
From Kcert.Spec.ir Require Import NormalizedMacro.
Import ListNotations.
Open Scope string_scope.
Open Scope list_scope.
Definition lane_replay_prefix base fresh :=
  map (fun lane=>normalized_vector_constant (fresh+lane)%nat (Z.of_nat (S lane))) (seq 0 7) ++
  map (fun lane=>fp16_packet_index_add (fresh+7+lane)%nat base (fresh+lane)%nat) (seq 0 7).
Fixpoint replace_lane_memory indices body := match indices with
  | []=>Some body
  | index::rest=>match body with
    | NormalizedDo (NormalizedPrimitiveInstruction primitive) next=>
        let operands:=match primitive_name primitive,primitive_operands primitive with
          | "memref.load",[view;(_,ty)]=>Some [view;(index,ty)]
          | "memref.store",[value;view;(_,ty)]=>Some [value;view;(index,ty)]
          | _,_=>None end in
        match operands,replace_lane_memory rest next with
        | Some args,Some tail=>Some (NormalizedDo (NormalizedPrimitiveInstruction (index_primitive_operands primitive args)) tail)
        | _,_=>None end
    | _=>None end end.
Definition rematerialize_lane_group base fresh body :=
  match replace_lane_memory (base::seq (fresh+7)%nat 7) body with
  | Some next=>Some (fold_right (fun operation next=>NormalizedDo (NormalizedPrimitiveInstruction operation) next)
      next (lane_replay_prefix base fresh))
  | None=>None end.
Fixpoint lane_replay_region base fresh path (region:normalized_region) {struct region} : option normalized_region :=
  match region with NormalizedRegion header body=>match lane_replay_body base fresh path body with
    | Some next=>Some (NormalizedRegion header next) | None=>None end end
with lane_replay_body base fresh path (body:normalized_body) {struct body} : option normalized_body := match path,body with
  | [0%nat],_=>rematerialize_lane_group base fresh body
  | 0%nat::position::rest,NormalizedDo (NormalizedForInstruction operation region) next=>
      match lane_replay_region base fresh (position::rest) region with
      | Some body=>Some (NormalizedDo (NormalizedForInstruction operation body) next) | None=>None end
  | S position::rest,NormalizedDo instruction next=>match lane_replay_body base fresh (position::rest) next with
    | Some following=>Some (NormalizedDo instruction following) | None=>None end
  | position::rest,NormalizedVectorDo transport next=>
      let count:=List.length (normalized_vector_expansion transport) in
      if Nat.leb count position then match lane_replay_body base fresh ((position-count)%nat::rest) next with
        | Some following=>Some (NormalizedVectorDo transport following) | None=>None end else None
  | position::rest,NormalizedPacketDo packet next=>
      let count:=List.length (fp16_packet_expansion packet) in
      if Nat.leb count position then match lane_replay_body base fresh ((position-count)%nat::rest) next with
        | Some following=>Some (NormalizedPacketDo packet following) | None=>None end else None
  | position::rest,NormalizedMacroDo packet next=>
      let count:=List.length (normalized_macro_expansion packet) in
      if Nat.leb count position then match lane_replay_body base fresh ((position-count)%nat::rest) next with
        | Some following=>Some (NormalizedMacroDo packet following) | None=>None end else None
  | _,_=>None end.
Definition lane_replay_source parameters source := match parameter_integers parameters,parameter_strings parameters,module_items source with
  | [base;fresh;width],[],[GpuModuleItem gpu]=>if (base <? 0)%Z || (fresh <? 0)%Z || negb (Z.eqb width 8) then None else
      match gpu_module_functions gpu with [function]=>
        match lane_replay_region (Z.to_nat base) (Z.to_nat fresh) (parameter_sites parameters) (function_body function) with
        | Some body=>Some {|module_header:=module_header source;module_symbol:=module_symbol source;
            module_attributes:=module_attributes source;module_items:=[GpuModuleItem
              {|gpu_module_header:=gpu_module_header gpu;gpu_module_symbol:=gpu_module_symbol gpu;
                gpu_module_attributes:=gpu_module_attributes gpu;
                gpu_module_functions:=[operand_function_body function body]|}]|}
        | None=>None end | _=>None end
  | _,_,_=>None end.
