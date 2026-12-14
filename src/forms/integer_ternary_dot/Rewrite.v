(** A source-owned packed dot keeps its complete scalar reference expansion. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From Kcert.Spec.ir Require Import NormalizedPrimitive NormalizedVector NormalizedPacket NormalizedMacro
 NormalizedTernaryDot NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.problem Require Import PassInterface.
From Kcert.Analyses.rewrite Require Import NormalizedBodyEdit NormalizedSourceRewrite.
Import ListNotations.

Fixpoint collect_dot_primitives count (body:normalized_body) := match count,body with
 | O,_=>Some ([],body)
 | S rest,NormalizedDo (NormalizedPrimitiveInstruction operation) following=>
   match collect_dot_primitives rest following with
   | Some (taken,tail)=>Some (operation::taken,tail) | None=>None end
 | _,_=>None end.
Definition propose_ternary_dot base body :=
 match collect_dot_primitives 160 body with
 | Some (operations,following)=>
   let dot:={|ternary_dot_body:=operations;ternary_dot_fresh_base:=base|} in
   if ternary_dot_shapeb dot then Some (dot,following) else None
 | None=>None end.
Definition ternary_dot_edit base body := match propose_ternary_dot base body with
 | Some (dot,following)=>Some (NormalizedMacroDo (NormalizedTernaryDotMacro dot) following)
 | None=>None end.
Fixpoint ternary_dot_region_paths prefix (region:normalized_region) {struct region} : list (list nat) :=
 match region with NormalizedRegion _ body=>ternary_dot_body_paths prefix 0 0 body end
with ternary_dot_body_paths prefix position skip (body:normalized_body) {struct body} : list (list nat) :=
 match body with
 | NormalizedEnd _=>[]
 | NormalizedDo instruction following=>match skip with
   | S remaining=>ternary_dot_body_paths prefix (S position) remaining following
   | O=>match propose_ternary_dot 0 body with
     | Some _=>(prefix++[position])::ternary_dot_body_paths prefix (S position) 159 following
     | None=>ternary_dot_instruction_paths (prefix++[position]) instruction++ternary_dot_body_paths prefix (S position) 0 following end end
 | NormalizedVectorDo transport following=>ternary_dot_body_paths prefix (position+List.length (normalized_vector_expansion transport)) 0 following
 | NormalizedPacketDo packet following=>ternary_dot_body_paths prefix (position+List.length (fp16_packet_expansion packet)) 0 following
 | NormalizedMacroDo macro following=>ternary_dot_body_paths prefix (position+List.length (normalized_macro_expansion macro)) 0 following
 end
with ternary_dot_instruction_paths prefix (instruction:normalized_instruction) {struct instruction} : list (list nat) := match instruction with
 | NormalizedForInstruction _ body=>ternary_dot_region_paths prefix body
 | NormalizedIfInstruction _ yes no=>ternary_dot_region_paths (prefix++[0]) yes++ternary_dot_region_paths (prefix++[1]) no
 | _=>[] end.
Fixpoint apply_ternary_dot_paths base paths source := match paths with
 | []=>Some source
 | path::following=>match normalized_edit_source (fun _=>ternary_dot_edit base) path source with
   | Some next=>apply_ternary_dot_paths (S base) following next | None=>None end end.
Definition ternary_dot_source parameters source :=
 match parameter_sites parameters,parameter_integers parameters,parameter_strings parameters,module_items source with
 | [],[],[],[GpuModuleItem gpu]=>match gpu_module_functions gpu with
   | [function]=>match ternary_dot_region_paths [] (function_body function) with
     | []=>None | paths=>apply_ternary_dot_paths (normalized_rewrite_fresh_base function) paths source end
   | _=>None end
 | _,_,_,_=>None end.
