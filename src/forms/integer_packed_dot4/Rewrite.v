(** A source-owned packed dot keeps its complete scalar reference expansion. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From Kcert.Spec.ir Require Import NormalizedPrimitive NormalizedVector NormalizedPacket NormalizedMacro
 NormalizedPackedDot4 NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.problem Require Import PassInterface.
From Kcert.Analyses.rewrite Require Import NormalizedBodyEdit NormalizedSourceRewrite.
Import ListNotations.

Fixpoint collect_pd4_primitives count (body:normalized_body) := match count,body with
 | O,_=>Some ([],body)
 | S rest,NormalizedDo (NormalizedPrimitiveInstruction operation) following=>
   match collect_pd4_primitives rest following with
   | Some (taken,tail)=>Some (operation::taken,tail) | None=>None end
 | _,_=>None end.
Definition propose_packed_dot4 base body :=
 match collect_pd4_primitives 36 body with
 | Some (operations,following)=>
   let dot:={|packed_dot4_body:=operations;packed_dot4_fresh_base:=base|} in
   if packed_dot4_shapeb dot then Some (dot,following) else None
 | None=>None end.
Definition packed_dot4_edit base body := match propose_packed_dot4 base body with
 | Some (dot,following)=>Some (NormalizedMacroDo (NormalizedPackedDot4Macro dot) following)
 | None=>None end.
Fixpoint packed_dot4_region_paths prefix (region:normalized_region) {struct region} : list (list nat) :=
 match region with NormalizedRegion _ body=>packed_dot4_body_paths prefix 0 0 body end
with packed_dot4_body_paths prefix position skip (body:normalized_body) {struct body} : list (list nat) :=
 match body with
 | NormalizedEnd _=>[]
 | NormalizedDo instruction following=>match skip with
   | S remaining=>packed_dot4_body_paths prefix (S position) remaining following
   | O=>match propose_packed_dot4 0 body with
     | Some _=>(prefix++[position])::packed_dot4_body_paths prefix (S position) 35 following
     | None=>packed_dot4_instruction_paths (prefix++[position]) instruction++packed_dot4_body_paths prefix (S position) 0 following end end
 | NormalizedVectorDo transport following=>packed_dot4_body_paths prefix (position+List.length (normalized_vector_expansion transport)) 0 following
 | NormalizedPacketDo packet following=>packed_dot4_body_paths prefix (position+List.length (fp16_packet_expansion packet)) 0 following
 | NormalizedMacroDo macro following=>packed_dot4_body_paths prefix (position+List.length (normalized_macro_expansion macro)) 0 following
 end
with packed_dot4_instruction_paths prefix (instruction:normalized_instruction) {struct instruction} : list (list nat) := match instruction with
 | NormalizedForInstruction _ body=>packed_dot4_region_paths prefix body
 | NormalizedIfInstruction _ yes no=>packed_dot4_region_paths (prefix++[0]) yes++packed_dot4_region_paths (prefix++[1]) no
 | _=>[] end.
Fixpoint apply_packed_dot4_paths base paths source := match paths with
 | []=>Some source
 | path::following=>match normalized_edit_source (fun _=>packed_dot4_edit base) path source with
   | Some next=>apply_packed_dot4_paths (S base) following next | None=>None end end.
Definition packed_dot4_source parameters source :=
 match parameter_sites parameters,parameter_integers parameters,parameter_strings parameters,module_items source with
 | [],[],[],[GpuModuleItem gpu]=>match gpu_module_functions gpu with
   | [function]=>match packed_dot4_region_paths [] (function_body function) with
     | []=>None | paths=>apply_packed_dot4_paths (normalized_rewrite_fresh_base function) paths source end
   | _=>None end
 | _,_,_,_=>None end.
