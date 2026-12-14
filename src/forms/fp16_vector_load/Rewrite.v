(** Replace each run that reads eight consecutive FP16 lanes of one view
    with an FP16 load-run macro. The macro expands to the same primitives,
    so scalar-expansion positions stay stable between edits. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat.
From Kcert.Spec.ir Require Import NormalizedTypes NormalizedPrimitive NormalizedVector NormalizedPacket NormalizedMacro
 NormalizedFp16LoadRun NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.problem Require Import PassInterface.
From Kcert.Analyses.rewrite Require Import NormalizedBodyEdit NormalizedSourceRewrite.
Import ListNotations.

(** Lane zero of a candidate run: an FP16 load from a rank-one global view. *)
Definition load_run_start (operation:normalized_primitive) :=
 if String.eqb (primitive_name operation) "memref.load" then
 match primitive_operands operation with
 | [(view,_);(index,NormalizedIndex)]=>match load_run_lane view operation with Some _=>Some (view,index) | None=>None end
 | _=>None end else None.
(** Collect consecutive primitives up to and including the eighth lane load. *)
Fixpoint collect_load_run view (lanes:nat) (taken:list normalized_primitive) (body:normalized_body) {struct body} :=
 match body with
 | NormalizedDo (NormalizedPrimitiveInstruction operation) following=>
   let counted:=match load_run_lane view operation with Some _=>S lanes | None=>lanes end in
   if Nat.eqb counted 8 then Some (rev (operation::taken),following)
   else collect_load_run view counted (operation::taken) following
 | _=>None end.
Definition propose_load_run base (body:normalized_body) :=
 match body with
 | NormalizedDo (NormalizedPrimitiveInstruction operation) following=>
   match load_run_start operation with
   | Some (view,index)=>match collect_load_run view 1 [operation] following with
     | Some (run_body,rest)=>
       let run:={|load_run_view:=view;load_run_index:=index;load_run_body:=run_body;load_run_fresh_base:=base|} in
       if load_run_shapeb run then Some (run,rest) else None
     | None=>None end
   | None=>None end
 | _=>None end.
Definition load_run_edit base body :=
 match propose_load_run base body with
 | Some (run,rest)=>Some (NormalizedMacroDo (NormalizedFp16LoadRunMacro run) rest)
 | None=>None end.

(** Run starts in scalar-expansion positions. Positions inside an accepted
    run are skipped, so runs never overlap. *)
Fixpoint load_run_region_paths prefix (region:normalized_region) {struct region} : list (list nat) :=
 match region with NormalizedRegion _ body=>load_run_body_paths prefix 0 0 body end
with load_run_body_paths prefix position skip (body:normalized_body) {struct body} : list (list nat) :=
 match body with
 | NormalizedEnd _=>[]
 | NormalizedDo instruction following=>
   match skip with
   | S remaining=>load_run_body_paths prefix (S position) remaining following
   | O=>match propose_load_run 0 body with
     | Some (run,_)=>(prefix++[position])::
       load_run_body_paths prefix (S position) (List.length (load_run_body run)-1) following
     | None=>load_run_instruction_paths (prefix++[position]) instruction++
       load_run_body_paths prefix (S position) 0 following end end
 | NormalizedVectorDo transport following=>
   load_run_body_paths prefix (position+List.length (normalized_vector_expansion transport)) 0 following
 | NormalizedPacketDo packet following=>
   load_run_body_paths prefix (position+List.length (fp16_packet_expansion packet)) 0 following
 | NormalizedMacroDo macro following=>
   load_run_body_paths prefix (position+List.length (normalized_macro_expansion macro)) 0 following end
with load_run_instruction_paths prefix (instruction:normalized_instruction) {struct instruction} : list (list nat) :=
 match instruction with
 | NormalizedForInstruction _ body=>load_run_region_paths prefix body
 | NormalizedIfInstruction _ yes no=>load_run_region_paths (prefix++[0]) yes++load_run_region_paths (prefix++[1]) no
 | _=>[] end.
Fixpoint apply_load_run_paths base paths source :=
 match paths with
 | []=>Some source
 | path::following=>match normalized_edit_source (fun _=>load_run_edit base) path source with
   | Some next=>apply_load_run_paths (S base) following next | None=>None end end.
Definition fp16_vector_load_source parameters source :=
 match parameter_sites parameters,parameter_integers parameters,parameter_strings parameters,module_items source with
 | [],[],[],[GpuModuleItem gpu]=>match gpu_module_functions gpu with
   | [function]=>match load_run_region_paths [] (function_body function) with
     | []=>None
     | paths=>apply_load_run_paths (normalized_rewrite_fresh_base function) paths source end
   | _=>None end
 | _,_,_,_=>None end.
