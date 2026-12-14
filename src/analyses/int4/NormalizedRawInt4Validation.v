(** Native raw INT4 macros are rechecked after every subsequent rewrite. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith.
From Kcert.Spec.ir Require Import ExecutionOutcome Scalar NormalizedVector NormalizedPacket NormalizedMacro NormalizedInt4RawPair NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import LaunchContext.
From Kcert.Analyses.int4 Require Import RawInt4Site.
From Kcert.Analyses.correspondence Require Import SourcePointFacts.
From Kcert.Analyses.int4 Require Import NativeRawInt4 StaticRawInt4Layout.
Import ListNotations.
Open Scope nat_scope.
Fixpoint normalized_raw_int4_region_sites prefix (region:normalized_region) {struct region} : list (list nat*normalized_int4_raw_pair) :=
 match region with NormalizedRegion _ body => normalized_raw_int4_body_sites prefix 0 body end
with normalized_raw_int4_body_sites prefix position (body:normalized_body) {struct body} : list (list nat*normalized_int4_raw_pair) := match body with
 | NormalizedEnd _ => []
 | NormalizedDo instruction following => normalized_raw_int4_instruction_sites (prefix++[position]) instruction ++ normalized_raw_int4_body_sites prefix (S position) following
 | NormalizedMacroDo macro following => (match macro with
   | NormalizedInt4RawPairMacro packet => [(prefix++[position],packet)] | _ => [] end) ++
   normalized_raw_int4_body_sites prefix (position+List.length (normalized_macro_expansion macro)) following
 | NormalizedVectorDo transport following => normalized_raw_int4_body_sites prefix (position+List.length (normalized_vector_expansion transport)) following
 | NormalizedPacketDo packet following => normalized_raw_int4_body_sites prefix (position+List.length (fp16_packet_expansion packet)) following end
with normalized_raw_int4_instruction_sites prefix (instruction:normalized_instruction) {struct instruction} : list (list nat*normalized_int4_raw_pair) := match instruction with
 | NormalizedForInstruction _ body => normalized_raw_int4_region_sites prefix body
 | NormalizedIfInstruction _ yes no => normalized_raw_int4_region_sites (prefix++[0]) yes ++ normalized_raw_int4_region_sites (prefix++[1]) no
 | _ => [] end.
Definition decoded_raw_int4_shape function : option launch_shape :=
 match property_known_grid (decoded_function_properties function),property_known_block (decoded_function_properties function) with
 | Some grid,Some block => Some {|launch_grid:=grid;launch_block:=block|} | _,_ => None end.
Definition normalized_raw_int4_function_checkedb iw function :=
 match normalized_raw_int4_region_sites [] (function_body function) with
 | [] => true | sites => match decode_normalized_function iw function with
   | Some decoded => match decoded_raw_int4_shape decoded with
     | Some shape => raw_int4_sites_checkedb iw shape sites (decoded_body (decoded_function_region decoded))
     | None => false end | None => false end end.
Definition normalized_raw_int4_item_checkedb iw item := match item with
 | ReferenceModuleItem function => normalized_raw_int4_function_checkedb iw function
 | GpuModuleItem gpu => forallb (normalized_raw_int4_function_checkedb iw) (gpu_module_functions gpu)
 | UnsupportedModuleItem _ => true end.
Definition normalized_raw_int4_module_checkedb iw source := forallb (normalized_raw_int4_item_checkedb iw) (module_items source).
Theorem normalized_raw_int4_function_actual_inputs : forall iw function decoded shape path packet cfg limits physical env memory selected local final,
 normalized_raw_int4_function_checkedb iw function=true -> decode_normalized_function iw function=Some decoded ->
 decoded_raw_int4_shape decoded=Some shape -> In (path,packet) (normalized_raw_int4_region_sites [] (function_body function)) ->
 check_bound_launch_context limits shape physical=Returned tt ->
 source_region_point iw cfg (PhysicalContext limits physical) path (decoded_body (decoded_function_region decoded)) env memory selected local final ->
 raw_int4_site_referenceb packet selected=true /\ raw_int4_input_models iw packet local.
Proof.
 intros iw function decoded shape path packet cfg limits physical env memory selected local final Checked Decode Shape Member Context Reach.
 unfold normalized_raw_int4_function_checkedb in Checked.
 destruct (normalized_raw_int4_region_sites [] (function_body function)) as [|head rest] eqn:Sites;[contradiction|].
 rewrite Decode,Shape in Checked.
 eapply raw_int4_sites_checked_from_actual_prefix;[exact Checked|exact Member|exact Context|exact Reach].
Qed.
