(** Replace two source-checked raw nibble-to-FP32 conversions. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool ZArith.ZArith.
From Kcert.Spec.ir Require Import StructuredIR Scalar FloatingValue FloatingCompute FloatingOps NormalizedTypes NormalizedPrimitive NormalizedInt4RawPair NormalizedMacro NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.problem Require Import PassInterface.
From Kcert.Analyses.rewrite Require Import NormalizedBodyEdit NormalizedSourceRewrite.
From Kcert.Analyses.correspondence Require Import SourceScalarState SourcePointFacts SourceCaptureTransfer.
From Kcert.Analyses.int4 Require Import RawInt4SourceDecode RawInt4Site NormalizedRawInt4Validation.
Import ListNotations.
Open Scope string_scope.
Open Scope list_scope.
Definition decode_strict_raw_int4_cast source := match primitive_attributes source with
 | [] => match primitive_operands source,primitive_results source with
   | [(input,NormalizedInteger 32 Signless)],[(result,NormalizedFloating Binary32)] =>
     if String.eqb (primitive_name source) "arith.sitofp" && Nat.eqb (primitive_region_count source) 0 then Some (input,result) else None
   | _,_ => None end | _ => None end.
Definition raw_int4_body_edit packet body := match body with
 | NormalizedDo (NormalizedPrimitiveInstruction first) (NormalizedDo (NormalizedPrimitiveInstruction second) following) =>
   match decode_strict_raw_int4_cast first,decode_strict_raw_int4_cast second with
   | Some (first_source,low),Some (second_source,high) =>
     if Nat.eqb first_source (raw_int4_low_source packet) && Nat.eqb second_source (raw_int4_high_source packet) &&
        Nat.eqb low (raw_int4_low_result packet) && Nat.eqb high (raw_int4_high_result packet) && raw_int4_shapeb packet
     then Some (NormalizedMacroDo (NormalizedInt4RawPairMacro packet) following) else None
   | _,_ => None end | _ => None end.
Definition propose_raw_int4_packet fresh state source := match source with
 | RegionDo (FloatingInstruction low (FloatFromInteger true W32 Binary32 NearestEven) [first])
   (RegionDo (FloatingInstruction high (FloatFromInteger true W32 Binary32 NearestEven) [second]) _) =>
   match decode_source_raw_int4 (source_scalars state) first with
   | Some lane => Some {|raw_int4_low_source:=first;raw_int4_high_source:=second;
     raw_int4_low_result:=low;raw_int4_high_result:=high;raw_int4_word:=raw_lane_word lane;
     raw_int4_shift:=raw_lane_shift lane;raw_int4_fresh_base:=fresh|} | None => None end
 | _ => None end.
Definition raw_int4_single_source parameters source : option normalized_module :=
 match parameter_integers parameters,parameter_strings parameters,module_items source with
 | [],[],[GpuModuleItem gpu] => match gpu_module_functions gpu with
   | [function] => match decode_normalized_function Index64 function with
     | Some decoded => match decoded_raw_int4_shape decoded with
       | Some shape => match certify_source_scalar_point Index64 shape 0%Z (parameter_sites parameters) (decoded_body (decoded_function_region decoded)) with
         | Some point => match propose_raw_int4_packet (normalized_rewrite_fresh_base function) (point_output _ _ _ _ _ _ point) (point_subject _ _ _ _ _ _ point) with
           | Some packet => match normalized_edit_source (fun _=>raw_int4_body_edit packet) (parameter_sites parameters) source with
             | Some next => if raw_int4_site_checkedb Index64 shape (parameter_sites parameters) (decoded_body (decoded_function_region decoded)) packet then Some next else None
             | None => None end | None => None end | None => None end | None => None end | None => None end | _ => None end
 | _,_,_ => None end.

(** Batch discovery uses one immutable decoded source and one source walk per
    thread case. Scalar expansion keeps all positions stable. The emitter independently rechecks every resulting
    macro against its actual current prefix. *)
Fixpoint raw_int4_candidate_paths prefix position body : list (list nat) :=
 match body with
 | RegionEnd _ _=>[]
 | RegionDo instruction following=>
   (match instruction,following with
    | FloatingInstruction _ (FloatFromInteger true W32 Binary32 NearestEven) [_],
      RegionDo (FloatingInstruction _ (FloatFromInteger true W32 Binary32 NearestEven) [_]) _=>[prefix++[position]]
    | _,_=>[] end) ++
   (match instruction with
    | ForInstruction _ _ _ _ _ _ _ _ inner=>raw_int4_candidate_paths (prefix++[position]) 0 inner
    | IfInstruction _ _ _ yes no=>raw_int4_candidate_paths (prefix++[position;0]) 0 yes ++
                                  raw_int4_candidate_paths (prefix++[position;1]) 0 no
    | _=>[] end) ++ raw_int4_candidate_paths prefix (S position) following
 end.
Fixpoint raw_int4_batch_plan fresh paths shape first summaries := match paths with
 | []=>[]
 | path::following=>
   let packet:=match lookup_source_point_summary path first with
    | Some (subject,output)=>propose_raw_int4_packet fresh output subject
    | None=>None end in
   match packet with
   | Some packet=>if raw_int4_shapeb packet && raw_int4_summaries_siteb shape summaries (path,packet)
     then (path,packet)::raw_int4_batch_plan (S fresh) following shape first summaries
     else raw_int4_batch_plan fresh following shape first summaries
   | None=>raw_int4_batch_plan fresh following shape first summaries end end.
Fixpoint raw_int4_apply_plan plan source := match plan with
 | []=>Some source
 | (path,packet)::following=>match normalized_edit_source (fun _=>raw_int4_body_edit packet) path source with
   | Some next=>raw_int4_apply_plan following next | None=>None end end.
Definition raw_int4_all_source source := match module_items source with
 | [GpuModuleItem gpu]=>match gpu_module_functions gpu with
   | [function]=>match decode_normalized_function Index64 function with
     | Some decoded=>match decoded_raw_int4_shape decoded with
       | Some shape=>let body:=decoded_body (decoded_function_region decoded) in
         let paths:=raw_int4_candidate_paths [] 0 body in
         let summaries:=raw_int4_thread_summaries Index64 shape paths body in
         let first:=match summaries with summary::_=>summary | []=>[] end in
         let plan:=raw_int4_batch_plan (normalized_rewrite_fresh_base function) paths shape first summaries in
         match plan with []=>None | _=>raw_int4_apply_plan plan source end
       | None=>None end | None=>None end | _=>None end | _=>None end.
Definition raw_int4_source parameters source :=
 match parameter_sites parameters,parameter_integers parameters,parameter_strings parameters with
 | [],[],[]=>raw_int4_all_source source
 | _,_,_=>raw_int4_single_source parameters source end.
