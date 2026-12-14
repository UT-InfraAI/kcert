(** Context-sensitive native macros are rechecked on the current decoded source. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith.
From Kcert.Spec.ir Require Import ExecutionOutcome Scalar NormalizedVector NormalizedPacket NormalizedMacro NormalizedInt4Pair
 NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import LaunchContext.
From Kcert.Analyses Require Import base.PairedDecodeSite correspondence.SourcePointFacts int4.StaticInt4PairSoundness int4.NormalizedRawInt4Validation.
Import ListNotations.
Open Scope nat_scope.
Fixpoint normalized_int4_region_sites prefix(region:normalized_region){struct region}:list(list nat*normalized_int4_pair):=
 match region with NormalizedRegion _ body=>normalized_int4_body_sites prefix 0 body end
with normalized_int4_body_sites prefix position(body:normalized_body){struct body}:list(list nat*normalized_int4_pair):=match body with
 |NormalizedEnd _=>[]
 |NormalizedDo instruction following=>normalized_int4_instruction_sites(prefix++[position])instruction++normalized_int4_body_sites prefix(S position)following
 |NormalizedMacroDo macro following=>(match macro with NormalizedHalfPairMacro _=>[]
 |NormalizedInt4PairMacro packet=>[(prefix++[position],packet)]|NormalizedInt4RawPairMacro _=>[]|NormalizedFp16LoadRunMacro _=>[]|NormalizedTernaryDotMacro _=>[]|NormalizedConstantLookupMacro _=>[]|NormalizedPackedDot4Macro _=>[]|NormalizedOrderedJoinMacro _ _=>[]|NormalizedReadonlyCacheMacro _=>[]|NormalizedBFloatFmaMacro _=>[]end)++
 normalized_int4_body_sites prefix(position+List.length(normalized_macro_expansion macro))following
 |NormalizedVectorDo transport following=>normalized_int4_body_sites prefix(position+List.length(normalized_vector_expansion transport))following
 |NormalizedPacketDo packet following=>normalized_int4_body_sites prefix(position+List.length(fp16_packet_expansion packet))following end
with normalized_int4_instruction_sites prefix(instruction:normalized_instruction){struct instruction}:list(list nat*normalized_int4_pair):=match instruction with
 |NormalizedForInstruction _ body=>normalized_int4_region_sites prefix body
 |NormalizedIfInstruction _ yes no=>normalized_int4_region_sites(prefix++[0])yes++normalized_int4_region_sites(prefix++[1])no
 |_=>[]end.
Definition decoded_int4_shape function:option launch_shape:=match property_known_grid(decoded_function_properties function),
 property_known_block(decoded_function_properties function)with
 |Some grid,Some block=>Some{|launch_grid:=grid;launch_block:=block|}|_,_=>None end.
Definition normalized_int4_function_checkedb iw function:=match normalized_int4_region_sites[](function_body function)with
 |[]=>true|sites=>match decode_normalized_function iw function with
 |Some decoded=>match decoded_int4_shape decoded with
 |Some shape=>forallb(fun site=>int4_site_checkedb iw shape(fst site)(decoded_body(decoded_function_region decoded))(snd site))sites
 |None=>false end|None=>false end end.
Definition normalized_int4_item_checkedb iw item:=match item with
 |ReferenceModuleItem function=>normalized_int4_function_checkedb iw function
 |GpuModuleItem gpu=>forallb(normalized_int4_function_checkedb iw)(gpu_module_functions gpu)
 |UnsupportedModuleItem _=>true end.
Definition normalized_int4_module_checkedb iw source:=forallb(normalized_int4_item_checkedb iw)(module_items source)&&
 normalized_raw_int4_module_checkedb iw source.
Theorem normalized_int4_function_site_checked:forall iw function decoded shape path packet,
 normalized_int4_function_checkedb iw function=true->decode_normalized_function iw function=Some decoded->
 decoded_int4_shape decoded=Some shape->In(path,packet)(normalized_int4_region_sites[](function_body function))->
 int4_site_checkedb iw shape path(decoded_body(decoded_function_region decoded))packet=true.
Proof.
 intros iw function decoded shape path packet Checked Decode Shape Member.
 unfold normalized_int4_function_checkedb in Checked.
 destruct(normalized_int4_region_sites[](function_body function))as[|head rest]eqn:Sites;[contradiction|].
 rewrite Decode,Shape in Checked.
 apply forallb_forall with(x:=(path,packet))in Checked;[exact Checked|exact Member].
Qed.
Theorem normalized_int4_function_actual_inputs:forall iw function decoded shape path packet cfg limits physical env memory selected local final,
 normalized_int4_function_checkedb iw function=true->decode_normalized_function iw function=Some decoded->
 decoded_int4_shape decoded=Some shape->In(path,packet)(normalized_int4_region_sites[](function_body function))->
 check_bound_launch_context limits shape physical=Returned tt->
 source_region_point iw cfg(PhysicalContext limits physical)path(decoded_body(decoded_function_region decoded))env memory selected local final->
 int4_site_referenceb packet selected=true/\int4_pair_input_models iw packet local.
Proof.
 intros iw function decoded shape path packet cfg limits physical env memory selected local final Checked Decode Shape Member Context Reach.
 eapply int4_site_checked_from_actual_prefix;[eapply normalized_int4_function_site_checked;eassumption|exact Context|exact Reach].
Qed.
