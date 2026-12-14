(** Source and immutable caller-schema checks for dense readonly I32/FP32 caches.
    Derived pointers are refused; every global store must name a separated
    original argument. A whole-view initialized region permits the prologue's
    extra reads even when the original source performs zero work. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar FloatingValue NormalizedTypes NormalizedPrimitive NormalizedMacro
 NormalizedReadonlyCache NormalizedVector NormalizedPacket NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.machine Require Import Memref StaticAttributions.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses.base Require Import NativeArgumentSeparation.
Import ListNotations.
Open Scope string_scope.
Open Scope Z_scope.

Definition cache_buffer_coversb position extent requirement :=
 Nat.eqb(buffer_argument requirement)position && buffer_readable requirement &&
 negb(buffer_writable requirement) && Z.eqb(buffer_alignment requirement mod 4)0 &&
 existsb(fun region=>match initialized_start region,initialized_length region with
 |ContractViewOffset actual,ContractConstant bytes=>Nat.eqb actual position && (4*extent<=?bytes)
 |_,_=>false end)(buffer_initialized requirement).
Definition cache_argument_matchesb function cache :=
 match nth_error(function_parameters function)(readonly_cache_argument cache)with
 |Some(pointer,NormalizedMemref 32 GlobalSpace [Some extent] NormalizedIdentity)=>
 Nat.eqb pointer(readonly_cache_pointer cache) && Z.eqb extent(readonly_cache_extent cache) && negb(readonly_cache_floatingb cache)
 |Some(pointer,NormalizedFloatingMemref Binary32 GlobalSpace [Some extent] NormalizedIdentity)=>
 Nat.eqb pointer(readonly_cache_pointer cache) && Z.eqb extent(readonly_cache_extent cache) && readonly_cache_floatingb cache
 | _=>false end.
Definition cache_is_pointer_typeb ty := match ty with
 |NormalizedMemref _ _ _ _|NormalizedFloatingMemref _ _ _ _=>true|_=>false end.
Fixpoint cache_argument_position (pointer position:nat) (parameters:list(nat*normalized_type)) := match parameters with
 |[]=>None|(actual,_)::rest=>if Nat.eqb actual pointer then Some position
 else cache_argument_position pointer(S position)rest end.
Definition cache_store_separatedb function schema cache operation :=
 negb(existsb(fun binding=>cache_is_pointer_typeb(snd binding))(primitive_results operation)) &&
 if String.eqb(primitive_name operation)"memref.store" then
 match primitive_operands operation with
 |_::(pointer,NormalizedMemref _ GlobalSpace _ _)::_
 | _::(pointer,NormalizedFloatingMemref _ GlobalSpace _ _)::_=>
 match cache_argument_position pointer 0(function_parameters function)with
 |Some position=>native_contract_separatesb schema(readonly_cache_argument cache)position
 |None=>false end
 | _=>true end else true.

Fixpoint cache_region_primitives(region:normalized_region){struct region}:list normalized_primitive:=
 match region with NormalizedRegion _ body=>cache_body_primitives body end
with cache_body_primitives(body:normalized_body){struct body}:list normalized_primitive:=match body with
 |NormalizedEnd operation=>[operation]
 |NormalizedDo instruction rest=>cache_instruction_primitives instruction++cache_body_primitives rest
 |NormalizedMacroDo macro rest=>normalized_macro_expansion macro++cache_body_primitives rest
 |NormalizedVectorDo vector rest=>normalized_vector_expansion vector++cache_body_primitives rest
 |NormalizedPacketDo packet rest=>fp16_packet_expansion packet++cache_body_primitives rest end
with cache_instruction_primitives(instruction:normalized_instruction){struct instruction}:list normalized_primitive:=match instruction with
 |NormalizedPrimitiveInstruction operation=>[operation]
 |NormalizedForInstruction operation region=>operation::cache_region_primitives region
 |NormalizedIfInstruction operation yes no=>operation::(cache_region_primitives yes++cache_region_primitives no)
 |_=>[] end.
Fixpoint cache_region_annotations(region:normalized_region){struct region}:list normalized_readonly_cache:=
 match region with NormalizedRegion _ body=>cache_body_annotations body end
with cache_body_annotations(body:normalized_body){struct body}:list normalized_readonly_cache:=match body with
 |NormalizedEnd _=>[]
 |NormalizedDo instruction rest=>cache_instruction_annotations instruction++cache_body_annotations rest
 |NormalizedMacroDo macro rest=>(match macro with NormalizedReadonlyCacheMacro cache=>[cache]|_=>[]end)++cache_body_annotations rest
 |NormalizedVectorDo _ rest|NormalizedPacketDo _ rest=>cache_body_annotations rest end
with cache_instruction_annotations(instruction:normalized_instruction){struct instruction}:list normalized_readonly_cache:=match instruction with
 |NormalizedForInstruction _ region=>cache_region_annotations region
 |NormalizedIfInstruction _ yes no=>cache_region_annotations yes++cache_region_annotations no|_=>[] end.

Definition cache_view_contract_checkedb function schema cache :=
 readonly_cache_shapeb cache && cache_argument_matchesb function cache &&
 existsb(cache_buffer_coversb(readonly_cache_argument cache)(readonly_cache_extent cache))(contract_buffers schema) &&
 forallb(cache_store_separatedb function schema cache)(cache_region_primitives(function_body function)).
Definition cache_function_storage_fitsb extra function :=
 match cache_region_annotations(function_body function)with
 |[]=>true
 |caches=>match decode_attribution_list Index64 WorkgroupAttribution(function_workgroup function)with
 |Some declarations=>
 (List.fold_right Z.add 0(map attribution_bytes(map fst declarations))+
  List.fold_right Z.add 0(map(fun cache=>4*readonly_cache_extent cache)caches)+extra<=?49152)
 |None=>false end end.
Definition cache_function_native_checkedb function :=
 forallb(fun cache=>readonly_cache_shapeb cache && cache_argument_matchesb function cache)
 (cache_region_annotations(function_body function)).
Definition cache_function_contract_checkedb schema function :=
 forallb(cache_view_contract_checkedb function schema)(cache_region_annotations(function_body function)).
Definition cache_module_contract_checkedb schema source :=
 forallb(fun item=>match item with
 |GpuModuleItem gpu=>forallb(cache_function_contract_checkedb schema)(gpu_module_functions gpu)
 |ReferenceModuleItem function=>cache_function_contract_checkedb schema function
 | _=>false end)(module_items source).

Theorem cache_checked_view_is_an_initialized_readonly_argument : forall function schema cache,
 cache_view_contract_checkedb function schema cache=true ->
 readonly_cache_shapeb cache=true /\ cache_argument_matchesb function cache=true /\
 exists requirement,In requirement(contract_buffers schema) /\
 cache_buffer_coversb(readonly_cache_argument cache)(readonly_cache_extent cache)requirement=true.
Proof.
 intros function schema cache Checked;unfold cache_view_contract_checkedb in Checked.
 repeat rewrite Bool.andb_true_iff in Checked;destruct Checked as[[[Shape Argument]Buffer]Stores].
 apply existsb_exists in Buffer;auto.
Qed.
Theorem cache_checked_view_is_separated_from_all_source_stores : forall function schema cache operation,
 cache_view_contract_checkedb function schema cache=true ->
 In operation(cache_region_primitives(function_body function)) ->
 cache_store_separatedb function schema cache operation=true.
Proof.
 intros function schema cache operation Checked Member;unfold cache_view_contract_checkedb in Checked.
 apply Bool.andb_true_iff in Checked as[_ Stores];apply forallb_forall with(x:=operation)in Stores;assumption.
Qed.
