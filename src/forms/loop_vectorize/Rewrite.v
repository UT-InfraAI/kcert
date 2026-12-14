(** * Width-four and width-eight grouping with fresh lane SSA identifiers.
    Width eight uses two consecutive four-lane transports per memory access.
    This rewrite proposes a source AST. Admission and complete observation
    refinement remain separate obligations before public registration. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar FloatingValue NormalizedTypes NormalizedPrimitive NormalizedFloating
  NormalizedVector NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.machine Require Import ByteEncoding Memref TypedStorage VectorTransport.
From Kcert.Spec.problem Require Import PassInterface.
From Kcert.Analyses Require Import vector.VectorScalarRenaming vector.VectorExpandedLanePlan rewrite.NormalizedGuardedSoftware.
From Kcert.Forms.loop_parallelize Require Import Rewrite.
Import ListNotations.
Open Scope string_scope.
Open Scope Z_scope.
Open Scope list_scope.

(** The request selects a site and a group width: four lanes (one transport
    per memory access) or eight lanes (two consecutive transports). *)
Definition vector_parameter_schema parameters :=
  match parameter_sites parameters,parameter_integers parameters,parameter_strings parameters with
  | [site],[width],[]=>if Z.eqb width 4 then Some (site,4%nat)
      else if Z.eqb width 8 then Some (site,8%nat) else None
  | _,_,_=>None end.
Theorem vector_parameter_schema_exact : forall parameters site width,
  vector_parameter_schema parameters=Some (site,width) ->
  parameter_sites parameters=[site] /\ parameter_integers parameters=[Z.of_nat width] /\ parameter_strings parameters=[] /\
  (width=4 \/ width=8)%nat.
Proof.
  intros [sites integers strings] site width H;unfold vector_parameter_schema in H;cbn in H.
  destruct sites as [|selected [|extra_site sites]],integers as [|requested [|extra_integer integers]],strings;try discriminate.
  destruct (Z.eqb requested 4) eqn:E;[apply Z.eqb_eq in E;inversion H;subst;repeat split;auto|].
  destruct (Z.eqb requested 8) eqn:F;[apply Z.eqb_eq in F;inversion H;subst;repeat split;auto|discriminate].
Qed.
Fixpoint vector_body_local_ids body := match body with
  | NormalizedEnd _=>[]
  | NormalizedDo (NormalizedPrimitiveInstruction operation) following=>
      map fst (primitive_results operation) ++ vector_body_local_ids following
  | NormalizedDo instruction following=>match normalized_guarded_software_shape instruction with
      | Some parts=>guarded_result parts::guarded_local parts::vector_body_local_ids following
      | None=>[] end
  | _=>[] end.
Definition vector_scalar_operation_supported induction operation :=
  Nat.eqb (primitive_region_count operation) 0 &&
  negb (existsb (fun pair=>Nat.eqb induction (fst pair)) (primitive_operands operation)) &&
  match lookup_named (primitive_name operation) primitive_codes with
  | Some CodeConstant | Some (CodeBinary _) | Some CodeCompare | Some CodeSelect
  | Some (CodeFloating FloatingCompareCode) | Some (CodeFloating (FloatingBinaryCode _))
  | Some (CodeFloating FloatingFMACode)
  | Some (CodeFloating FloatingSoftwareUnaryCode) | Some (CodeFloating FloatingSoftwareLogCode)
  | Some (CodeFloating FloatingSoftwareLog1pCode) | Some (CodeFloating FloatingSoftwareErfCode)
  | Some (CodeFloating FloatingBitcastCode)=>true
  | _=>false end.
Theorem vector_scalar_induction_unused : forall induction operation,
  vector_scalar_operation_supported induction operation=true ->
  forall id ty,In (id,ty) (primitive_operands operation) -> id<>induction.
Proof.
  intros induction operation H id ty Hin Heq;subst id.
  unfold vector_scalar_operation_supported in H.
  apply Bool.andb_true_iff in H as [Hleft _];apply Bool.andb_true_iff in Hleft as [_ Habsent].
  apply Bool.negb_true_iff in Habsent.
  assert (Hpresent:existsb (fun pair=>Nat.eqb induction (fst pair)) (primitive_operands operation)=true).
  { apply existsb_exists;exists (induction,ty);split;[exact Hin|apply Nat.eqb_refl]. }
  congruence.
Qed.
(** Integer binary arithmetic may also read the induction. Each lane copy
    renames every local identifier, including the induction, and lane [k]
    binds its renamed induction to [4*g+k] before its body; a lane therefore
    recomputes, for example, the row quotient of its own element index. *)
Definition vector_lane_index_operation_supported operation :=
  Nat.eqb (primitive_region_count operation) 0 &&
  match lookup_named (primitive_name operation) primitive_codes with
  | Some (CodeBinary _)=>true
  | _=>false end.
Definition vector_lane_operation_supported induction operation :=
  vector_scalar_operation_supported induction operation ||
  vector_lane_index_operation_supported operation.
Theorem vector_lane_operation_supported_cases : forall induction operation,
  vector_lane_operation_supported induction operation=true ->
  vector_scalar_operation_supported induction operation=true \/
  (Nat.eqb (primitive_region_count operation) 0=true /\
   exists opcode,lookup_named (primitive_name operation) primitive_codes=Some (CodeBinary opcode)).
Proof.
  intros induction operation H;unfold vector_lane_operation_supported in H.
  apply Bool.orb_true_iff in H as [H|H];[left;exact H|right].
  unfold vector_lane_index_operation_supported in H.
  apply Bool.andb_true_iff in H as [Hregions Hcode];split;[exact Hregions|].
  destruct (lookup_named (primitive_name operation) primitive_codes) as [code|];[|discriminate].
  destruct code;try discriminate;eexists;reflexivity.
Qed.
Definition vector_view_kind ty := match ty with
  | NormalizedMemref 32 GlobalSpace [_] NormalizedIdentity=>Some (IntegerStorage Store32)
  | NormalizedFloatingMemref Binary32 GlobalSpace [_] NormalizedIdentity=>Some (FloatingStorage Binary32)
  | _=>None end.
Definition vector_lane_ids (rename:nat->nat->nat) offset (id:nat) : lane_four nat :=
  {|lane_zero:=rename offset id;lane_one:=rename (offset+1)%nat id;
    lane_two:=rename (offset+2)%nat id;lane_three:=rename (offset+3)%nat id|}.
Definition vector_memory_group mode kind view ty index lanes fresh : normalized_vector_transport :=
  {|normalized_vector_mode:=mode;normalized_vector_kind:=kind;normalized_vector_view:=view;
    normalized_vector_view_type:=ty;normalized_vector_index:=index;
    normalized_vector_lanes:=lanes;normalized_vector_fresh_base:=fresh|}.
(** Packet [p] of a width-[4*k] group covers lanes [4*p] through [4*p+3].
    Packet zero uses the group element index; a later packet uses the renamed
    induction of its first lane, which holds the same index plus [4*p]. *)
Definition vector_packet_element element (rename:nat->nat->nat) induction offset :=
  match offset with O=>element | S _=>rename offset induction end.
Fixpoint vector_memory_packets mode kind view ty element (rename:nat->nat->nat) induction id fresh offset packets following :=
  match packets with
  | O=>following
  | S remaining=>NormalizedVectorDo (vector_memory_group mode kind view ty
      (vector_packet_element element rename induction offset) (vector_lane_ids rename offset id) fresh)
      (vector_memory_packets mode kind view ty element rename induction id (fresh+6)%nat (offset+4)%nat remaining following)
  end.
(** A modular-consecutive load reads a view at [r = remui i, p], where [i]
    is the induction and [p] is an index constant [D] of the prefix that is
    positive, below [2^31] and a multiple of four. Packet [p] of a group reads
    four consecutive elements from [4*((b/4) mod (D/4))], where [b] is the
    packet's first element index. Five index operations at [f..f+4] compute it
    and the transport takes [f+5..f+10]. The decoder rechecks the remainder
    facts against the original source. *)
Definition vector_prefix_divisor operation : option (nat*Z) :=
  match primitive_operands operation,primitive_results operation,primitive_attributes operation with
  | [],[(id,NormalizedIndex)],[(name,IntegerLiteral value NormalizedIndex)]=>
      if String.eqb (primitive_name operation) "arith.constant" && String.eqb name "value" &&
        Nat.eqb (primitive_region_count operation) 0 && vector_divisor_okb value then Some (id,value) else None
  | _,_,_=>None end.
Fixpoint vector_modular_ids induction (divisors:list (nat*Z)) body : list (nat*Z) := match body with
  | NormalizedDo (NormalizedPrimitiveInstruction operation) following=>
      let rest:=vector_modular_ids induction divisors following in
      if String.eqb (primitive_name operation) "arith.remui" && Nat.eqb (primitive_region_count operation) 0 &&
        Nat.eqb (List.length (primitive_attributes operation)) 0 then
        match primitive_operands operation,primitive_results operation with
        | [(numerator,NormalizedIndex);(divisor,NormalizedIndex)],[(result,NormalizedIndex)]=>
            match vector_divisor_lookup divisors divisor with
            | Some value=>if Nat.eqb numerator induction then (result,value)::rest else rest
            | None=>rest end
        | _,_=>rest end
      else rest
  | NormalizedDo _ following=>vector_modular_ids induction divisors following
  | _=>[] end.
Fixpoint vector_modular_packets mode kind view ty element (rename:nat->nat->nat) induction quarter id fresh offset packets following :=
  match packets with
  | O=>following
  | S remaining=>
      NormalizedDo (NormalizedPrimitiveInstruction (normalized_vector_constant fresh 4))
      (NormalizedDo (NormalizedPrimitiveInstruction (normalized_vector_constant (fresh+1)%nat quarter))
      (NormalizedDo (parallel_index_binary "arith.divui" (fresh+2)%nat (vector_packet_element element rename induction offset) fresh)
      (NormalizedDo (parallel_index_binary "arith.remui" (fresh+3)%nat (fresh+2)%nat (fresh+1)%nat)
      (NormalizedDo (parallel_index_binary "arith.muli" (fresh+4)%nat (fresh+3)%nat fresh)
      (NormalizedVectorDo (vector_memory_group mode kind view ty (fresh+4)%nat (vector_lane_ids rename offset id) (fresh+5)%nat)
        (vector_modular_packets mode kind view ty element rename induction quarter id (fresh+11)%nat (offset+4)%nat remaining following))))))
  end.
Definition vector_scalar_lanes width (rename:nat->nat->nat) operation following :=
  fold_right (fun lane tail=>NormalizedDo
    (NormalizedPrimitiveInstruction (vector_rename_primitive (rename lane) operation)) tail)
    following (seq 0 width).

(** Renamed lane copies of a lazy software-unary conditional. Its
    condition and input must not read the induction, as for scalar lanes. *)
Fixpoint vector_guarded_lanes (rename:nat->nat->nat) instruction lanes following :=
  match lanes with
  | []=>Some following
  | lane::rest=>match normalized_rename_guarded_software (rename lane) instruction,
      vector_guarded_lanes rename instruction rest following with
    | Some copy,Some tail=>Some (NormalizedDo copy tail)
    | _,_=>None end end.
Definition vector_guarded_supported induction instruction :=
  match normalized_guarded_software_shape instruction with
  | Some parts=>negb (Nat.eqb (guarded_condition parts) induction) && negb (Nat.eqb (guarded_input parts) induction)
  | None=>false end.
Fixpoint vector_rewrite_element_body width induction index (modular:list (nat*Z)) rename fresh body : option (normalized_body*nat) :=
  match body with
  | NormalizedEnd operation=>if parallel_empty_end "scf.yield" operation
      then Some (body,fresh) else None
  | NormalizedDo (NormalizedPrimitiveInstruction operation) following=>
      if String.eqb (primitive_name operation) "memref.load" then
        match primitive_operands operation,primitive_results operation with
        | [(view,ty);(lane_index,NormalizedIndex)],[(result,_)]=>
            if Nat.eqb lane_index induction && Nat.eqb (primitive_region_count operation) 0 &&
              Nat.eqb (List.length (primitive_attributes operation)) 0 then
              match vector_view_kind ty,vector_rewrite_element_body width induction index modular rename (fresh+6*(width/4))%nat following with
              | Some kind,Some (tail,next)=>Some (vector_memory_packets NormalizedVectorLoad kind view ty index rename induction
                  result fresh 0 (width/4) tail,next)
              | _,_=>None end
            else if negb (Nat.eqb lane_index induction) &&
              match vector_divisor_lookup modular lane_index with Some _=>true | None=>false end &&
              Nat.eqb (primitive_region_count operation) 0 &&
              Nat.eqb (List.length (primitive_attributes operation)) 0 then
              match vector_view_kind ty,vector_divisor_lookup modular lane_index,
                vector_rewrite_element_body width induction index modular rename (fresh+11*(width/4))%nat following with
              | Some kind,Some divisor,Some (tail,next)=>Some (vector_modular_packets NormalizedVectorLoad kind view ty index rename induction
                  (divisor/4) result fresh 0 (width/4) tail,next)
              | _,_,_=>None end
            else if negb (Nat.eqb lane_index induction) &&
              Nat.eqb (primitive_region_count operation) 0 &&
              Nat.eqb (List.length (primitive_attributes operation)) 0 then
              match vector_view_kind ty,vector_rewrite_element_body width induction index modular rename fresh following with
              | Some _,Some (tail,next)=>Some (vector_scalar_lanes width rename operation tail,next)
              | _,_=>None end
            else None
        | _,_=>None end
      else if String.eqb (primitive_name operation) "memref.store" then
        match primitive_operands operation,primitive_results operation with
        | [(value,_);(view,ty);(lane_index,NormalizedIndex)],[]=>
            if Nat.eqb lane_index induction && Nat.eqb (primitive_region_count operation) 0 &&
              Nat.eqb (List.length (primitive_attributes operation)) 0 then
              match vector_view_kind ty,vector_rewrite_element_body width induction index modular rename (fresh+6*(width/4))%nat following with
              | Some kind,Some (tail,next)=>Some (vector_memory_packets NormalizedVectorStore kind view ty index rename induction
                  value fresh 0 (width/4) tail,next)
              | _,_=>None end
            else None
        | _,_=>None end
      else if vector_lane_operation_supported induction operation then
        match vector_rewrite_element_body width induction index modular rename fresh following with
        | Some (tail,next)=>Some (vector_scalar_lanes width rename operation tail,next) | None=>None end
      else None
  | NormalizedDo instruction following=>
      if vector_guarded_supported induction instruction then
        match vector_rewrite_element_body width induction index modular rename fresh following with
        | Some (tail,next)=>match vector_guarded_lanes rename instruction (seq 0 width) tail with
            | Some lanes=>Some (lanes,next) | None=>None end
        | None=>None end
      else None
  | _=>None end.

Definition vector_loop_header operation lower upper step :=
  {|primitive_name:=primitive_name operation;
    primitive_operands:=[(lower,NormalizedIndex);(upper,NormalizedIndex);(step,NormalizedIndex)];
    primitive_results:=primitive_results operation;primitive_attributes:=primitive_attributes operation;
    primitive_region_count:=primitive_region_count operation;primitive_static_site:=primitive_static_site operation|}.
Definition vector_induction_region header induction body := NormalizedRegion
  {|normalized_block_count:=normalized_block_count header;
    normalized_block_arguments:=[(induction,NormalizedIndex)];
    normalized_region_attributes:=normalized_region_attributes header|} body.
Definition vector_lane_induction_prefix width fresh index (induction:nat) (rename:nat->nat->nat) following :=
  fold_right (fun lane tail=>NormalizedDo
    (parallel_index_binary "arith.addi" (rename lane induction) index (fresh+lane)%nat) tail)
    following (seq 0 width).
(** Fresh identifiers: constants [0..width] at [fresh..fresh+width], then the
    quotient, the tail base, the tail start, the group induction, the group
    element index, the lane names and the transport arithmetic. Width four
    gives the original layout. *)
Definition vector_grouped_loop width bound fresh divisors operation region following :=
  match primitive_operands operation,region with
  | [(owner,NormalizedIndex);(upper,NormalizedIndex);(stride,NormalizedIndex)],NormalizedRegion header body=>
      match normalized_block_arguments header with
      | [(induction,NormalizedIndex)]=>
          if String.eqb (primitive_name operation) "scf.for" &&
            Nat.eqb (primitive_region_count operation) 1 &&
            Nat.eqb (List.length (primitive_results operation)) 0 &&
            Nat.eqb (List.length (primitive_attributes operation)) 0 &&
            Nat.eqb (normalized_block_count header) 1 &&
            Nat.eqb (List.length (normalized_region_attributes header)) 0 then
            let local_ids:=induction::vector_body_local_ids body in
            let rename:=fun lane=>vector_lane_rename bound (fresh+width+6)%nat lane local_ids in
            let group_index:=(fresh+width+4)%nat in
            let element_index:=(fresh+width+5)%nat in
            match vector_rewrite_element_body width induction element_index (vector_modular_ids induction divisors body) rename
              (fresh+width+6+width*bound)%nat body with
            | Some (group_body,next)=>
                let full_body:=NormalizedDo
                  (parallel_index_binary "arith.muli" element_index group_index (fresh+width)%nat)
                  (vector_lane_induction_prefix width fresh element_index induction rename group_body) in
                let loops:=NormalizedDo (NormalizedForInstruction
                  (vector_loop_header operation owner (fresh+width+1)%nat stride)
                  (vector_induction_region header group_index full_body))
                  (NormalizedDo (NormalizedForInstruction
                    (vector_loop_header operation (fresh+width+3)%nat upper stride) region) following) in
                let arithmetic:=NormalizedDo (parallel_index_binary "arith.divui" (fresh+width+1)%nat upper (fresh+width)%nat)
                  (NormalizedDo (parallel_index_binary "arith.muli" (fresh+width+2)%nat (fresh+width+1)%nat (fresh+width)%nat)
                  (NormalizedDo (parallel_index_binary "arith.addi" (fresh+width+3)%nat (fresh+width+2)%nat owner) loops)) in
                Some (fold_right (fun lane tail=>NormalizedDo
                  (NormalizedPrimitiveInstruction (normalized_vector_constant (fresh+lane)%nat (Z.of_nat lane))) tail)
                  arithmetic (seq 0 (S width)))
            | None=>None end
          else None
      | _=>None end
  | _,_=>None end.

Fixpoint vector_rewrite_body width bound fresh divisors site body := match body,site with
  | NormalizedDo (NormalizedForInstruction operation region) following,O=>
      vector_grouped_loop width bound fresh divisors operation region following
  | NormalizedDo (NormalizedPrimitiveInstruction operation) following,S rest=>
      let next:=match vector_prefix_divisor operation with Some entry=>entry::divisors | None=>divisors end in
      match vector_rewrite_body width bound fresh next rest following with
      | Some tail=>Some (NormalizedDo (NormalizedPrimitiveInstruction operation) tail) | None=>None end
  | _,_=>None end.
Definition vector_replace_function function body : normalized_function :=
  {|function_operation:=function_operation function;function_symbol:=function_symbol function;
    function_parameters:=function_parameters function;function_returns:=function_returns function;
    function_workgroup:=function_workgroup function;function_private:=function_private function;
    function_attributes:=function_attributes function;function_region_count:=function_region_count function;
    function_extra_fields:=function_extra_fields function;function_operands:=function_operands function;
    function_results:=function_results function;function_body:=body|}.
Definition vector_rewrite_source parameters source :=
  match vector_parameter_schema parameters,module_items source with
  | Some (site,width),[GpuModuleItem gpu]=>match gpu_module_functions gpu with
    | [function]=>match function_body function with NormalizedRegion header body=>
      let bound:=parallel_fresh_base function in
      match vector_rewrite_body width bound bound [] site body with
      | Some next=>Some {|module_header:=module_header source;module_symbol:=module_symbol source;
        module_attributes:=module_attributes source;module_items:=[GpuModuleItem
          {|gpu_module_header:=gpu_module_header gpu;gpu_module_symbol:=gpu_module_symbol gpu;
            gpu_module_attributes:=gpu_module_attributes gpu;
            gpu_module_functions:=[vector_replace_function function (NormalizedRegion header next)]|}]|}
      | None=>None end end
    | _=>None end
  | _,_=>None end.

Theorem vector_function_signature_preserved : forall function body,
  function_parameters (vector_replace_function function body)=function_parameters function /\
  function_returns (vector_replace_function function body)=function_returns function /\
  function_symbol (vector_replace_function function body)=function_symbol function /\
  function_attributes (vector_replace_function function body)=function_attributes function.
Proof. intros;repeat split;reflexivity. Qed.
Theorem vector_primitive_declarations_preserved : forall rename operation,
  primitive_name (vector_rename_primitive rename operation)=primitive_name operation /\
  primitive_attributes (vector_rename_primitive rename operation)=primitive_attributes operation /\
  primitive_region_count (vector_rename_primitive rename operation)=primitive_region_count operation /\
  primitive_static_site (vector_rename_primitive rename operation)=primitive_static_site operation.
Proof. intros;repeat split;reflexivity. Qed.
