(** Private normalized proposal builder. Reintake, canonical decoded comparison,
    complete numerical refinement and registration remain separate obligations. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar FloatingValue FloatingBits FloatingConversions FloatingOps NormalizedTypes
  NormalizedFloating NormalizedPrimitive NormalizedVector NormalizedPacket NormalizedStructured NormalizedDeclarations.
From Kcert.Analyses Require Import halfdot.GuardedHalfDotSyntax halfdot.GuardedHalfDotOutput rewrite.NormalizedSourceRewrite.
From Kcert.Spec.problem Require Import PassInterface.
From Kcert.Forms.integer_operands Require Import Rewrite.
From Kcert.Spec.ir Require Import NormalizedMacro.
Import ListNotations.
Open Scope string_scope.

Definition proposal_guard_ids base : guarded_half_dot_ids :=
  {|guarded_dot_valid_carry:=base;guarded_dot_negative_constant:=S base;
    guarded_dot_positive_constant:=Nat.add base 2;guarded_dot_lower_ok:=Nat.add base 3;
    guarded_dot_upper_ok:=Nat.add base 4;guarded_dot_pair_ok:=Nat.add base 5;
    guarded_dot_next_ok:=Nat.add base 6|}.
Definition proposal_output_ids base : guarded_half_dot_output_ids :=
  {|guarded_output_half_zero:=Nat.add base 7;guarded_output_true:=Nat.add base 8;
    guarded_output_fast_half:=Nat.add base 9;guarded_output_fast_valid:=Nat.add base 10;
    guarded_output_wrapper_induction:=Nat.add base 11;guarded_output_wrapper_carry:=Nat.add base 12;
    guarded_output_choice:=Nat.add base 13;guarded_output_fallback_half:=Nat.add base 14|}.
Definition proposal_primitive site name inputs outputs attrs regions :=
  {|primitive_name:=name;primitive_operands:=inputs;primitive_results:=outputs;
    primitive_attributes:=attrs;primitive_region_count:=regions;primitive_static_site:=site|}.
Definition proposal_yield site values := proposal_primitive site "scf.yield" values [] [] 0.
Definition proposal_region body :=
  NormalizedRegion {|normalized_block_count:=1;normalized_block_arguments:=[];
    normalized_region_attributes:=[]|} body.
Definition proposal_add_yield_check carry product next add yield :=
  match primitive_operands add,primitive_operands yield with
  | [(first,NormalizedFloating Binary32);(second,NormalizedFloating Binary32)],
    [(yielded,NormalizedFloating Binary32)]=>
      ((Nat.eqb first carry && Nat.eqb second product) ||
       (Nat.eqb first product && Nat.eqb second carry)) && Nat.eqb yielded next
  | _,_=>false end.

Definition proposal_guarded_suffix base carry body := match body with
  | NormalizedDo (NormalizedPrimitiveInstruction extend_left)
      (NormalizedDo (NormalizedPrimitiveInstruction extend_right)
        (NormalizedDo (NormalizedPrimitiveInstruction multiply)
          (NormalizedDo (NormalizedPrimitiveInstruction add) (NormalizedEnd yield))))=>
    match primitive_operands extend_left,primitive_results extend_left,primitive_operands extend_right,primitive_results extend_right,
      primitive_operands multiply,primitive_results multiply,primitive_results add with
    | [(lhs,NormalizedFloating Binary16)],[(wide_lhs,NormalizedFloating Binary32)],
      [(rhs,NormalizedFloating Binary16)],[(wide_rhs,NormalizedFloating Binary32)],
      [(first,NormalizedFloating Binary32);(second,NormalizedFloating Binary32)],
      [(product,NormalizedFloating Binary32)],[(next,NormalizedFloating Binary32)]=>
      if String.eqb (primitive_name extend_left) "arith.extf" && String.eqb (primitive_name extend_right) "arith.extf" &&
        String.eqb (primitive_name multiply) "arith.mulf" && String.eqb (primitive_name add) "arith.addf" &&
        String.eqb (primitive_name yield) "scf.yield" &&
        ((Nat.eqb first wide_lhs && Nat.eqb second wide_rhs) ||
         (Nat.eqb first wide_rhs && Nat.eqb second wide_lhs)) &&
        proposal_add_yield_check carry product next add yield
      then let guard:=proposal_guard_ids base in let site:=primitive_static_site add in
        let half_operands:=if Nat.eqb first wide_lhs && Nat.eqb second wide_rhs
          then [(lhs,NormalizedFloating Binary16);(rhs,NormalizedFloating Binary16)]
          else [(rhs,NormalizedFloating Binary16);(lhs,NormalizedFloating Binary16)] in
        Some (fold_right (fun operation next=>NormalizedDo (NormalizedPrimitiveInstruction operation) next)
          (NormalizedEnd (proposal_yield (primitive_static_site yield)
            [(next,NormalizedFloating Binary16);(guarded_dot_next_ok guard,NormalizedInteger 1 Signless)]))
          [extend_left;extend_right;multiply;
           proposal_primitive site "arith.cmpf"
             [(guarded_dot_negative_constant guard,NormalizedFloating Binary32);(product,NormalizedFloating Binary32)]
             [(guarded_dot_lower_ok guard,NormalizedInteger 1 Signless)]
             [("predicate",FloatingAttribute (FloatingPredicate FloatOrderedLessEqual))] 0;
           proposal_primitive site "arith.cmpf"
             [(product,NormalizedFloating Binary32);(guarded_dot_positive_constant guard,NormalizedFloating Binary32)]
             [(guarded_dot_upper_ok guard,NormalizedInteger 1 Signless)]
             [("predicate",FloatingAttribute (FloatingPredicate FloatOrderedLessEqual))] 0;
           proposal_primitive site "arith.andi"
             [(guarded_dot_lower_ok guard,NormalizedInteger 1 Signless);(guarded_dot_upper_ok guard,NormalizedInteger 1 Signless)]
             [(guarded_dot_pair_ok guard,NormalizedInteger 1 Signless)] [] 0;
           proposal_primitive site "arith.andi"
             [(guarded_dot_valid_carry guard,NormalizedInteger 1 Signless);(guarded_dot_pair_ok guard,NormalizedInteger 1 Signless)]
             [(guarded_dot_next_ok guard,NormalizedInteger 1 Signless)] [] 0;
           proposal_primitive site "math.fma" (half_operands++[(carry,NormalizedFloating Binary16)])
             [(next,NormalizedFloating Binary16)] [] 0])
      else None
    | _,_,_,_,_,_,_=>None end
  | _=>None end.
Fixpoint proposal_guarded_body base carry body := match proposal_guarded_suffix base carry body with
  | Some changed=>Some changed
  | None=>match body with
    | NormalizedDo operation next=>match proposal_guarded_body base carry next with
      | Some following=>Some (NormalizedDo operation following) | None=>None end
    | NormalizedVectorDo operation next=>match proposal_guarded_body base carry next with
      | Some following=>Some (NormalizedVectorDo operation following) | None=>None end
    | NormalizedPacketDo operation next=>match proposal_guarded_body base carry next with
      | Some following=>Some (NormalizedPacketDo operation following) | None=>None end
    | NormalizedMacroDo operation next=>match proposal_guarded_body base carry next with
      | Some following=>Some (NormalizedMacroDo operation following) | None=>None end
    | _=>None end end.

Definition proposal_guarded_output base body := match body with
  | NormalizedDo (NormalizedForInstruction operation (NormalizedRegion header original_body))
      (NormalizedDo (NormalizedPrimitiveInstruction truncate) following)=>
    match normalized_block_arguments header,primitive_operands operation,primitive_results operation,
      primitive_operands truncate,primitive_results truncate with
    | [(induction,NormalizedIndex);(carry,NormalizedFloating Binary32)],
      [(lower,NormalizedIndex);(upper,NormalizedIndex);(step,NormalizedIndex);(seed,NormalizedFloating Binary32)],
      [(result,NormalizedFloating Binary32)],[(source,NormalizedFloating Binary32)],[(output,NormalizedFloating Binary16)]=>
      if Nat.eqb result source && String.eqb (primitive_name truncate) "arith.truncf" then
      match proposal_guarded_body base carry original_body with
      | Some fast_body=>let guard:=proposal_guard_ids base in let ids:=proposal_output_ids base in
        let site:=primitive_static_site operation in
        let fast_operation:=proposal_primitive site "scf.for"
          [(lower,NormalizedIndex);(upper,NormalizedIndex);(step,NormalizedIndex);
           (guarded_output_half_zero ids,NormalizedFloating Binary16);(guarded_output_true ids,NormalizedInteger 1 Signless)]
          [(guarded_output_fast_half ids,NormalizedFloating Binary16);(guarded_output_fast_valid ids,NormalizedInteger 1 Signless)] [] 1 in
        let fast_header:={|normalized_block_count:=1;normalized_block_arguments:=
          [(induction,NormalizedIndex);(carry,NormalizedFloating Binary16);(guarded_dot_valid_carry guard,NormalizedInteger 1 Signless)];
          normalized_region_attributes:=[]|} in
        let fallback_truncate:=proposal_primitive (primitive_static_site truncate) (primitive_name truncate)
          (primitive_operands truncate) [(guarded_output_fallback_half ids,NormalizedFloating Binary16)]
          (primitive_attributes truncate) (primitive_region_count truncate) in
        let fallback:=proposal_region (NormalizedDo (NormalizedForInstruction operation (NormalizedRegion header original_body))
          (NormalizedDo (NormalizedPrimitiveInstruction fallback_truncate)
            (NormalizedEnd (proposal_yield site [(guarded_output_fallback_half ids,NormalizedFloating Binary16)])))) in
        let yes:=proposal_region (NormalizedEnd (proposal_yield site [(guarded_output_wrapper_carry ids,NormalizedFloating Binary16)])) in
        let choice:=proposal_primitive site "scf.if" [(guarded_output_fast_valid ids,NormalizedInteger 1 Signless)]
          [(guarded_output_choice ids,NormalizedFloating Binary16)] [] 2 in
        let wrapper:=proposal_primitive site "scf.for"
          [(lower,NormalizedIndex);(step,NormalizedIndex);(step,NormalizedIndex);(guarded_output_fast_half ids,NormalizedFloating Binary16)]
          [(output,NormalizedFloating Binary16)] [] 1 in
        let wrapper_header:={|normalized_block_count:=1;normalized_block_arguments:=
          [(guarded_output_wrapper_induction ids,NormalizedIndex);(guarded_output_wrapper_carry ids,NormalizedFloating Binary16)];
          normalized_region_attributes:=[]|} in
        let wrapper_body:=NormalizedDo (NormalizedIfInstruction choice yes fallback)
          (NormalizedEnd (proposal_yield site [(guarded_output_choice ids,NormalizedFloating Binary16)])) in
        Some (fold_right (fun item next=>NormalizedDo (NormalizedPrimitiveInstruction item) next)
          (NormalizedDo (NormalizedForInstruction fast_operation (NormalizedRegion fast_header fast_body))
            (NormalizedDo (NormalizedForInstruction wrapper (NormalizedRegion wrapper_header wrapper_body)) following))
          [proposal_primitive site "arith.constant" [] [(guarded_output_half_zero ids,NormalizedFloating Binary16)]
             [("value",FloatingAttribute (FloatingLiteral 0 (NormalizedFloating Binary16)))] 0;
           proposal_primitive site "arith.constant" [] [(guarded_output_true ids,NormalizedInteger 1 Signless)]
             [("value",IntegerLiteral 1 (NormalizedInteger 1 Signless))] 0;
           proposal_primitive site "arith.constant" [] [(guarded_dot_negative_constant guard,NormalizedFloating Binary32)]
             [("value",FloatingAttribute (FloatingLiteral 3271557120 (NormalizedFloating Binary32)))] 0;
           proposal_primitive site "arith.constant" [] [(guarded_dot_positive_constant guard,NormalizedFloating Binary32)]
             [("value",FloatingAttribute (FloatingLiteral 1124073472 (NormalizedFloating Binary32)))] 0])
      | None=>None end else None
    | _,_,_,_,_=>None end
  | _=>None end.

Fixpoint proposal_guarded_region base path (region:normalized_region) {struct region} : option normalized_region :=
  match region with NormalizedRegion header body=>match proposal_guarded_path base path body with
    | Some changed=>Some (NormalizedRegion header changed) | None=>None end end
with proposal_guarded_path base path (body:normalized_body) {struct body} : option normalized_body := match path,body with
  | [0%nat],_=>proposal_guarded_output base body
  | 0%nat::position::rest,NormalizedDo (NormalizedForInstruction operation region) next=>
      match proposal_guarded_region base (position::rest) region with
      | Some changed=>Some (NormalizedDo (NormalizedForInstruction operation changed) next) | None=>None end
  | S position::rest,NormalizedDo instruction next=>match proposal_guarded_path base (position::rest) next with
      | Some changed=>Some (NormalizedDo instruction changed) | None=>None end
  | position::rest,NormalizedVectorDo transport next=>
      let count:=List.length (normalized_vector_expansion transport) in
      if Nat.leb count position then
        match proposal_guarded_path base ((position-count)%nat::rest) next with
        | Some changed=>Some (NormalizedVectorDo transport changed) | None=>None end
      else None
  | position::rest,NormalizedPacketDo packet next=>
      let count:=List.length (fp16_packet_expansion packet) in
      if Nat.leb count position then
        match proposal_guarded_path base ((position-count)%nat::rest) next with
        | Some changed=>Some (NormalizedPacketDo packet changed) | None=>None end
      else None
  | position::rest,NormalizedMacroDo packet next=>
      let count:=List.length (normalized_macro_expansion packet) in
      if Nat.leb count position then
        match proposal_guarded_path base ((position-count)%nat::rest) next with
        | Some changed=>Some (NormalizedMacroDo packet changed) | None=>None end
      else None
  | _,_=>None end.
Definition proposal_guarded_source base parameters source := match
  parameter_integers parameters,parameter_strings parameters,module_items source with
  | [],[],[GpuModuleItem gpu]=>match gpu_module_functions gpu with [function]=>
      match proposal_guarded_region base (parameter_sites parameters) (function_body function) with
      | Some body=>Some {|module_header:=module_header source;module_symbol:=module_symbol source;
          module_attributes:=module_attributes source;module_items:=[GpuModuleItem
            {|gpu_module_header:=gpu_module_header gpu;gpu_module_symbol:=gpu_module_symbol gpu;
              gpu_module_attributes:=gpu_module_attributes gpu;
              gpu_module_functions:=[operand_function_body function body]|}]|}
      | None=>None end | _=>None end
  | _,_,_=>None end.

(** The compiler derives this range from the complete actual normalized source.
    The caller supplies only a path. Numerical admission and canonical decoded
    comparison still govern acceptance of the resulting proposal. *)
Definition proposal_guarded_fresh_source parameters source := match module_items source with
  | [GpuModuleItem gpu]=>match gpu_module_functions gpu with
    | [function]=>proposal_guarded_source (normalized_rewrite_fresh_base function) parameters source
    | _=>None end
  | _=>None end.
Definition proposal_generated_id_list base :=
  let guard:=proposal_guard_ids base in let ids:=proposal_output_ids base in
  [guarded_dot_valid_carry guard;guarded_dot_negative_constant guard;
   guarded_dot_positive_constant guard;guarded_dot_lower_ok guard;
   guarded_dot_upper_ok guard;guarded_dot_pair_ok guard;guarded_dot_next_ok guard;
   guarded_output_half_zero ids;guarded_output_true ids;guarded_output_fast_half ids;
   guarded_output_fast_valid ids;guarded_output_wrapper_induction ids;
   guarded_output_wrapper_carry ids;guarded_output_choice ids;guarded_output_fallback_half ids].
Lemma proposal_generated_id_list_range : forall base,
  proposal_generated_id_list base=seq base 15.
Proof.
  intros;unfold proposal_generated_id_list,proposal_guard_ids,proposal_output_ids;cbn.
  repeat (f_equal;try lia).
Qed.
Theorem proposal_generated_ids_fresh : forall function id,
  In id (proposal_generated_id_list (normalized_rewrite_fresh_base function)) ->
  ~In id (normalized_rewrite_function_ids function).
Proof.
  intros function id Generated;rewrite proposal_generated_id_list_range in Generated.
  exact (normalized_rewrite_generated_ids_fresh function 15 id Generated).
Qed.
Theorem proposal_generated_ids_unique : forall base,NoDup (proposal_generated_id_list base).
Proof. intros;rewrite proposal_generated_id_list_range;apply seq_NoDup. Qed.
