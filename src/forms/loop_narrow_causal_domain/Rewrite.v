(** * Candidate construction for [loop.narrow_causal_domain].
    Narrows a target [scf.for] loop whose body is a causal upper-triangular
    guard ([<], [<=], [>=], [>], in either operand order and either branch
    polarity) around an arbitrary active body with an identity noop branch.
    Supports void and arbitrarily carried loops at arbitrary enclosing void-loop
    depth, in clamped [min(hi, B)] mode (default / mode 0) and direct [B] mode
    (mode 1). *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ScalarOps StaticTypes NormalizedTypes
  NormalizedPrimitive NormalizedVector NormalizedPacket NormalizedMacro
  NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.problem Require Import PassInterface.
From Kcert.Analyses Require Import rewrite.NormalizedSourceRewrite rewrite.NormalizedFunctionBody.
Import ListNotations.
Open Scope string_scope.
Open Scope Z_scope.
Open Scope list_scope.

Inductive causal_mode :=
  | CausalClampMode
  | CausalDirectMode.

Definition parse_causal_mode (ints : list Z) : option causal_mode :=
  match ints with
  | [] | [0%Z] => Some CausalClampMode
  | [1%Z] => Some CausalDirectMode
  | _ => None
  end.

Record causal_guard_info := {
  guard_bound : nat;
  guard_inclusive : bool;
  guard_then_active : bool;
}.

(** Classify all 8 signed causal comparison forms (4 predicates x 2 operand
    orders) into the effective upper-bound operand, inclusivity ([iv < bound]
    vs [iv <= row]), and active branch polarity ([yes] vs [no]). *)
Definition classify_causal_cmp (iv : nat) (pred : integer_predicate) (lhs rhs : nat)
    : option causal_guard_info :=
  if Nat.eqb lhs iv then
    if Nat.eqb rhs iv then None else
    match pred with
    | SLt => Some {| guard_bound := rhs; guard_inclusive := false; guard_then_active := true |}
    | SLe => Some {| guard_bound := rhs; guard_inclusive := true;  guard_then_active := true |}
    | SGe => Some {| guard_bound := rhs; guard_inclusive := false; guard_then_active := false |}
    | SGt => Some {| guard_bound := rhs; guard_inclusive := true;  guard_then_active := false |}
    | _ => None
    end
  else if Nat.eqb rhs iv then
    match pred with
    | SGt => Some {| guard_bound := lhs; guard_inclusive := false; guard_then_active := true |}
    | SGe => Some {| guard_bound := lhs; guard_inclusive := true;  guard_then_active := true |}
    | SLe => Some {| guard_bound := lhs; guard_inclusive := false; guard_then_active := false |}
    | SLt => Some {| guard_bound := lhs; guard_inclusive := true;  guard_then_active := false |}
    | _ => None
    end
  else None.

Definition narrow_causal_constant (id : nat) (value : Z) : normalized_instruction :=
  NormalizedPrimitiveInstruction {|
    primitive_name := "arith.constant";
    primitive_operands := [];
    primitive_results := [(id, NormalizedIndex)];
    primitive_attributes := [("value", IntegerLiteral value NormalizedIndex)];
    primitive_region_count := 0;
    primitive_static_site := N.of_nat id
  |}.

Definition narrow_causal_cmpi_slt (id lhs rhs : nat) : normalized_instruction :=
  NormalizedPrimitiveInstruction {|
    primitive_name := "arith.cmpi";
    primitive_operands := [(lhs, NormalizedIndex); (rhs, NormalizedIndex)];
    primitive_results := [(id, NormalizedInteger 1 Signless)];
    primitive_attributes := [("predicate", ComparisonPredicate SLt)];
    primitive_region_count := 0;
    primitive_static_site := N.of_nat id
  |}.

Definition narrow_causal_select (id cond lhs rhs : nat) : normalized_instruction :=
  NormalizedPrimitiveInstruction {|
    primitive_name := "arith.select";
    primitive_operands := [(cond, NormalizedInteger 1 Signless); (lhs, NormalizedIndex); (rhs, NormalizedIndex)];
    primitive_results := [(id, NormalizedIndex)];
    primitive_attributes := [];
    primitive_region_count := 0;
    primitive_static_site := N.of_nat id
  |}.

Definition narrow_causal_for_header (original : normalized_primitive) (new_upper : nat)
    : option normalized_primitive :=
  match primitive_operands original with
  | (lower, NormalizedIndex) :: (_, NormalizedIndex) :: (step, NormalizedIndex) :: initial =>
      Some {|
        primitive_name := primitive_name original;
        primitive_operands := (lower, NormalizedIndex) :: (new_upper, NormalizedIndex) :: (step, NormalizedIndex) :: initial;
        primitive_results := primitive_results original;
        primitive_attributes := primitive_attributes original;
        primitive_region_count := primitive_region_count original;
        primitive_static_site := primitive_static_site original
      |}
  | _ => None
  end.

Definition normalized_empty_block_header (header : normalized_block_header) : bool :=
  Nat.eqb (normalized_block_count header) 1 &&
  no_attributes (normalized_region_attributes header) &&
  Nat.eqb (List.length (normalized_block_arguments header)) 0.

Definition normalized_yield_matches (ids : list nat) (body : normalized_body) : bool :=
  match body with
  | NormalizedEnd op =>
      String.eqb (primitive_name op) "scf.yield" &&
      Nat.eqb (primitive_region_count op) 0 &&
      no_attributes (primitive_attributes op) &&
      Nat.eqb (List.length (primitive_results op)) 0 &&
      list_equalb Nat.eqb (map fst (primitive_operands op)) ids
  | _ => false
  end.

Definition match_normalized_causal_cmp (iv : nat) (op : normalized_primitive)
    : option (nat * causal_guard_info) :=
  match primitive_operands op, primitive_results op, primitive_attributes op with
  | [(lhs, NormalizedIndex); (rhs, NormalizedIndex)],
    [(cond, NormalizedInteger 1 Signless)],
    [(key, ComparisonPredicate pred)] =>
      if String.eqb (primitive_name op) "arith.cmpi" &&
         String.eqb key "predicate" &&
         Nat.eqb (primitive_region_count op) 0
      then
        match classify_causal_cmp iv pred lhs rhs with
        | Some info => Some (cond, info)
        | None => None
        end
      else None
  | _, _, _ => None
  end.

Definition narrow_causal_selected (base : nat) (mode : causal_mode)
    (for_op : normalized_primitive) (for_region : normalized_region) (following : normalized_body)
    : option normalized_body :=
  match primitive_operands for_op, for_region with
  | (lower, NormalizedIndex) :: (upper, NormalizedIndex) :: (step, NormalizedIndex) :: initial,
    NormalizedRegion for_header for_body =>
      match normalized_block_arguments for_header with
      | (iv, NormalizedIndex) :: args =>
          if String.eqb (primitive_name for_op) "scf.for" &&
             Nat.eqb (primitive_region_count for_op) 1 &&
             structured_attributes_validb "scf.for" (primitive_attributes for_op) &&
             Nat.eqb (normalized_block_count for_header) 1 &&
             no_attributes (normalized_region_attributes for_header) &&
             Nat.eqb (List.length initial) (List.length args) &&
             Nat.eqb (List.length (primitive_results for_op)) (List.length args)
          then
            match for_body with
            | NormalizedDo (NormalizedPrimitiveInstruction cmp_op)
                (NormalizedDo (NormalizedIfInstruction if_op
                  (NormalizedRegion yes_hdr yes_body)
                  (NormalizedRegion no_hdr no_body))
                  yield_tail) =>
                match match_normalized_causal_cmp iv cmp_op, primitive_operands if_op with
                | Some (cond, info), [(if_cond, NormalizedInteger 1 Signless)] =>
                    let arg_ids := map fst args in
                    let if_res_ids := map fst (primitive_results if_op) in
                    let '(active_body, noop_body) :=
                      if guard_then_active info then (yes_body, no_body) else (no_body, yes_body) in
                    if String.eqb (primitive_name if_op) "scf.if" &&
                       Nat.eqb (primitive_region_count if_op) 2 &&
                       no_attributes (primitive_attributes if_op) &&
                       Nat.eqb if_cond cond &&
                       Nat.eqb (List.length if_res_ids) (List.length args) &&
                       normalized_empty_block_header yes_hdr &&
                       normalized_empty_block_header no_hdr &&
                       normalized_yield_matches if_res_ids yield_tail &&
                       normalized_yield_matches arg_ids noop_body &&
                       negb (existsb (Nat.eqb (guard_bound info)) arg_ids) &&
                       negb (existsb (Nat.eqb cond) (normalized_rewrite_body_ids active_body))
                    then
                      let '(prefix, new_upper) :=
                        match guard_inclusive info, mode with
                        | false, CausalClampMode =>
                            ([narrow_causal_cmpi_slt base upper (guard_bound info);
                              narrow_causal_select (base + 1)%nat base upper (guard_bound info)],
                             (base + 1)%nat)
                        | false, CausalDirectMode =>
                            ([], guard_bound info)
                        | true, CausalClampMode =>
                            ([narrow_causal_constant base 1%Z;
                              normalized_rewrite_index_binary "arith.addi" (base + 1)%nat (guard_bound info) base;
                              narrow_causal_cmpi_slt (base + 2)%nat upper (base + 1)%nat;
                              narrow_causal_select (base + 3)%nat (base + 2)%nat upper (base + 1)%nat],
                             (base + 3)%nat)
                        | true, CausalDirectMode =>
                            ([narrow_causal_constant base 1%Z;
                              normalized_rewrite_index_binary "arith.addi" (base + 1)%nat (guard_bound info) base],
                             (base + 1)%nat)
                        end in
                      match narrow_causal_for_header for_op new_upper with
                      | Some new_for_op =>
                          Some (fold_right NormalizedDo
                            (NormalizedDo
                              (NormalizedForInstruction new_for_op (NormalizedRegion for_header active_body))
                              following)
                            prefix)
                      | None => None
                      end
                    else None
                | _, _ => None
                end
            | _ => None
            end
          else None
      | _ => None
      end
  | _, _ => None
  end.

Definition narrow_causal_void_for (for_op : normalized_primitive) (for_region : normalized_region) : bool :=
  match primitive_operands for_op, primitive_results for_op, for_region with
  | [(_, NormalizedIndex); (_, NormalizedIndex); (_, NormalizedIndex)], [],
    NormalizedRegion for_header _ =>
      match normalized_block_arguments for_header with
      | [(_, NormalizedIndex)] =>
          String.eqb (primitive_name for_op) "scf.for" &&
          Nat.eqb (primitive_region_count for_op) 1 &&
          structured_attributes_validb "scf.for" (primitive_attributes for_op) &&
          Nat.eqb (normalized_block_count for_header) 1 &&
          no_attributes (normalized_region_attributes for_header)
      | _ => false
      end
  | _, _, _ => false
  end.

Fixpoint narrow_causal_domain_region (base : nat) (mode : causal_mode) (path : list nat)
    (region : normalized_region) {struct region} : option normalized_region :=
  match region with
  | NormalizedRegion header body =>
      match narrow_causal_domain_body base mode path body with
      | Some next => Some (NormalizedRegion header next)
      | None => None
      end
  end
with narrow_causal_domain_body (base : nat) (mode : causal_mode) (path : list nat)
    (body : normalized_body) {struct body} : option normalized_body :=
  match body, path with
  | NormalizedDo (NormalizedForInstruction for_op for_region) following, [0%nat] =>
      narrow_causal_selected base mode for_op for_region following
  | NormalizedDo (NormalizedForInstruction for_op for_region) following, 0%nat :: pos :: rest =>
      if narrow_causal_void_for for_op for_region then
        match narrow_causal_domain_region base mode (pos :: rest) for_region with
        | Some next_region => Some (NormalizedDo (NormalizedForInstruction for_op next_region) following)
        | None => None
        end
      else None
  | NormalizedDo instruction following, S position :: rest =>
      match narrow_causal_domain_body base mode (position :: rest) following with
      | Some next => Some (NormalizedDo instruction next)
      | None => None
      end
  | NormalizedVectorDo transport following, position :: rest =>
      let count := List.length (normalized_vector_expansion transport) in
      if Nat.leb count position then
        match narrow_causal_domain_body base mode ((position - count)%nat :: rest) following with
        | Some next => Some (NormalizedVectorDo transport next)
        | None => None
        end
      else None
  | NormalizedPacketDo packet following, position :: rest =>
      let count := List.length (fp16_packet_expansion packet) in
      if Nat.leb count position then
        match narrow_causal_domain_body base mode ((position - count)%nat :: rest) following with
        | Some next => Some (NormalizedPacketDo packet next)
        | None => None
        end
      else None
  | NormalizedMacroDo macro_value following, position :: rest =>
      let count := List.length (normalized_macro_expansion macro_value) in
      if Nat.leb count position then
        match narrow_causal_domain_body base mode ((position - count)%nat :: rest) following with
        | Some next => Some (NormalizedMacroDo macro_value next)
        | None => None
        end
      else None
  | _, _ => None
  end.

Definition narrow_causal_domain_source (parameters : pass_parameters) (source : normalized_module)
    : option normalized_module :=
  match parse_causal_mode (parameter_integers parameters), parameter_strings parameters, module_items source with
  | Some mode, [], [GpuModuleItem gpu] =>
      match gpu_module_functions gpu with
      | [function] =>
          match narrow_causal_domain_region (normalized_rewrite_fresh_base function) mode
                  (parameter_sites parameters) (function_body function) with
          | Some body =>
              Some {|
                module_header := module_header source;
                module_symbol := module_symbol source;
                module_attributes := module_attributes source;
                module_items := [GpuModuleItem {|
                  gpu_module_header := gpu_module_header gpu;
                  gpu_module_symbol := gpu_module_symbol gpu;
                  gpu_module_attributes := gpu_module_attributes gpu;
                  gpu_module_functions := [operand_function_body function body]
                |}]
              |}
          | None => None
          end
      | _ => None
      end
  | _, _, _ => None
  end.
