(** * Candidate construction for [loop.specialize_aligned].
    Untrusted structural rewrites on normalized MLIR regions at deterministic
    instruction paths. Semantic eligibility and exact refinement are checked
    independently on decoded IR in [Checked.v] and [Extension.v]. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat.
From Kcert.Spec.ir Require Import Scalar NormalizedTypes NormalizedPrimitive NormalizedVector
  NormalizedPacket NormalizedMacro NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.problem Require Import PassInterface.
From Kcert.Analyses.base Require Import Deciders.
From Kcert.Analyses.rewrite Require Import NormalizedSourceRewrite NormalizedBodyEdit.
Import ListNotations.
Open Scope string_scope.
Open Scope list_scope.

Inductive specialize_mode :=
  | SpecializeDropEmptyLoop
  | SpecializeFoldUnitLoop
  | SpecializeIf (branch : bool)
  | SpecializeFoldCompare (value : bool)
  | SpecializeFoldSelect (branch : bool)
  | SpecializeFoldCompareSelect (value : bool).

Definition decode_specialize_mode (ints : list Z) : option specialize_mode :=
  match ints with
  | [0%Z] => Some SpecializeDropEmptyLoop
  | [1%Z] => Some SpecializeFoldUnitLoop
  | [2%Z; 1%Z] => Some (SpecializeIf true)
  | [2%Z; 0%Z] => Some (SpecializeIf false)
  | [3%Z; 1%Z] => Some (SpecializeFoldCompare true)
  | [3%Z; 0%Z] => Some (SpecializeFoldCompare false)
  | [4%Z; 1%Z] => Some (SpecializeFoldSelect true)
  | [4%Z; 0%Z] => Some (SpecializeFoldSelect false)
  | [5%Z; 1%Z] => Some (SpecializeFoldCompareSelect true)
  | [5%Z; 0%Z] => Some (SpecializeFoldCompareSelect false)
  | _ => None
  end.

Definition in_nat_listb (x : nat) (xs : list nat) : bool :=
  existsb (Nat.eqb x) xs.

Definition disjoint_nat_listsb (xs ys : list nat) : bool :=
  forallb (fun x => negb (in_nat_listb x ys)) xs.

Definition normalized_type_eqb (a b : normalized_type) : bool :=
  if normalized_type_eq_dec a b then true else false.

Fixpoint normalized_body_top_result_ids (body : normalized_body) : list nat :=
  match body with
  | NormalizedEnd op => map fst (primitive_results op)
  | NormalizedDo inst rest =>
      normalized_instruction_result_ids inst ++ normalized_body_top_result_ids rest
  | NormalizedVectorDo transport rest =>
      List.concat (map (fun p => map fst (primitive_results p)) (normalized_vector_expansion transport))
      ++ normalized_body_top_result_ids rest
  | NormalizedPacketDo packet rest =>
      List.concat (map (fun p => map fst (primitive_results p)) (fp16_packet_expansion packet))
      ++ normalized_body_top_result_ids rest
  | NormalizedMacroDo macro rest =>
      List.concat (map (fun p => map fst (primitive_results p)) (normalized_macro_expansion macro))
      ++ normalized_body_top_result_ids rest
  end.

Definition subst_normalized_primitive (old new : nat) (op : normalized_primitive) : normalized_primitive :=
  {| primitive_name := primitive_name op;
     primitive_operands :=
       map (fun pair => (if Nat.eqb (fst pair) old then new else fst pair, snd pair))
         (primitive_operands op);
     primitive_results := primitive_results op;
     primitive_attributes := primitive_attributes op;
     primitive_region_count := primitive_region_count op;
     primitive_static_site := primitive_static_site op |}.

Definition primitive_binds_either (old new : nat) (op : normalized_primitive) : bool :=
  let defs := map fst (primitive_results op) in
  in_nat_listb old defs || in_nat_listb new defs.

Fixpoint subst_normalized_region (old new : nat) (region : normalized_region) {struct region}
  : option normalized_region :=
  match region with
  | NormalizedRegion header body =>
      let args := map fst (normalized_block_arguments header) in
      if in_nat_listb old args || in_nat_listb new args then None
      else
        match subst_normalized_body old new body with
        | Some next => Some (NormalizedRegion header next)
        | None => None
        end
  end
with subst_normalized_body (old new : nat) (body : normalized_body) {struct body}
  : option normalized_body :=
  match body with
  | NormalizedEnd op =>
      if primitive_binds_either old new op then None
      else Some (NormalizedEnd (subst_normalized_primitive old new op))
  | NormalizedDo inst rest =>
      match subst_normalized_instruction old new inst, subst_normalized_body old new rest with
      | Some inst', Some rest' => Some (NormalizedDo inst' rest')
      | _, _ => None
      end
  | NormalizedVectorDo transport rest =>
      let ids := List.concat (map normalized_rewrite_primitive_ids (normalized_vector_expansion transport)) in
      let defs := List.concat (map (fun p => map fst (primitive_results p)) (normalized_vector_expansion transport)) in
      if in_nat_listb old ids || in_nat_listb new defs then None
      else
        match subst_normalized_body old new rest with
        | Some rest' => Some (NormalizedVectorDo transport rest')
        | None => None
        end
  | NormalizedPacketDo packet rest =>
      let ids := List.concat (map normalized_rewrite_primitive_ids (fp16_packet_expansion packet)) in
      let defs := List.concat (map (fun p => map fst (primitive_results p)) (fp16_packet_expansion packet)) in
      if in_nat_listb old ids || in_nat_listb new defs then None
      else
        match subst_normalized_body old new rest with
        | Some rest' => Some (NormalizedPacketDo packet rest')
        | None => None
        end
  | NormalizedMacroDo macro rest =>
      let ids := normalized_macro_fresh_base macro ::
        List.concat (map normalized_rewrite_primitive_ids (normalized_macro_expansion macro)) in
      let defs := normalized_macro_fresh_base macro ::
        List.concat (map (fun p => map fst (primitive_results p)) (normalized_macro_expansion macro)) in
      if in_nat_listb old ids || in_nat_listb new defs then None
      else
        match subst_normalized_body old new rest with
        | Some rest' => Some (NormalizedMacroDo macro rest')
        | None => None
        end
  end
with subst_normalized_instruction (old new : nat) (inst : normalized_instruction) {struct inst}
  : option normalized_instruction :=
  match inst with
  | NormalizedPrimitiveInstruction op =>
      if primitive_binds_either old new op then None
      else Some (NormalizedPrimitiveInstruction (subst_normalized_primitive old new op))
  | NormalizedIfInstruction op yes no =>
      if primitive_binds_either old new op then None
      else
        match subst_normalized_region old new yes, subst_normalized_region old new no with
        | Some yes', Some no' =>
            Some (NormalizedIfInstruction (subst_normalized_primitive old new op) yes' no')
        | _, _ => None
        end
  | NormalizedForInstruction op region =>
      if primitive_binds_either old new op then None
      else
        match subst_normalized_region old new region with
        | Some region' =>
            Some (NormalizedForInstruction (subst_normalized_primitive old new op) region')
        | None => None
        end
  | UnsupportedStructuredInstruction _ => None
  end.

Fixpoint splice_normalized_body (prefix following : normalized_body) : option normalized_body :=
  match prefix with
  | NormalizedEnd op =>
      if normalized_rewrite_empty_end "scf.yield" op then Some following else None
  | NormalizedDo inst rest =>
      match splice_normalized_body rest following with
      | Some next => Some (NormalizedDo inst next)
      | None => None
      end
  | NormalizedVectorDo transport rest =>
      match splice_normalized_body rest following with
      | Some next => Some (NormalizedVectorDo transport next)
      | None => None
      end
  | NormalizedPacketDo packet rest =>
      match splice_normalized_body rest following with
      | Some next => Some (NormalizedPacketDo packet next)
      | None => None
      end
  | NormalizedMacroDo macro rest =>
      match splice_normalized_body rest following with
      | Some next => Some (NormalizedMacroDo macro next)
      | None => None
      end
  end.

Definition specialize_drop_empty_loop (body : normalized_body) : option normalized_body :=
  match body with
  | NormalizedDo (NormalizedForInstruction op (NormalizedRegion header _)) following =>
      match primitive_operands op, primitive_results op, normalized_block_arguments header with
      | [(_, NormalizedIndex); (_, NormalizedIndex); (_, NormalizedIndex)], [], [(_, NormalizedIndex)] =>
          if String.eqb (primitive_name op) "scf.for" &&
             Nat.eqb (primitive_region_count op) 1 &&
             structured_attributes_validb "scf.for" (primitive_attributes op) &&
             Nat.eqb (normalized_block_count header) 1 &&
             no_attributes (normalized_region_attributes header)
          then Some following
          else None
      | _, _, _ => None
      end
  | _ => None
  end.

Definition specialize_fold_unit_loop (body : normalized_body) : option normalized_body :=
  match body with
  | NormalizedDo (NormalizedForInstruction op (NormalizedRegion header loop_body)) following =>
      match primitive_operands op, primitive_results op, normalized_block_arguments header with
      | [(lower, NormalizedIndex); (_, NormalizedIndex); (_, NormalizedIndex)], [], [(iv, NormalizedIndex)] =>
          if String.eqb (primitive_name op) "scf.for" &&
             Nat.eqb (primitive_region_count op) 1 &&
             structured_attributes_validb "scf.for" (primitive_attributes op) &&
             Nat.eqb (normalized_block_count header) 1 &&
             no_attributes (normalized_region_attributes header) &&
             negb (Nat.eqb iv lower)
          then
            match subst_normalized_body iv lower loop_body with
            | Some subst_body =>
                if disjoint_nat_listsb (normalized_body_top_result_ids subst_body)
                     (normalized_rewrite_body_ids following)
                then splice_normalized_body subst_body following
                else None
            | None => None
            end
          else None
      | _, _, _ => None
      end
  | _ => None
  end.

Definition specialize_if_branch (branch : bool) (body : normalized_body) : option normalized_body :=
  match body with
  | NormalizedDo (NormalizedIfInstruction op yes no) following =>
      match primitive_operands op, primitive_results op with
      | [(_, NormalizedInteger 1%nat Signless)], [] =>
          if String.eqb (primitive_name op) "scf.if" &&
             Nat.eqb (primitive_region_count op) 2 &&
             no_attributes (primitive_attributes op)
          then
            match (if branch then yes else no) with
            | NormalizedRegion header branch_body =>
                if Nat.eqb (normalized_block_count header) 1 &&
                   no_attributes (normalized_region_attributes header) &&
                   match normalized_block_arguments header with [] => true | _ => false end &&
                   disjoint_nat_listsb (normalized_body_top_result_ids branch_body)
                     (normalized_rewrite_body_ids following)
                then splice_normalized_body branch_body following
                else None
            end
          else None
      | _, _ => None
      end
  | _ => None
  end.

Definition specialize_fold_compare (value : bool) (body : normalized_body) : option normalized_body :=
  match body with
  | NormalizedDo (NormalizedPrimitiveInstruction op) following =>
      match primitive_operands op, primitive_results op, primitive_attributes op with
      | [(_, NormalizedIndex); (_, NormalizedIndex)],
        [(dst, NormalizedInteger 1%nat Signless)],
        [(key, ComparisonPredicate _)] =>
          if String.eqb (primitive_name op) "arith.cmpi" &&
             Nat.eqb (primitive_region_count op) 0 &&
             String.eqb key "predicate"
          then
            let literal : Z := if value then 1%Z else 0%Z in
            let const_op :=
              {| primitive_name := "arith.constant";
                 primitive_operands := [];
                 primitive_results := [(dst, NormalizedInteger 1%nat Signless)];
                 primitive_attributes := [("value", IntegerLiteral literal (NormalizedInteger 1%nat Signless))];
                 primitive_region_count := 0%nat;
                 primitive_static_site := primitive_static_site op |} in
            Some (NormalizedDo (NormalizedPrimitiveInstruction const_op) following)
          else None
      | _, _, _ => None
      end
  | _ => None
  end.

Definition specialize_fold_select (branch : bool) (body : normalized_body) : option normalized_body :=
  match body with
  | NormalizedDo (NormalizedPrimitiveInstruction op) following =>
      match primitive_operands op, primitive_results op with
      | [(_, NormalizedInteger 1%nat Signless); (lhs, ty1); (rhs, ty2)], [(dst, ty_res)] =>
          if String.eqb (primitive_name op) "arith.select" &&
             Nat.eqb (primitive_region_count op) 0 &&
             no_attributes (primitive_attributes op) &&
             normalized_type_eqb ty1 ty_res &&
             normalized_type_eqb ty2 ty_res
          then
            let chosen := if branch then lhs else rhs in
            if negb (Nat.eqb dst chosen)
            then subst_normalized_body dst chosen following
            else None
          else None
      | _, _ => None
      end
  | _ => None
  end.

Definition specialize_fold_compare_select (value : bool) (body : normalized_body) : option normalized_body :=
  match body with
  | NormalizedDo (NormalizedPrimitiveInstruction cmp_op)
      (NormalizedDo (NormalizedPrimitiveInstruction sel_op) following) =>
      match primitive_operands cmp_op, primitive_results cmp_op, primitive_attributes cmp_op,
            primitive_operands sel_op, primitive_results sel_op with
      | [(_, NormalizedIndex); (_, NormalizedIndex)],
        [(cmp_dst, NormalizedInteger 1%nat Signless)],
        [(key, ComparisonPredicate _)],
        [(cond, NormalizedInteger 1%nat Signless); (lhs, ty1); (rhs, ty2)],
        [(sel_dst, ty_res)] =>
          if String.eqb (primitive_name cmp_op) "arith.cmpi" &&
             Nat.eqb (primitive_region_count cmp_op) 0 &&
             String.eqb key "predicate" &&
             String.eqb (primitive_name sel_op) "arith.select" &&
             Nat.eqb (primitive_region_count sel_op) 0 &&
             no_attributes (primitive_attributes sel_op) &&
             Nat.eqb cond cmp_dst &&
             normalized_type_eqb ty1 ty_res &&
             normalized_type_eqb ty2 ty_res
          then
            let chosen := if value then lhs else rhs in
            if negb (Nat.eqb sel_dst chosen) then
              match subst_normalized_body sel_dst chosen following with
              | Some following' =>
                  let literal : Z := if value then 1%Z else 0%Z in
                  let const_op :=
                    {| primitive_name := "arith.constant";
                       primitive_operands := [];
                       primitive_results := [(cmp_dst, NormalizedInteger 1%nat Signless)];
                       primitive_attributes := [("value", IntegerLiteral literal (NormalizedInteger 1%nat Signless))];
                       primitive_region_count := 0%nat;
                       primitive_static_site := primitive_static_site cmp_op |} in
                  Some (NormalizedDo (NormalizedPrimitiveInstruction const_op) following')
              | None => None
              end
            else None
          else None
      | _, _, _, _, _ => None
      end
  | _ => None
  end.

Definition specialize_selected (mode : specialize_mode) (body : normalized_body) : option normalized_body :=
  match mode with
  | SpecializeDropEmptyLoop => specialize_drop_empty_loop body
  | SpecializeFoldUnitLoop => specialize_fold_unit_loop body
  | SpecializeIf branch => specialize_if_branch branch body
  | SpecializeFoldCompare value => specialize_fold_compare value body
  | SpecializeFoldSelect branch => specialize_fold_select branch body
  | SpecializeFoldCompareSelect value => specialize_fold_compare_select value body
  end.

Definition specialize_aligned_source (parameters : pass_parameters) (source : normalized_module)
  : option normalized_module :=
  match parameter_strings parameters, decode_specialize_mode (parameter_integers parameters) with
  | [], Some mode =>
      normalized_edit_source (fun _ body => specialize_selected mode body)
        (parameter_sites parameters) source
  | _, _ => None
  end.

Lemma decode_specialize_mode_integers : forall ints mode,
  decode_specialize_mode ints = Some mode ->
  (ints = [0%Z] /\ mode = SpecializeDropEmptyLoop) \/
  (ints = [1%Z] /\ mode = SpecializeFoldUnitLoop) \/
  (ints = [2%Z; 1%Z] /\ mode = SpecializeIf true) \/
  (ints = [2%Z; 0%Z] /\ mode = SpecializeIf false) \/
  (ints = [3%Z; 1%Z] /\ mode = SpecializeFoldCompare true) \/
  (ints = [3%Z; 0%Z] /\ mode = SpecializeFoldCompare false) \/
  (ints = [4%Z; 1%Z] /\ mode = SpecializeFoldSelect true) \/
  (ints = [4%Z; 0%Z] /\ mode = SpecializeFoldSelect false) \/
  (ints = [5%Z; 1%Z] /\ mode = SpecializeFoldCompareSelect true) \/
  (ints = [5%Z; 0%Z] /\ mode = SpecializeFoldCompareSelect false).
Proof.
  intros ints mode H.
  destruct ints as [|m [|v [|extra rest]]]; cbn [decode_specialize_mode] in H; try discriminate;
    repeat match goal with
    | H : match ?x with _ => _ end = Some _ |- _ => destruct x; cbn in H; try discriminate
    end;
    inversion H; subst;
    repeat (try (left; split; reflexivity); right); split; reflexivity.
Qed.
