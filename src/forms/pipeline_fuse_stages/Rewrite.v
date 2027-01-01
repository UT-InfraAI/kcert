(** * Normalized source rewrite for [pipeline.fuse_tile_stages] (Layer 5).

    Navigates [parameter_sites parameters] through arbitrary enclosing void
    loops to a pair of adjacent void [scf.for] loops [ForA; ForB] with
    identical (or provably equal constant) bounds [(lo, hi, step)],
    alpha-renames all locally bound SSA IDs of [ForB] using
    [normalized_rewrite_fresh_base] (substituting [ivB -> ivA]), and fuses
    them into a single void [scf.for] loop whose body is [bodyA ++ bodyB']. *)

From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat.
From Kcert.Spec.ir Require Import Scalar NormalizedTypes NormalizedPrimitive
  NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.problem Require Import PassInterface.
From Kcert.Analyses Require Import rewrite.NormalizedSourceRewrite.
From Kcert.Forms.integer_operands Require Import Rewrite.
Import ListNotations.
Open Scope string_scope.
Open Scope Z_scope.
Open Scope list_scope.

(** Lookup an SSA renaming in an association list (defaulting to identity). *)
Fixpoint fuse_lookup_ren (env : list (nat * nat)) (id : nat) : nat :=
  match env with
  | [] => id
  | (k, v) :: rest => if Nat.eqb id k then v else fuse_lookup_ren rest id
  end.

Definition fuse_rename_typed_ids (env : list (nat * nat))
    (items : list (nat * normalized_type)) : list (nat * normalized_type) :=
  map (fun '(id, ty) => (fuse_lookup_ren env id, ty)) items.

Fixpoint fuse_alloc_fresh (next_id : nat) (items : list (nat * normalized_type))
    : list (nat * normalized_type) * list (nat * nat) * nat :=
  match items with
  | [] => ([], [], next_id)
  | (old_id, ty) :: rest =>
      let '(rest_items, rest_env, final_id) := fuse_alloc_fresh (S next_id) rest in
      ((next_id, ty) :: rest_items, (old_id, next_id) :: rest_env, final_id)
  end.

Definition fuse_rename_primitive_operands (env : list (nat * nat))
    (op : normalized_primitive) : normalized_primitive :=
  {| primitive_name := primitive_name op;
     primitive_operands := fuse_rename_typed_ids env (primitive_operands op);
     primitive_results := primitive_results op;
     primitive_attributes := primitive_attributes op;
     primitive_region_count := primitive_region_count op;
     primitive_static_site := primitive_static_site op |}.

Definition fuse_rebuild_primitive (env : list (nat * nat)) (next_id : nat)
    (op : normalized_primitive)
    : normalized_primitive * list (nat * nat) * nat :=
  let '(new_res, ext, next') := fuse_alloc_fresh next_id (primitive_results op) in
  ({| primitive_name := primitive_name op;
      primitive_operands := fuse_rename_typed_ids env (primitive_operands op);
      primitive_results := new_res;
      primitive_attributes := primitive_attributes op;
      primitive_region_count := primitive_region_count op;
      primitive_static_site := primitive_static_site op |},
   ext ++ env,
   next').

(** Alpha-rename all locally bound SSA IDs in a [normalized_region] /
    [normalized_body] / [normalized_instruction], threading a monotonically
    increasing fresh ID counter [next_id]. *)
Fixpoint fuse_alpha_region (env : list (nat * nat)) (next_id : nat)
    (region : normalized_region) {struct region} : option (normalized_region * nat) :=
  match region with
  | NormalizedRegion hdr body =>
      let '(new_args, ext, next1) := fuse_alloc_fresh next_id (normalized_block_arguments hdr) in
      match fuse_alpha_body (ext ++ env) next1 body with
      | Some (body', next2) =>
          Some (NormalizedRegion
                  {| normalized_block_count := normalized_block_count hdr;
                     normalized_block_arguments := new_args;
                     normalized_region_attributes := normalized_region_attributes hdr |}
                  body',
                next2)
      | None => None
      end
  end
with fuse_alpha_body (env : list (nat * nat)) (next_id : nat)
    (body : normalized_body) {struct body} : option (normalized_body * nat) :=
  match body with
  | NormalizedEnd op =>
      if Nat.eqb (List.length (primitive_results op)) 0%nat
      then Some (NormalizedEnd (fuse_rename_primitive_operands env op), next_id)
      else None
  | NormalizedDo instr tail =>
      match fuse_alpha_instruction env next_id instr with
      | Some (instr', env', next1) =>
          match fuse_alpha_body env' next1 tail with
          | Some (tail', next2) => Some (NormalizedDo instr' tail', next2)
          | None => None
          end
      | None => None
      end
  | _ => None
  end
with fuse_alpha_instruction (env : list (nat * nat)) (next_id : nat)
    (instr : normalized_instruction) {struct instr}
    : option (normalized_instruction * list (nat * nat) * nat) :=
  match instr with
  | NormalizedPrimitiveInstruction op =>
      let '(op', env', next') := fuse_rebuild_primitive env next_id op in
      Some (NormalizedPrimitiveInstruction op', env', next')
  | NormalizedIfInstruction op yes no =>
      match fuse_alpha_region env next_id yes with
      | Some (yes', next1) =>
          match fuse_alpha_region env next1 no with
          | Some (no', next2) =>
              let '(op', env', next3) := fuse_rebuild_primitive env next2 op in
              Some (NormalizedIfInstruction op' yes' no', env', next3)
          | None => None
          end
      | None => None
      end
  | NormalizedForInstruction op region =>
      match fuse_alpha_region env next_id region with
      | Some (region', next1) =>
          let '(op', env', next2) := fuse_rebuild_primitive env next1 op in
          Some (NormalizedForInstruction op' region', env', next2)
      | None => None
      end
  | UnsupportedStructuredInstruction _ => None
  end.

(** Concatenate two normalized loop bodies, stripping [first]'s empty
    [scf.yield] terminator. *)
Fixpoint append_normalized_yield_body (first second : normalized_body)
    : option normalized_body :=
  match first with
  | NormalizedEnd op =>
      if normalized_rewrite_empty_end "scf.yield" op then Some second else None
  | NormalizedDo instr tail =>
      match append_normalized_yield_body tail second with
      | Some tail' => Some (NormalizedDo instr tail')
      | None => None
      end
  | _ => None
  end.

Fixpoint lookup_index_constant (constants : list (nat * Z)) (id : nat) : option Z :=
  match constants with
  | [] => None
  | (k, v) :: rest => if Nat.eqb id k then Some v else lookup_index_constant rest id
  end.

Definition same_bound_idb (constants : list (nat * Z)) (a b : nat) : bool :=
  Nat.eqb a b ||
  match lookup_index_constant constants a, lookup_index_constant constants b with
  | Some va, Some vb => Z.eqb va vb
  | _, _ => false
  end.

Definition is_void_for_headerb (op : normalized_primitive) (hdr : normalized_block_header) : bool :=
  String.eqb (primitive_name op) "scf.for" &&
  Nat.eqb (primitive_region_count op) 1%nat &&
  no_attributes (primitive_attributes op) &&
  Nat.eqb (List.length (primitive_results op)) 0%nat &&
  Nat.eqb (normalized_block_count hdr) 1%nat &&
  no_attributes (normalized_region_attributes hdr).

Definition fuse_adjacent_void_loops (constants : list (nat * Z)) (base : nat)
    (opA : normalized_primitive) (regA : normalized_region)
    (opB : normalized_primitive) (regB : normalized_region)
    (rest : normalized_body) : option normalized_body :=
  match primitive_operands opA, regA, primitive_operands opB, regB with
  | [(loA, NormalizedIndex); (hiA, NormalizedIndex); (stA, NormalizedIndex)],
    NormalizedRegion hdrA bodyA,
    [(loB, NormalizedIndex); (hiB, NormalizedIndex); (stB, NormalizedIndex)],
    NormalizedRegion hdrB bodyB =>
      match normalized_block_arguments hdrA, normalized_block_arguments hdrB with
      | [(ivA, NormalizedIndex)], [(ivB, NormalizedIndex)] =>
          if is_void_for_headerb opA hdrA &&
             is_void_for_headerb opB hdrB &&
             same_bound_idb constants loA loB &&
             same_bound_idb constants hiA hiB &&
             same_bound_idb constants stA stB
          then
            match fuse_alpha_body [(ivB, ivA)] base bodyB with
            | Some (bodyB', _) =>
                match append_normalized_yield_body bodyA bodyB' with
                | Some fused_body =>
                    Some (NormalizedDo
                            (NormalizedForInstruction opA (NormalizedRegion hdrA fused_body))
                            rest)
                | None => None
                end
            | None => None
            end
          else None
      | _, _ => None
      end
  | _, _, _, _ => None
  end.

(** Navigate [path] through arbitrary enclosing void loops to the adjacent
    [ForA; ForB] pair at the site leaf [[0]]. *)
Fixpoint fuse_tile_stages_region (base : nat) (constants : list (nat * Z))
    (path : list nat) (region : normalized_region) {struct region}
    : option normalized_region :=
  match region with
  | NormalizedRegion hdr body =>
      match fuse_tile_stages_body base constants path body with
      | Some body' => Some (NormalizedRegion hdr body')
      | None => None
      end
  end
with fuse_tile_stages_body (base : nat) (constants : list (nat * Z))
    (path : list nat) (body : normalized_body) {struct body}
    : option normalized_body :=
  match body, path with
  | NormalizedDo (NormalizedForInstruction opA regA)
      (NormalizedDo (NormalizedForInstruction opB regB) rest), [0%nat] =>
      fuse_adjacent_void_loops constants base opA regA opB regB rest
  | NormalizedDo instr following, 0%nat :: sub_hd :: sub_tl =>
      match fuse_tile_stages_instruction base constants (sub_hd :: sub_tl) instr with
      | Some instr' => Some (NormalizedDo instr' following)
      | None => None
      end
  | NormalizedDo instr following, S position :: rest =>
      let constants' :=
        match instr with
        | NormalizedPrimitiveInstruction op =>
            match normalized_rewrite_index_constant op with
            | Some binding => binding :: constants
            | None => constants
            end
        | _ => constants
        end in
      match fuse_tile_stages_body base constants' (position :: rest) following with
      | Some following' => Some (NormalizedDo instr following')
      | None => None
      end
  | _, _ => None
  end
with fuse_tile_stages_instruction (base : nat) (constants : list (nat * Z))
    (path : list nat) (instr : normalized_instruction) {struct instr}
    : option normalized_instruction :=
  match instr, path with
  | NormalizedForInstruction op region, _ :: _ =>
      match fuse_tile_stages_region base constants path region with
      | Some region' => Some (NormalizedForInstruction op region')
      | None => None
      end
  | _, _ => None
  end.

Definition fuse_tile_stages_source (parameters : pass_parameters)
    (source : normalized_module) : option normalized_module :=
  match parameter_integers parameters, parameter_strings parameters, module_items source with
  | [], [], [GpuModuleItem gpu] =>
      match gpu_module_functions gpu with
      | [function] =>
          match fuse_tile_stages_region (normalized_rewrite_fresh_base function)
                  [] (parameter_sites parameters) (function_body function) with
          | Some body =>
              Some {| module_header := module_header source;
                      module_symbol := module_symbol source;
                      module_attributes := module_attributes source;
                      module_items := [GpuModuleItem
                        {| gpu_module_header := gpu_module_header gpu;
                           gpu_module_symbol := gpu_module_symbol gpu;
                           gpu_module_attributes := gpu_module_attributes gpu;
                           gpu_module_functions := [operand_function_body function body] |}] |}
          | None => None
          end
      | _ => None
      end
  | _, _, _ => None
  end.
