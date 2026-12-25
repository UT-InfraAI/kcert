(** * Untrusted candidate rewrite for [loop.hoist_invariant].
    Extracts a primitive instruction at 0-based index [k] from the body of a
    selected [scf.for] loop (void or carried) and places it immediately before
    the loop. The construction is untrusted: [Checked.v] and [Extension.v]
    re-decode, re-admit, and certify exact semantic equivalence. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Arith.PeanoNat Bool.Bool.
From Kcert.Spec.ir Require Import NormalizedPrimitive NormalizedVector NormalizedPacket NormalizedMacro NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.problem Require Import PassInterface.
From Kcert.Analyses Require Import rewrite.NormalizedFunctionBody.
Import ListNotations.
Open Scope string_scope.
Open Scope list_scope.

Definition hoist_invariant_index (parameters : pass_parameters) : option nat :=
  match parameter_strings parameters, parameter_integers parameters with
  | [], [] => Some 0%nat
  | [], [z] => if (0 <=? z)%Z then Some (Z.to_nat z) else None
  | _, _ => None
  end.

Fixpoint extract_normalized_primitive (k : nat) (body : normalized_body) {struct body}
  : option (normalized_primitive * normalized_body) :=
  match body with
  | NormalizedDo (NormalizedPrimitiveInstruction prim) rest =>
      match k with
      | O => Some (prim, rest)
      | S k' =>
          match extract_normalized_primitive k' rest with
          | Some (hoisted, rest') =>
              Some (hoisted, NormalizedDo (NormalizedPrimitiveInstruction prim) rest')
          | None => None
          end
      end
  | NormalizedDo inst rest =>
      match k with
      | O => None
      | S k' =>
          match extract_normalized_primitive k' rest with
          | Some (hoisted, rest') => Some (hoisted, NormalizedDo inst rest')
          | None => None
          end
      end
  | NormalizedVectorDo transport rest =>
      let count := List.length (normalized_vector_expansion transport) in
      if Nat.leb count k then
        match extract_normalized_primitive (k - count) rest with
        | Some (hoisted, rest') => Some (hoisted, NormalizedVectorDo transport rest')
        | None => None
        end
      else None
  | NormalizedPacketDo packet rest =>
      let count := List.length (fp16_packet_expansion packet) in
      if Nat.leb count k then
        match extract_normalized_primitive (k - count) rest with
        | Some (hoisted, rest') => Some (hoisted, NormalizedPacketDo packet rest')
        | None => None
        end
      else None
  | NormalizedMacroDo macro_value rest =>
      let count := List.length (normalized_macro_expansion macro_value) in
      if Nat.leb count k then
        match extract_normalized_primitive (k - count) rest with
        | Some (hoisted, rest') => Some (hoisted, NormalizedMacroDo macro_value rest')
        | None => None
        end
      else None
  | NormalizedEnd _ => None
  end.

Definition hoist_selected_loop (k : nat) (op : normalized_primitive)
  (region : normalized_region) (following : normalized_body) : option normalized_body :=
  match region with
  | NormalizedRegion header body =>
      match extract_normalized_primitive k body with
      | Some (prim, body') =>
          Some (NormalizedDo (NormalizedPrimitiveInstruction prim)
                 (NormalizedDo (NormalizedForInstruction op (NormalizedRegion header body'))
                   following))
      | None => None
      end
  end.

Fixpoint hoist_invariant_region (k : nat) (path : list nat) (region : normalized_region) {struct region}
  : option normalized_region :=
  match region with
  | NormalizedRegion header body =>
      match hoist_invariant_body k path body with
      | Some next => Some (NormalizedRegion header next)
      | None => None
      end
  end
with hoist_invariant_body (k : nat) (path : list nat) (body : normalized_body) {struct body}
  : option normalized_body :=
  match body, path with
  | NormalizedDo (NormalizedForInstruction op region) following, [0%nat] =>
      hoist_selected_loop k op region following
  | NormalizedDo inst following, 0%nat :: rest =>
      match hoist_invariant_instruction k rest inst with
      | Some next => Some (NormalizedDo next following)
      | None => None
      end
  | NormalizedDo inst following, S pos :: rest =>
      match hoist_invariant_body k (pos :: rest) following with
      | Some next => Some (NormalizedDo inst next)
      | None => None
      end
  | NormalizedVectorDo transport following, pos :: rest =>
      let count := List.length (normalized_vector_expansion transport) in
      if Nat.leb count pos then
        match hoist_invariant_body k ((pos - count)%nat :: rest) following with
        | Some next => Some (NormalizedVectorDo transport next)
        | None => None
        end
      else None
  | NormalizedPacketDo packet following, pos :: rest =>
      let count := List.length (fp16_packet_expansion packet) in
      if Nat.leb count pos then
        match hoist_invariant_body k ((pos - count)%nat :: rest) following with
        | Some next => Some (NormalizedPacketDo packet next)
        | None => None
        end
      else None
  | NormalizedMacroDo macro_value following, pos :: rest =>
      let count := List.length (normalized_macro_expansion macro_value) in
      if Nat.leb count pos then
        match hoist_invariant_body k ((pos - count)%nat :: rest) following with
        | Some next => Some (NormalizedMacroDo macro_value next)
        | None => None
        end
      else None
  | _, _ => None
  end
with hoist_invariant_instruction (k : nat) (path : list nat) (inst : normalized_instruction) {struct inst}
  : option normalized_instruction :=
  match inst, path with
  | NormalizedForInstruction op body, _ :: _ =>
      match hoist_invariant_region k path body with
      | Some next => Some (NormalizedForInstruction op next)
      | None => None
      end
  | NormalizedIfInstruction op yes no, 0%nat :: rest =>
      match hoist_invariant_region k rest yes with
      | Some next => Some (NormalizedIfInstruction op next no)
      | None => None
      end
  | NormalizedIfInstruction op yes no, 1%nat :: rest =>
      match hoist_invariant_region k rest no with
      | Some next => Some (NormalizedIfInstruction op yes next)
      | None => None
      end
  | _, _ => None
  end.

Definition hoist_invariant_source (parameters : pass_parameters) (source : normalized_module)
  : option normalized_module :=
  match hoist_invariant_index parameters, module_items source with
  | Some k, [GpuModuleItem gpu] =>
      match gpu_module_functions gpu with
      | [function] =>
          match hoist_invariant_region k (parameter_sites parameters) (function_body function) with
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
  | _, _ => None
  end.
