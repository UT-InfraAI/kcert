(** * Candidate construction for [loop.unroll_and_jam].
    Unrolls [u] consecutive iterations ([2 <= u <= 8]) of a carry-free outer
    loop [for %i = 0 to %M step 1 { pre; inner; post }] and jams their [u]
    inner loops (multi-result carried reductions or read-only void loops) into
    one jammed inner loop with concatenated [iter_args] and results.
    Supports both general mode (with cleanup tail loop) and aligned mode
    (omitting the tail loop).
    Note: the semantic certifier ([Checked.v]) requires [pre] and the inner
    loop body to be read-only (no [memref.store] inside the inner loop) and
    requires every view written in [post] to be contract-separated from every
    view read in [pre] and [inner_body]. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar NormalizedTypes NormalizedPrimitive NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.problem Require Import PassInterface.
From Kcert.Analyses Require Import rewrite.NormalizedSourceRewrite rewrite.NormalizedGuardedSoftware.
From Kcert.Forms.integer_operands Require Import Rewrite.
From Kcert.Forms.loop_tile_ordered Require Import Rewrite.
Import ListNotations.
Open Scope string_scope.
Open Scope list_scope.

(** Deterministic order-preserving deduplication and index lookup shared
    with [Checked.v] so normalized and decoded ID maps agree identically. *)
Fixpoint uj_dedup_aux (seen ids : list nat) : list nat :=
  match ids with
  | [] => []
  | x :: rest =>
      if existsb (Nat.eqb x) seen then uj_dedup_aux seen rest
      else x :: uj_dedup_aux (x :: seen) rest
  end.

Definition uj_dedup (ids : list nat) : list nat := uj_dedup_aux [] ids.

Fixpoint uj_index_of (ids : list nat) (x : nat) : option nat :=
  match ids with
  | [] => None
  | y :: rest =>
      if Nat.eqb x y then Some 0%nat
      else match uj_index_of rest x with
           | Some j => Some (S j)
           | None => None
           end
  end.

(** Deterministic control and local ID layout above [base].
    Slots [base + 0 .. base + 23] are reserved for control values ([u <= 8],
    so [c_r]/[iv_r] occupy at most [base + 6 .. base + 21]).
    Copy [r] maps the [j]-th local ID to [base + 24 + r * L + j]. *)
Definition uj_cu_id (base : nat) : nat := (base + 0)%nat.
Definition uj_q_id (base : nat) : nat := (base + 1)%nat.
Definition uj_tail_lo_id (base : nat) : nat := (base + 2)%nat.
Definition uj_io_id (base : nat) : nat := (base + 3)%nat.
Definition uj_base_i_id (base : nat) : nat := (base + 4)%nat.
Definition uj_k_jam_id (base : nat) : nat := (base + 5)%nat.
Definition uj_c_r_id (base r : nat) : nat := (base + 6 + 2 * r)%nat.
Definition uj_iv_r_id (base r : nat) : nat := (base + 6 + 2 * r + 1)%nat.
Definition uj_local_base (base : nat) : nat := (base + 24)%nat.

Definition uj_outer_rename (base iv : nat) (locals : list nat) (r id : nat) : nat :=
  if Nat.eqb id iv then uj_iv_r_id base r
  else match uj_index_of locals id with
       | Some j => (uj_local_base base + r * List.length locals + j)%nat
       | None => id
       end.

Definition uj_inner_rename (base iv inner_iv : nat) (locals : list nat) (r id : nat) : nat :=
  if Nat.eqb id inner_iv then uj_k_jam_id base
  else uj_outer_rename base iv locals r id.

(** Option-lifting helpers. *)
Fixpoint uj_option_map {A B : Type} (f : A -> option B) (xs : list A) : option (list B) :=
  match xs with
  | [] => Some []
  | x :: rest =>
      match f x, uj_option_map f rest with
      | Some y, Some ys => Some (y :: ys)
      | _, _ => None
      end
  end.

Fixpoint uj_option_flat_map {A B : Type} (f : A -> option (list B)) (xs : list A) : option (list B) :=
  match xs with
  | [] => Some []
  | x :: rest =>
      match f x, uj_option_flat_map f rest with
      | Some ys, Some zs => Some (ys ++ zs)
      | _, _ => None
      end
  end.

(** Splitting an outer loop body at the first [NormalizedForInstruction].
    Rejects if no inner loop exists or if [pre] contains any non-primitive
    instruction. *)
Fixpoint split_norm_at_first_for (body : normalized_body)
    : option (list normalized_instruction * normalized_primitive * normalized_block_header * normalized_body * normalized_body) :=
  match body with
  | NormalizedDo (NormalizedForInstruction inner_op (NormalizedRegion inner_header inner_body)) post =>
      Some ([], inner_op, inner_header, inner_body, post)
  | NormalizedDo (NormalizedPrimitiveInstruction prim) rest =>
      match split_norm_at_first_for rest with
      | Some (pre, inner_op, inner_header, inner_body, post) =>
          Some (NormalizedPrimitiveInstruction prim :: pre, inner_op, inner_header, inner_body, post)
      | None => None
      end
  | _ => None
  end.

(** Splitting a [normalized_body] into its instruction list and terminator.
    Rejects vector/packet/macro nodes. *)
Fixpoint split_norm_body (body : normalized_body)
    : option (list normalized_instruction * normalized_primitive) :=
  match body with
  | NormalizedEnd op => Some ([], op)
  | NormalizedDo instr rest =>
      match split_norm_body rest with
      | Some (instrs, end_op) => Some (instr :: instrs, end_op)
      | None => None
      end
  | _ => None
  end.

(** Collect local SSA IDs defined in normalized regions/instructions in the
    exact same order as [Checked.v] collects them on [StructuredIR].
    Guarded software-unary [scf.if] nodes decode to a single
    [FloatingInstruction], so only their outer result ID is collected. *)
Fixpoint norm_region_defined_ids (region : normalized_region) {struct region} : list nat :=
  match region with
  | NormalizedRegion header body =>
      map fst (normalized_block_arguments header) ++ norm_body_defined_ids body
  end
with norm_body_defined_ids (body : normalized_body) {struct body} : list nat :=
  match body with
  | NormalizedEnd _ => []
  | NormalizedDo instr rest => norm_instr_defined_ids instr ++ norm_body_defined_ids rest
  | _ => []
  end
with norm_instr_defined_ids (instr : normalized_instruction) {struct instr} : list nat :=
  match instr with
  | NormalizedPrimitiveInstruction op => map fst (primitive_results op)
  | NormalizedIfInstruction op yes no =>
      if normalized_guarded_software_shapeb (NormalizedIfInstruction op yes no)
      then map fst (primitive_results op)
      else map fst (primitive_results op) ++ norm_region_defined_ids yes ++ norm_region_defined_ids no
  | NormalizedForInstruction op region =>
      map fst (primitive_results op) ++ norm_region_defined_ids region
  | UnsupportedStructuredInstruction _ => []
  end.

Definition norm_outer_locals (pre : list normalized_instruction)
    (inner_op : normalized_primitive) (inner_args : list (nat * normalized_type))
    (inner_instrs post_instrs : list normalized_instruction) : list nat :=
  uj_dedup (
    flat_map norm_instr_defined_ids pre ++
    map fst inner_args ++
    map fst (primitive_results inner_op) ++
    flat_map norm_instr_defined_ids inner_instrs ++
    flat_map norm_instr_defined_ids post_instrs).

(** Alpha-renaming normalized syntax trees. *)
Definition rename_norm_header (rho : nat -> nat) (header : normalized_block_header) : normalized_block_header :=
  {| normalized_block_count := normalized_block_count header;
     normalized_block_arguments := map (fun p => (rho (fst p), snd p)) (normalized_block_arguments header);
     normalized_region_attributes := normalized_region_attributes header |}.

Fixpoint rename_norm_region (rho : nat -> nat) (region : normalized_region) {struct region}
    : option normalized_region :=
  match region with
  | NormalizedRegion header body =>
      match rename_norm_body rho body with
      | Some next => Some (NormalizedRegion (rename_norm_header rho header) next)
      | None => None
      end
  end
with rename_norm_body (rho : nat -> nat) (body : normalized_body) {struct body}
    : option normalized_body :=
  match body with
  | NormalizedEnd op => Some (NormalizedEnd (normalized_rename_primitive rho op))
  | NormalizedDo instr rest =>
      match rename_norm_instr rho instr, rename_norm_body rho rest with
      | Some next_i, Some next_r => Some (NormalizedDo next_i next_r)
      | _, _ => None
      end
  | _ => None
  end
with rename_norm_instr (rho : nat -> nat) (instr : normalized_instruction) {struct instr}
    : option normalized_instruction :=
  match instr with
  | NormalizedPrimitiveInstruction op =>
      Some (NormalizedPrimitiveInstruction (normalized_rename_primitive rho op))
  | NormalizedIfInstruction op yes no =>
      match rename_norm_region rho yes, rename_norm_region rho no with
      | Some yes', Some no' =>
          Some (NormalizedIfInstruction (normalized_rename_primitive rho op) yes' no')
      | _, _ => None
      end
  | NormalizedForInstruction op region =>
      match rename_norm_region rho region with
      | Some region' =>
          Some (NormalizedForInstruction (normalized_rename_primitive rho op) region')
      | None => None
      end
  | UnsupportedStructuredInstruction _ => None
  end.

Definition uj_norm_yield_validb (arity : nat) (op : normalized_primitive) : bool :=
  String.eqb (primitive_name op) "scf.yield" &&
  Nat.eqb (List.length (primitive_results op)) 0 &&
  no_attributes (primitive_attributes op) &&
  Nat.eqb (primitive_region_count op) 0 &&
  Nat.eqb (List.length (primitive_operands op)) arity.

Definition unroll_and_jam_selected (base u : nat) (aligned : bool)
    (outer_op : normalized_primitive) (outer_reg : normalized_region)
    (following : normalized_body) : option normalized_body :=
  if negb ((2 <=? u)%nat && (u <=? 8)%nat) then None
  else
  match primitive_operands outer_op, primitive_results outer_op, outer_reg with
  | [(lo, NormalizedIndex); (M, NormalizedIndex); (st, NormalizedIndex)], [],
    NormalizedRegion outer_header outer_body =>
      match normalized_block_arguments outer_header with
      | [(iv, NormalizedIndex)] =>
          if String.eqb (primitive_name outer_op) "scf.for" &&
             Nat.eqb (primitive_region_count outer_op) 1 &&
             no_attributes (primitive_attributes outer_op) &&
             Nat.eqb (normalized_block_count outer_header) 1 &&
             no_attributes (normalized_region_attributes outer_header)
          then
            match split_norm_at_first_for outer_body with
            | Some (pre, inner_op, inner_header, inner_body, post) =>
                match primitive_operands inner_op, normalized_block_arguments inner_header with
                | (k0, NormalizedIndex) :: (K, NormalizedIndex) :: (ks, NormalizedIndex) :: inner_init,
                  (inner_iv, NormalizedIndex) :: inner_args =>
                    if String.eqb (primitive_name inner_op) "scf.for" &&
                       Nat.eqb (primitive_region_count inner_op) 1 &&
                       no_attributes (primitive_attributes inner_op) &&
                       Nat.eqb (normalized_block_count inner_header) 1 &&
                       no_attributes (normalized_region_attributes inner_header) &&
                       Nat.eqb (List.length inner_init) (List.length inner_args) &&
                       Nat.eqb (List.length (primitive_results inner_op)) (List.length inner_args)
                    then
                      match split_norm_body inner_body, split_norm_body post with
                      | Some (inner_instrs, inner_end), Some (post_instrs, post_end) =>
                          if uj_norm_yield_validb (List.length inner_args) inner_end &&
                             normalized_rewrite_empty_end "scf.yield" post_end
                          then
                            let locals := norm_outer_locals pre inner_op inner_args inner_instrs post_instrs in
                            let rs := seq 0 u in
                            let iv_prefix :=
                              normalized_rewrite_index_binary "arith.muli" (uj_base_i_id base) (uj_io_id base) (uj_cu_id base) ::
                              flat_map (fun r =>
                                [ordered_tile_constant (uj_c_r_id base r) (Z.of_nat r);
                                 normalized_rewrite_index_binary "arith.addi" (uj_iv_r_id base r) (uj_base_i_id base) (uj_c_r_id base r)])
                                rs in
                            match uj_option_flat_map (fun r => uj_option_map (rename_norm_instr (uj_outer_rename base iv locals r)) pre) rs,
                                  uj_option_flat_map (fun r => uj_option_map (rename_norm_instr (uj_inner_rename base iv inner_iv locals r)) inner_instrs) rs,
                                  uj_option_flat_map (fun r => uj_option_map (rename_norm_instr (uj_outer_rename base iv locals r)) post_instrs) rs with
                            | Some pre_copies, Some inner_copies, Some post_copies =>
                                let jam_init := flat_map (fun r => map (fun p => (uj_outer_rename base iv locals r (fst p), snd p)) inner_init) rs in
                                let jam_results := flat_map (fun r => map (fun p => (uj_outer_rename base iv locals r (fst p), snd p)) (primitive_results inner_op)) rs in
                                let jam_args := flat_map (fun r => map (fun p => (uj_outer_rename base iv locals r (fst p), snd p)) inner_args) rs in
                                let jam_yields := flat_map (fun r => map (fun p => (uj_inner_rename base iv inner_iv locals r (fst p), snd p)) (primitive_operands inner_end)) rs in
                                let jammed_inner :=
                                  NormalizedForInstruction
                                    (ordered_tile_header k0 K ks jam_init jam_results)
                                    (NormalizedRegion
                                      (ordered_tile_block ((uj_k_jam_id base, NormalizedIndex) :: jam_args))
                                      (fold_right NormalizedDo (ordered_tile_yield jam_yields) inner_copies)) in
                                let blocked_body :=
                                  fold_right NormalizedDo
                                    (NormalizedDo jammed_inner (fold_right NormalizedDo (ordered_tile_yield []) post_copies))
                                    (iv_prefix ++ pre_copies) in
                                let blocked_loop :=
                                  NormalizedForInstruction
                                    (ordered_tile_header lo (uj_q_id base) st [] [])
                                    (NormalizedRegion (ordered_tile_block [(uj_io_id base, NormalizedIndex)]) blocked_body) in
                                let c_u_instr := ordered_tile_constant (uj_cu_id base) (Z.of_nat u) in
                                let q_instr := normalized_rewrite_index_binary "arith.divui" (uj_q_id base) M (uj_cu_id base) in
                                if aligned then
                                  Some (NormalizedDo c_u_instr (NormalizedDo q_instr (NormalizedDo blocked_loop following)))
                                else
                                  let tail_lo_instr := normalized_rewrite_index_binary "arith.muli" (uj_tail_lo_id base) (uj_q_id base) (uj_cu_id base) in
                                  let tail_loop :=
                                    NormalizedForInstruction
                                      (ordered_tile_header (uj_tail_lo_id base) M st [] [])
                                      (NormalizedRegion outer_header outer_body) in
                                  Some (NormalizedDo c_u_instr
                                         (NormalizedDo q_instr
                                           (NormalizedDo blocked_loop
                                             (NormalizedDo tail_lo_instr
                                               (NormalizedDo tail_loop following)))))
                            | _, _, _ => None
                            end
                          else None
                      | _, _ => None
                      end
                    else None
                | _, _ => None
                end
            | None => None
            end
          else None
      | _ => None
      end
  | _, _, _ => None
  end.

Fixpoint unroll_and_jam_region (base u : nat) (aligned : bool) (path : list nat) (region : normalized_region) {struct region}
    : option normalized_region :=
  match region with
  | NormalizedRegion header body =>
      match unroll_and_jam_body base u aligned path body with
      | Some next => Some (NormalizedRegion header next)
      | None => None
      end
  end
with unroll_and_jam_body (base u : nat) (aligned : bool) (path : list nat) (body : normalized_body) {struct body}
    : option normalized_body :=
  match body, path with
  | NormalizedDo (NormalizedForInstruction op region) following, [0%nat] =>
      unroll_and_jam_selected base u aligned op region following
  | NormalizedDo (NormalizedForInstruction op region) following, 0%nat :: (p :: ps) =>
      match unroll_and_jam_region base u aligned (p :: ps) region with
      | Some next => Some (NormalizedDo (NormalizedForInstruction op next) following)
      | None => None
      end
  | NormalizedDo instr following, S pos :: rest =>
      match unroll_and_jam_body base u aligned (pos :: rest) following with
      | Some next => Some (NormalizedDo instr next)
      | None => None
      end
  | _, _ => None
  end.

Definition parse_unroll_and_jam_params (parameters : pass_parameters) : option (nat * bool) :=
  match parameter_strings parameters, parameter_integers parameters with
  | [], [u] =>
      if (2 <=? u)%Z && (u <=? 8)%Z then Some (Z.to_nat u, false) else None
  | [], [u; flag] =>
      if (2 <=? u)%Z && (u <=? 8)%Z then
        if Z.eqb flag 0 then Some (Z.to_nat u, false)
        else if Z.eqb flag 1 then Some (Z.to_nat u, true)
        else None
      else None
  | _, _ => None
  end.

Definition unroll_and_jam_source (parameters : pass_parameters) (source : normalized_module) : option normalized_module :=
  match parse_unroll_and_jam_params parameters, module_items source with
  | Some (u, aligned), [GpuModuleItem gpu] =>
      match gpu_module_functions gpu with
      | [function] =>
          match unroll_and_jam_region (normalized_rewrite_fresh_base function) u aligned
                  (parameter_sites parameters) (function_body function) with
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
