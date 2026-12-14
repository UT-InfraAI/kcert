(** * Verified printer of nested warp-exchange programs with G3 dynamic SMEM (#1701 G1/G2/G3)

    Prints a checked [nested_warp_program] through the normalized printer:
    - Each checked exchange placeholder ([WpxI32] [arith.ori] or [WpxF32]
      [arith.addf]) at any nesting depth inside [scf.if]/[scf.for] prints as
      [%v<r> = nvvm.shfl.sync bfly %v<mask>, %v<word>, %v<delta>, %v<clamp> : T -> T]
      using the function's own checked top-level [arith.constant : i32] SSA IDs.
    - When [nwp_dynamic_smem] is non-empty, prints the Form (b) attribute
      [kcert.dynamic_smem_bytes = N : i64] on [gpu.func] and emits the checked
      [gpu.dynamic_shared_memory] -> [memref.memory_space_cast] -> [memref.view]
      prologue for each pairwise-disjoint view. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat.
From Kcert.Spec.ir Require Import Scalar NormalizedTypes NormalizedPrimitive NormalizedStructured
  NormalizedDeclarations WarpProgram DynamicSmem NestedWarpProgram.
From Kcert.Analyses.int4 Require Import NormalizedInt4Validation.
From Kcert.Emit Require Import NormalizedPrinter.
Import ListNotations.
Open Scope string_scope.

Definition nwp_line (text : string) : string := "      " ++ text ++ normalized_newline.

Definition nwp_kind_type_text (kind : wpx_kind) : string :=
  match kind with
  | WpxI32 => "i32"
  | WpxF32 => "f32"
  end.

Definition nwp_exchange_text (ex : nwp_exchange) : string :=
  let ty := nwp_kind_type_text (nwpx_kind ex) in
  nwp_line (normalized_ssa (nwpx_result ex) ++ " = nvvm.shfl.sync bfly " ++
    normalized_ssa (nwpx_mask_id ex) ++ ", " ++
    normalized_ssa (nwpx_word ex) ++ ", " ++
    normalized_ssa (nwpx_delta_id ex) ++ ", " ++
    normalized_ssa (nwpx_clamp_id ex) ++ " : " ++ ty ++ " -> " ++ ty).

Definition nwp_find_exchange (exchanges : list nwp_exchange) (op : normalized_primitive)
    : option nwp_exchange :=
  find (fun ex => nwp_placeholder_matchesb ex op) exchanges.

(** Print a checked G3 dynamic shared-memory arena prologue. *)
Definition nwp_dynamic_view_text (v : dynamic_smem_view) : option string :=
  match normalized_print_type (dsv_normalized_type v) with
  | Some ty_text =>
      let off_name := "%kdyn_off_" ++ normalized_natural (dsv_identity v) in
      Some (nwp_line (off_name ++ " = arith.constant " ++ normalized_decimal (dsv_byte_offset v) ++ " : index") ++
            nwp_line (normalized_ssa (dsv_identity v) ++ " = memref.view %kdyn_arena[" ++ off_name ++
              "][] : memref<?xi8, 3> to " ++ ty_text))
  | None => None
  end.

Definition nwp_dynamic_smem_prologue (arena : dynamic_smem_arena) : option string :=
  match dsa_views arena with
  | [] => Some ""
  | views =>
      match normalized_options (map nwp_dynamic_view_text views) with
      | Some view_texts =>
          Some (nwp_line "%kdyn_raw = gpu.dynamic_shared_memory : memref<?xi8, #gpu.address_space<workgroup>>" ++
                nwp_line "%kdyn_arena = memref.memory_space_cast %kdyn_raw : memref<?xi8, #gpu.address_space<workgroup>> to memref<?xi8, 3>" ++
                normalized_join "" view_texts)
      | None => None
      end
  end.

Definition nwp_dynamic_smem_attr (arena : dynamic_smem_arena) : list string :=
  match dsa_views arena with
  | [] => []
  | _ => ["kcert.dynamic_smem_bytes = " ++ normalized_decimal (dsa_bytes arena) ++ " : i64"]
  end.

Fixpoint nwp_print_nested_region (exchanges : list nwp_exchange) bits capabilities emit_macro
    (region : normalized_region) {struct region} : option string :=
  match region with
  | NormalizedRegion header body =>
      if Nat.eqb (normalized_block_count header) 1 && Nat.eqb (List.length (normalized_region_attributes header)) 0 then
        match normalized_options (map normalized_print_binding (normalized_block_arguments header)),
              nwp_print_body exchanges bits capabilities emit_macro body with
        | Some arguments, Some text =>
            Some ("      ^bb0(" ++ normalized_join ", " arguments ++ "):" ++ normalized_newline ++ text)
        | _, _ => None
        end
      else None
  end
with nwp_print_body (exchanges : list nwp_exchange) bits capabilities emit_macro
    (body : normalized_body) {struct body} : option string :=
  match body with
  | NormalizedEnd op => normalized_print_operation op
  | NormalizedDo instr tail =>
      match nwp_print_instruction exchanges bits capabilities emit_macro instr,
            nwp_print_body exchanges bits capabilities emit_macro tail with
      | Some head, Some rest => Some (head ++ rest)
      | _, _ => None
      end
  | NormalizedVectorDo transport tail =>
      match capabilities with
      | None => None
      | Some checked =>
          match normalized_print_vector_transport bits checked transport,
                nwp_print_body exchanges bits capabilities emit_macro tail with
          | Some head, Some rest => Some (head ++ rest)
          | _, _ => None
          end
      end
  | NormalizedPacketDo packet tail =>
      match capabilities with
      | None => None
      | Some checked =>
          match print_normalized_fp16_packet bits checked packet,
                nwp_print_body exchanges bits capabilities emit_macro tail with
          | Some head, Some rest => Some (head ++ rest)
          | _, _ => None
          end
      end
  | NormalizedMacroDo macro tail =>
      match emit_macro macro,
            nwp_print_body exchanges bits capabilities emit_macro tail with
      | Some head, Some rest => Some (head ++ rest)
      | _, _ => None
      end
  end
with nwp_print_instruction (exchanges : list nwp_exchange) bits capabilities emit_macro
    (instr : normalized_instruction) {struct instr} : option string :=
  match instr with
  | NormalizedPrimitiveInstruction op =>
      match nwp_find_exchange exchanges op with
      | Some ex => Some (nwp_exchange_text ex)
      | None => normalized_print_operation op
      end
  | NormalizedForInstruction op body =>
      match nwp_print_nested_region exchanges bits capabilities emit_macro body with
      | Some text => normalized_print_for op text
      | None => None
      end
  | NormalizedIfInstruction op yes no =>
      if normalized_void_if_shapeb op && normalized_no_block_argumentsb yes && normalized_no_block_argumentsb no then
        match nwp_print_nested_region exchanges bits capabilities emit_macro yes,
              nwp_print_nested_region exchanges bits capabilities emit_macro no with
        | Some yes_text, Some no_text => normalized_print_void_if op yes_text no_text
        | _, _ => None
        end
      else if normalized_readonly_if_branchesb yes no then
        match nwp_print_nested_region exchanges bits capabilities emit_macro yes,
              nwp_print_nested_region exchanges bits capabilities emit_macro no with
        | Some yes_text, Some no_text => normalized_print_value_if op yes_text no_text
        | _, _ => None
        end
      else None
  | UnsupportedStructuredInstruction _ => None
  end.

Definition nwp_print_function bits capabilities enabled flags prefix
    (exchanges : list nwp_exchange) (arena : dynamic_smem_arena) (orig_fn : normalized_function)
    : option string :=
  let emit_macro := normalized_print_context_checked_macro bits capabilities enabled in
  if normalized_native_argument_mask_valid flags (function_parameters orig_fn) then
    if String.eqb (function_operation orig_fn) "gpu.func" && normalized_symbol (function_symbol orig_fn) &&
       Nat.eqb (List.length (function_private orig_fn)) 0 &&
       Nat.eqb (List.length (function_returns orig_fn)) 0 then
      match function_body orig_fn with
      | NormalizedRegion header body =>
          match normalized_options (map normalized_print_binding (normalized_block_arguments header)),
                normalized_print_types (function_parameters orig_fn),
                nwp_dynamic_smem_prologue arena,
                nwp_print_body exchanges bits capabilities emit_macro body,
                normalized_options (map normalized_print_declaration (function_attributes orig_fn)) with
          | Some arguments, Some parameters, Some dyn_prologue, Some body_text, Some declarations =>
              Some (normalized_native_function_text flags orig_fn arguments parameters
                (normalized_function_software_prefix orig_fn ++ dyn_prologue ++ prefix ++ body_text)
                (declarations ++ nwp_dynamic_smem_attr arena))
          | _, _, _, _, _ => None
          end
      end
    else None
  else None.

Definition nwp_print_module bits capabilities enabled flags prefix (prog : nested_warp_program)
    : option string :=
  if nwp_checkb prog then
    match module_items (nwp_shell prog), nwp_typing_module prog with
    | [GpuModuleItem orig_gpu], Some typed =>
        match gpu_module_functions orig_gpu with
        | [orig_fn] =>
            if normalized_distinct_naturalsb (normalized_macro_module_bases typed) &&
               normalized_int4_module_checkedb Index64 typed then
              print_normalized_module_scoped_packets_using_function
                (fun _ => nwp_print_function bits capabilities enabled flags prefix
                            (nwp_exchanges prog) (nwp_dynamic_smem prog) orig_fn)
                typed
            else None
        | _ => None
        end
    | _, _ => None
    end
  else None.

Theorem nwp_print_module_sound : forall bits capabilities enabled flags prefix prog text,
  nwp_print_module bits capabilities enabled flags prefix prog = Some text ->
  nwp_checkb prog = true /\
  exists typed decoded,
    nwp_typing_module prog = Some typed /\
    decode_normalized_module Index64 typed = Some decoded /\
    normalized_module_corresponds Index64 typed decoded /\
    NoDup (normalized_macro_module_bases typed) /\
    normalized_int4_module_checkedb Index64 typed = true.
Proof.
  intros bits capabilities enabled flags prefix prog text H; unfold nwp_print_module in H.
  destruct (nwp_checkb prog) eqn:Hchk; [|discriminate].
  destruct (module_items (nwp_shell prog)) as [|[|orig_gpu|] [|? ?]]; try discriminate.
  destruct (nwp_typing_module prog) as [typed|] eqn:Etyped; [|discriminate].
  destruct (gpu_module_functions orig_gpu) as [|orig_fn [|? ?]]; try discriminate.
  destruct (normalized_distinct_naturalsb (normalized_macro_module_bases typed) &&
            normalized_int4_module_checkedb Index64 typed) eqn:Emac; [|discriminate].
  apply Bool.andb_true_iff in Emac as [Hnd Hint4].
  unfold print_normalized_module_scoped_packets_using_function in H.
  destruct (decode_normalized_module Index64 typed) as [decoded|] eqn:Edec; [|discriminate].
  split; [reflexivity|].
  exists typed, decoded; repeat split; try assumption; try reflexivity.
  - apply decode_normalized_module_sound; exact Edec.
  - apply normalized_distinct_naturalsb_spec; exact Hnd.
Qed.
