(** * Text of a warp program (#1701)

    Segments are printed by the normalized printer. An exchange prints three
    constants and one [nvvm.shfl.sync bfly] with mask -1 and clamp 31. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat.
From Kcert.Spec.ir Require Import Scalar NormalizedTypes NormalizedStructured NormalizedDeclarations WarpProgram.
From Kcert.Spec.target Require Import PtxReduxSync.
From Kcert.Analyses.int4 Require Import NormalizedInt4Validation.
From Kcert.Emit Require Import NormalizedPrinter.
Import ListNotations.
Open Scope string_scope.

Definition wp_line text := "      "++text++normalized_newline.
Definition wp_exchange_text exchange :=
  let name role:="%kwx"++normalized_natural (wpx_result exchange)++"_"++role in
  wp_line (name "mask"++" = arith.constant -1 : i32")++
  wp_line (name "delta"++" = arith.constant "++normalized_natural (wpx_delta exchange)++" : i32")++
  wp_line (name "clamp"++" = arith.constant 31 : i32")++
  wp_line (normalized_ssa (wpx_result exchange)++" = nvvm.shfl.sync bfly "++name "mask"++", "++
    normalized_ssa (wpx_word exchange)++", "++name "delta"++", "++name "clamp"++" : i32 -> i32").
Definition wp_item_text bits capabilities enabled item : option string :=
  let emit_macro:=normalized_print_context_checked_macro bits capabilities enabled in match item,capabilities with
  | WpInstruction instruction,_=>normalized_print_instruction_with_macro bits capabilities emit_macro instruction
  | WpMacro macro,_=>emit_macro macro
  | WpVector transport,Some checked=>normalized_print_vector_transport bits checked transport
  | WpPacket packet,Some checked=>print_normalized_fp16_packet bits checked packet
  | _,None=>None end.
Definition wp_items_text bits capabilities enabled items :=
  option_map (normalized_join "") (normalized_options (map (wp_item_text bits capabilities enabled) items)).
Definition wp_body_text bits capabilities enabled program : option string :=
  match normalized_options (map (fun '(segment,exchange)=>
      option_map (fun text=>text++wp_exchange_text exchange) (wp_items_text bits capabilities enabled segment)) (wp_segments program)),
    wp_items_text bits capabilities enabled (wp_tail program) with
  | Some segments,Some tail=>Some (normalized_join "" segments++tail++wp_line "gpu.return")
  | _,_=>None end.
Definition wp_print_module bits capabilities enabled flags prefix program : option string :=
  if wp_checkb program then match wp_typing_module program with
  | Some typed=>
    if normalized_distinct_naturalsb (normalized_macro_module_bases typed) && normalized_int4_module_checkedb Index64 typed then
      print_normalized_module_scoped_packets_using_function
        (normalized_print_function_with_renderer (fun _=>wp_body_text bits capabilities enabled program) flags prefix) typed
    else None
  | None=>None end else None.

Definition wp_redux_op_text (op : redux_op) : string :=
  match op with
  | ReduxAdd    => "add"
  | ReduxMinS32 => "min"
  | ReduxMaxS32 => "max"
  | ReduxMinU32 => "umin"
  | ReduxMaxU32 => "umax"
  end.
Definition wp_redux_text (r : wp_redux) : string :=
  let mask := "%kwx"++normalized_natural (wpr_result r)++"_mask" in
  wp_line (mask++" = arith.constant -1 : i32")++
  wp_line (normalized_ssa (wpr_result r)++" = nvvm.redux.sync "++wp_redux_op_text (wpr_op r)++" "++
    normalized_ssa (wpr_word r)++", "++mask++" : i32 -> i32").
Definition wrp_body_text bits capabilities enabled program : option string :=
  match normalized_options (map (fun '(segment,r)=>
      option_map (fun text=>text++wp_redux_text r) (wp_items_text bits capabilities enabled segment)) (wrp_segments program)),
    wp_items_text bits capabilities enabled (wrp_tail program) with
  | Some segments,Some tail=>Some (normalized_join "" segments++tail++wp_line "gpu.return")
  | _,_=>None end.
Definition wrp_print_module bits capabilities enabled flags prefix program : option string :=
  if wrp_checkb program then match wrp_typing_module program with
  | Some typed=>
    if normalized_distinct_naturalsb (normalized_macro_module_bases typed) && normalized_int4_module_checkedb Index64 typed then
      print_normalized_module_scoped_packets_using_function
        (normalized_print_function_with_renderer (fun _=>wrp_body_text bits capabilities enabled program) flags prefix) typed
    else None
  | None=>None end else None.
