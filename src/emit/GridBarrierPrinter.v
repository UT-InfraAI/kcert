(** * Printing kernels with a grid barrier (P1)

    The primitive [kcert.grid_barrier] (decoded to the ["grid"] barrier) is printed as the fixed sequence of
    the premise [grid_barrier_conformance] (a100_ and h100_grid_barrier_conformance, spec/target/GridBarrier.v; litmus
    test/native/a100_grid_barrier.cu): [bar.sync 0]; thread 0 of each block adds
    [block 0 ? 0x80000001 - nblocks : 1] to the launch-private counter with [atom.add.release.gpu] and spins
    with [ld.acquire.gpu] until bit 31 differs from the value it read; [bar.sync 0]. The counter is a
    trailing kernel parameter [memref<1xi32>] (bare pointer under the NVVM lowering's calling convention),
    after the normalized parameters and before the workgroup attributions; [runtime/launch/source.py] passes
    it for a "cooperative" binding. Every other operation is printed by [NormalizedPrinter]. The
    sequence is [grid_barrier_term] (spec/target/GridBarrierTerm.v), printed one instruction at a time;
    analyses/grid/GridBarrierProtocol.v proves that the term is a grid barrier on a machine with sequentially
    consistent counter atomics. Untrusted: nothing is proved about the meaning of the printed text. *)
From Stdlib Require Import Lists.List Strings.String NArith.NArith ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import NormalizedTypes NormalizedPrimitive NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.target Require Import GridBarrierTerm.
From Kcert.Emit Require Import NormalizedPrinter.
Import ListNotations.
Open Scope string_scope.

Definition grid_counter_name := "%kgrid_counter".
Definition grid_counter_type := "memref<1xi32>".

(** ** The barrier term, printed one instruction at a time *)
Definition gb_word_text r := match r with
  | GbThread => "%kgt" | GbBlock => "%kgb" | GbBlocks => "%kgn" | GbIncrement => "%kgi" | GbOld => "%kgo"
  | GbCurrent => "%kgc" end.
Definition gb_pred_text p := match p with GbSkip => "%kgp" | GbTest => "%kgq" end.
Definition gb_label_text l := match l with GbWait => "KGRID_WAIT" | GbDone => "KGRID_DONE" end.
Definition gb_special_text s := match s with GbTidX => "%tid.x" | GbCtaidX => "%ctaid.x" | GbNctaidX => "%nctaid.x" end.
Definition gb_hex_digit (z : Z) : string := String.substring (Z.to_nat (Z.modulo z 16)) 1 "0123456789abcdef".
Definition gb_hex (z : Z) : string :=
  fold_left (fun text shift => text ++ gb_hex_digit (Z.shiftr z shift)) [28; 24; 20; 16; 12; 8; 4; 0]%Z "0x".
(** A digit below 10, else eight hexadecimal digits. *)
Definition gb_immediate (z : Z) : string := if Z.ltb z 10 then gb_hex_digit z else gb_hex z.

Definition gb_instruction_text (i : gb_instruction) : string := match i with
  | GbBarSync id => "bar.sync " ++ gb_immediate (Z.of_nat id)
  | GbMov d s => "mov.u32 " ++ gb_word_text d ++ ", " ++ gb_special_text s
  | GbSetpNe p a z => "setp.ne.u32 " ++ gb_pred_text p ++ ", " ++ gb_word_text a ++ ", " ++ gb_immediate z
  | GbSetpEq p a z => "setp.eq.u32 " ++ gb_pred_text p ++ ", " ++ gb_word_text a ++ ", " ++ gb_immediate z
  | GbBraIf p l => "@" ++ gb_pred_text p ++ " bra " ++ gb_label_text l
  | GbSubFrom d z b => "sub.u32 " ++ gb_word_text d ++ ", " ++ gb_immediate z ++ ", " ++ gb_word_text b
  | GbSelect d a z p => "selp.u32 " ++ gb_word_text d ++ ", " ++ gb_word_text a ++ ", " ++ gb_immediate z ++ ", " ++ gb_pred_text p
  | GbAtomAddRelease d a => "atom.add.release.gpu.global.u32 " ++ gb_word_text d ++ ", [$0], " ++ gb_word_text a
  | GbLoadAcquire d => "ld.acquire.gpu.global.u32 " ++ gb_word_text d ++ ", [$0]"
  | GbXor d a b => "xor.b32 " ++ gb_word_text d ++ ", " ++ gb_word_text a ++ ", " ++ gb_word_text b
  | GbAnd d a z => "and.b32 " ++ gb_word_text d ++ ", " ++ gb_word_text a ++ ", " ++ gb_immediate z end.
Definition gb_line_text (line : gb_line) : string :=
  match fst line with Some l => gb_label_text l ++ ": " | None => "" end ++ gb_instruction_text (snd line) ++ "; ".
Definition gb_program_text (program : list gb_line) : string :=
  "{ .reg .pred " ++ normalized_join ", " (map gb_pred_text [GbSkip; GbTest]) ++ "; .reg .u32 " ++
  normalized_join ", " (map gb_word_text [GbThread; GbBlock; GbBlocks; GbIncrement; GbOld; GbCurrent]) ++ "; " ++
  fold_right (fun line text => gb_line_text line ++ text) "}" program.

(** The counter's address is the one 64-bit operand; the side effects and the memory clobber of
    [grid_barrier_text] keep the sequence ordered with every memory operation around it. *)
Definition grid_barrier_asm := gb_program_text grid_barrier_term.

Definition grid_barrier_text :=
  "      %kgrid_i = memref.extract_aligned_pointer_as_index " ++ grid_counter_name ++ " : " ++ grid_counter_type ++ " -> index" ++ normalized_newline ++
  "      %kgrid_q = arith.index_cast %kgrid_i : index to i64" ++ normalized_newline ++
  "      %kgrid_p = llvm.inttoptr %kgrid_q : i64 to !llvm.ptr<1>" ++ normalized_newline ++
  "      llvm.inline_asm has_side_effects """ ++ grid_barrier_asm ++ """, ""l,~{memory}"" %kgrid_p : (!llvm.ptr<1>) -> ()" ++
  normalized_newline.

Definition grid_barrier_primitiveb (operation : normalized_primitive) :=
  String.eqb (primitive_name operation) "kcert.grid_barrier" && Nat.eqb (primitive_region_count operation) 0 &&
  match primitive_operands operation, primitive_results operation, primitive_attributes operation with
  | [], [], [] => true | _, _, _ => false end.

Fixpoint grid_print_region (region : normalized_region) {struct region} : option string :=
  match region with NormalizedRegion header body =>
    if Nat.eqb (normalized_block_count header) 1 && Nat.eqb (List.length (normalized_region_attributes header)) 0 then
      match normalized_options (map normalized_print_binding (normalized_block_arguments header)), grid_print_body body with
      | Some arguments, Some text => Some ("      ^bb0(" ++ normalized_join ", " arguments ++ "):" ++ normalized_newline ++ text)
      | _, _ => None end else None end
with grid_print_body (body : normalized_body) {struct body} : option string :=
  match body with
  | NormalizedEnd operation => normalized_print_operation operation
  | NormalizedDo instruction tail =>
    match grid_print_instruction instruction, grid_print_body tail with
    | Some head, Some rest => Some (head ++ rest) | _, _ => None end
  | _ => None end
with grid_print_instruction (instruction : normalized_instruction) {struct instruction} : option string :=
  match instruction with
  | NormalizedPrimitiveInstruction operation =>
    if grid_barrier_primitiveb operation then Some grid_barrier_text else normalized_print_operation operation
  | NormalizedForInstruction operation body =>
    match grid_print_region body with Some text => normalized_print_for operation text | None => None end
  | NormalizedIfInstruction operation yes no =>
    if normalized_void_if_shapeb operation && normalized_no_block_argumentsb yes && normalized_no_block_argumentsb no then
      match grid_print_region yes, grid_print_region no with
      | Some y, Some n => normalized_print_void_if operation y n | _, _ => None end
    else if normalized_readonly_if_branchesb yes no then
      match grid_print_region yes, grid_print_region no with
      | Some y, Some n => normalized_print_value_if operation y n | _, _ => None end
    else None
  | _ => None end.

Fixpoint split_at {A} (n : nat) (l : list A) : list A * list A :=
  match n, l with 0, _ => ([], l) | S n', x :: rest => let (a, b) := split_at n' rest in (x :: a, b) | S _, [] => ([], []) end.

(** The kernel: the normalized function with the counter appended to its parameters. *)
Definition grid_print_function (source : normalized_function) : option string :=
  if String.eqb (function_operation source) "gpu.func" && normalized_symbol (function_symbol source) &&
    Nat.eqb (List.length (function_private source)) 0 && Nat.eqb (List.length (function_returns source)) 0 then
    match function_body source with NormalizedRegion header body =>
      let (params, workgroup) := split_at (List.length (function_parameters source)) (normalized_block_arguments header) in
      match normalized_options (map normalized_print_binding params), normalized_options (map normalized_print_binding workgroup),
        normalized_print_types (function_parameters source), grid_print_body body,
        normalized_options (map normalized_print_declaration (function_attributes source)) with
      | Some ps, Some ws, Some types, Some text, Some declarations =>
        Some (normalized_native_function_text (map (fun _ => false) (function_parameters source ++ [(0, NormalizedIndex)]))
          source (ps ++ [grid_counter_name ++ ": " ++ grid_counter_type] ++ ws) (types ++ [grid_counter_type])
          (normalized_function_software_prefix source ++ text) declarations)
      | _, _, _, _, _ => None end end
  else None.
