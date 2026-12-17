(** * L2 Cache Prefetch & Eviction Policy Hint Printer and MLIR Annotator (sm_80 & sm_90a)

    Emits and rewrites global loads and [cp.async] transfers with validated PTX L2
    sector prefetch ([L2::{64B,128B,256B}]), eviction policy
    ([createpolicy.fractional.L2::evict_*.b64] + [ld.global.L2::cache_hint]),
    and software prefetch ([prefetch.global.{L1,L2}]) hints on [sm_80] and [sm_90a].

    Every string traversal is tail-recursive so extracted OCaml operates in O(1)
    stack space even on large kernels. Semantic transparency is certified in
    [Kcert.Core.CacheHintEmission] via [CacheHintsTheory.cache_hint_refines_plain_trace]. *)
From Stdlib Require Import Lists.List Strings.Ascii Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat.
From Kcert.Spec.target Require Import PtxCacheHints.
From Kcert.Emit Require Import NormalizedPrinter.
Import ListNotations.
Open Scope string_scope.

Record cache_hint_config : Type := mk_cache_hint_config {
  chc_load_hint : l2_load_hint;
  chc_prefetch : option prefetch_hint;
  chc_cp_async_op : cp_async_cache_op;
  chc_cp_async_bytes : nat
}.

Definition cache_hint_config_has_hintb (cfg : cache_hint_config) : bool :=
  match l2h_prefetch (chc_load_hint cfg), l2h_eviction (chc_load_hint cfg), chc_prefetch cfg with
  | None, None, None => false
  | _, _, _ => true
  end.

Definition cache_hint_config_validb (cfg : cache_hint_config) : bool :=
  cache_hint_config_has_hintb cfg &&
  ptx_cp_async_bytes_okb (chc_cp_async_op cfg) (chc_cp_async_bytes cfg).

(** ** 1. String option parsing for [memory.cache_hint] *)

Definition parse_prefetch_size (s : string) : option cache_prefetch_size :=
  if String.eqb s "L2::64B" || String.eqb s "64B" then Some L2_64B
  else if String.eqb s "L2::128B" || String.eqb s "128B" then Some L2_128B
  else if String.eqb s "L2::256B" || String.eqb s "256B" then Some L2_256B
  else None.

Definition parse_eviction_policy (s : string) : option cache_eviction_policy :=
  if String.eqb s "L2::evict_normal" || String.eqb s "evict_normal" then Some EvictNormal
  else if String.eqb s "L2::evict_first" || String.eqb s "evict_first" then Some EvictFirst
  else if String.eqb s "L2::evict_last" || String.eqb s "evict_last" then Some EvictLast
  else if String.eqb s "L2::evict_unchanged" || String.eqb s "evict_unchanged" then Some EvictUnchanged
  else None.

Definition parse_prefetch_level (s : string) : option prefetch_hint :=
  if String.eqb s "prefetch.global.L1" || String.eqb s "prefetch_l1" || String.eqb s "L1" then Some PrefetchL1
  else if String.eqb s "prefetch.global.L2" || String.eqb s "prefetch_l2" || String.eqb s "L2" then Some PrefetchL2
  else None.

Fixpoint parse_cache_hint_strings_acc
    (pref : option cache_prefetch_size)
    (evict : option cache_eviction_policy)
    (pf : option prefetch_hint)
    (cop : cp_async_cache_op)
    (bytes : nat)
    (strs : list string) : option cache_hint_config :=
  match strs with
  | [] =>
      let cfg := mk_cache_hint_config (mk_l2_load_hint pref evict) pf cop bytes in
      if cache_hint_config_validb cfg then Some cfg else None
  | s :: rest =>
      match parse_prefetch_size s with
      | Some sz =>
          match pref with
          | None => parse_cache_hint_strings_acc (Some sz) evict pf cop bytes rest
          | Some _ => None
          end
      | None =>
          match parse_eviction_policy s with
          | Some ev =>
              match evict with
              | None => parse_cache_hint_strings_acc pref (Some ev) pf cop bytes rest
              | Some _ => None
              end
          | None =>
              match parse_prefetch_level s with
              | Some lv =>
                  match pf with
                  | None => parse_cache_hint_strings_acc pref evict (Some lv) cop bytes rest
                  | Some _ => None
                  end
              | None =>
                  if String.eqb s "cp_async_cg" then
                    parse_cache_hint_strings_acc pref evict pf CpAsyncCg 16%nat rest
                  else if String.eqb s "cp_async_ca" then
                    parse_cache_hint_strings_acc pref evict pf CpAsyncCa bytes rest
                  else None
              end
          end
      end
  end.

Definition parse_cache_hint_strings (strs : list string) : option cache_hint_config :=
  parse_cache_hint_strings_acc None None None CpAsyncCa 16%nat strs.

(** ** 2. Inline PTX printers for hinted global loads, prefetches, and [cp.async] *)

Definition ptx_load_type_suffix (mlir_ty : string) : option (string * string) :=
  if String.eqb mlir_ty "f32" then Some ("f32", "=f")
  else if String.eqb mlir_ty "i32" then Some ("u32", "=r")
  else None.

Definition print_hinted_load_sequence (indent fresh_prefix dst buf idx memref_ty mlir_ty : string)
    (cfg : cache_hint_config) : option string :=
  match ptx_load_type_suffix mlir_ty with
  | None => None
  | Some (ptx_ty, out_constr) =>
      let bp := fresh_prefix ++ "_bp" in
      let bi := fresh_prefix ++ "_bi" in
      let ii := fresh_prefix ++ "_ii" in
      let c4 := fresh_prefix ++ "_c4" in
      let bo := fresh_prefix ++ "_bo" in
      let addr := fresh_prefix ++ "_addr" in
      let pol := fresh_prefix ++ "_pol" in
      let addr_calc :=
        indent ++ bp ++ " = memref.extract_aligned_pointer_as_index " ++ buf ++
          " : " ++ memref_ty ++ " -> index" ++ normalized_newline ++
        indent ++ bi ++ " = arith.index_cast " ++ bp ++ " : index to i64" ++ normalized_newline ++
        indent ++ ii ++ " = arith.index_cast " ++ idx ++ " : index to i64" ++ normalized_newline ++
        indent ++ c4 ++ " = arith.constant 4 : i64" ++ normalized_newline ++
        indent ++ bo ++ " = arith.muli " ++ ii ++ ", " ++ c4 ++ " : i64" ++ normalized_newline ++
        indent ++ addr ++ " = arith.addi " ++ bi ++ ", " ++ bo ++ " : i64" ++ normalized_newline in
      let pf_line :=
        match chc_prefetch cfg with
        | None => ""
        | Some lvl =>
            indent ++ "llvm.inline_asm has_side_effects """ ++ ptx_prefetch_hint_str lvl ++
            " [$0];"", ""l"" " ++ addr ++ " : (i64) -> ()" ++ normalized_newline
        end in
      let sec_mod :=
        match l2h_prefetch (chc_load_hint cfg) with
        | None => ""
        | Some sz => "." ++ ptx_prefetch_size_str sz
        end in
      let load_lines :=
        match l2h_eviction (chc_load_hint cfg) with
        | None =>
            indent ++ dst ++ " = llvm.inline_asm has_side_effects ""ld.global" ++ sec_mod ++ "." ++
            ptx_ty ++ " $0, [$1];"", """ ++ out_constr ++ ",l"" " ++ addr ++
            " : (i64) -> " ++ mlir_ty ++ normalized_newline
        | Some ev =>
            indent ++ pol ++ " = llvm.inline_asm ""createpolicy.fractional." ++
            ptx_eviction_policy_str ev ++ ".b64 $0, 1.0;"", ""=l"" : () -> i64" ++ normalized_newline ++
            indent ++ dst ++ " = llvm.inline_asm has_side_effects ""ld.global.L2::cache_hint" ++
            sec_mod ++ "." ++ ptx_ty ++ " $0, [$1], $2;"", """ ++ out_constr ++ ",l,l"" " ++
            addr ++ ", " ++ pol ++ " : (i64, i64) -> " ++ mlir_ty ++ normalized_newline
        end in
      Some (addr_calc ++ pf_line ++ load_lines)
  end.

Definition print_hinted_cp_async_asm (op : cp_async_cache_op) (bytes : nat)
    (hint : l2_load_hint) (smem_u32 gmem_i64 : string) : option string :=
  if negb (ptx_cp_async_bytes_okb op bytes) then None
  else
    let sec_mod :=
      match l2h_prefetch hint with
      | None => ""
      | Some sz => "." ++ ptx_prefetch_size_str sz
      end in
    Some ("llvm.inline_asm has_side_effects ""cp.async." ++ ptx_cp_async_op_str op ++
          ".shared.global" ++ sec_mod ++ " [$0], [$1], " ++ normalized_natural bytes ++
          ";"", ""r,l,~{memory}"" " ++ smem_u32 ++ ", " ++ gmem_i64 ++ " : (i32, i64) -> ()").

(** ** 3. Tail-recursive MLIR line scanner & global-load rewriter *)

Fixpoint ch_rev_chars_onto (acc s : string) : string :=
  match s with
  | EmptyString => acc
  | String c rest => ch_rev_chars_onto (String c acc) rest
  end.

Definition ch_rev_string (s : string) : string := ch_rev_chars_onto EmptyString s.

Fixpoint ch_split_lines_acc (cur : string) (acc : list string) (s : string) : list string :=
  match s with
  | EmptyString =>
      match cur with
      | EmptyString => List.rev acc
      | _ => List.rev (ch_rev_string cur :: acc)
      end
  | String c rest =>
      if Ascii.eqb c (Ascii.ascii_of_nat 10) then
        ch_split_lines_acc EmptyString (ch_rev_string cur :: acc) rest
      else
        ch_split_lines_acc (String c cur) acc rest
  end.

Definition ch_split_lines (s : string) : list string :=
  ch_split_lines_acc EmptyString [] s.

Fixpoint ch_contains_substr (needle s : string) : bool :=
  match s with
  | EmptyString => String.eqb needle EmptyString
  | String _ rest =>
      if String.prefix needle s then true else ch_contains_substr needle rest
  end.

Fixpoint ch_split_leading_spaces_acc (acc s : string) : string * string :=
  match s with
  | String c rest =>
      if Ascii.eqb c " "%char then ch_split_leading_spaces_acc (String c acc) rest
      else (ch_rev_string acc, s)
  | EmptyString => (ch_rev_string acc, EmptyString)
  end.

Fixpoint ch_split_on_once_acc (sep acc s : string) : option (string * string) :=
  if String.prefix sep s then
    Some (ch_rev_string acc, String.substring (String.length sep) (String.length s - String.length sep) s)
  else
    match s with
    | EmptyString => None
    | String c rest => ch_split_on_once_acc sep (String c acc) rest
    end.

Definition ch_split_on_once (sep s : string) : option (string * string) :=
  ch_split_on_once_acc sep EmptyString s.

(** Strict helpers for 1D static global memref and SSA token validation. *)
Definition ch_is_ascii_digit (c : Ascii.ascii) : bool :=
  let n := Ascii.nat_of_ascii c in
  Nat.leb 48 n && Nat.leb n 57.

Fixpoint ch_all_digits (s : string) : bool :=
  match s with
  | EmptyString => true
  | String c rest => ch_is_ascii_digit c && ch_all_digits rest
  end.

Definition ch_all_digits_nonempty (s : string) : bool :=
  match s with
  | EmptyString => false
  | _ => ch_all_digits s
  end.

Definition ch_is_ssa_char (c : Ascii.ascii) : bool :=
  let n := Ascii.nat_of_ascii c in
  (Nat.leb 48 n && Nat.leb n 57) ||
  (Nat.leb 65 n && Nat.leb n 90) ||
  (Nat.leb 97 n && Nat.leb n 122) ||
  Ascii.eqb c "_"%char || Ascii.eqb c "."%char.

Fixpoint ch_all_ssa_chars (s : string) : bool :=
  match s with
  | EmptyString => true
  | String c rest => ch_is_ssa_char c && ch_all_ssa_chars rest
  end.

Definition ch_is_ssa_name (s : string) : bool :=
  match s with
  | String c rest =>
      Ascii.eqb c "%"%char &&
      match rest with
      | EmptyString => false
      | _ => ch_all_ssa_chars rest
      end
  | EmptyString => false
  end.

(** Accepts ONLY exact 1D static global memref types [memref<DIGITSxf32>] or
    [memref<DIGITSxi32>]. Any address space ([, 3>], [, 3 : i32>], [, 4>],
    [, 5>], [workgroup], [private]), strided layout ([strided<...>],
    [offset: ...]), [vector<...>], dynamic [?], 2D+ shape, or trailing text
    fails this exact grammar check. *)
Definition parse_exact_1d_static_global_memref (memref_ty : string) : option string :=
  if negb (String.prefix "memref<" memref_ty) then None
  else
    let after := String.substring 7 (String.length memref_ty - 7) memref_ty in
    match ch_split_on_once "x" after with
    | Some (dim_s, tail) =>
        if negb (ch_all_digits_nonempty dim_s) || String.eqb dim_s "0" then None
        else if String.eqb tail "f32>" then Some "f32"
        else if String.eqb tail "i32>" then Some "i32"
        else None
    | None => None
    end.

Definition ch_line_has_comment_or_loc (line body : string) : bool :=
  String.prefix "//" body || ch_contains_substr "//" line || ch_contains_substr "loc(" line.

(** Collects result SSA names defined by [memref.alloca] (generic or pretty)
    so stack-allocated local memrefs are never rewritten as global loads. *)
Definition parse_alloca_dst (line : string) : option string :=
  let '(_, body) := ch_split_leading_spaces_acc EmptyString line in
  if ch_line_has_comment_or_loc line body then None
  else
    match ch_split_on_once " = ""memref.alloca""" body with
    | Some (dst, _) => if ch_is_ssa_name dst then Some dst else None
    | None =>
        match ch_split_on_once " = memref.alloca" body with
        | Some (dst, _) => if ch_is_ssa_name dst then Some dst else None
        | None => None
        end
    end.

Fixpoint ch_collect_allocas_acc (acc : list string) (lines : list string) : list string :=
  match lines with
  | [] => acc
  | line :: rest =>
      match parse_alloca_dst line with
      | Some dst => ch_collect_allocas_acc (dst :: acc) rest
      | None => ch_collect_allocas_acc acc rest
      end
  end.

Definition ch_str_in_list (s : string) (xs : list string) : bool :=
  existsb (String.eqb s) xs.

(** Matches a 1D global generic load line:
    [%dst = "memref.load"(%buf, %idx) : (memref<DIGITSxf32>, index) -> (f32)]
    (or [i32]), strictly rejecting comments, [loc(...)], non-global address
    spaces, [vector<...>], strided layouts, 2D+ shapes, and [memref.alloca]. *)
Definition parse_generic_global_load_line (line : string)
    : option (string * string * string * string * string * string) :=
  let '(indent, body) := ch_split_leading_spaces_acc EmptyString line in
  if ch_line_has_comment_or_loc line body then None
  else match ch_split_on_once " = ""memref.load""(" body with
  | None => None
  | Some (dst, rest1) =>
      if negb (ch_is_ssa_name dst) then None
      else match ch_split_on_once ") : (" rest1 with
      | None => None
      | Some (args_part, rest2) =>
          match ch_split_on_once ", " args_part with
          | None => None
          | Some (buf, idx) =>
              if negb (ch_is_ssa_name buf && ch_is_ssa_name idx) then None
              else match ch_split_on_once ", index) -> (" rest2 with
              | None => None
              | Some (memref_ty, rest3) =>
                  match parse_exact_1d_static_global_memref memref_ty, ch_split_on_once ")" rest3 with
                  | Some elem_ty, Some (mlir_ty, EmptyString) =>
                      if String.eqb elem_ty mlir_ty then
                        Some (indent, dst, buf, idx, memref_ty, mlir_ty)
                      else None
                  | _, _ => None
                  end
              end
          end
      end
  end.

(** Matches a 1D global pretty load line:
    [%dst = memref.load %buf[%idx] : memref<DIGITSxf32>]
    (or [i32]), with the same strict rejections. *)
Definition parse_pretty_global_load_line (line : string)
    : option (string * string * string * string * string * string) :=
  let '(indent, body) := ch_split_leading_spaces_acc EmptyString line in
  if ch_line_has_comment_or_loc line body then None
  else match ch_split_on_once " = memref.load " body with
  | None => None
  | Some (dst, rest1) =>
      if negb (ch_is_ssa_name dst) then None
      else match ch_split_on_once "[" rest1 with
      | None => None
      | Some (buf, rest2) =>
          match ch_split_on_once "] : " rest2 with
          | None => None
          | Some (idx, memref_ty) =>
              if negb (ch_is_ssa_name buf && ch_is_ssa_name idx) then None
              else match parse_exact_1d_static_global_memref memref_ty with
              | Some elem_ty => Some (indent, dst, buf, idx, memref_ty, elem_ty)
              | None => None
              end
          end
      end
  end.

Definition parse_global_load_line (line : string)
    : option (string * string * string * string * string * string) :=
  match parse_generic_global_load_line line with
  | Some r => Some r
  | None => parse_pretty_global_load_line line
  end.

Fixpoint ch_rewrite_lines_acc (cfg : cache_hint_config) (allocas : list string) (idx : nat)
    (rewritten : nat) (rev_acc : list string) (lines : list string) : nat * list string :=
  match lines with
  | [] => (rewritten, rev_acc)
  | line :: rest =>
      match parse_global_load_line line with
      | Some (indent, dst, buf, lidx, memref_ty, mlir_ty) =>
          if ch_str_in_list buf allocas then
            ch_rewrite_lines_acc cfg allocas (S idx) rewritten ((line ++ normalized_newline) :: rev_acc) rest
          else
            let prefix := "%kch_" ++ normalized_natural idx in
            match print_hinted_load_sequence indent prefix dst buf lidx memref_ty mlir_ty cfg with
            | Some rep => ch_rewrite_lines_acc cfg allocas (S idx) (S rewritten) (rep :: rev_acc) rest
            | None => ch_rewrite_lines_acc cfg allocas (S idx) rewritten ((line ++ normalized_newline) :: rev_acc) rest
            end
      | None =>
          ch_rewrite_lines_acc cfg allocas (S idx) rewritten ((line ++ normalized_newline) :: rev_acc) rest
      end
  end.

(** O(N)-time, O(1)-stack concatenation from a reversed list of line fragments:
    each [p ++ acc] touches only [p] (tail-recursive [String.append] in extraction). *)
Fixpoint ch_concat_lines_rev_acc (acc : string) (rev_parts : list string) : string :=
  match rev_parts with
  | [] => acc
  | p :: rest => ch_concat_lines_rev_acc (p ++ acc) rest
  end.

(** Rewrites every 1D static global [f32]/[i32] load in a mapped GPU MLIR module
    with the validated PTX L2 sector / eviction / prefetch hints. Refuses
    unknown architectures, invalid hint configs, or modules with zero rewritable
    global loads. *)
Definition cache_hint_annotate_mlir (arch : string) (cfg : cache_hint_config)
    (text : string) : option string :=
  if negb (ptx_cache_hint_arch_okb arch && cache_hint_config_validb cfg) then None
  else
    let lines := ch_split_lines text in
    let allocas := ch_collect_allocas_acc [] lines in
    let '(count, rev_parts) := ch_rewrite_lines_acc cfg allocas 0%nat 0%nat [] lines in
    if Nat.ltb 0 count then Some (ch_concat_lines_rev_acc EmptyString rev_parts)
    else None.

(** ** 4. Standalone hinted global-load & [cp.async] kernel emitter *)

Definition print_cache_hint_kernel (arch entry : string) (cfg : cache_hint_config)
    (n block : nat) : option string :=
  if negb (ptx_cache_hint_arch_okb arch && cache_hint_config_validb cfg &&
           normalized_symbol entry && Nat.ltb 0 n && Nat.ltb 0 block && Nat.leb block 1024) then None
  else
    let n_s := normalized_natural n in
    let b_s := normalized_natural block in
    let ty := "memref<" ++ n_s ++ "xf32>" in
    match print_hinted_load_sequence "        " "%kch0" "%val" "%x" "%gid" ty "f32" cfg with
    | None => None
    | Some load_seq =>
        Some (
          "module attributes {gpu.container_module} {" ++ normalized_newline ++
          "  gpu.module @device {" ++ normalized_newline ++
          "    gpu.func @" ++ entry ++ "(%x: " ++ ty ++ ", %y: " ++ ty ++
          ") kernel attributes {known_block_size = array<i32: " ++ b_s ++ ", 1, 1>} {" ++ normalized_newline ++
          "      %bid = gpu.block_id x" ++ normalized_newline ++
          "      %bdim = gpu.block_dim x" ++ normalized_newline ++
          "      %tid = gpu.thread_id x" ++ normalized_newline ++
          "      %base = arith.muli %bid, %bdim : index" ++ normalized_newline ++
          "      %gid = arith.addi %base, %tid : index" ++ normalized_newline ++
          "      %cN = arith.constant " ++ n_s ++ " : index" ++ normalized_newline ++
          "      %inb = arith.cmpi ult, %gid, %cN : index" ++ normalized_newline ++
          "      scf.if %inb {" ++ normalized_newline ++
          load_seq ++
          "        memref.store %val, %y[%gid] : " ++ ty ++ normalized_newline ++
          "      }" ++ normalized_newline ++
          "      gpu.return" ++ normalized_newline ++
          "    }" ++ normalized_newline ++
          "  }" ++ normalized_newline ++
          "}" ++ normalized_newline)
    end.

(** Standalone hinted [cp.async.{ca,cg}.shared.global.L2::*] kernel copying
    [n_chunks] 16-byte chunks (4 u32 words each) through shared memory. *)
Definition print_cache_hint_cp_async_kernel (arch entry : string)
    (cfg : cache_hint_config) (n_words : nat) : option string :=
  if negb (ptx_cache_hint_arch_okb arch && cache_hint_config_validb cfg &&
           Nat.eqb (chc_cp_async_bytes cfg) 16 &&
           normalized_symbol entry && Nat.ltb 0 n_words &&
           Nat.eqb (Nat.modulo n_words 4) 0 && Nat.leb n_words 1024) then None
  else
    let n_chunks := Nat.div n_words 4 in
    let nw_s := normalized_natural n_words in
    let nc_s := normalized_natural n_chunks in
    let bytes_s := normalized_natural (n_words * 4)%nat in
    let ty := "memref<" ++ nw_s ++ "xi32>" in
    match print_hinted_cp_async_asm (chc_cp_async_op cfg) (chc_cp_async_bytes cfg) (chc_load_hint cfg) "%saddr" "%gaddr" with
    | None => None
    | Some cp_asm =>
        Some (
          "module attributes {gpu.container_module} {" ++ normalized_newline ++
          "  gpu.module @device {" ++ normalized_newline ++
          "    llvm.mlir.global internal @kch_smem() {addr_space = 3 : i32, alignment = 16 : i64} : !llvm.array<" ++ bytes_s ++ " x i8>" ++ normalized_newline ++
          "    gpu.func @" ++ entry ++ "(%src: " ++ ty ++ ", %dst: " ++ ty ++
          ") kernel attributes {known_block_size = array<i32: " ++ nw_s ++ ", 1, 1>} {" ++ normalized_newline ++
          "      %tid = gpu.thread_id x" ++ normalized_newline ++
          "      %tid32 = arith.index_cast %tid : index to i32" ++ normalized_newline ++
          "      %tid64 = arith.index_cast %tid : index to i64" ++ normalized_newline ++
          "      %cNC = arith.constant " ++ nc_s ++ " : index" ++ normalized_newline ++
          "      %is_cp = arith.cmpi ult, %tid, %cNC : index" ++ normalized_newline ++
          "      %sbase_p = llvm.mlir.addressof @kch_smem : !llvm.ptr<3>" ++ normalized_newline ++
          "      %sbase32 = llvm.ptrtoint %sbase_p : !llvm.ptr<3> to i32" ++ normalized_newline ++
          "      scf.if %is_cp {" ++ normalized_newline ++
          "        %gidx = memref.extract_aligned_pointer_as_index %src : " ++ ty ++ " -> index" ++ normalized_newline ++
          "        %gbase = arith.index_cast %gidx : index to i64" ++ normalized_newline ++
          "        %c16_64 = arith.constant 16 : i64" ++ normalized_newline ++
          "        %goff = arith.muli %tid64, %c16_64 : i64" ++ normalized_newline ++
          "        %gaddr = arith.addi %gbase, %goff : i64" ++ normalized_newline ++
          "        %c16_32 = arith.constant 16 : i32" ++ normalized_newline ++
          "        %soff = arith.muli %tid32, %c16_32 : i32" ++ normalized_newline ++
          "        %saddr = arith.addi %sbase32, %soff : i32" ++ normalized_newline ++
          "        " ++ cp_asm ++ normalized_newline ++
          "      }" ++ normalized_newline ++
          "      llvm.inline_asm has_side_effects ""cp.async.commit_group;"", ""~{memory}"" : () -> ()" ++ normalized_newline ++
          "      llvm.inline_asm has_side_effects ""cp.async.wait_group 0;"", ""~{memory}"" : () -> ()" ++ normalized_newline ++
          "      gpu.barrier" ++ normalized_newline ++
          "      %c4_64 = arith.constant 4 : i64" ++ normalized_newline ++
          "      %woff = arith.muli %tid64, %c4_64 : i64" ++ normalized_newline ++
          "      %wp = llvm.getelementptr %sbase_p[%woff] : (!llvm.ptr<3>, i64) -> !llvm.ptr<3>, i8" ++ normalized_newline ++
          "      %wval = llvm.load %wp {alignment = 4 : i64} : !llvm.ptr<3> -> i32" ++ normalized_newline ++
          "      memref.store %wval, %dst[%tid] : " ++ ty ++ normalized_newline ++
          "      gpu.return" ++ normalized_newline ++
          "    }" ++ normalized_newline ++
          "  }" ++ normalized_newline ++
          "}" ++ normalized_newline)
    end.
