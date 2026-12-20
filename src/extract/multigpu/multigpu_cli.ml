(* Native OCaml CLI for KCert's verified Multi-GPU Collective Compiler.
   Calls extracted Rocq code in Kcert_multigpu_core directly (zero external opam deps)
   and prints JSON with MLIR, launch bindings, and Rocq-exported sync_manifest. *)

module K = Kcert_multigpu_core

let native_string (s : K.string) : string =
  let buf = Buffer.create 4096 in
  let rec go = function
    | K.EmptyString -> Buffer.contents buf
    | K.String (K.Ascii (a, b, c, d, e, f, g, h), rest) ->
      let v =
        (if a then 1 else 0)
        lor (if b then 2 else 0)
        lor (if c then 4 else 0)
        lor (if d then 8 else 0)
        lor (if e then 16 else 0)
        lor (if f then 32 else 0)
        lor (if g then 64 else 0)
        lor (if h then 128 else 0)
      in
      Buffer.add_char buf (Char.chr v);
      go rest
  in
  go s

let coq_string (s : string) : K.string =
  let rec go i acc =
    if i < 0 then acc
    else
      let v = Char.code s.[i] in
      let ch =
        K.Ascii
          ( (v land 1) <> 0,
            (v land 2) <> 0,
            (v land 4) <> 0,
            (v land 8) <> 0,
            (v land 16) <> 0,
            (v land 32) <> 0,
            (v land 64) <> 0,
            (v land 128) <> 0 )
      in
      go (i - 1) (K.String (ch, acc))
  in
  go (String.length s - 1) K.EmptyString

let json_escape (s : string) : string =
  let b = Buffer.create (String.length s + 32) in
  Buffer.add_char b '"';
  for i = 0 to String.length s - 1 do
    match s.[i] with
    | '"' -> Buffer.add_string b "\\\""
    | '\\' -> Buffer.add_string b "\\\\"
    | '\b' -> Buffer.add_string b "\\b"
    | '\012' -> Buffer.add_string b "\\f"
    | '\n' -> Buffer.add_string b "\\n"
    | '\r' -> Buffer.add_string b "\\r"
    | '\t' -> Buffer.add_string b "\\t"
    | c when Char.code c < 0x20 ->
      Buffer.add_string b (Printf.sprintf "\\u%04x" (Char.code c))
    | c -> Buffer.add_char b c
  done;
  Buffer.add_char b '"';
  Buffer.contents b

let json_str_list (xs : string list) : string =
  "[" ^ String.concat ", " (List.map json_escape xs) ^ "]"

let json_int_list (xs : int list) : string =
  "[" ^ String.concat ", " (List.map string_of_int xs) ^ "]"

let parse_nonneg (name : string) (s : string) : int =
  let v =
    try int_of_string s
    with Failure _ ->
      Printf.eprintf "Error: invalid integer for %s: %s\n" name s;
      exit 2
  in
  if v < 0 then begin
    Printf.eprintf "Error: negative integer for %s: %d\n" name v;
    exit 2
  end;
  v

let parse_int (name : string) (s : string) : int =
  try int_of_string s
  with Failure _ ->
    Printf.eprintf "Error: invalid integer for %s: %s\n" name s;
    exit 2

let rec pos_of_int (n : int) : K.positive =
  if n <= 1 then K.XH
  else if n mod 2 = 0 then K.XO (pos_of_int (n / 2))
  else K.XI (pos_of_int (n / 2))

let z_of_int (n : int) : K.z =
  if n = 0 then K.Z0
  else if n > 0 then K.Zpos (pos_of_int n)
  else if n = min_int then K.Zneg (K.XO (pos_of_int (-(min_int / 2))))
  else K.Zneg (pos_of_int (-n))

let parse_ckir_dtype (s : string) : K.ckir_dtype =
  match String.lowercase_ascii s with
  | "f32" | "float32" -> K.CkF32
  | "f64" | "float64" -> K.CkF64
  | "bf16" | "bfloat16" -> K.CkBF16
  | "f16" | "float16" -> K.CkF16
  | "i32" | "int32" -> K.CkI32
  | "i64" | "int64" -> K.CkI64
  | "bytes" | "raw_bytes" | "u8" -> K.CkRawBytes
  | _ ->
    Printf.eprintf "Error: unsupported dtype: %s (expected f32|f64|bf16|f16|i32|i64)\n" s;
    exit 2

let parse_ckir_reduce_op (s : string) : K.ckir_reduce_op =
  match String.lowercase_ascii s with
  | "sum" | "add" -> K.CkSum
  | "max" -> K.CkMax
  | "min" -> K.CkMin
  | _ ->
    Printf.eprintf "Error: unsupported reduce_op: %s (expected sum|max|min)\n" s;
    exit 2

let ckir_dtype_tag_str (dt : K.ckir_dtype) : string =
  match dt with
  | K.CkRawBytes -> "bytes"
  | K.CkF32 -> "f32"
  | K.CkF64 -> "f64"
  | K.CkBF16 -> "bf16"
  | K.CkF16 -> "f16"
  | K.CkI32 -> "i32"
  | K.CkI64 -> "i64"

let ckir_rop_tag_str (rop : K.ckir_reduce_op) : string =
  match rop with
  | K.CkSum -> "sum"
  | K.CkMax -> "max"
  | K.CkMin -> "min"

let parse_ckir_region_op (s : string) : K.ckir_region_op =
  match String.lowercase_ascii (String.trim s) with
  | "id" | "identity" | "rcidentity" -> K.CkRegIdentity
  | "affine" | "affine_scale_bias" | "rcaffinescalebias" -> K.CkRegAffineScaleBias
  | "relu" | "rcunaryact(relu)" -> K.CkRegUnaryAct K.CkActRelu
  | "square" | "rcunaryact(square)" -> K.CkRegUnaryAct K.CkActSquare
  | "abs" | "rcunaryact(abs)" -> K.CkRegUnaryAct K.CkActAbs
  | "rope" | "rope_pair" | "rcropepair" -> K.CkRegRoPEPair
  | "fp8_dequant" | "block_fp8_dequant" | "rcblockfp8dequant" -> K.CkRegBlockFp8Dequant
  | "adam" | "fused_adam" | "fused_adam_step" | "rcfusedadamstep" -> K.CkRegFusedAdamStep
  | _ ->
    Printf.eprintf "Error: invalid region_op '%s'\n" s;
    exit 2

let emit_compile_json_for_target
    ~(target_arch : string)
    ~(target_profile : string)
    ~(entry_point : string)
    ~(argument_abi : string list)
    ~(grid_dim : int list)
    ~(block_dim : int list)
    ~(cooperative : bool)
    ~(requires_coresidency : bool)
    ~(dynamic_smem_bytes : int)
    ~(max_ep_per_launch : int)
    ~(num_channels : int)
    ~(elapsed_ms : float)
    ~(label : K.mgpu_compile_label)
    ~(mlir_coq : K.string)
    ~(manifest_json : string) =
  let certified =
    match label with
    | K.MgpuProtocolCertified -> true
    | K.MgpuRejected -> false
  in
  let status = if certified then "certified" else "rejected" in
  let mlir = if certified then native_string mlir_coq else "" in
  let manifest_out = if certified && manifest_json <> "" then manifest_json else "[]" in
  Printf.printf
    "{\n  \"status\": %s,\n  \"protocol_verified\": %b,\n  \"check_and_emit_ms\": %.6f,\n  \"entry_point\": %s,\n  \"binding\": {\n    \"entry_point\": %s,\n    \"argument_abi\": %s,\n    \"grid_dim\": %s,\n    \"block_dim\": %s,\n    \"cooperative\": %b,\n    \"requires_coresidency\": %b,\n    \"dynamic_smem_bytes\": %d,\n    \"max_ep_per_launch\": %d,\n    \"num_channels\": %d,\n    \"target\": {\"architecture\": %s, \"profile\": %s}\n  },\n  \"sync_manifest\": %s,\n  \"mlir\": %s\n}\n"
    (json_escape status)
    certified
    elapsed_ms
    (json_escape entry_point)
    (json_escape entry_point)
    (json_str_list argument_abi)
    (json_int_list grid_dim)
    (json_int_list block_dim)
    cooperative
    requires_coresidency
    dynamic_smem_bytes
    max_ep_per_launch
    num_channels
    (json_escape target_arch)
    (json_escape target_profile)
    manifest_out
    (json_escape mlir)

let usage_text =
  "Usage:\n"
  ^ "  multigpu_core compile twoshot_allreduce <W> <N> <blocks> <threads>\n"
  ^ "  multigpu_core compile tp_gemm_reducescatter <W> <M> <N> <K> <BM> <BN> <BK> <blocks>\n"
  ^ "  multigpu_core compile tp_gemm_reducescatter_tf32 <W> <M> <N> <K> <BM> <BN> <BK> <blocks>\n"
  ^ "  multigpu_core compile tp_gemm_rs_tf32_bk32 <W> <M> <N> <K> <BM> <BN> <blocks>\n"
  ^ "  multigpu_core compile tp_gemm_rs_bf16_tc <W> <M> <N> <K> [<BM> <BN>] <blocks>\n"
  ^ "  multigpu_core compile tp_gemm_rs_f16_tc <W> <M> <N> <K> [<BM> <BN>] <blocks>\n"
  ^ "  multigpu_core compile tp_allgather_gemm_tf32 <W> <M> <N> <K> <BM> <BN> <BK> <blocks>\n"
  ^ "  multigpu_core compile tp_allgather_gemm_bf16_tc <W> <M> <N> <K> [<BM> <BN> <BK>] <blocks>\n"
  ^ "  multigpu_core compile tp_gemm_allreduce_rmsnorm_tf32 <W> <M> <N> <K> <blocks>\n"
  ^ "  multigpu_core compile ring_allgather <W> <N> <blocks> <threads>\n"
  ^ "  multigpu_core compile hopper_tma_twoshot_allreduce_f32 <W> <N> <blocks> <threads>\n"
  ^ "  multigpu_core compile hopper_wgmma_gemm_reducescatter_bf16 <W> <M> <N> <K> <blocks>\n"
  ^ "  multigpu_core compile twoshot_allreduce_bf16 <W> <N> <blocks> <threads>\n"
  ^ "  multigpu_core compile twoshot_allreduce_f16 <W> <N> <blocks> <threads> <max_abs_sum>\n"
  ^ "  multigpu_core compile tree_allreduce_f32 <W> <N> <blocks> <threads>\n"
  ^ "  multigpu_core compile moe_alltoall_f32 <W> <max_tokens> <hidden_dim> <blocks> <threads>\n"
  ^ "  multigpu_core compile allgather_bytes <W> <total_bytes> <blocks> <threads>\n"
  ^ "  multigpu_core compile alltoall_bytes <W> <max_bytes> <blocks> <threads>\n"
  ^ "  multigpu_core compile alltoall_varlen_bytes <W> <max_bytes> <blocks> <threads>\n"
  ^ "  multigpu_core compile broadcast_bytes <W> <total_bytes> <root> <blocks> <threads>\n"
  ^ "  multigpu_core compile scatter_bytes <W> <shard_bytes> <root> <blocks> <threads>\n"
  ^ "  multigpu_core compile gather_bytes <W> <shard_bytes> <root> <blocks> <threads>\n"
  ^ "  multigpu_core compile p2p_exchange_bytes <W> <max_bytes> <blocks> <threads>\n"
  ^ "  multigpu_core compile allreduce_typed <W> <N> <blocks> <threads> <dtype> <reduce_op> <fp16_max_abs>\n"
  ^ "  multigpu_core compile reducescatter_typed <W> <N> <blocks> <threads> <dtype> <reduce_op> <fp16_max_abs>\n"
  ^ "  multigpu_core compile reduce_typed <W> <N> <root> <blocks> <threads> <dtype> <reduce_op> <fp16_max_abs>\n"
  ^ "  multigpu_core compile fused_region_allgather <W> <nbytes> <blocks> <threads> <dtype> <region_op>\n"
  ^ "  multigpu_core compile fused_region_alltoall <W> <nbytes> <blocks> <threads> <dtype> <region_op>\n"
  ^ "  multigpu_core compile fused_region_allreduce <W> <nelems> <blocks> <threads> <dtype> <reduce_op> <fp16_max_abs> <pro_region_op> <epi_region_op>\n"
  ^ "  multigpu_core compile async_p2p_exchange_bytes <W> <max_bytes> <blocks> <threads>\n"
  ^ "  multigpu_core compile async_allgather_bytes <W> <nbytes> <blocks> <threads>\n"
  ^ "  multigpu_core compile async_alltoall_bytes <W> <nbytes> <blocks> <threads>\n"
  ^ "  multigpu_core compile multimem_allreduce <W> <N> <blocks> <threads> <dtype> [<reduce_op> [<fp16_max_abs>]]\n"
  ^ "  multigpu_core compile graph_allgather_bytes <W> <total_bytes> <blocks> <threads>\n"
  ^ "  multigpu_core compile graph_p2p_exchange_bytes <W> <max_bytes> <blocks> <threads>\n"
  ^ "  multigpu_core compile graph_allreduce_typed <W> <N> <blocks> <threads> <dtype> <reduce_op> <fp16_max_abs>\n"
  ^ "  multigpu_core emit-ibgda-allgather-bytes --world-size <W> --bytes <N> [--blocks <B> --threads <T>]\n"
  ^ "  multigpu_core emit-ibgda-allreduce --world-size <W> --elems <N> --dtype <DT> --op <OP> [--fp16-max <M> --blocks <B> --threads <T>]\n"
  ^ "  multigpu_core emit-ibgda-reducescatter --world-size <W> --elems <N> --dtype <DT> --op <OP> [--fp16-max <M> --blocks <B> --threads <T>]\n"
  ^ "  multigpu_core emit-ibgda-alltoall-bytes --world-size <W> --bytes <N> [--blocks <B> --threads <T>]\n"
  ^ "  multigpu_core emit-ibgda-p2p-exchange-bytes --world-size <W> --bytes <N> [--blocks <B> --threads <T>]\n"
  ^ "  multigpu_core compile-ir  (reads JSON CKIR spec from stdin)\n"
  ^ "  multigpu_core compile-pipeline  (reads JSON ShardedPipelineProgram from stdin)\n"
  ^ "  multigpu_core fuse-generic-ir  (reads JSON generic fusion IR from stdin)\n"
  ^ "  multigpu_core check-negatives\n"
  ^ "  multigpu_core verify-pipelines\n"
  ^ "  Supported typed dtypes: f32|f64|bf16|f16|i32|i64 (features: rope_exact_bf16)\n"

let abi_p3_i2 = [ "pointer"; "pointer"; "pointer"; "i32"; "i32" ]
let abi_p4_i2 = [ "pointer"; "pointer"; "pointer"; "pointer"; "i32"; "i32" ]
let abi_p5_i2 = [ "pointer"; "pointer"; "pointer"; "pointer"; "pointer"; "i32"; "i32" ]
let abi_p6_i2 = [ "pointer"; "pointer"; "pointer"; "pointer"; "pointer"; "pointer"; "i32"; "i32" ]
let abi_p3_i5 = [ "pointer"; "pointer"; "pointer"; "i32"; "i32"; "i32"; "i32"; "i32" ]
let abi_rmsnorm = [ "pointer"; "pointer"; "pointer"; "pointer"; "pointer"; "pointer"; "f32"; "i32"; "i32" ]
let abi_ibgda = [ "pointer"; "pointer"; "pointer"; "pointer"; "i64"; "i32"; "i32"; "i64" ]
let abi_ibgda_p2p = [ "pointer"; "pointer"; "pointer"; "pointer"; "i64"; "i64"; "i32"; "i32"; "i32"; "i32"; "i64" ]
let abi_graph_ag = [ "pointer"; "pointer"; "pointer"; "pointer"; "pointer"; "pointer"; "i32"; "i64" ]
let abi_graph_p2p = [ "pointer"; "pointer"; "pointer"; "pointer"; "pointer"; "pointer"; "i32"; "i32"; "i32"; "i64"; "i64" ]
let abi_graph_ar = [ "pointer"; "pointer"; "pointer"; "pointer"; "pointer"; "pointer"; "i32"; "i64" ]
let abi_rag_elem = [ "pointer"; "pointer"; "pointer"; "pointer"; "i32"; "i32"; "i64"; "f32"; "f32" ]
let abi_rag_rope = [ "pointer"; "pointer"; "pointer"; "pointer"; "pointer"; "pointer"; "i32"; "i32"; "i64"; "i32"; "i32"; "i32"; "i64" ]
let abi_rag_adam = [ "pointer"; "pointer"; "pointer"; "pointer"; "pointer"; "pointer"; "pointer"; "i32"; "i32"; "i64"; "f32"; "f32"; "f32"; "f32"; "f32"; "f32" ]
let abi_rag_fp8 = [ "pointer"; "pointer"; "pointer"; "pointer"; "pointer"; "i32"; "i32"; "i64"; "i64" ]
let abi_rar = [ "pointer"; "pointer"; "pointer"; "pointer"; "i32"; "i32"; "f32"; "f32" ]
let abi_async_p2p = [ "pointer"; "pointer"; "pointer"; "pointer"; "i32"; "i32"; "i32"; "i64"; "i64"; "i32" ]
let abi_async_bytes = [ "pointer"; "pointer"; "pointer"; "pointer"; "i32"; "i32"; "i64" ]

let run_timed_emit
    ?(target_arch = "sm_80")
    ?(target_profile = "a100@v0")
    ?(cooperative : bool option)
    ?(requires_coresidency : bool option)
    ?(dynamic_smem_bytes = 0)
    ?(num_channels = 1)
    ~entry_point
    ~argument_abi
    ~blocks
    ~threads
    ~max_ep_per_launch
    (compile_fn : unit -> K.mgpu_compile_label * K.string * string) =
  let coop = match cooperative with Some b -> b | None -> blocks > 1 in
  let req_cores = match requires_coresidency with Some b -> b | None -> blocks > 1 in
  let t0 = Unix.gettimeofday () in
  let label, mlir_coq, manifest_json = compile_fn () in
  let t1 = Unix.gettimeofday () in
  emit_compile_json_for_target
    ~target_arch
    ~target_profile
    ~entry_point
    ~argument_abi
    ~grid_dim:[ blocks; 1; 1 ]
    ~block_dim:[ threads; 1; 1 ]
    ~cooperative:coop
    ~requires_coresidency:req_cores
    ~dynamic_smem_bytes
    ~max_ep_per_launch
    ~num_channels
    ~elapsed_ms:((t1 -. t0) *. 1000.0)
    ~label
    ~mlir_coq
    ~manifest_json

let of_pair (label, mlir_coq) manifest_coq =
  (label, mlir_coq, native_string manifest_coq)

let of_ckir ((label, mlir_coq), manifest_coq) =
  (label, mlir_coq, native_string manifest_coq)

let check_nonneg (name : string) (v : int) : int =
  if v < 0 then begin
    Printf.eprintf "Error: negative integer for %s: %d\n" name v;
    exit 2
  end;
  v

(* Typed internal compile helpers shared directly by [run_compile] and [run_compile_ir] *)
let compile_tree_allreduce_f32 w n blocks threads =
  let rounds = if w <= 2 then 1 else if w <= 4 then 2 else 3 in
  run_timed_emit
    ~entry_point:"kcert_tree_allreduce_f32" ~argument_abi:abi_p4_i2
    ~blocks ~threads ~max_ep_per_launch:(rounds + 1)
    (fun () -> of_pair (K.tree_allreduce_f32_labelled_text w n blocks threads)
                       (K.tree_allreduce_f32_sync_manifest_json w blocks))

let compile_hopper_tma_twoshot_allreduce_f32 w n blocks threads =
  run_timed_emit
    ~target_arch:"sm_90a" ~target_profile:"h100@v0"
    ~entry_point:"kcert_hopper_tma_twoshot_allreduce_f32" ~argument_abi:abi_p4_i2
    ~blocks ~threads ~max_ep_per_launch:2
    (fun () -> of_pair (K.hopper_tma_twoshot_allreduce_f32_labelled_text w n blocks threads)
                       (K.hopper_tma_twoshot_allreduce_f32_sync_manifest_json w blocks))

let compile_ckir_4 ~entry_point ~argument_abi ~max_ep fn w sz blocks threads =
  run_timed_emit ~entry_point ~argument_abi ~blocks ~threads ~max_ep_per_launch:max_ep
    (fun () -> of_ckir (fn w sz blocks threads))

let compile_ckir_rooted ~entry_point fn w sz root blocks threads =
  run_timed_emit ~entry_point ~argument_abi:abi_p3_i2 ~blocks ~threads ~max_ep_per_launch:1
    (fun () -> of_ckir (fn w sz root blocks threads))

let compile_ckir_typed ~entry_point fn w n blocks threads dt rop fp16_max =
  run_timed_emit ~entry_point ~argument_abi:abi_p4_i2 ~blocks ~threads ~max_ep_per_launch:2
    (fun () -> of_ckir (fn w n blocks threads dt rop (z_of_int fp16_max)))

let compile_reduce_typed w n root blocks threads dt rop fp16_max =
  run_timed_emit ~entry_point:"kcert_reduce_typed" ~argument_abi:abi_p4_i2
    ~blocks ~threads ~max_ep_per_launch:2
    (fun () -> of_ckir (K.ckir_reduce_typed_labelled w n root blocks threads dt rop (z_of_int fp16_max)))

let compile_fused_region_allgather w nbytes blocks threads dt reg =
  let dts = ckir_dtype_tag_str dt in
  let entry_point, argument_abi =
    match reg with
    | K.CkRegRoPEPair -> ("kcert_fused_rope_allgather_" ^ dts, abi_rag_rope)
    | K.CkRegFusedAdamStep -> ("kcert_fused_adam_allgather_" ^ dts, abi_rag_adam)
    | K.CkRegBlockFp8Dequant -> ("kcert_fused_allgather_fp8_dequant_" ^ dts, abi_rag_fp8)
    | K.CkRegIdentity | K.CkRegAffineScaleBias | K.CkRegUnaryAct _ ->
      ("kcert_fused_allgather_" ^ native_string (K.ckir_region_op_tag reg) ^ "_" ^ dts, abi_rag_elem)
  in
  run_timed_emit ~entry_point ~argument_abi ~blocks ~threads ~max_ep_per_launch:2
    (fun () -> of_ckir (K.ckir_region_allgather_labelled w nbytes blocks threads dt reg))

let compile_fused_region_alltoall w nbytes blocks threads dt reg =
  let dts = ckir_dtype_tag_str dt in
  let entry_point, argument_abi =
    match reg with
    | K.CkRegBlockFp8Dequant -> ("kcert_fused_alltoall_fp8_dequant_" ^ dts, abi_rag_fp8)
    | _ ->
      ("kcert_fused_alltoall_" ^ native_string (K.ckir_region_op_tag reg) ^ "_" ^ dts, abi_rag_elem)
  in
  run_timed_emit ~entry_point ~argument_abi ~blocks ~threads ~max_ep_per_launch:2
    (fun () -> of_ckir (K.ckir_region_alltoall_labelled w nbytes blocks threads dt reg))

let compile_fused_region_allreduce w nelems blocks threads dt rop fp16_max pro epi =
  let entry_point =
    "kcert_fused_allreduce_"
    ^ native_string (K.ckir_region_op_tag pro) ^ "_"
    ^ native_string (K.ckir_region_op_tag epi) ^ "_"
    ^ ckir_dtype_tag_str dt ^ "_"
    ^ ckir_rop_tag_str rop
  in
  run_timed_emit ~entry_point ~argument_abi:abi_rar ~blocks ~threads ~max_ep_per_launch:2
    (fun () ->
       of_ckir (K.ckir_region_allreduce_labelled w nelems blocks threads dt rop (z_of_int fp16_max) pro epi))

let compile_async_p2p_exchange_bytes w max_bytes blocks threads =
  run_timed_emit
    ~entry_point:"kcert_async_p2p_exchange_bytes" ~argument_abi:abi_async_p2p
    ~blocks ~threads ~cooperative:false ~requires_coresidency:false
    ~max_ep_per_launch:2 ~num_channels:(2 * blocks)
    (fun () -> of_ckir (K.ckir_async_p2p_exchange_bytes_labelled w max_bytes blocks threads))

let compile_async_allgather_bytes w nbytes blocks threads =
  run_timed_emit
    ~entry_point:"kcert_async_allgather_bytes" ~argument_abi:abi_async_bytes
    ~blocks ~threads ~cooperative:false ~requires_coresidency:false
    ~max_ep_per_launch:2 ~num_channels:(2 * blocks)
    (fun () -> of_ckir (K.ckir_async_allgather_bytes_labelled w nbytes blocks threads))

let compile_async_alltoall_bytes w nbytes blocks threads =
  run_timed_emit
    ~entry_point:"kcert_async_alltoall_bytes" ~argument_abi:abi_async_bytes
    ~blocks ~threads ~cooperative:false ~requires_coresidency:false
    ~max_ep_per_launch:2 ~num_channels:(2 * blocks)
    (fun () -> of_ckir (K.ckir_async_alltoall_bytes_labelled w nbytes blocks threads))

let mk_mm_spec w n blocks threads dt fp16_max mc pre post : K.mm_collective_spec =
  { K.mm_world_size = w;
    K.mm_nelems = n;
    K.mm_blocks = blocks;
    K.mm_threads = threads;
    K.mm_dtype = dt;
    K.mm_fp16_max_abs = z_of_int fp16_max;
    K.mm_multicast_supported = mc;
    K.mm_has_pre_sys_barrier = pre;
    K.mm_has_post_sys_barrier = post }

let gemm_rs_ch m n bm bn = if bm > 0 && bn > 0 then 2 * (m / bm) * (n / bn) else 1

let ag_gemm_ch w m n bm bn =
  let tiles_per_rank = if bm > 0 && w > 0 then (m / w) / bm else 0 in
  let tiles_n = if bn > 0 then n / bn else 0 in
  let chunk_tiles = tiles_per_rank * tiles_n in
  max 2 (tiles_per_rank + max 0 (w - 1) * chunk_tiles)

let compile_tp_gemm_rs_tc16 ~entry_point labelled_fn manifest_fn w m n k bm bn blocks =
  run_timed_emit ~entry_point ~argument_abi:abi_p5_i2
    ~blocks ~threads:128 ~cooperative:false ~requires_coresidency:false
    ~dynamic_smem_bytes:K.tc16_smem_bytes ~max_ep_per_launch:2
    ~num_channels:(gemm_rs_ch m n 64 64)
    (fun () ->
       if bm <> 64 || bn <> 64 then (K.MgpuRejected, coq_string "", "[]")
       else of_pair (labelled_fn w m n k blocks) (manifest_fn w))

let compile_tp_allgather_gemm_bf16_tc w m n k bm bn bk blocks =
  run_timed_emit
    ~entry_point:"kcert_tp_allgather_gemm_bf16_tc" ~argument_abi:abi_p5_i2
    ~blocks ~threads:128 ~cooperative:false ~requires_coresidency:false
    ~dynamic_smem_bytes:K.tc16_smem_bytes ~max_ep_per_launch:2
    ~num_channels:(ag_gemm_ch w m n 64 64)
    (fun () ->
       if bm <> 64 || bn <> 64 || bk <> 32 then (K.MgpuRejected, coq_string "", "[]")
       else of_pair (K.tp_allgather_gemm_bf16_tc_labelled_text w m n k blocks)
                    (K.tp_allgather_gemm_bf16_tc_sync_manifest_json w))

let compile_multimem_allreduce w n blocks threads dt rop fp16_max =
  let entry_point = "kcert_multimem_allreduce_" ^ ckir_dtype_tag_str dt in
  run_timed_emit
    ~target_arch:"sm_90a" ~target_profile:"h100@v0"
    ~entry_point ~argument_abi:abi_p5_i2
    ~blocks ~threads ~max_ep_per_launch:2
    (fun () ->
       let spec = mk_mm_spec w n blocks threads dt fp16_max true true true in
       if rop = K.CkSum && K.ckir_multimem_p_m3_ok spec then
         of_ckir (K.ckir_multimem_allreduce_labelled w n blocks threads dt (z_of_int fp16_max))
       else
         (K.MgpuRejected, coq_string "", "[]"))

let compile_graph_allgather_bytes w sz blocks threads =
  run_timed_emit
    ~entry_point:"kcert_graph_allgather_bytes" ~argument_abi:abi_graph_ag
    ~blocks ~threads ~cooperative:false ~requires_coresidency:false
    ~max_ep_per_launch:2 ~num_channels:(2 * blocks)
    (fun () ->
       if K.graph_epoch_plan_ok w blocks 2 1000 4000000000 true then
         of_ckir (K.ckir_graph_allgather_bytes_labelled w sz blocks threads)
       else
         (K.MgpuRejected, coq_string "", "[]"))

let compile_graph_p2p_exchange_bytes w sz blocks threads =
  run_timed_emit
    ~entry_point:"kcert_graph_p2p_exchange_bytes" ~argument_abi:abi_graph_p2p
    ~blocks ~threads ~cooperative:false ~requires_coresidency:false
    ~max_ep_per_launch:2 ~num_channels:(2 * blocks)
    (fun () ->
       if K.graph_epoch_plan_ok w blocks 2 1000 4000000000 true then
         of_ckir (K.ckir_graph_p2p_exchange_bytes_labelled w sz blocks threads)
       else
         (K.MgpuRejected, coq_string "", "[]"))

let compile_graph_allreduce_typed w n blocks threads dt rop fp16_max =
  let entry_point = "kcert_graph_allreduce_" ^ ckir_dtype_tag_str dt ^ "_" ^ ckir_rop_tag_str rop in
  run_timed_emit
    ~entry_point ~argument_abi:abi_graph_ar
    ~blocks ~threads ~cooperative:false ~requires_coresidency:false
    ~max_ep_per_launch:2 ~num_channels:(2 * blocks)
    (fun () ->
       if K.graph_epoch_plan_ok w blocks 2 1000 4000000000 true then
         of_ckir (K.ckir_graph_allreduce_typed_labelled w n blocks threads dt rop (z_of_int fp16_max))
       else
         (K.MgpuRejected, coq_string "", "[]"))

let compile_usage_exit () =
  Printf.eprintf "%s" usage_text;
  exit 2

let parse_4 n1 n2 n3 n4 = function
  | [ a1; a2; a3; a4 ] ->
    (parse_nonneg n1 a1, parse_nonneg n2 a2, parse_nonneg n3 a3, parse_nonneg n4 a4)
  | _ -> compile_usage_exit ()

let parse_5 n1 n2 n3 n4 n5 = function
  | [ a1; a2; a3; a4; a5 ] ->
    (parse_nonneg n1 a1, parse_nonneg n2 a2, parse_nonneg n3 a3, parse_nonneg n4 a4, parse_nonneg n5 a5)
  | _ -> compile_usage_exit ()

let parse_typed7 = function
  | [ w_s; n_s; b_s; t_s; dt_s; op_s; f_s ] ->
    (parse_nonneg "W" w_s, parse_nonneg "N" n_s, parse_nonneg "blocks" b_s,
     parse_nonneg "threads" t_s, parse_ckir_dtype dt_s, parse_ckir_reduce_op op_s,
     parse_int "fp16_max_abs" f_s)
  | _ -> compile_usage_exit ()

let parse_gemm8 = function
  | [ w_s; m_s; n_s; k_s; bm_s; bn_s; bk_s; b_s ] ->
    (parse_nonneg "W" w_s, parse_nonneg "M" m_s, parse_nonneg "N" n_s, parse_nonneg "K" k_s,
     parse_nonneg "BM" bm_s, parse_nonneg "BN" bn_s, parse_nonneg "BK" bk_s, parse_nonneg "blocks" b_s)
  | _ -> compile_usage_exit ()

(* Declarative descriptor table for all [multigpu_core compile <subcmd> ...] subcommands *)
let compile_dispatch : (string * (string list -> unit)) list =
  [ ( "twoshot_allreduce", fun xs ->
      let w, n, b, t = parse_4 "W" "N" "blocks" "threads" xs in
      run_timed_emit ~entry_point:"kcert_twoshot_allreduce_f32" ~argument_abi:abi_p4_i2
        ~blocks:b ~threads:t ~max_ep_per_launch:2
        (fun () -> of_pair (K.twoshot_allreduce_labelled_text w n b t)
                           (K.twoshot_allreduce_sync_manifest_json w b)) );
    ( "tp_gemm_reducescatter", fun xs ->
      let w, m, n, k, bm, bn, bk, b = parse_gemm8 xs in
      run_timed_emit ~entry_point:"kcert_tp_gemm_reducescatter_f32" ~argument_abi:abi_p5_i2
        ~blocks:b ~threads:128 ~cooperative:false ~max_ep_per_launch:2 ~num_channels:(gemm_rs_ch m n bm bn)
        (fun () -> of_pair (K.tp_gemm_reducescatter_labelled_text w m n k bm bn bk b)
                           (K.tp_gemm_reducescatter_sync_manifest_json w)) );
    ( "tp_gemm_reducescatter_tf32", fun xs ->
      let w, m, n, k, bm, bn, bk, b = parse_gemm8 xs in
      let threads = if bm = 128 then 256 else 128 in
      run_timed_emit ~entry_point:"kcert_tp_gemm_reducescatter_tf32" ~argument_abi:abi_p5_i2
        ~blocks:b ~threads ~cooperative:false ~max_ep_per_launch:2 ~num_channels:(gemm_rs_ch m n bm bn)
        (fun () -> of_pair (K.tp_gemm_reducescatter_tf32_labelled_text w m n k bm bn bk b)
                           (K.tp_gemm_reducescatter_tf32_sync_manifest_json w)) );
    ( "tp_gemm_rs_tf32_bk32", fun xs ->
      match xs with
      | [ w_s; m_s; n_s; k_s; bm_s; bn_s; b_s ] ->
        let w, m, n, k = parse_nonneg "W" w_s, parse_nonneg "M" m_s, parse_nonneg "N" n_s, parse_nonneg "K" k_s in
        let bm, bn, b = parse_nonneg "BM" bm_s, parse_nonneg "BN" bn_s, parse_nonneg "blocks" b_s in
        run_timed_emit ~entry_point:"kcert_tp_gemm_reducescatter_tf32_bk32" ~argument_abi:abi_p5_i2
          ~blocks:b ~threads:(K.bk32_threads bm bn) ~cooperative:false
          ~dynamic_smem_bytes:(K.bk32_smem_bytes bm bn) ~max_ep_per_launch:2 ~num_channels:(gemm_rs_ch m n bm bn)
          (fun () -> of_pair (K.tp_gemm_rs_tf32_bk32_labelled_text w m n k bm bn b)
                             (K.tp_gemm_rs_tf32_bk32_sync_manifest_json w))
      | _ -> compile_usage_exit () );
    ( "tp_gemm_rs_bf16_tc", fun xs ->
      match xs with
      | [ w_s; m_s; n_s; k_s; b_s ] ->
        compile_tp_gemm_rs_tc16 ~entry_point:"kcert_tp_gemm_reducescatter_bf16_tc"
          K.tp_gemm_rs_bf16_tc_labelled_text K.tp_gemm_rs_bf16_tc_sync_manifest_json
          (parse_nonneg "W" w_s) (parse_nonneg "M" m_s) (parse_nonneg "N" n_s) (parse_nonneg "K" k_s)
          64 64 (parse_nonneg "blocks" b_s)
      | [ w_s; m_s; n_s; k_s; bm_s; bn_s; b_s ] ->
        compile_tp_gemm_rs_tc16 ~entry_point:"kcert_tp_gemm_reducescatter_bf16_tc"
          K.tp_gemm_rs_bf16_tc_labelled_text K.tp_gemm_rs_bf16_tc_sync_manifest_json
          (parse_nonneg "W" w_s) (parse_nonneg "M" m_s) (parse_nonneg "N" n_s) (parse_nonneg "K" k_s)
          (parse_nonneg "BM" bm_s) (parse_nonneg "BN" bn_s) (parse_nonneg "blocks" b_s)
      | _ -> compile_usage_exit () );
    ( "tp_gemm_rs_f16_tc", fun xs ->
      match xs with
      | [ w_s; m_s; n_s; k_s; b_s ] ->
        compile_tp_gemm_rs_tc16 ~entry_point:"kcert_tp_gemm_reducescatter_f16_tc"
          K.tp_gemm_rs_f16_tc_labelled_text K.tp_gemm_rs_f16_tc_sync_manifest_json
          (parse_nonneg "W" w_s) (parse_nonneg "M" m_s) (parse_nonneg "N" n_s) (parse_nonneg "K" k_s)
          64 64 (parse_nonneg "blocks" b_s)
      | [ w_s; m_s; n_s; k_s; bm_s; bn_s; b_s ] ->
        compile_tp_gemm_rs_tc16 ~entry_point:"kcert_tp_gemm_reducescatter_f16_tc"
          K.tp_gemm_rs_f16_tc_labelled_text K.tp_gemm_rs_f16_tc_sync_manifest_json
          (parse_nonneg "W" w_s) (parse_nonneg "M" m_s) (parse_nonneg "N" n_s) (parse_nonneg "K" k_s)
          (parse_nonneg "BM" bm_s) (parse_nonneg "BN" bn_s) (parse_nonneg "blocks" b_s)
      | _ -> compile_usage_exit () );
    ( "tp_allgather_gemm_tf32", fun xs ->
      let w, m, n, k, bm, bn, bk, b = parse_gemm8 xs in
      run_timed_emit ~entry_point:"kcert_tp_allgather_gemm_tf32" ~argument_abi:abi_p5_i2
        ~blocks:b ~threads:(K.bk32_threads bm bn) ~cooperative:false
        ~dynamic_smem_bytes:(K.bk32_smem_bytes bm bn) ~max_ep_per_launch:2
        ~num_channels:(ag_gemm_ch w m n bm bn)
        (fun () -> of_pair (K.tp_allgather_gemm_tf32_labelled_text w m n k bm bn bk b)
                           (K.tp_allgather_gemm_tf32_sync_manifest_json w)) );
    ( "tp_allgather_gemm_bf16_tc", fun xs ->
      match xs with
      | [ w_s; m_s; n_s; k_s; b_s ] ->
        compile_tp_allgather_gemm_bf16_tc
          (parse_nonneg "W" w_s) (parse_nonneg "M" m_s) (parse_nonneg "N" n_s) (parse_nonneg "K" k_s)
          64 64 32 (parse_nonneg "blocks" b_s)
      | [ w_s; m_s; n_s; k_s; bm_s; bn_s; bk_s; b_s ] ->
        compile_tp_allgather_gemm_bf16_tc
          (parse_nonneg "W" w_s) (parse_nonneg "M" m_s) (parse_nonneg "N" n_s) (parse_nonneg "K" k_s)
          (parse_nonneg "BM" bm_s) (parse_nonneg "BN" bn_s) (parse_nonneg "BK" bk_s) (parse_nonneg "blocks" b_s)
      | _ -> compile_usage_exit () );
    ( "tp_gemm_allreduce_rmsnorm_tf32", fun xs ->
      let w, m, n, k, b = parse_5 "W" "M" "N" "K" "blocks" xs in
      let bm, bn = K.rmsnorm_bm w m n, K.rmsnorm_bn w m n in
      run_timed_emit ~entry_point:"kcert_tp_gemm_allreduce_rmsnorm_tf32" ~argument_abi:abi_rmsnorm
        ~blocks:b ~threads:(K.bk32_threads bm bn)
        ~dynamic_smem_bytes:(K.rmsnorm_smem_bytes w m n) ~max_ep_per_launch:2
        (fun () -> of_pair (K.tp_gemm_allreduce_rmsnorm_tf32_labelled_text w m n k b)
                           (K.tp_gemm_allreduce_rmsnorm_tf32_sync_manifest_json w b)) );
    ( "ring_allgather", fun xs ->
      let w, n, b, t = parse_4 "W" "N" "blocks" "threads" xs in
      run_timed_emit ~entry_point:"kcert_ring_allgather_f32" ~argument_abi:abi_p3_i2
        ~blocks:b ~threads:t ~max_ep_per_launch:(if w = 2 then 1 else w)
        (fun () -> of_pair (K.ring_allgather_labelled_text w n b t)
                           (K.ring_allgather_sync_manifest_json w b)) );
    ( "hopper_tma_twoshot_allreduce_f32", fun xs ->
      let w, n, b, t = parse_4 "W" "N" "blocks" "threads" xs in
      compile_hopper_tma_twoshot_allreduce_f32 w n b t );
    ( "hopper_wgmma_gemm_reducescatter_bf16", fun xs ->
      let w, m, n, k, b = parse_5 "W" "M" "N" "K" "blocks" xs in
      run_timed_emit ~target_arch:"sm_90a" ~target_profile:"h100@v0"
        ~entry_point:"kcert_hopper_wgmma_gemm_reducescatter_bf16" ~argument_abi:abi_p5_i2
        ~blocks:b ~threads:128 ~cooperative:false ~dynamic_smem_bytes:8192
        ~max_ep_per_launch:2 ~num_channels:(2 * (m / 64) * (n / 64))
        (fun () -> of_pair (K.hopper_wgmma_gemm_reducescatter_bf16_labelled_text w m n k b)
                           (K.hopper_wgmma_gemm_reducescatter_bf16_sync_manifest_json w)) );
    ( "twoshot_allreduce_bf16", fun xs ->
      let w, n, b, t = parse_4 "W" "N" "blocks" "threads" xs in
      run_timed_emit ~entry_point:"kcert_twoshot_allreduce_bf16" ~argument_abi:abi_p4_i2
        ~blocks:b ~threads:t ~max_ep_per_launch:2
        (fun () -> of_pair (K.twoshot_allreduce_bf16_labelled_text w n b t)
                           (K.twoshot_allreduce_bf16_sync_manifest_json w b)) );
    ( "twoshot_allreduce_f16", fun xs ->
      match xs with
      | [ w_s; n_s; b_s; t_s; m_s ] ->
        let w, n, b, t = parse_nonneg "W" w_s, parse_nonneg "N" n_s, parse_nonneg "blocks" b_s, parse_nonneg "threads" t_s in
        let max_abs = parse_int "max_abs_sum" m_s in
        run_timed_emit ~entry_point:"kcert_twoshot_allreduce_f16" ~argument_abi:abi_p4_i2
          ~blocks:b ~threads:t ~max_ep_per_launch:2
          (fun () -> of_pair (K.twoshot_allreduce_f16_labelled_text w n b t (z_of_int max_abs))
                             (K.twoshot_allreduce_f16_sync_manifest_json w b))
      | _ -> compile_usage_exit () );
    ( "tree_allreduce_f32", fun xs ->
      let w, n, b, t = parse_4 "W" "N" "blocks" "threads" xs in
      compile_tree_allreduce_f32 w n b t );
    ( "moe_alltoall_f32", fun xs ->
      let w, mt, hd, b, t = parse_5 "W" "max_tokens" "hidden_dim" "blocks" "threads" xs in
      run_timed_emit ~entry_point:"kcert_moe_alltoall_f32" ~argument_abi:abi_p6_i2
        ~blocks:b ~threads:t ~max_ep_per_launch:1
        (fun () -> of_pair (K.moe_alltoall_f32_labelled_text w mt hd b t)
                           (K.moe_alltoall_f32_sync_manifest_json w b)) );
    (* Phase 7 Generic CollectiveIrPrinter subcommands *)
    ( "allgather_bytes", fun xs ->
      let w, sz, b, t = parse_4 "W" "total_bytes" "blocks" "threads" xs in
      compile_ckir_4 ~entry_point:"kcert_allgather_bytes" ~argument_abi:abi_p3_i2 ~max_ep:1
        K.ckir_allgather_bytes_labelled w sz b t );
    ( "alltoall_bytes", fun xs ->
      let w, sz, b, t = parse_4 "W" "max_bytes" "blocks" "threads" xs in
      compile_ckir_4 ~entry_point:"kcert_alltoall_bytes" ~argument_abi:abi_p6_i2 ~max_ep:1
        K.ckir_alltoall_bytes_labelled w sz b t );
    ( "alltoall_varlen_bytes", fun xs ->
      let w, sz, b, t = parse_4 "W" "max_bytes" "blocks" "threads" xs in
      compile_ckir_4 ~entry_point:"kcert_alltoall_varlen_bytes" ~argument_abi:abi_p5_i2 ~max_ep:2
        K.ckir_alltoall_varlen_bytes_labelled w sz b t );
    ( "broadcast_bytes", fun xs ->
      let w, sz, r, b, t = parse_5 "W" "total_bytes" "root" "blocks" "threads" xs in
      compile_ckir_rooted ~entry_point:"kcert_broadcast_bytes" K.ckir_broadcast_bytes_labelled w sz r b t );
    ( "scatter_bytes", fun xs ->
      let w, sz, r, b, t = parse_5 "W" "shard_bytes" "root" "blocks" "threads" xs in
      compile_ckir_rooted ~entry_point:"kcert_scatter_bytes" K.ckir_scatter_bytes_labelled w sz r b t );
    ( "gather_bytes", fun xs ->
      let w, sz, r, b, t = parse_5 "W" "shard_bytes" "root" "blocks" "threads" xs in
      compile_ckir_rooted ~entry_point:"kcert_gather_bytes" K.ckir_gather_bytes_labelled w sz r b t );
    ( "p2p_exchange_bytes", fun xs ->
      let w, sz, b, t = parse_4 "W" "max_bytes" "blocks" "threads" xs in
      compile_ckir_4 ~entry_point:"kcert_p2p_exchange_bytes" ~argument_abi:abi_p3_i5 ~max_ep:1
        K.ckir_p2p_exchange_bytes_labelled w sz b t );
    ( "allreduce_typed", fun xs ->
      let w, n, b, t, dt, rop, fp16 = parse_typed7 xs in
      compile_ckir_typed ~entry_point:"kcert_allreduce_typed" K.ckir_allreduce_typed_labelled w n b t dt rop fp16 );
    ( "reducescatter_typed", fun xs ->
      let w, n, b, t, dt, rop, fp16 = parse_typed7 xs in
      compile_ckir_typed ~entry_point:"kcert_reducescatter_typed" K.ckir_reducescatter_typed_labelled w n b t dt rop fp16 );
    ( "reduce_typed", fun xs ->
      match xs with
      | [ w_s; n_s; r_s; b_s; t_s; dt_s; op_s; f_s ] ->
        compile_reduce_typed
          (parse_nonneg "W" w_s) (parse_nonneg "N" n_s) (parse_nonneg "root" r_s)
          (parse_nonneg "blocks" b_s) (parse_nonneg "threads" t_s)
          (parse_ckir_dtype dt_s) (parse_ckir_reduce_op op_s) (parse_int "fp16_max_abs" f_s)
      | _ -> compile_usage_exit () );
    (* Phase 8 Mode 1 Region-Fused & Mode 2 Non-Cooperative Async subcommands *)
    ( "fused_region_allgather", fun xs ->
      match xs with
      | [ w_s; nb_s; b_s; t_s; dt_s; reg_s ] ->
        compile_fused_region_allgather
          (parse_nonneg "W" w_s) (parse_nonneg "nbytes" nb_s)
          (parse_nonneg "blocks" b_s) (parse_nonneg "threads" t_s)
          (parse_ckir_dtype dt_s) (parse_ckir_region_op reg_s)
      | _ -> compile_usage_exit () );
    ( "fused_region_alltoall", fun xs ->
      match xs with
      | [ w_s; nb_s; b_s; t_s; dt_s; reg_s ] ->
        compile_fused_region_alltoall
          (parse_nonneg "W" w_s) (parse_nonneg "nbytes" nb_s)
          (parse_nonneg "blocks" b_s) (parse_nonneg "threads" t_s)
          (parse_ckir_dtype dt_s) (parse_ckir_region_op reg_s)
      | _ -> compile_usage_exit () );
    ( "fused_region_allreduce", fun xs ->
      match xs with
      | [ w_s; n_s; b_s; t_s; dt_s; op_s; f_s; pro_s; epi_s ] ->
        compile_fused_region_allreduce
          (parse_nonneg "W" w_s) (parse_nonneg "nelems" n_s)
          (parse_nonneg "blocks" b_s) (parse_nonneg "threads" t_s)
          (parse_ckir_dtype dt_s) (parse_ckir_reduce_op op_s) (parse_int "fp16_max_abs" f_s)
          (parse_ckir_region_op pro_s) (parse_ckir_region_op epi_s)
      | _ -> compile_usage_exit () );
    ( "async_p2p_exchange_bytes", fun xs ->
      let w, sz, b, t = parse_4 "W" "max_bytes" "blocks" "threads" xs in
      compile_async_p2p_exchange_bytes w sz b t );
    ( "async_allgather_bytes", fun xs ->
      let w, sz, b, t = parse_4 "W" "nbytes" "blocks" "threads" xs in
      compile_async_allgather_bytes w sz b t );
    ( "async_alltoall_bytes", fun xs ->
      let w, sz, b, t = parse_4 "W" "nbytes" "blocks" "threads" xs in
      compile_async_alltoall_bytes w sz b t );
    (* Phase 9 Hopper NVSwitch Multimem & CUDA-Graph Device-Epoch subcommands *)
    ( "multimem_allreduce", fun xs ->
      match xs with
      | [ w_s; n_s; b_s; t_s; dt_s ] ->
        let dt = parse_ckir_dtype dt_s in
        let fp16 = if dt = K.CkF16 then 8000 else 0 in
        compile_multimem_allreduce
          (parse_nonneg "W" w_s) (parse_nonneg "N" n_s)
          (parse_nonneg "blocks" b_s) (parse_nonneg "threads" t_s)
          dt K.CkSum fp16
      | [ w_s; n_s; b_s; t_s; dt_s; op_s ] ->
        let dt = parse_ckir_dtype dt_s in
        let fp16 = if dt = K.CkF16 then 8000 else 0 in
        compile_multimem_allreduce
          (parse_nonneg "W" w_s) (parse_nonneg "N" n_s)
          (parse_nonneg "blocks" b_s) (parse_nonneg "threads" t_s)
          dt (parse_ckir_reduce_op op_s) fp16
      | [ w_s; n_s; b_s; t_s; dt_s; op_s; f_s ] ->
        compile_multimem_allreduce
          (parse_nonneg "W" w_s) (parse_nonneg "N" n_s)
          (parse_nonneg "blocks" b_s) (parse_nonneg "threads" t_s)
          (parse_ckir_dtype dt_s) (parse_ckir_reduce_op op_s) (parse_int "fp16_max_abs" f_s)
      | _ -> compile_usage_exit () );
    ( "graph_allgather_bytes", fun xs ->
      let w, sz, b, t = parse_4 "W" "total_bytes" "blocks" "threads" xs in
      compile_graph_allgather_bytes w sz b t );
    ( "graph_p2p_exchange_bytes", fun xs ->
      let w, sz, b, t = parse_4 "W" "max_bytes" "blocks" "threads" xs in
      compile_graph_p2p_exchange_bytes w sz b t );
    ( "graph_allreduce_typed", fun xs ->
      let w, n, b, t, dt, rop, fp16 = parse_typed7 xs in
      compile_graph_allreduce_typed w n b t dt rop fp16 ) ]

let run_compile (args : string list) =
  match args with
  | subcmd :: rest ->
    (match List.assoc_opt subcmd compile_dispatch with
     | Some handler -> handler rest
     | None -> compile_usage_exit ())
  | [] -> compile_usage_exit ()

(* Minimal zero-dependency JSON parser for compile-ir and compile-pipeline *)
type jval =
  | JNull
  | JBool of bool
  | JInt of int
  | JFloat of float
  | JStr of string
  | JArr of jval list
  | JObj of (string * jval) list

let parse_json (s : string) : jval =
  let len = String.length s in
  let pos = ref 0 in
  let skip_ws () =
    while !pos < len &&
      (let c = s.[!pos] in c = ' ' || c = '\t' || c = '\n' || c = '\r') do
      incr pos
    done
  in
  let expect c =
    skip_ws ();
    if !pos >= len || s.[!pos] <> c then
      failwith (Printf.sprintf "JSON parse error: expected '%c' at %d" c !pos);
    incr pos
  in
  let parse_string () =
    expect '"';
    let b = Buffer.create 32 in
    while !pos < len && s.[!pos] <> '"' do
      let c = s.[!pos] in
      if c = '\\' then begin
        incr pos;
        if !pos >= len then failwith "Unterminated escape";
        (match s.[!pos] with
         | '"' -> Buffer.add_char b '"'
         | '\\' -> Buffer.add_char b '\\'
         | '/' -> Buffer.add_char b '/'
         | 'b' -> Buffer.add_char b '\b'
         | 'f' -> Buffer.add_char b '\012'
         | 'n' -> Buffer.add_char b '\n'
         | 'r' -> Buffer.add_char b '\r'
         | 't' -> Buffer.add_char b '\t'
         | 'u' ->
           if !pos + 4 >= len then failwith "Short \\u escape";
           let hex = String.sub s (!pos + 1) 4 in
           let code = int_of_string ("0x" ^ hex) in
           if code < 128 then Buffer.add_char b (Char.chr code);
           pos := !pos + 4
         | other -> Buffer.add_char b other);
        incr pos
      end else begin
        Buffer.add_char b c;
        incr pos
      end
    done;
    expect '"';
    Buffer.contents b
  in
  let rec parse_val () =
    skip_ws ();
    if !pos >= len then failwith "Unexpected EOF in JSON";
    match s.[!pos] with
    | '"' -> JStr (parse_string ())
    | '[' ->
      incr pos;
      skip_ws ();
      if !pos < len && s.[!pos] = ']' then (incr pos; JArr [])
      else begin
        let acc = ref [] in
        let done_arr = ref false in
        while not !done_arr do
          acc := parse_val () :: !acc;
          skip_ws ();
          if !pos < len && s.[!pos] = ',' then incr pos
          else (expect ']'; done_arr := true)
        done;
        JArr (List.rev !acc)
      end
    | '{' ->
      incr pos;
      skip_ws ();
      if !pos < len && s.[!pos] = '}' then (incr pos; JObj [])
      else begin
        let acc = ref [] in
        let done_obj = ref false in
        while not !done_obj do
          skip_ws ();
          let k = parse_string () in
          expect ':';
          let v = parse_val () in
          acc := (k, v) :: !acc;
          skip_ws ();
          if !pos < len && s.[!pos] = ',' then incr pos
          else (expect '}'; done_obj := true)
        done;
        JObj (List.rev !acc)
      end
    | 't' ->
      if !pos + 4 <= len && String.sub s !pos 4 = "true" then (pos := !pos + 4; JBool true)
      else failwith "Invalid literal"
    | 'f' ->
      if !pos + 5 <= len && String.sub s !pos 5 = "false" then (pos := !pos + 5; JBool false)
      else failwith "Invalid literal"
    | 'n' ->
      if !pos + 4 <= len && String.sub s !pos 4 = "null" then (pos := !pos + 4; JNull)
      else failwith "Invalid literal"
    | c when c = '-' || (c >= '0' && c <= '9') ->
      let start = !pos in
      if s.[!pos] = '-' then incr pos;
      let is_flt = ref false in
      while !pos < len &&
        (let ch = s.[!pos] in
         (ch >= '0' && ch <= '9') || ch = '.' || ch = 'e' || ch = 'E' || ch = '+' || ch = '-') do
        if s.[!pos] = '.' || s.[!pos] = 'e' || s.[!pos] = 'E' then is_flt := true;
        incr pos
      done;
      let tok = String.sub s start (!pos - start) in
      if !is_flt then JFloat (float_of_string tok)
      else (try JInt (int_of_string tok) with Failure _ -> JFloat (float_of_string tok))
    | c -> failwith (Printf.sprintf "Unexpected char '%c' at %d" c !pos)
  in
  parse_val ()

let rec render_json = function
  | JNull -> "null"
  | JBool b -> if b then "true" else "false"
  | JInt i -> string_of_int i
  | JFloat f -> Printf.sprintf "%.12g" f
  | JStr s -> json_escape s
  | JArr xs -> "[" ^ String.concat ", " (List.map render_json xs) ^ "]"
  | JObj kvs ->
    "{"
    ^ String.concat ", "
        (List.map (fun (k, v) -> json_escape k ^ ": " ^ render_json v) kvs)
    ^ "}"

let read_all_stdin () : string =
  let b = Buffer.create 4096 in
  (try
     while true do
       Buffer.add_string b (input_line stdin);
       Buffer.add_char b '\n'
     done
   with End_of_file -> ());
  Buffer.contents b

let jget key = function
  | JObj kvs -> (try Some (List.assoc key kvs) with Not_found -> None)
  | _ -> None

let jstr_opt key j = match jget key j with Some (JStr s) -> Some s | _ -> None
let jstr_def key def j = match jstr_opt key j with Some s -> s | None -> def
let jint_def key def j = match jget key j with Some (JInt i) -> i | _ -> def
let jbool_def key def j = match jget key j with Some (JBool b) -> b | _ -> def
let jarr_def key j = match jget key j with Some (JArr xs) -> xs | _ -> []

(* compile-ir: dispatches JSON CollectiveKernelIR spec directly to typed compile helpers *)
let run_compile_ir () =
  let j = parse_json (read_all_stdin ()) in
  let kind_raw = jstr_def "kind" "" j in
  let kind = String.lowercase_ascii (if kind_raw <> "" then kind_raw else jstr_def "op" "" j) in
  let w = check_nonneg "W" (jint_def "world_size" 2 j) in
  let blocks = check_nonneg "blocks" (jint_def "blocks" 1 j) in
  let threads = check_nonneg "threads" (jint_def "threads" 128 j) in
  let root = check_nonneg "root" (jint_def "root" 0 j) in
  let dt = parse_ckir_dtype (jstr_def "dtype" "f32" j) in
  let rop = parse_ckir_reduce_op (jstr_def "reduce_op" "sum" j) in
  let fp16_max = jint_def "fp16_max_abs" 32768 j in
  let jnn k = check_nonneg k (jint_def k 0 j) in
  let rec jnn_any = function
    | [] -> 0
    | [ k ] -> jnn k
    | k :: rest ->
      (match jget k j with
       | Some (JInt v) -> check_nonneg k v
       | _ -> jnn_any rest)
  in
  match kind with
  | "allgather_bytes" ->
    compile_ckir_4 ~entry_point:"kcert_allgather_bytes" ~argument_abi:abi_p3_i2 ~max_ep:1
      K.ckir_allgather_bytes_labelled w (jnn "total_bytes") blocks threads
  | "alltoall_bytes" ->
    compile_ckir_4 ~entry_point:"kcert_alltoall_bytes" ~argument_abi:abi_p6_i2 ~max_ep:1
      K.ckir_alltoall_bytes_labelled w (jnn "max_bytes") blocks threads
  | "alltoall_varlen_bytes" ->
    compile_ckir_4 ~entry_point:"kcert_alltoall_varlen_bytes" ~argument_abi:abi_p5_i2 ~max_ep:2
      K.ckir_alltoall_varlen_bytes_labelled w (jnn "max_bytes") blocks threads
  | "broadcast_bytes" ->
    compile_ckir_rooted ~entry_point:"kcert_broadcast_bytes"
      K.ckir_broadcast_bytes_labelled w (jnn "total_bytes") root blocks threads
  | "scatter_bytes" ->
    compile_ckir_rooted ~entry_point:"kcert_scatter_bytes"
      K.ckir_scatter_bytes_labelled w (jnn "shard_bytes") root blocks threads
  | "gather_bytes" ->
    compile_ckir_rooted ~entry_point:"kcert_gather_bytes"
      K.ckir_gather_bytes_labelled w (jnn "shard_bytes") root blocks threads
  | "p2p_exchange_bytes" ->
    compile_ckir_4 ~entry_point:"kcert_p2p_exchange_bytes" ~argument_abi:abi_p3_i5 ~max_ep:1
      K.ckir_p2p_exchange_bytes_labelled w (jnn "max_bytes") blocks threads
  | "allreduce_typed" | "allreduce" ->
    compile_ckir_typed ~entry_point:"kcert_allreduce_typed"
      K.ckir_allreduce_typed_labelled w (jnn "N") blocks threads dt rop fp16_max
  | "reducescatter_typed" | "reducescatter" ->
    compile_ckir_typed ~entry_point:"kcert_reducescatter_typed"
      K.ckir_reducescatter_typed_labelled w (jnn "N") blocks threads dt rop fp16_max
  | "reduce_typed" | "reduce" ->
    compile_reduce_typed w (jnn "N") root blocks threads dt rop fp16_max
  | "tree_allreduce_f32" ->
    compile_tree_allreduce_f32 w (jnn "N") blocks threads
  | "hopper_tma_twoshot_allreduce_f32" ->
    compile_hopper_tma_twoshot_allreduce_f32 w (jnn "N") blocks threads
  | "fused_region_allgather" ->
    let reg = parse_ckir_region_op (jstr_def "region_op" "id" j) in
    compile_fused_region_allgather w (jnn_any [ "nbytes"; "total_bytes"; "N" ]) blocks threads dt reg
  | "fused_region_alltoall" ->
    let reg = parse_ckir_region_op (jstr_def "region_op" "id" j) in
    compile_fused_region_alltoall w (jnn_any [ "nbytes"; "max_bytes"; "N" ]) blocks threads dt reg
  | "fused_region_allreduce" ->
    let pro = parse_ckir_region_op (jstr_def "pro_region_op" "id" j) in
    let epi = parse_ckir_region_op (jstr_def "epi_region_op" "id" j) in
    compile_fused_region_allreduce w (jnn_any [ "nelems"; "N" ]) blocks threads dt rop fp16_max pro epi
  | "async_p2p_exchange_bytes" ->
    compile_async_p2p_exchange_bytes w (jnn_any [ "max_bytes"; "nbytes" ]) blocks threads
  | "async_allgather_bytes" ->
    compile_async_allgather_bytes w (jnn_any [ "nbytes"; "total_bytes" ]) blocks threads
  | "async_alltoall_bytes" ->
    compile_async_alltoall_bytes w (jnn_any [ "nbytes"; "max_bytes" ]) blocks threads
  | "tp_gemm_rs_bf16_tc" ->
    compile_tp_gemm_rs_tc16 ~entry_point:"kcert_tp_gemm_reducescatter_bf16_tc"
      K.tp_gemm_rs_bf16_tc_labelled_text K.tp_gemm_rs_bf16_tc_sync_manifest_json
      w (jnn "M") (jnn "N") (jnn "K") (check_nonneg "BM" (jint_def "BM" 64 j))
      (check_nonneg "BN" (jint_def "BN" 64 j)) blocks
  | "tp_gemm_rs_f16_tc" ->
    compile_tp_gemm_rs_tc16 ~entry_point:"kcert_tp_gemm_reducescatter_f16_tc"
      K.tp_gemm_rs_f16_tc_labelled_text K.tp_gemm_rs_f16_tc_sync_manifest_json
      w (jnn "M") (jnn "N") (jnn "K") (check_nonneg "BM" (jint_def "BM" 64 j))
      (check_nonneg "BN" (jint_def "BN" 64 j)) blocks
  | "tp_allgather_gemm_bf16_tc" ->
    compile_tp_allgather_gemm_bf16_tc
      w (jnn "M") (jnn "N") (jnn "K") (check_nonneg "BM" (jint_def "BM" 64 j))
      (check_nonneg "BN" (jint_def "BN" 64 j)) (check_nonneg "BK" (jint_def "BK" 32 j)) blocks
  | "multimem_allreduce" ->
    let mm_fp16 =
      match jget "fp16_max_abs" j with
      | Some (JInt v) -> v
      | _ -> if dt = K.CkF16 then 8000 else 0
    in
    compile_multimem_allreduce w (jnn "N") blocks threads dt rop mm_fp16
  | "graph_allgather_bytes" ->
    compile_graph_allgather_bytes w (jnn_any [ "total_bytes"; "nbytes" ]) blocks threads
  | "graph_p2p_exchange_bytes" ->
    compile_graph_p2p_exchange_bytes w (jnn_any [ "max_bytes"; "nbytes" ]) blocks threads
  | "graph_allreduce_typed" ->
    compile_graph_allreduce_typed w (jnn "N") blocks threads dt rop fp16_max
  | other ->
    Printf.eprintf "Error: unknown compile-ir kind: %s\n" other;
    exit 2

(* compile-pipeline: runs extracted Rocq ShardedFusionPass.fuse_sharded_stages on JSON pipeline *)
let parse_stage_dtype (s : string) : K.stage_dtype_tag =
  match String.lowercase_ascii s with
  | "f32" | "float32" -> K.SdtF32
  | "bf16" | "bfloat16" -> K.SdtBF16
  | "f16" | "float16" -> K.SdtF16
  | "fp8" | "float8" | "float8_e4m3fn" -> K.SdtFP8
  | _ -> K.SdtOther

let parse_coll_kind (op : string) : K.collective_stage_kind option =
  match String.lowercase_ascii op with
  | "all_reduce" | "allreduce" -> Some K.CollAllReduce
  | "reduce_scatter" | "reducescatter" | "reduce_scatter_tensor" -> Some K.CollReduceScatter
  | "all_gather" | "allgather" | "all_gather_into_tensor" -> Some K.CollAllGather
  | "all_to_all" | "alltoall" | "all_to_all_single" -> Some K.CollAllToAll
  | "ring_attention_kv" -> Some K.CollRingAttentionKV
  | "broadcast" -> Some K.CollBroadcast
  | "reduce" -> Some K.CollReduce
  | "scatter" -> Some K.CollScatter
  | "gather" -> Some K.CollGather
  | "p2p_exchange" | "batch_isend_irecv" -> Some K.CollP2PExchange
  | _ -> None

let is_fused_op_name (op : string) : bool =
  match op with
  | "FsFusedGemmRS"
  | "FsFusedAllGatherGemm"
  | "FsFusedGemmAllReduceRMSNorm"
  | "FsFusedReduceScatterRMSNorm" -> true
  | _ -> false

let is_gemm_stage_j (sj : jval) : bool =
  let skind = String.lowercase_ascii (jstr_def "kind" "local" sj) in
  let op = String.lowercase_ascii (jstr_def "op" "" sj) in
  skind <> "collective" && skind <> "fused"
  && (op = "matmul" || op = "gemm" || op = "gemm_row_parallel")

let is_rmsnorm_stage_j (sj : jval) : bool =
  let skind = String.lowercase_ascii (jstr_def "kind" "local" sj) in
  let op = String.lowercase_ascii (jstr_def "op" "" sj) in
  skind <> "collective" && skind <> "fused"
  && (op = "rmsnorm" || op = "rms_norm")

let run_compile_pipeline () =
  let t0 = Unix.gettimeofday () in
  let j = parse_json (read_all_stdin ()) in
  let raw_world_size = jint_def "world_size" 2 j in
  let safe_world_size = if raw_world_size < 0 then 0 else raw_world_size in
  let raw_stages = jarr_def "stages" j in
  let stage_arr = Array.of_list raw_stages in
  let n_stages = Array.length stage_arr in
  let stage_table : (string, jval) Hashtbl.t = Hashtbl.create 16 in
  let refusals = ref [] in
  let out_stages_rev = ref [] in
  let out_idx = ref 0 in
  let has_unrecognized = ref false in
  let all_segments_ok = ref true in
  let checked_any_segment = ref false in
  (* Per-segment state for contiguous recognized stages (prevents fusion across
     unrecognized collectives or pre-fused legacy stages) *)
  let dists = ref [ K.DistReplicated ] in
  let anns = ref [] in
  let coq_stages = ref [] in
  let cur_buf = ref 0 in
  let prev_was_collective = ref false in
  let alloc_buf (d : K.buffer_distribution) : int =
    let id = List.length !dists in
    dists := !dists @ [ d ];
    id
  in
  let set_buf_dist idx d =
    dists := List.mapi (fun i x -> if i = idx then d else x) !dists
  in
  let merged_params ids =
    let kvs = ref [] in
    List.iter
      (fun id ->
         match Hashtbl.find_opt stage_table id with
         | Some sj ->
           (match jget "params" sj with
            | Some (JObj ps) ->
              List.iter (fun (k, v) -> kvs := (k, v) :: List.remove_assoc k !kvs) ps
            | _ -> ())
         | None -> ())
      ids;
    JObj (List.rev !kvs)
  in
  let flush_segment () =
    if !coq_stages <> [] then begin
      checked_any_segment := true;
      let pp_buffers =
        List.mapi (fun i _ -> K.PublicBuffer (i, K.Store32, z_of_int 4096)) !dists
      in
      let local_calls =
        List.rev
          (List.fold_left
             (fun acc st ->
                match st with
                | K.LocalComputeStage psc -> psc :: acc
                | K.CollectiveStage _ -> acc)
             [] !coq_stages)
      in
      let base_pp =
        { K.pp_public_arity = List.length pp_buffers;
          K.pp_buffers = pp_buffers;
          K.pp_public_buffers = [];
          K.pp_scalars = [];
          K.pp_separations = [];
          K.pp_stages = local_calls }
      in
      let spp =
        { K.spp_world_size = safe_world_size;
          K.spp_base = base_pp;
          K.spp_dists = !dists;
          K.spp_stages = !coq_stages }
      in
      if not (K.sharded_pipeline_ok spp) then all_segments_ok := false;
      let fused = K.fuse_sharded_pipeline spp !anns in
      List.iter
        (fun fs ->
           let idx = !out_idx in
           incr out_idx;
           let obj =
             match fs with
             | K.FsLocal psc ->
               let id = native_string psc.K.psc_id in
               let orig = Hashtbl.find_opt stage_table id in
               let op =
                 match orig with
                 | Some sj -> jstr_def "op" (native_string psc.K.psc_symbol) sj
                 | None -> native_string psc.K.psc_symbol
               in
               JObj
                 [ ("id", JStr id);
                   ("kind", JStr "compute");
                   ("op", JStr op);
                   ("params", merged_params [ id ]);
                   ("source_stages", JArr [ JStr id ]) ]
             | K.FsCollective csc ->
               let id = native_string csc.K.csc_id in
               let orig = Hashtbl.find_opt stage_table id in
               let op =
                 match orig with
                 | Some sj -> jstr_def "op" "collective" sj
                 | None -> "collective"
               in
               JObj
                 [ ("id", JStr id);
                   ("kind", JStr "collective");
                   ("op", JStr op);
                   ("params", merged_params [ id ]);
                   ("source_stages", JArr [ JStr id ]) ]
             | K.FsFusedGemmRS (gemm, rs, _) ->
               let g_id = native_string gemm.K.psc_id in
               let r_id = native_string rs.K.csc_id in
               JObj
                 [ ("id", JStr (Printf.sprintf "fused_%d_gemm_rs" idx));
                   ("kind", JStr "fused");
                   ("op", JStr "FsFusedGemmRS");
                   ("params", merged_params [ g_id; r_id ]);
                   ("source_stages", JArr [ JStr g_id; JStr r_id ]) ]
             | K.FsFusedAllGatherGemm (ag, gemm, _) ->
               let a_id = native_string ag.K.csc_id in
               let g_id = native_string gemm.K.psc_id in
               JObj
                 [ ("id", JStr (Printf.sprintf "fused_%d_ag_gemm" idx));
                   ("kind", JStr "fused");
                   ("op", JStr "FsFusedAllGatherGemm");
                   ("params", merged_params [ a_id; g_id ]);
                   ("source_stages", JArr [ JStr a_id; JStr g_id ]) ]
             | K.FsFusedGemmAllReduceRMSNorm (gemm, ar, rms, _) ->
               let g_id = native_string gemm.K.psc_id in
               let a_id = native_string ar.K.csc_id in
               let n_id = native_string rms.K.psc_id in
               JObj
                 [ ("id", JStr (Printf.sprintf "fused_%d_gemm_ar_rmsnorm" idx));
                   ("kind", JStr "fused");
                   ("op", JStr "FsFusedGemmAllReduceRMSNorm");
                   ("params", merged_params [ g_id; a_id; n_id ]);
                   ("source_stages", JArr [ JStr g_id; JStr a_id; JStr n_id ]) ]
             | K.FsFusedReduceScatterRMSNorm (rs, rms, inv_w, _) ->
               let r_id = native_string rs.K.csc_id in
               let n_id = native_string rms.K.psc_id in
               let p =
                 match merged_params [ r_id; n_id ] with
                 | JObj kvs -> JObj (("inv_w_scale", JBool inv_w) :: List.remove_assoc "inv_w_scale" kvs)
                 | other -> other
               in
               JObj
                 [ ("id", JStr (Printf.sprintf "fused_%d_rs_rmsnorm" idx));
                   ("kind", JStr "fused");
                   ("op", JStr "FsFusedReduceScatterRMSNorm");
                   ("params", p);
                   ("source_stages", JArr [ JStr r_id; JStr n_id ]) ]
           in
           out_stages_rev := obj :: !out_stages_rev)
        fused;
      dists := [ K.DistReplicated ];
      anns := [];
      coq_stages := [];
      cur_buf := 0;
      prev_was_collective := false
    end
  in
  let passthrough_stage (sid : string) (kind_str : string) (raw_op : string) (params : jval) (sj : jval) =
    let src_stages =
      match jget "source_stages" sj with
      | Some (JArr _ as arr) -> arr
      | _ -> JArr [ JStr sid ]
    in
    incr out_idx;
    let obj =
      JObj
        [ ("id", JStr sid);
          ("kind", JStr kind_str);
          ("op", JStr raw_op);
          ("params", params);
          ("source_stages", src_stages) ]
    in
    out_stages_rev := obj :: !out_stages_rev
  in
  for idx = 0 to n_stages - 1 do
    let sj = stage_arr.(idx) in
    let sid = jstr_def "id" (Printf.sprintf "stage_%d" idx) sj in
    let skind = String.lowercase_ascii (jstr_def "kind" "local" sj) in
    let raw_op = jstr_def "op" "" sj in
    let op = String.lowercase_ascii raw_op in
    let params = match jget "params" sj with Some p -> p | None -> JObj [] in
    Hashtbl.replace stage_table sid sj;
    let dt = parse_stage_dtype (jstr_def "dtype" "f32" params) in
    if skind = "fused" || is_fused_op_name raw_op then begin
      flush_segment ();
      passthrough_stage sid "fused" raw_op params sj
    end else if skind = "collective" then begin
      match parse_coll_kind op with
      | None ->
        flush_segment ();
        has_unrecognized := true;
        refusals :=
          JObj
            [ ("stage", JStr sid);
              ("reason", JStr (Printf.sprintf "Unknown collective op '%s' kept unfused (not coerced to CollAllReduce)" raw_op)) ]
          :: !refusals;
        passthrough_stage sid "collective" raw_op params sj
      | Some ck ->
        let in_b = !cur_buf in
        let raw_gather_axis = jint_def "cat_dim" (jint_def "gather_axis" 0 params) params in
        let safe_gather_axis = if raw_gather_axis < 0 then 999999 else raw_gather_axis in
        let red_op = jstr_def "reduce_op" "SUM" params in
        let red_op_upper = String.uppercase_ascii red_op in
        let is_sum = red_op_upper = "SUM" in
        let maybe_set_in_dist d =
          if not !prev_was_collective then set_buf_dist in_b d
        in
        let out_d =
          match ck with
          | K.CollAllReduce ->
            maybe_set_in_dist K.DistPartialSum;
            K.DistReplicated
          | K.CollReduceScatter ->
            maybe_set_in_dist K.DistPartialSum;
            K.DistSharded (0, z_of_int 1)
          | K.CollAllGather ->
            maybe_set_in_dist (K.DistSharded (safe_gather_axis, z_of_int 1));
            if raw_gather_axis <> 0 then
              refusals :=
                JObj
                  [ ("stage", JStr sid);
                    ("reason", JStr (Printf.sprintf "AllGather cat_dim=%d (gather_axis=%d != 0) refused by ShardedFusionPass" raw_gather_axis raw_gather_axis)) ]
                :: !refusals;
            K.DistReplicated
          | K.CollAllToAll | K.CollP2PExchange | K.CollRingAttentionKV ->
            maybe_set_in_dist (K.DistSharded (0, z_of_int 1));
            K.DistSharded (0, z_of_int 1)
          | K.CollScatter ->
            maybe_set_in_dist K.DistReplicated;
            K.DistSharded (0, z_of_int 1)
          | K.CollGather ->
            maybe_set_in_dist (K.DistSharded (0, z_of_int 1));
            K.DistReplicated
          | K.CollBroadcast | K.CollReduce -> K.DistReplicated
        in
        if not is_sum then begin
          let prev_is_gemm = idx > 0 && is_gemm_stage_j stage_arr.(idx - 1) in
          let next_is_rmsnorm = idx + 1 < n_stages && is_rmsnorm_stage_j stage_arr.(idx + 1) in
          match ck with
          | K.CollReduceScatter when prev_is_gemm || next_is_rmsnorm ->
            refusals :=
              JObj
                [ ("stage", JStr sid);
                  ("reason", JStr (Printf.sprintf "ReduceScatter reduce_op=%s != SUM refused by ShardedFusionPass" red_op_upper)) ]
              :: !refusals
          | K.CollAllReduce when prev_is_gemm && next_is_rmsnorm ->
            refusals :=
              JObj
                [ ("stage", JStr sid);
                  ("reason", JStr (Printf.sprintf "AllReduce reduce_op=%s != SUM refused by ShardedFusionPass" red_op_upper)) ]
              :: !refusals
          | _ -> ()
        end;
        let out_b = alloc_buf out_d in
        let scratch_b = alloc_buf (K.DistSymmetricScratch (z_of_int 4)) in
        let ccall =
          { K.csc_id = coq_string sid;
            K.csc_kind = ck;
            K.csc_input_buf = in_b;
            K.csc_output_buf = out_b;
            K.csc_scratch_buf = scratch_b }
        in
        let ann =
          { K.sa_stage_id = coq_string sid;
            K.sa_compute_kind = K.SckOther;
            K.sa_dtype = dt;
            K.sa_gather_axis = safe_gather_axis;
            K.sa_has_inv_w_scale = false;
            K.sa_is_sum = is_sum;
            K.sa_in_buf = in_b;
            K.sa_out_buf = out_b }
        in
        anns := !anns @ [ ann ];
        coq_stages := !coq_stages @ [ K.CollectiveStage ccall ];
        cur_buf := out_b;
        prev_was_collective := true
    end else begin
      let in_b = !cur_buf in
      let ck_comp, out_d, inv_w =
        match op with
        | "matmul" | "gemm" | "gemm_row_parallel" ->
          (K.SckGemmRowParallel, K.DistPartialSum, false)
        | "gemm_col_parallel" ->
          (K.SckGemmColParallel, K.DistSharded (0, z_of_int 1), false)
        | "rmsnorm" | "rms_norm" ->
          let scaled = jbool_def "inv_w_scale" false params in
          ((if scaled then K.SckRmsNormScaledInvW else K.SckRmsNorm), K.DistReplicated, scaled)
        | _ -> (K.SckOther, K.DistReplicated, false)
      in
      let out_b = alloc_buf out_d in
      let psc =
        { K.psc_id = coq_string sid;
          K.psc_symbol = coq_string op;
          K.psc_args = [ K.StageBufferArg in_b; K.StageBufferArg out_b ];
          K.psc_reads = [ in_b ];
          K.psc_writes = [ out_b ] }
      in
      let ann =
        { K.sa_stage_id = coq_string sid;
          K.sa_compute_kind = ck_comp;
          K.sa_dtype = dt;
          K.sa_gather_axis = 0;
          K.sa_has_inv_w_scale = inv_w;
          K.sa_is_sum = true;
          K.sa_in_buf = in_b;
          K.sa_out_buf = out_b }
      in
      anns := !anns @ [ ann ];
      coq_stages := !coq_stages @ [ K.LocalComputeStage psc ];
      cur_buf := out_b;
      prev_was_collective := false
    end
  done;
  flush_segment ();
  if not !checked_any_segment then begin
    let empty_pp =
      { K.pp_public_arity = 0;
        K.pp_buffers = [];
        K.pp_public_buffers = [];
        K.pp_scalars = [];
        K.pp_separations = [];
        K.pp_stages = [] }
    in
    let empty_spp =
      { K.spp_world_size = safe_world_size;
        K.spp_base = empty_pp;
        K.spp_dists = [];
        K.spp_stages = [] }
    in
    if not (K.sharded_pipeline_ok empty_spp) then all_segments_ok := false
  end;
  let pipeline_ok = (not !has_unrecognized) && !all_segments_ok in
  let out_stages = List.rev !out_stages_rev in
  let t1 = Unix.gettimeofday () in
  let resp =
    JObj
      [ ("status", JStr (if pipeline_ok then "verified" else "unverified"));
        ("pipeline_ok", JBool pipeline_ok);
        ("verified_by", JStr "Kcert.Analyses.collective.ShardedFusionPass.fuse_sharded_stages");
        ("elapsed_ms", JFloat ((t1 -. t0) *. 1000.0));
        ("stages", JArr out_stages);
        ("fusion_refusals", JArr (List.rev !refusals)) ]
  in
  Printf.printf "%s\n" (render_json resp)

(* fuse-generic-ir: runs extracted Rocq GenericTileFusion.fuse_generic_stages &
   DualStreamOverlap.dual_stream_plan_ok on JSON generic fusion IR *)
let parse_gf_reduce_op_opt (s : string) : K.gf_reduce_op option =
  match String.lowercase_ascii (String.trim s) with
  | "sum" | "add" | "gfsum" -> Some K.GfSum
  | "max" | "gfmax" -> Some K.GfMax
  | "min" | "gfmin" -> Some K.GfMin
  | _ -> None

let gf_reduce_op_str (rop : K.gf_reduce_op) : string =
  match rop with
  | K.GfSum -> "sum"
  | K.GfMax -> "max"
  | K.GfMin -> "min"

let parse_gf_region_tag_opt (s : string) : K.region_combinator_tag option =
  match String.lowercase_ascii (String.trim s) with
  | "id" | "identity" | "rcidentity" -> Some K.RcIdentity
  | "affine" | "affine_scale_bias" | "rcaffinescalebias" -> Some K.RcAffineScaleBias
  | "relu" | "square" | "abs"
  | "rcunaryact" | "rcunaryact(relu)" | "rcunaryact(square)" | "rcunaryact(abs)" ->
    Some K.RcUnaryAct
  | "rope" | "rope_pair" | "rcropepair" -> Some K.RcRoPEPair
  | "fp8_dequant" | "block_fp8_dequant" | "rcblockfp8dequant" -> Some K.RcBlockFp8Dequant
  | "adam" | "fused_adam" | "fused_adam_step" | "rcfusedadamstep" -> Some K.RcFusedAdamStep
  | _ -> None

let gf_region_tag_str (tag : K.region_combinator_tag) : string =
  match tag with
  | K.RcIdentity -> "RcIdentity"
  | K.RcAffineScaleBias -> "RcAffineScaleBias"
  | K.RcUnaryAct -> "RcUnaryAct"
  | K.RcRoPEPair -> "RcRoPEPair"
  | K.RcBlockFp8Dequant -> "RcBlockFp8Dequant"
  | K.RcFusedAdamStep -> "RcFusedAdamStep"

let parse_gf_axis_role_checked (jv : jval) : K.tile_axis_role * string option =
  match jv with
  | JStr s ->
    (match String.lowercase_ascii (String.trim s) with
     | "axisindependent" | "independent" -> (K.AxisIndependent, None)
     | "axiscoupled" | "coupled" -> (K.AxisCoupled, None)
     | "axisonlinemonoid" | "onlinemonoid" ->
       (* Fail-closed: bare AxisOnlineMonoid defaults to non-commutative (false). *)
       (K.AxisOnlineMonoid false, None)
     | "axishomomorphic" | "homomorphic" ->
       (K.AxisCoupled, Some "Bare 'AxisHomomorphic' axis role missing explicit reduce_op (fail-closed)")
     | _ ->
       (K.AxisCoupled, Some (Printf.sprintf "Unrecognized axis role '%s' (fail-closed)" s)))
  | JObj _ ->
    (match jget "role" jv with
     | Some (JStr role_raw) ->
       let role = String.lowercase_ascii (String.trim role_raw) in
       (match role with
        | "axisindependent" | "independent" -> (K.AxisIndependent, None)
        | "axiscoupled" | "coupled" -> (K.AxisCoupled, None)
        | "axishomomorphic" | "homomorphic" ->
          (match jget "reduce_op" jv with
           | Some (JStr rop_s) ->
             (match parse_gf_reduce_op_opt rop_s with
              | Some r -> (K.AxisHomomorphic r, None)
              | None ->
                (K.AxisCoupled,
                 Some (Printf.sprintf "Unknown reduce_op '%s' on AxisHomomorphic (fail-closed)" rop_s)))
           | None | Some JNull ->
             (K.AxisCoupled, Some "Missing reduce_op on AxisHomomorphic (fail-closed)")
           | Some _ ->
             (K.AxisCoupled, Some "Non-string reduce_op on AxisHomomorphic (fail-closed)"))
        | "axisonlinemonoid" | "onlinemonoid" ->
          (match jget "is_commutative" jv with
           | Some (JBool b) -> (K.AxisOnlineMonoid b, None)
           | None | Some JNull ->
             (* Fail-closed: missing is_commutative defaults to non-commutative (false). *)
             (K.AxisOnlineMonoid false, None)
           | Some _ ->
             (K.AxisOnlineMonoid false,
              Some "Non-boolean is_commutative on AxisOnlineMonoid (defaulted to false, fail-closed)"))
        | _ ->
          (K.AxisCoupled, Some (Printf.sprintf "Unrecognized axis role '%s' (fail-closed)" role_raw)))
     | None ->
       (K.AxisCoupled, Some "Malformed axis_roles object missing 'role' field (fail-closed)")
     | Some _ ->
       (K.AxisCoupled, Some "Malformed axis_roles object with non-string 'role' field (fail-closed)"))
  | _ ->
    (K.AxisCoupled, Some "Malformed non-string/non-object entry in axis_roles (fail-closed)")

let gf_mode_str (m : K.fusion_exec_mode) : string =
  match m with
  | K.ModeInKernelRegion -> "ModeInKernelRegion"
  | K.ModeDualStreamChunk -> "ModeDualStreamOverlap"

let gf_coll_dist_pair (ck : K.collective_stage_kind) (ax : int)
    : K.buffer_distribution * K.buffer_distribution =
  match ck with
  | K.CollAllGather | K.CollGather ->
    (K.DistSharded (ax, z_of_int 1), K.DistReplicated)
  | K.CollReduceScatter ->
    (K.DistPartialSum, K.DistSharded (ax, z_of_int 1))
  | K.CollAllReduce | K.CollReduce ->
    (K.DistPartialSum, K.DistReplicated)
  | K.CollAllToAll | K.CollP2PExchange | K.CollRingAttentionKV ->
    (K.DistSharded (ax, z_of_int 1), K.DistSharded (ax, z_of_int 1))
  | K.CollScatter ->
    (K.DistReplicated, K.DistSharded (ax, z_of_int 1))
  | K.CollBroadcast ->
    (K.DistReplicated, K.DistReplicated)

let gf_coll_dist_compatible (ck : K.collective_stage_kind) (d_in : K.buffer_distribution) : bool =
  match ck, d_in with
  | K.CollAllReduce, K.DistPartialSum -> true
  | K.CollReduceScatter, K.DistPartialSum -> true
  | K.CollAllGather, K.DistSharded _ -> true
  | K.CollAllToAll, K.DistSharded _ -> true
  | K.CollRingAttentionKV, K.DistSharded _ -> true
  | K.CollP2PExchange, (K.DistSharded _ | K.DistReplicated) -> true
  | K.CollBroadcast, (K.DistReplicated | K.DistSharded _ | K.DistPartialSum) -> true
  | K.CollReduce, (K.DistPartialSum | K.DistReplicated | K.DistSharded _) -> true
  | K.CollScatter, K.DistReplicated -> true
  | K.CollGather, K.DistSharded _ -> true
  | _, _ -> false

let gf_mode1_fused_op (ck : K.collective_stage_kind) (fallback : string) : string =
  match ck with
  | K.CollAllGather -> "fused_region_allgather"
  | K.CollAllToAll -> "fused_region_alltoall"
  | K.CollAllReduce -> "fused_region_allreduce"
  | K.CollReduceScatter -> fallback
  | _ -> fallback

let gf_nth_role (roles : K.tile_axis_role list) (ax : int) : K.tile_axis_role =
  if ax < 0 || ax >= List.length roles then K.AxisCoupled
  else List.nth roles ax

let parse_dso_nonneg_field (invalid : bool ref) (reasons : string list ref)
    (key : string) (def : int) (obj : jval) : int =
  match jget key obj with
  | None | Some JNull -> def
  | Some (JInt v) when v >= 0 -> v
  | Some (JInt v) ->
    invalid := true;
    reasons := Printf.sprintf "negative integer %s=%d in dual_stream_plan" key v :: !reasons;
    0
  | Some _ ->
    invalid := true;
    reasons := Printf.sprintf "non-integer field '%s' in dual_stream_plan" key :: !reasons;
    0

let parse_dso_bool_field (invalid : bool ref) (reasons : string list ref)
    (key : string) (def : bool) (obj : jval) : bool =
  match jget key obj with
  | None | Some JNull -> def
  | Some (JBool b) -> b
  | Some _ ->
    invalid := true;
    reasons := Printf.sprintf "non-boolean field '%s' in dual_stream_plan" key :: !reasons;
    false

let parse_dso_chunk_j (invalid : bool ref) (reasons : string list ref)
    (idx : int) (cj : jval) : K.dso_chunk_desc =
  match cj with
  | JObj _ ->
    let f_int = parse_dso_nonneg_field invalid reasons in
    let f_bool = parse_dso_bool_field invalid reasons in
    { K.dcd_local_slot = f_int "local_slot" 0 cj;
      K.dcd_sym_bank = f_int "sym_bank" 0 cj;
      K.dcd_epoch_base = f_int "epoch_base" 0 cj;
      K.dcd_num_syncs = f_int "num_syncs" 0 cj;
      K.dcd_comp_stream = f_int "comp_stream" 0 cj;
      K.dcd_comm_stream = f_int "comm_stream" 1 cj;
      K.dcd_covers_all_ranks = f_bool "covers_all_ranks" false cj;
      K.dcd_has_ready_event = f_bool "has_ready_event" false cj;
      K.dcd_has_done_event = f_bool "has_done_event" false cj;
      K.dcd_comp_fifo_from_prev = f_bool "comp_fifo_from_prev" false cj;
      K.dcd_comm_fifo_from_prev = f_bool "comm_fifo_from_prev" false cj }
  | _ ->
    invalid := true;
    reasons := Printf.sprintf "chunk %d in dual_stream_plan is not a JSON object" idx :: !reasons;
    { K.dcd_local_slot = 0;
      K.dcd_sym_bank = 0;
      K.dcd_epoch_base = 0;
      K.dcd_num_syncs = 0;
      K.dcd_comp_stream = 0;
      K.dcd_comm_stream = 0;
      K.dcd_covers_all_ranks = false;
      K.dcd_has_ready_event = false;
      K.dcd_has_done_event = false;
      K.dcd_comp_fifo_from_prev = false;
      K.dcd_comm_fifo_from_prev = false }

let run_fuse_generic_ir () =
  let t0 = Unix.gettimeofday () in
  let j = parse_json (read_all_stdin ()) in
  match j with
  | JObj _ ->
  let stage_table : (string, jval) Hashtbl.t = Hashtbl.create 16 in
  let refusals = ref [] in
  let out_stages_rev = ref [] in
  let out_idx = ref 0 in
  let has_unrecognized = ref false in
  let all_plans_ok = ref true in
  let safe_w =
    match jget "world_size" j with
    | Some (JInt w) when w >= 1 -> w
    | Some (JInt w) ->
      has_unrecognized := true;
      refusals :=
        JObj
          [ ("stage", JStr "<root>");
            ("reason", JStr (Printf.sprintf "Invalid world_size=%d: must be integer >= 1 (fail-closed)" w)) ]
        :: !refusals;
      0
    | None ->
      has_unrecognized := true;
      refusals :=
        JObj
          [ ("stage", JStr "<root>");
            ("reason", JStr "Missing required 'world_size' integer >= 1 (fail-closed)") ]
        :: !refusals;
      0
    | Some _ ->
      has_unrecognized := true;
      refusals :=
        JObj
          [ ("stage", JStr "<root>");
            ("reason", JStr "Invalid non-integer 'world_size': must be integer >= 1 (fail-closed)") ]
        :: !refusals;
      0
  in
  let raw_stages =
    match jget "stages" j with
    | Some (JArr xs) -> xs
    | None ->
      has_unrecognized := true;
      refusals :=
        JObj
          [ ("stage", JStr "<root>");
            ("reason", JStr "Missing required 'stages' array (fail-closed)") ]
        :: !refusals;
      []
    | Some _ ->
      has_unrecognized := true;
      refusals :=
        JObj
          [ ("stage", JStr "<root>");
            ("reason", JStr "Invalid non-array 'stages' field (fail-closed)") ]
        :: !refusals;
      []
  in
  (* Optional DualStreamOverlap plan verification (strict fail-closed) *)
  (match jget "dual_stream_plan" j with
   | None | Some JNull -> ()
   | Some (JArr chunks) ->
     let dso_invalid = ref false in
     let dso_reasons = ref [] in
     let num_slots = parse_dso_nonneg_field dso_invalid dso_reasons "num_slots" 2 j in
     let num_banks = parse_dso_nonneg_field dso_invalid dso_reasons "num_banks" 2 j in
     if chunks = [] then begin
       dso_invalid := true;
       dso_reasons := "dual_stream_plan chunks array must be non-empty (1 <= length chunks)" :: !dso_reasons
     end;
     let dso_chunks = List.mapi (parse_dso_chunk_j dso_invalid dso_reasons) chunks in
     if !dso_invalid then begin
       all_plans_ok := false;
       has_unrecognized := true;
       refusals :=
         JObj
           [ ("stage", JStr "dual_stream_plan");
             ("reason", JStr (String.concat "; " (List.rev !dso_reasons))) ]
         :: !refusals
     end else if not (K.dual_stream_plan_ok num_slots num_banks dso_chunks) then begin
       all_plans_ok := false;
       refusals :=
         JObj
           [ ("stage", JStr "dual_stream_plan");
             ("reason", JStr "dual_stream_plan failed DualStreamOverlap.dual_stream_plan_ok") ]
         :: !refusals
     end
   | Some (JObj _ as dso_obj) ->
     let dso_invalid = ref false in
     let dso_reasons = ref [] in
     let num_slots = parse_dso_nonneg_field dso_invalid dso_reasons "num_slots" 2 dso_obj in
     let num_banks = parse_dso_nonneg_field dso_invalid dso_reasons "num_banks" 2 dso_obj in
     let chunks =
       match jget "chunks" dso_obj with
       | Some (JArr xs) -> xs
       | Some _ ->
         dso_invalid := true;
         dso_reasons := "dual_stream_plan 'chunks' field must be an array" :: !dso_reasons;
         []
       | None ->
         (match jget "plan" dso_obj with
          | Some (JArr xs) -> xs
          | Some _ ->
            dso_invalid := true;
            dso_reasons := "dual_stream_plan 'plan' field must be an array" :: !dso_reasons;
            []
          | None ->
            dso_invalid := true;
            dso_reasons := "dual_stream_plan object missing 'chunks' array" :: !dso_reasons;
            [])
     in
     if (not !dso_invalid) && chunks = [] then begin
       dso_invalid := true;
       dso_reasons := "dual_stream_plan chunks array must be non-empty (1 <= length chunks)" :: !dso_reasons
     end;
     let dso_chunks = List.mapi (parse_dso_chunk_j dso_invalid dso_reasons) chunks in
     if !dso_invalid then begin
       all_plans_ok := false;
       has_unrecognized := true;
       refusals :=
         JObj
           [ ("stage", JStr "dual_stream_plan");
             ("reason", JStr (String.concat "; " (List.rev !dso_reasons))) ]
         :: !refusals
     end else if not (K.dual_stream_plan_ok num_slots num_banks dso_chunks) then begin
       all_plans_ok := false;
       refusals :=
         JObj
           [ ("stage", JStr "dual_stream_plan");
             ("reason", JStr "dual_stream_plan failed DualStreamOverlap.dual_stream_plan_ok") ]
         :: !refusals
     end
   | Some _ ->
     all_plans_ok := false;
     has_unrecognized := true;
     refusals :=
       JObj
         [ ("stage", JStr "dual_stream_plan");
           ("reason", JStr "Malformed 'dual_stream_plan': expected array or object with 'chunks' array (fail-closed)") ]
       :: !refusals);
  let dists = ref [ K.DistReplicated ] in
  let coq_stages = ref [] in
  let cur_buf = ref 0 in
  let prev_was_collective = ref false in
  let alloc_buf (d : K.buffer_distribution) : int =
    let id = List.length !dists in
    dists := !dists @ [ d ];
    id
  in
  let set_buf_dist idx d =
    dists := List.mapi (fun i x -> if i = idx then d else x) !dists
  in
  let get_buf_dist idx =
    if idx >= 0 && idx < List.length !dists then List.nth !dists idx else K.DistReplicated
  in
  let merged_params ids =
    let kvs = ref [] in
    List.iter
      (fun id ->
         match Hashtbl.find_opt stage_table id with
         | Some sj ->
           (match jget "params" sj with
            | Some (JObj ps) ->
              List.iter (fun (k, v) -> kvs := (k, v) :: List.remove_assoc k !kvs) ps
            | _ -> ())
         | None -> ())
      ids;
    JObj (List.rev !kvs)
  in
  let parse_compute_attrs (sid : string) (sj : jval) (params : jval) =
    let raw_roles =
      match jget "axis_roles" sj with
      | None | Some JNull -> []
      | Some (JArr xs) -> xs
      | Some _ ->
        has_unrecognized := true;
        refusals :=
          JObj
            [ ("stage", JStr sid);
              ("reason", JStr (Printf.sprintf "Non-array 'axis_roles' on stage '%s' (fail-closed)" sid)) ]
          :: !refusals;
        []
    in
    let roles =
      List.mapi
        (fun ax_idx rv ->
           let r, err_opt = parse_gf_axis_role_checked rv in
           (match err_opt with
            | Some msg ->
              has_unrecognized := true;
              refusals :=
                JObj
                  [ ("stage", JStr sid);
                    ("axis", JInt ax_idx);
                    ("reason", JStr msg) ]
                :: !refusals
            | None -> ());
           r)
        raw_roles
    in
    let rk_opt =
      match jstr_opt "region_kind" sj with
      | Some s -> Some s
      | None ->
        (match jstr_opt "region_kind" params with
         | Some s -> Some s
         | None ->
           (match jstr_opt "region_tag" params with
            | Some s -> Some s
            | None -> jstr_opt "region" params))
    in
    let parsed_tag_opt =
      match rk_opt with
      | Some s -> parse_gf_region_tag_opt s
      | None -> None
    in
    let mode_is_m1 =
      String.lowercase_ascii (String.trim (jstr_def "mode" "" sj)) = "modeinkernelregion"
    in
    let supports_in_kernel =
      match jget "supports_in_kernel" params with
      | Some (JBool b) -> b
      | _ -> mode_is_m1 || parsed_tag_opt <> None
    in
    let region_tag =
      match parsed_tag_opt with
      | Some t -> t
      | None -> K.RcIdentity
    in
    (roles, supports_in_kernel, region_tag)
  in
  let parse_fusion_dim (sid : string) (sj : jval) (params : jval) (fallback_keys : string list) : int =
    match jget "fusion_dim" sj with
    | Some (JInt d) -> if d < 0 then 999999 else d
    | Some JNull | None ->
      let rec find_param = function
        | [] -> 0
        | k :: ks ->
          (match jget k params with
           | Some (JInt d) -> if d < 0 then 999999 else d
           | Some JNull | None -> find_param ks
           | Some _ ->
             has_unrecognized := true;
             refusals :=
               JObj
                 [ ("stage", JStr sid);
                   ("reason", JStr (Printf.sprintf "Non-integer param '%s' on stage '%s' (fail-closed)" k sid)) ]
               :: !refusals;
             999999)
      in
      find_param fallback_keys
    | Some _ ->
      has_unrecognized := true;
      refusals :=
        JObj
          [ ("stage", JStr sid);
            ("reason", JStr (Printf.sprintf "Non-integer 'fusion_dim' on stage '%s' (fail-closed)" sid)) ]
        :: !refusals;
      999999
  in
  let parse_num_chunks (sid : string) (sj : jval) (params : jval) : int =
    match jget "num_chunks" sj with
    | Some (JInt c) when c >= 0 -> c
    | Some (JInt c) ->
      has_unrecognized := true;
      refusals :=
        JObj
          [ ("stage", JStr sid);
            ("reason", JStr (Printf.sprintf "Negative 'num_chunks'=%d on stage '%s' (fail-closed)" c sid)) ]
        :: !refusals;
      0
    | Some JNull | None ->
      (match jget "num_chunks" params with
       | Some (JInt c) when c >= 0 -> c
       | Some (JInt c) ->
         has_unrecognized := true;
         refusals :=
           JObj
             [ ("stage", JStr sid);
               ("reason", JStr (Printf.sprintf "Negative params.num_chunks=%d on stage '%s' (fail-closed)" c sid)) ]
           :: !refusals;
         0
       | Some JNull | None -> max 1 safe_w
       | Some _ ->
         has_unrecognized := true;
         refusals :=
           JObj
             [ ("stage", JStr sid);
               ("reason", JStr (Printf.sprintf "Non-integer params.num_chunks on stage '%s' (fail-closed)" sid)) ]
           :: !refusals;
         0)
    | Some _ ->
      has_unrecognized := true;
      refusals :=
        JObj
          [ ("stage", JStr sid);
            ("reason", JStr (Printf.sprintf "Non-integer 'num_chunks' on stage '%s' (fail-closed)" sid)) ]
        :: !refusals;
      0
  in
  let parse_stage_rop_raw (sid : string) (sj : jval) (params : jval) : string option =
    match jget "reduce_op" sj with
    | Some (JStr s) -> Some s
    | Some JNull | None ->
      (match jget "reduce_op" params with
       | Some (JStr s) -> Some s
       | Some JNull | None -> Some "sum"
       | Some _ ->
         has_unrecognized := true;
         refusals :=
           JObj
             [ ("stage", JStr sid);
               ("reason", JStr (Printf.sprintf "Non-string params.reduce_op on stage '%s' (fail-closed)" sid)) ]
           :: !refusals;
         None)
    | Some _ ->
      has_unrecognized := true;
      refusals :=
        JObj
          [ ("stage", JStr sid);
            ("reason", JStr (Printf.sprintf "Non-string 'reduce_op' on stage '%s' (fail-closed)" sid)) ]
        :: !refusals;
      None
  in
  let orig_region_kind_json (id : string) (tag : K.region_combinator_tag) (m : K.fusion_exec_mode) : jval =
    match Hashtbl.find_opt stage_table id with
    | Some sj ->
      let params = match jget "params" sj with Some p -> p | None -> JObj [] in
      let raw_rk =
        match jstr_opt "region_kind" sj with
        | Some rk -> Some rk
        | None ->
          (match jstr_opt "region_kind" params with
           | Some rk -> Some rk
           | None ->
             (match jstr_opt "region_tag" params with
              | Some rk -> Some rk
              | None -> jstr_opt "region" params))
      in
      (match raw_rk with
       | Some rk ->
         (match String.lowercase_ascii (String.trim rk) with
          | "relu" | "rcunaryact(relu)" -> JStr "RcUnaryAct(ReLU)"
          | "square" | "rcunaryact(square)" -> JStr "RcUnaryAct(Square)"
          | "abs" | "rcunaryact(abs)" -> JStr "RcUnaryAct(Abs)"
          | _ -> JStr rk)
       | None ->
         (match m with
          | K.ModeInKernelRegion -> JStr (gf_region_tag_str tag)
          | K.ModeDualStreamChunk -> JNull))
    | None ->
      (match m with
       | K.ModeInKernelRegion -> JStr (gf_region_tag_str tag)
       | K.ModeDualStreamChunk -> JNull)
  in
  let orig_op (id : string) (def : string) : string =
    match Hashtbl.find_opt stage_table id with
    | Some sj -> jstr_def "op" def sj
    | None -> def
  in
  let serialize_fused_stage (fs : K.fused_generic_stage) : jval =
    let idx = !out_idx in
    incr out_idx;
    match fs with
    | K.FgsUnfused (K.GsCompute c) ->
      let id = native_string c.K.cts_stage_id in
      let op = orig_op id "compute" in
      let rk =
        match Hashtbl.find_opt stage_table id with
        | Some sj -> (match jget "region_kind" sj with Some v -> v | None -> JNull)
        | None -> JNull
      in
      let fdim =
        match Hashtbl.find_opt stage_table id with
        | Some sj -> (match jget "fusion_dim" sj with Some v -> v | None -> JNull)
        | None -> JNull
      in
      let rop =
        match Hashtbl.find_opt stage_table id with
        | Some sj -> (match jget "reduce_op" sj with Some v -> v | None -> JNull)
        | None -> JNull
      in
      JObj
        [ ("id", JStr id);
          ("kind", JStr "GsCompute");
          ("op", JStr op);
          ("fusion_dim", fdim);
          ("reduce_op", rop);
          ("region_kind", rk);
          ("mode", JStr "ModeUnfused");
          ("params", merged_params [ id ]);
          ("source_stages", JArr [ JStr id ]) ]
    | K.FgsUnfused (K.GsCollective coll) ->
      let id = native_string coll.K.gcd_id in
      let op = orig_op id "collective" in
      let fdim =
        match Hashtbl.find_opt stage_table id with
        | Some sj -> (match jget "fusion_dim" sj with Some v -> v | None -> JInt coll.K.gcd_axis)
        | None -> JInt coll.K.gcd_axis
      in
      JObj
        [ ("id", JStr id);
          ("kind", JStr "GsCollective");
          ("op", JStr op);
          ("fusion_dim", fdim);
          ("reduce_op", JStr (gf_reduce_op_str coll.K.gcd_rop));
          ("region_kind", JNull);
          ("mode", JStr "ModeUnfused");
          ("params", merged_params [ id ]);
          ("source_stages", JArr [ JStr id ]) ]
    | K.FgsProducerPipe (prod, coll, axis, num_chunks, mode) ->
      let pid = native_string prod.K.cts_stage_id in
      let cid = native_string coll.K.gcd_id in
      let pop = orig_op pid "compute" in
      let cop = orig_op cid "collective" in
      let fused_op =
        match mode with
        | K.ModeInKernelRegion -> gf_mode1_fused_op coll.K.gcd_kind (pop ^ "+" ^ cop)
        | K.ModeDualStreamChunk -> pop ^ "+" ^ cop
      in
      let base_p = merged_params [ pid; cid ] in
      let params =
        match base_p with
        | JObj kvs ->
          let kvs = ("collective", JStr cop) :: List.remove_assoc "collective" kvs in
          let kvs = ("num_chunks", JInt num_chunks) :: List.remove_assoc "num_chunks" kvs in
          JObj kvs
        | other -> other
      in
      JObj
        [ ("id", JStr (Printf.sprintf "fg_%d_producer_pipe" idx));
          ("kind", JStr "FgsProducerPipe");
          ("op", JStr fused_op);
          ("fusion_dim", JInt axis);
          ("reduce_op", JStr (gf_reduce_op_str coll.K.gcd_rop));
          ("region_kind", orig_region_kind_json pid prod.K.cts_region_tag mode);
          ("mode", JStr (gf_mode_str mode));
          ("params", params);
          ("source_stages", JArr [ JStr pid; JStr cid ]) ]
    | K.FgsConsumerPipe (coll, cons, axis, num_chunks, mode) ->
      let cid = native_string coll.K.gcd_id in
      let nid = native_string cons.K.cts_stage_id in
      let cop = orig_op cid "collective" in
      let nop = orig_op nid "compute" in
      let fused_op =
        match mode with
        | K.ModeInKernelRegion -> gf_mode1_fused_op coll.K.gcd_kind (cop ^ "+" ^ nop)
        | K.ModeDualStreamChunk -> cop ^ "+" ^ nop
      in
      let base_p = merged_params [ cid; nid ] in
      let params =
        match base_p with
        | JObj kvs ->
          let kvs = ("collective", JStr cop) :: List.remove_assoc "collective" kvs in
          let kvs = ("num_chunks", JInt num_chunks) :: List.remove_assoc "num_chunks" kvs in
          JObj kvs
        | other -> other
      in
      JObj
        [ ("id", JStr (Printf.sprintf "fg_%d_consumer_pipe" idx));
          ("kind", JStr "FgsConsumerPipe");
          ("op", JStr fused_op);
          ("fusion_dim", JInt axis);
          ("reduce_op", JStr (gf_reduce_op_str coll.K.gcd_rop));
          ("region_kind", orig_region_kind_json nid cons.K.cts_region_tag mode);
          ("mode", JStr (gf_mode_str mode));
          ("params", params);
          ("source_stages", JArr [ JStr cid; JStr nid ]) ]
    | K.FgsMonoidRing (p2p, step, axis, _w) ->
      let cid = native_string p2p.K.gcd_id in
      let sid = native_string step.K.cts_stage_id in
      let cop = orig_op cid "p2p_exchange" in
      let sop = orig_op sid "compute" in
      let base_p = merged_params [ cid; sid ] in
      let params =
        match base_p with
        | JObj kvs ->
          let kvs = ("collective", JStr cop) :: List.remove_assoc "collective" kvs in
          JObj kvs
        | other -> other
      in
      JObj
        [ ("id", JStr (Printf.sprintf "fg_%d_ring_online" idx));
          ("kind", JStr "FgsRingOnline");
          ("op", JStr (cop ^ "+" ^ sop));
          ("fusion_dim", JInt axis);
          ("reduce_op", JStr (gf_reduce_op_str p2p.K.gcd_rop));
          ("region_kind", JNull);
          ("mode", JStr "ModeDualStreamOverlap");
          ("params", params);
          ("source_stages", JArr [ JStr cid; JStr sid ]) ]
  in
  let record_unfused_pair_refusals (fused : K.fused_generic_stage list) =
    let rec scan = function
      | K.FgsUnfused (K.GsCompute prod) :: (K.FgsUnfused (K.GsCollective coll) :: _ as rest) ->
        let pid = native_string prod.K.cts_stage_id in
        let cid = native_string coll.K.gcd_id in
        let reason =
          if safe_w < 2 then
            Printf.sprintf "world_size=%d < 2 refused by GenericTileFusion.can_fuse_producer_pipe" safe_w
          else if coll.K.gcd_num_chunks < 1 then
            "num_chunks < 1 refused by GenericTileFusion.can_fuse_producer_pipe"
          else if coll.K.gcd_axis >= List.length prod.K.cts_axis_roles then
            Printf.sprintf "fusion_dim=%d out of range for %s axis_roles (rank=%d)"
              coll.K.gcd_axis pid (List.length prod.K.cts_axis_roles)
          else
            match gf_nth_role prod.K.cts_axis_roles coll.K.gcd_axis with
            | K.AxisCoupled ->
              Printf.sprintf "AxisCoupled on dim=%d refused by GenericTileFusion.can_fuse_producer_pipe"
                coll.K.gcd_axis
            | K.AxisHomomorphic r when r <> coll.K.gcd_rop ->
              Printf.sprintf "mismatched AxisHomomorphic(%s) vs collective reduce_op=%s refused"
                (gf_reduce_op_str r) (gf_reduce_op_str coll.K.gcd_rop)
            | K.AxisHomomorphic _ ->
              "AxisHomomorphic incompatible with non-reduction collective in producer_pipe"
            | K.AxisOnlineMonoid _ ->
              "AxisOnlineMonoid incompatible with producer_pipe"
            | K.AxisIndependent ->
              "collective kind or buffer distribution incompatible with producer_pipe"
        in
        refusals :=
          JObj
            [ ("stages", JArr [ JStr pid; JStr cid ]);
              ("direction", JStr "producer_pipe");
              ("reason", JStr reason) ]
          :: !refusals;
        scan rest
      | K.FgsUnfused (K.GsCollective coll) :: (K.FgsUnfused (K.GsCompute cons) :: _ as rest) ->
        let cid = native_string coll.K.gcd_id in
        let nid = native_string cons.K.cts_stage_id in
        let is_ring_coll =
          match coll.K.gcd_kind with
          | K.CollP2PExchange | K.CollRingAttentionKV -> true
          | _ -> false
        in
        let dir = if is_ring_coll then "monoid_ring" else "consumer_pipe" in
        let reason =
          if safe_w < 2 then
            Printf.sprintf "world_size=%d < 2 refused by GenericTileFusion" safe_w
          else if coll.K.gcd_num_chunks < 1 then
            "num_chunks < 1 refused by GenericTileFusion"
          else if coll.K.gcd_axis >= List.length cons.K.cts_axis_roles then
            Printf.sprintf "fusion_dim=%d out of range for %s axis_roles (rank=%d)"
              coll.K.gcd_axis nid (List.length cons.K.cts_axis_roles)
          else
            match gf_nth_role cons.K.cts_axis_roles coll.K.gcd_axis with
            | K.AxisOnlineMonoid false ->
              Printf.sprintf "non-commutative AxisOnlineMonoid(false) on dim=%d refused by GenericTileFusion.can_fuse_monoid_ring"
                coll.K.gcd_axis
            | K.AxisOnlineMonoid true when not is_ring_coll ->
              "AxisOnlineMonoid requires P2PExchange or RingAttentionKV collective"
            | K.AxisCoupled ->
              Printf.sprintf "AxisCoupled on dim=%d refused by GenericTileFusion.can_fuse_consumer_pipe"
                coll.K.gcd_axis
            | K.AxisHomomorphic _ ->
              Printf.sprintf "AxisHomomorphic on dim=%d refused by GenericTileFusion.can_fuse_consumer_pipe (requires AxisIndependent)"
                coll.K.gcd_axis
            | _ ->
              Printf.sprintf "collective kind or axis role incompatible with %s" dir
        in
        refusals :=
          JObj
            [ ("stages", JArr [ JStr cid; JStr nid ]);
              ("direction", JStr dir);
              ("reason", JStr reason) ]
          :: !refusals;
        scan rest
      | _ :: rest -> scan rest
      | [] -> ()
    in
    scan fused
  in
  let flush_segment () =
    if !coq_stages <> [] then begin
      let seg_dists = !dists in
      let fused = K.fuse_generic_stages safe_w seg_dists !coq_stages in
      if not (K.generic_fusion_plan_ok safe_w seg_dists fused) then all_plans_ok := false;
      record_unfused_pair_refusals fused;
      List.iter (fun fs -> out_stages_rev := serialize_fused_stage fs :: !out_stages_rev) fused;
      dists := [ K.DistReplicated ];
      coq_stages := [];
      cur_buf := 0;
      prev_was_collective := false
    end
  in
  List.iteri
    (fun idx sj ->
       match sj with
       | JObj _ ->
       let sid = jstr_def "id" (Printf.sprintf "g_%d" idx) sj in
       let raw_kind_opt =
         match jget "kind" sj with
         | Some (JStr s) -> Some s
         | _ -> None
       in
       let raw_op = jstr_def "op" "" sj in
       let params = match jget "params" sj with Some p -> p | None -> JObj [] in
       Hashtbl.replace stage_table sid sj;
       (match raw_kind_opt with
        | None ->
          flush_segment ();
          has_unrecognized := true;
          refusals :=
            JObj
              [ ("stage", JStr sid);
                ("reason", JStr (Printf.sprintf "Missing or non-string stage 'kind' on stage '%s' (fail-closed)" sid)) ]
            :: !refusals;
          incr out_idx;
          out_stages_rev := sj :: !out_stages_rev
        | Some raw_kind ->
       let skind = String.lowercase_ascii (String.trim raw_kind) in
       match skind with
       | "fgsproducerpipe" | "fgsconsumerpipe" | "fgsmonoidring" | "fgsringonline" ->
         flush_segment ();
         let coll_op = jstr_def "collective" raw_op params in
         let rop_raw_opt = parse_stage_rop_raw sid sj params in
         let safe_ax = parse_fusion_dim sid sj params [ "dim"; "cat_dim" ] in
         let num_chunks = parse_num_chunks sid sj params in
         let roles, supports_in_kernel, region_tag = parse_compute_attrs sid sj params in
         let mode =
           if String.lowercase_ascii (String.trim (jstr_def "mode" "" sj)) = "modeinkernelregion"
           then K.ModeInKernelRegion
           else K.ModeDualStreamChunk
         in
         let rop_parsed =
           match rop_raw_opt with
           | Some s -> parse_gf_reduce_op_opt s
           | None -> None
         in
         (match parse_coll_kind coll_op, rop_parsed with
          | Some ck, Some rop ->
            let in_d, out_d = gf_coll_dist_pair ck safe_ax in
            let seg_dists, fgs =
              match skind with
              | "fgsproducerpipe" ->
                let seg_dists = [ K.DistReplicated; in_d; out_d ] in
                let prod =
                  { K.cts_stage_id = coq_string sid;
                    K.cts_rank = List.length roles;
                    K.cts_axis_roles = roles;
                    K.cts_supports_in_kernel = supports_in_kernel;
                    K.cts_region_tag = region_tag;
                    K.cts_in_buf = 0;
                    K.cts_out_buf = 1 }
                in
                let coll =
                  { K.gcd_id = coq_string (sid ^ "_coll");
                    K.gcd_kind = ck;
                    K.gcd_axis = safe_ax;
                    K.gcd_rop = rop;
                    K.gcd_num_chunks = num_chunks;
                    K.gcd_in_buf = 1;
                    K.gcd_out_buf = 2 }
                in
                (seg_dists, K.FgsProducerPipe (prod, coll, safe_ax, num_chunks, mode))
              | "fgsconsumerpipe" ->
                let seg_dists = [ in_d; out_d; K.DistReplicated ] in
                let coll =
                  { K.gcd_id = coq_string (sid ^ "_coll");
                    K.gcd_kind = ck;
                    K.gcd_axis = safe_ax;
                    K.gcd_rop = rop;
                    K.gcd_num_chunks = num_chunks;
                    K.gcd_in_buf = 0;
                    K.gcd_out_buf = 1 }
                in
                let cons =
                  { K.cts_stage_id = coq_string sid;
                    K.cts_rank = List.length roles;
                    K.cts_axis_roles = roles;
                    K.cts_supports_in_kernel = supports_in_kernel;
                    K.cts_region_tag = region_tag;
                    K.cts_in_buf = 1;
                    K.cts_out_buf = 2 }
                in
                (seg_dists, K.FgsConsumerPipe (coll, cons, safe_ax, num_chunks, mode))
              | _ ->
                let seg_dists = [ in_d; out_d; K.DistReplicated ] in
                let coll =
                  { K.gcd_id = coq_string (sid ^ "_coll");
                    K.gcd_kind = ck;
                    K.gcd_axis = safe_ax;
                    K.gcd_rop = rop;
                    K.gcd_num_chunks = num_chunks;
                    K.gcd_in_buf = 0;
                    K.gcd_out_buf = 1 }
                in
                let step =
                  { K.cts_stage_id = coq_string sid;
                    K.cts_rank = List.length roles;
                    K.cts_axis_roles = roles;
                    K.cts_supports_in_kernel = supports_in_kernel;
                    K.cts_region_tag = region_tag;
                    K.cts_in_buf = 1;
                    K.cts_out_buf = 2 }
                in
                (seg_dists, K.FgsMonoidRing (coll, step, safe_ax, safe_w))
            in
            let ok = K.generic_fusion_plan_ok safe_w seg_dists [ fgs ] in
            if not ok then begin
              all_plans_ok := false;
              refusals :=
                JObj
                  [ ("stage", JStr sid);
                    ("reason", JStr (Printf.sprintf "pre-fused stage '%s' (%s) rejected by GenericTileFusion.generic_fusion_plan_ok" sid raw_kind)) ]
                :: !refusals
            end;
            let src_stages =
              match jget "source_stages" sj with
              | Some (JArr _ as arr) -> arr
              | _ -> JArr [ JStr sid ]
            in
            incr out_idx;
            out_stages_rev :=
              JObj
                [ ("id", JStr sid);
                  ("kind", JStr (if skind = "fgsmonoidring" then "FgsRingOnline" else raw_kind));
                  ("op", JStr raw_op);
                  ("fusion_dim", JInt safe_ax);
                  ("reduce_op", JStr (gf_reduce_op_str rop));
                  ("region_kind", (match jget "region_kind" sj with Some v -> v | None -> JNull));
                  ("mode", JStr (gf_mode_str mode));
                  ("params", params);
                  ("source_stages", src_stages) ]
              :: !out_stages_rev
          | None, _ ->
            has_unrecognized := true;
            all_plans_ok := false;
            refusals :=
              JObj
                [ ("stage", JStr sid);
                  ("reason", JStr (Printf.sprintf "Unknown collective op '%s' in pre-fused stage '%s'" coll_op sid)) ]
              :: !refusals;
            incr out_idx;
            out_stages_rev := sj :: !out_stages_rev
          | _, None ->
            has_unrecognized := true;
            all_plans_ok := false;
            (match rop_raw_opt with
             | Some rop_raw ->
               refusals :=
                 JObj
                   [ ("stage", JStr sid);
                     ("reason", JStr (Printf.sprintf "Unknown reduce_op '%s' in pre-fused stage '%s'" rop_raw sid)) ]
                 :: !refusals
             | None -> ());
            incr out_idx;
            out_stages_rev := sj :: !out_stages_rev)
       | "gscollective" | "collective" ->
         let rop_raw_opt = parse_stage_rop_raw sid sj params in
         let rop_parsed =
           match rop_raw_opt with
           | Some s -> parse_gf_reduce_op_opt s
           | None -> None
         in
         (match parse_coll_kind raw_op, rop_parsed with
          | None, _ ->
            flush_segment ();
            has_unrecognized := true;
            refusals :=
              JObj
                [ ("stage", JStr sid);
                  ("reason", JStr (Printf.sprintf "Unknown collective op '%s' kept unfused (fail-closed)" raw_op)) ]
              :: !refusals;
            incr out_idx;
            out_stages_rev :=
              JObj
                [ ("id", JStr sid);
                  ("kind", JStr "GsCollective");
                  ("op", JStr raw_op);
                  ("fusion_dim", (match jget "fusion_dim" sj with Some v -> v | None -> JNull));
                  ("reduce_op", (match jget "reduce_op" sj with Some v -> v | None -> JNull));
                  ("region_kind", JNull);
                  ("mode", JStr "ModeUnfused");
                  ("params", params);
                  ("source_stages", JArr [ JStr sid ]) ]
              :: !out_stages_rev
          | _, None ->
            flush_segment ();
            has_unrecognized := true;
            let rop_label =
              match rop_raw_opt with
              | Some rop_raw ->
                refusals :=
                  JObj
                    [ ("stage", JStr sid);
                      ("reason", JStr (Printf.sprintf "Unknown reduce_op '%s' on collective '%s' (fail-closed)" rop_raw raw_op)) ]
                  :: !refusals;
                JStr rop_raw
              | None -> JNull
            in
            incr out_idx;
            out_stages_rev :=
              JObj
                [ ("id", JStr sid);
                  ("kind", JStr "GsCollective");
                  ("op", JStr raw_op);
                  ("fusion_dim", (match jget "fusion_dim" sj with Some v -> v | None -> JNull));
                  ("reduce_op", rop_label);
                  ("region_kind", JNull);
                  ("mode", JStr "ModeUnfused");
                  ("params", params);
                  ("source_stages", JArr [ JStr sid ]) ]
              :: !out_stages_rev
          | Some ck, Some rop ->
            let safe_ax = parse_fusion_dim sid sj params [ "cat_dim"; "gather_axis"; "dim" ] in
            let num_chunks = parse_num_chunks sid sj params in
            let in_d, out_d = gf_coll_dist_pair ck safe_ax in
            let in_b =
              if not !prev_was_collective then begin
                set_buf_dist !cur_buf in_d;
                !cur_buf
              end else if gf_coll_dist_compatible ck (get_buf_dist !cur_buf) then
                !cur_buf
              else
                alloc_buf in_d
            in
            let out_b = alloc_buf out_d in
            let coll =
              { K.gcd_id = coq_string sid;
                K.gcd_kind = ck;
                K.gcd_axis = safe_ax;
                K.gcd_rop = rop;
                K.gcd_num_chunks = num_chunks;
                K.gcd_in_buf = in_b;
                K.gcd_out_buf = out_b }
            in
            coq_stages := !coq_stages @ [ K.GsCollective coll ];
            cur_buf := out_b;
            prev_was_collective := true)
       | "gscompute" | "compute" ->
         (match jget "fusion_dim" sj with
          | None | Some JNull | Some (JInt _) -> ()
          | Some _ ->
            has_unrecognized := true;
            refusals :=
              JObj
                [ ("stage", JStr sid);
                  ("reason", JStr (Printf.sprintf "Non-integer 'fusion_dim' on compute stage '%s' (fail-closed)" sid)) ]
              :: !refusals);
         let roles, supports_in_kernel, region_tag = parse_compute_attrs sid sj params in
         let in_b = !cur_buf in
         let out_b = alloc_buf K.DistReplicated in
         let comp =
           { K.cts_stage_id = coq_string sid;
             K.cts_rank = List.length roles;
             K.cts_axis_roles = roles;
             K.cts_supports_in_kernel = supports_in_kernel;
             K.cts_region_tag = region_tag;
             K.cts_in_buf = in_b;
             K.cts_out_buf = out_b }
         in
         coq_stages := !coq_stages @ [ K.GsCompute comp ];
         cur_buf := out_b;
         prev_was_collective := false
       | "fgsunfused" ->
         flush_segment ();
         incr out_idx;
         out_stages_rev := sj :: !out_stages_rev
       | _ ->
         flush_segment ();
         has_unrecognized := true;
         refusals :=
           JObj
             [ ("stage", JStr sid);
               ("reason", JStr (Printf.sprintf "Unknown stage kind '%s' on stage '%s' (fail-closed)" raw_kind sid)) ]
           :: !refusals;
         incr out_idx;
         out_stages_rev := sj :: !out_stages_rev)
       | _ ->
         flush_segment ();
         has_unrecognized := true;
         refusals :=
           JObj
             [ ("stage", JStr (Printf.sprintf "stage_%d" idx));
               ("reason", JStr (Printf.sprintf "Stage entry at index %d is not a JSON object (fail-closed)" idx)) ]
           :: !refusals)
    raw_stages;
  flush_segment ();
  let plan_ok = (not !has_unrecognized) && !all_plans_ok in
  let out_stages = List.rev !out_stages_rev in
  let t1 = Unix.gettimeofday () in
  let resp =
    JObj
      [ ("status", JStr (if plan_ok then "verified" else "unverified"));
        ("pipeline_ok", JBool plan_ok);
        ("verified_by", JStr "Kcert.Analyses.collective.GenericTileFusion.fuse_generic_stages");
        ("elapsed_ms", JFloat ((t1 -. t0) *. 1000.0));
        ("stages", JArr out_stages);
        ("fusion_refusals", JArr (List.rev !refusals)) ]
  in
  Printf.printf "%s\n" (render_json resp)
  | _ ->
    let t1 = Unix.gettimeofday () in
    let resp =
      JObj
        [ ("status", JStr "unverified");
          ("pipeline_ok", JBool false);
          ("verified_by", JStr "Kcert.Analyses.collective.GenericTileFusion.fuse_generic_stages");
          ("elapsed_ms", JFloat ((t1 -. t0) *. 1000.0));
          ("stages", JArr []);
          ("fusion_refusals",
           JArr
             [ JObj
                 [ ("stage", JStr "<root>");
                   ("reason", JStr "Top-level JSON must be an object (fail-closed)") ] ]) ]
    in
    Printf.printf "%s\n" (render_json resp)

let parse_flag_kv (args : string list) : (string * string) list =
  let rec go acc = function
    | [] -> List.rev acc
    | flag :: value :: rest when String.length flag > 2 && String.sub flag 0 2 = "--" ->
      go ((flag, value) :: acc) rest
    | other :: _ ->
      Printf.eprintf "Error: unexpected argument '%s'\n%s" other usage_text;
      exit 2
  in
  go [] args

let validate_flags (allowed : string list) (kvs : (string * string) list) : unit =
  List.iter
    (fun (flag, _) ->
       if not (List.mem flag allowed) then begin
         Printf.eprintf "Error: unknown flag '%s' (allowed: %s)\n%s"
           flag (String.concat ", " allowed) usage_text;
         exit 2
       end)
    kvs

let require_flag (kvs : (string * string) list) (name : string) : string =
  match List.assoc_opt name kvs with
  | Some v -> v
  | None ->
    Printf.eprintf "Error: missing required flag %s\n%s" name usage_text;
    exit 2

let opt_flag (kvs : (string * string) list) (name : string) (def : string) : string =
  match List.assoc_opt name kvs with
  | Some v -> v
  | None -> def

let ibgda_common_flags = [ "--world-size"; "--blocks"; "--threads"; "--arch" ]

let run_emit_ibgda ?(argument_abi = abi_ibgda) (extra_flags : string list) (args : string list)
    (build : (string * string) list -> int -> int -> int -> string * (unit -> K.mgpu_compile_label * K.string * string)) =
  let kvs = parse_flag_kv args in
  validate_flags (ibgda_common_flags @ extra_flags) kvs;
  let w = parse_nonneg "world-size" (require_flag kvs "--world-size") in
  let blocks = parse_nonneg "blocks" (opt_flag kvs "--blocks" "1") in
  let threads = parse_nonneg "threads" (opt_flag kvs "--threads" "256") in
  let arch = opt_flag kvs "--arch" "sm_80" in
  let profile = if arch = "sm_90" || arch = "sm_90a" then "h100@v0" else "a100@v0" in
  let entry_point, compile_fn = build kvs w blocks threads in
  run_timed_emit
    ~target_arch:arch ~target_profile:profile
    ~entry_point ~argument_abi
    ~blocks ~threads ~cooperative:false ~requires_coresidency:false
    ~max_ep_per_launch:1 ~num_channels:w
    compile_fn

let run_emit_ibgda_bytes ?(argument_abi = abi_ibgda) entry_point fn args =
  run_emit_ibgda ~argument_abi [ "--bytes" ] args (fun kvs w blocks threads ->
    let nbytes = parse_nonneg "bytes" (require_flag kvs "--bytes") in
    (entry_point, fun () -> of_ckir (fn w nbytes blocks threads)))

let run_emit_ibgda_allreduce args =
  run_emit_ibgda [ "--elems"; "--dtype"; "--op"; "--fp16-max" ] args (fun kvs w blocks threads ->
    let nelems = parse_nonneg "elems" (require_flag kvs "--elems") in
    let dt = parse_ckir_dtype (require_flag kvs "--dtype") in
    let rop = parse_ckir_reduce_op (require_flag kvs "--op") in
    let fp16_max = parse_int "fp16-max" (opt_flag kvs "--fp16-max" "32768") in
    let entry = "kcert_ibgda_allreduce_" ^ ckir_dtype_tag_str dt ^ "_" ^ ckir_rop_tag_str rop in
    (entry, fun () -> of_ckir (K.ckir_ibgda_allreduce_typed_labelled w nelems dt rop (z_of_int fp16_max) blocks threads)))

let run_emit_ibgda_reducescatter args =
  run_emit_ibgda [ "--elems"; "--dtype"; "--op"; "--fp16-max" ] args (fun kvs w blocks threads ->
    let nelems = parse_nonneg "elems" (require_flag kvs "--elems") in
    let dt = parse_ckir_dtype (require_flag kvs "--dtype") in
    let rop = parse_ckir_reduce_op (require_flag kvs "--op") in
    let fp16_max = parse_int "fp16-max" (opt_flag kvs "--fp16-max" "32768") in
    let entry = "kcert_ibgda_reducescatter_" ^ ckir_dtype_tag_str dt ^ "_" ^ ckir_rop_tag_str rop in
    (entry, fun () -> of_ckir (K.ckir_ibgda_reducescatter_typed_labelled w nelems dt rop (z_of_int fp16_max) blocks threads)))

let run_emit_ibgda_p2p_exchange_bytes args =
  run_emit_ibgda_bytes ~argument_abi:abi_ibgda_p2p
    "kcert_ibgda_p2p_exchange_bytes" K.ckir_ibgda_p2p_exchange_bytes_labelled args

let run_check_negatives () =
  let default_rank _ _ ep = if ep > 0 then ep - 1 else 0 in
  let negatives =
    [ ("bad_gpu_scope_proto", K.bad_gpu_scope_proto);
      ("bad_unsettled_proto", K.bad_unsettled_proto);
      ("bad_unfenced_async_proto", K.bad_unfenced_async_proto);
      ("bad_aba_epoch_proto", K.bad_aba_epoch_proto);
      ("bad_no_exit_bracket_proto", K.bad_no_exit_bracket_proto);
      ("bad_cyclic_deadlock_proto", K.bad_cyclic_deadlock_proto);
      ("bad_cross_gpu_rw_race_proto", K.bad_cross_gpu_rw_race_proto);
      ("bad_sync_after_async_proto", K.bad_sync_after_async_proto);
      ("bad_wrong_channel_settle_proto", K.bad_wrong_channel_settle_proto);
      ("bad_push_peer_touch_race_proto", K.bad_push_peer_touch_race_proto);
      ("bad_push_waw_race_proto", K.bad_push_waw_race_proto);
      ("bad_w3_mixed_push_pull_proto", K.bad_w3_mixed_push_pull_proto) ]
  in
  let ckir_negatives =
    [ ("ckir_neg_ibgda_missing_quiet", K.ckir_neg_ibgda_missing_quiet);
      ("ckir_neg_ibgda_generic_fence_not_quiet", K.ckir_neg_ibgda_generic_fence_not_quiet) ]
  in
  let mk_hld bank ep syncs stream cov ev co =
    { K.hld_bank = bank;
      K.hld_epoch_base = ep;
      K.hld_num_syncs = syncs;
      K.hld_stream = stream;
      K.hld_covers_all_ranks = cov;
      K.hld_stream_event_from_prev = ev;
      K.hld_has_copyout = co }
  in
  let stream_negatives =
    [ ("host_stream_neg_single_bank", 1,
       [ mk_hld 0 0 1 0 true false true;
         mk_hld 0 1 1 0 true false true ]);
      ("host_stream_neg_unbridged_stream_switch", 2,
       [ mk_hld 0 0 1 0 true false true;
         mk_hld 1 1 1 1 true false true;
         mk_hld 0 2 1 1 true false true ]);
      ("host_stream_neg_missing_barrier", 2,
       [ mk_hld 0 0 1 0 true false true;
         mk_hld 1 1 0 0 true false true;
         mk_hld 0 1 1 0 true false true ]);
      ("host_stream_neg_epoch_reuse", 2,
       [ mk_hld 0 0 2 0 true false true;
         mk_hld 1 1 1 0 true false true ]) ]
  in
  let mk_dso_desc local_slot sym_bank epoch_base num_syncs comp_stream comm_stream
      covers_all_ranks has_ready_event has_done_event comp_fifo_from_prev comm_fifo_from_prev =
    { K.dcd_local_slot = local_slot;
      K.dcd_sym_bank = sym_bank;
      K.dcd_epoch_base = epoch_base;
      K.dcd_num_syncs = num_syncs;
      K.dcd_comp_stream = comp_stream;
      K.dcd_comm_stream = comm_stream;
      K.dcd_covers_all_ranks = covers_all_ranks;
      K.dcd_has_ready_event = has_ready_event;
      K.dcd_has_done_event = has_done_event;
      K.dcd_comp_fifo_from_prev = comp_fifo_from_prev;
      K.dcd_comm_fifo_from_prev = comm_fifo_from_prev }
  in
  let generic_fusion_and_dso_negatives : (string * (unit -> bool)) list =
    [ ( "gf_neg_coupled_axis_producer", fun () ->
        K.can_fuse_producer_pipe 8 K.gf_example_dists K.gf_rmsnorm_coupled K.gf_rs_hidden K.ModeInKernelRegion
        || K.can_fuse_producer_pipe 8 K.gf_example_dists K.gf_rmsnorm_coupled K.gf_rs_hidden K.ModeDualStreamChunk );
      ( "gf_neg_coupled_axis_consumer", fun () ->
        K.can_fuse_consumer_pipe 8 K.gf_example_dists K.gf_ag_kdim K.gf_gemm_kdim_hom K.ModeDualStreamChunk
        || K.can_fuse_consumer_pipe 8 K.gf_example_dists K.gf_ag_kdim K.gf_gemm_kdim_coupled K.ModeDualStreamChunk );
      ( "gf_neg_mismatched_hom_op", fun () ->
        K.can_fuse_producer_pipe 8 K.gf_example_dists K.gf_gemm_row_sum K.gf_ar_max K.ModeInKernelRegion
        || K.can_fuse_producer_pipe 8 K.gf_example_dists K.gf_gemm_row_sum K.gf_ar_max K.ModeDualStreamChunk );
      ( "gf_neg_non_commutative_monoid_ring", fun () ->
        K.can_fuse_monoid_ring 8 K.gf_example_dists K.gf_p2p_ring K.gf_deltanet_noncomm_scan );
      ( "dso_neg_missing_ready_event", fun () ->
        K.dual_stream_plan_ok 2 2
          [ mk_dso_desc 0 0 0 1 10 20 true false true false false;
            mk_dso_desc 1 1 1 1 10 20 true true true false false ] );
      ( "dso_neg_missing_done_wait", fun () ->
        K.dual_stream_plan_ok 2 2
          [ mk_dso_desc 0 0 0 1 10 20 true true false false false;
            mk_dso_desc 1 1 1 1 10 20 true true true false false ] );
      ( "gep_neg_u32_wrap_rejected", fun () ->
        K.graph_epoch_plan_ok 8 4 2 51 100 true );
      ( "gep_neg_non_exclusive_slot_rejected", fun () ->
        K.graph_epoch_plan_ok 8 4 2 10 100 false );
      ( "gep_neg_zero_stride_rejected", fun () ->
        K.graph_epoch_plan_ok 8 4 0 10 100 true );
      ( "mm_neg_multicast_unsupported_rejected", fun () ->
        K.ckir_multimem_p_m3_ok (mk_mm_spec 8 4096 16 256 K.CkBF16 0 false true true) );
      ( "mm_neg_missing_pre_barrier_rejected", fun () ->
        K.ckir_multimem_p_m3_ok (mk_mm_spec 8 4096 16 256 K.CkBF16 0 true false true) );
      ( "mm_neg_missing_post_barrier_rejected", fun () ->
        K.ckir_multimem_p_m3_ok (mk_mm_spec 8 4096 16 256 K.CkBF16 0 true true false) );
      ( "mm_neg_fp16_overflow_rejected", fun () ->
        K.ckir_multimem_p_m3_ok (mk_mm_spec 8 4096 16 256 K.CkF16 8188 true true true) ) ]
  in
  let items =
    List.map
      (fun (name, proto) ->
         let t0 = Unix.gettimeofday () in
         let accepted = K.mgpu_protocol_ok default_rank proto in
         let t1 = Unix.gettimeofday () in
         let elapsed_ms = (t1 -. t0) *. 1000.0 in
         Printf.sprintf
           "  {\"name\": %s, \"rejected\": %b, \"elapsed_ms\": %.6f}"
           (json_escape name) (not accepted) elapsed_ms)
      negatives
    @ List.map
        (fun (name, prog) ->
           let t0 = Unix.gettimeofday () in
           let accepted = K.ckir_ok prog in
           let t1 = Unix.gettimeofday () in
           let elapsed_ms = (t1 -. t0) *. 1000.0 in
           Printf.sprintf
             "  {\"name\": %s, \"rejected\": %b, \"elapsed_ms\": %.6f}"
             (json_escape name) (not accepted) elapsed_ms)
        ckir_negatives
    @ List.map
        (fun (name, nbanks, plan) ->
           let t0 = Unix.gettimeofday () in
           let accepted = K.host_stream_plan_ok nbanks plan in
           let t1 = Unix.gettimeofday () in
           let elapsed_ms = (t1 -. t0) *. 1000.0 in
           Printf.sprintf
             "  {\"name\": %s, \"rejected\": %b, \"elapsed_ms\": %.6f}"
             (json_escape name) (not accepted) elapsed_ms)
        stream_negatives
    @ List.map
        (fun (name, check_fn) ->
           let t0 = Unix.gettimeofday () in
           let accepted = check_fn () in
           let t1 = Unix.gettimeofday () in
           let elapsed_ms = (t1 -. t0) *. 1000.0 in
           Printf.sprintf
             "  {\"name\": %s, \"rejected\": %b, \"elapsed_ms\": %.6f}"
             (json_escape name) (not accepted) elapsed_ms)
        generic_fusion_and_dso_negatives
  in
  Printf.printf "[\n%s\n]\n" (String.concat ",\n" items)

let run_verify_pipelines () =
  let t0 = Unix.gettimeofday () in
  let ok = K.sharded_pipeline_ok K.gemm_allreduce_rmsnorm_sharded_pipeline in
  let t1 = Unix.gettimeofday () in
  Printf.printf
    "[\n  {\"name\": \"gemm_allreduce_rmsnorm_sharded_pipeline\", \"verified\": %b, \"elapsed_ms\": %.6f}\n]\n"
    ok ((t1 -. t0) *. 1000.0)

let () =
  let argv = Array.to_list Sys.argv in
  match argv with
  | [ _; "--help" ] | [ _; "-h" ] ->
    Printf.printf "%s" usage_text
  | _ :: "compile" :: rest -> run_compile rest
  | _ :: "emit-ibgda-allgather-bytes" :: rest ->
    run_emit_ibgda_bytes "kcert_ibgda_allgather_bytes" K.ckir_ibgda_allgather_bytes_labelled rest
  | _ :: "emit-ibgda-allreduce" :: rest -> run_emit_ibgda_allreduce rest
  | _ :: "emit-ibgda-reducescatter" :: rest -> run_emit_ibgda_reducescatter rest
  | _ :: "emit-ibgda-alltoall-bytes" :: rest ->
    run_emit_ibgda_bytes "kcert_ibgda_alltoall_bytes" K.ckir_ibgda_alltoall_bytes_labelled rest
  | _ :: "emit-ibgda-p2p-exchange-bytes" :: rest -> run_emit_ibgda_p2p_exchange_bytes rest
  | [ _; "compile-ir" ] -> run_compile_ir ()
  | [ _; "compile-pipeline" ] -> run_compile_pipeline ()
  | [ _; "fuse-generic-ir" ] -> run_fuse_generic_ir ()
  | [ _; "check-negatives" ] -> run_check_negatives ()
  | [ _; "verify-pipelines" ] -> run_verify_pipelines ()
  | _ ->
    Printf.eprintf "%s" usage_text;
    exit 2
