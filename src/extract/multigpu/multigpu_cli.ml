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
  | "bf16" | "bfloat16" -> K.CkBF16
  | "f16" | "float16" -> K.CkF16
  | "i32" | "int32" -> K.CkI32
  | "i64" | "int64" -> K.CkI64
  | "bytes" | "raw_bytes" | "u8" -> K.CkRawBytes
  | _ ->
    Printf.eprintf "Error: unsupported dtype: %s (expected f32|bf16|f16|i32|i64)\n" s;
    exit 2

let parse_ckir_reduce_op (s : string) : K.ckir_reduce_op =
  match String.lowercase_ascii s with
  | "sum" | "add" -> K.CkSum
  | "max" -> K.CkMax
  | "min" -> K.CkMin
  | _ ->
    Printf.eprintf "Error: unsupported reduce_op: %s (expected sum|max|min)\n" s;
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

let emit_compile_json =
  emit_compile_json_for_target ~target_arch:"sm_80" ~target_profile:"a100@v0"

let usage_text =
  "Usage:\n"
  ^ "  multigpu_core compile twoshot_allreduce <W> <N> <blocks> <threads>\n"
  ^ "  multigpu_core compile tp_gemm_reducescatter <W> <M> <N> <K> <BM> <BN> <BK> <blocks>\n"
  ^ "  multigpu_core compile tp_gemm_reducescatter_tf32 <W> <M> <N> <K> <BM> <BN> <BK> <blocks>\n"
  ^ "  multigpu_core compile tp_gemm_rs_tf32_bk32 <W> <M> <N> <K> <BM> <BN> <blocks>\n"
  ^ "  multigpu_core compile tp_allgather_gemm_tf32 <W> <M> <N> <K> <BM> <BN> <BK> <blocks>\n"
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
  ^ "  multigpu_core emit-ibgda-allgather-bytes --world-size <W> --bytes <N> [--blocks <B> --threads <T>]\n"
  ^ "  multigpu_core emit-ibgda-allreduce --world-size <W> --elems <N> --dtype <DT> --op <OP> [--fp16-max <M> --blocks <B> --threads <T>]\n"
  ^ "  multigpu_core emit-ibgda-alltoall-bytes --world-size <W> --bytes <N> [--blocks <B> --threads <T>]\n"
  ^ "  multigpu_core compile-ir  (reads JSON CKIR spec from stdin)\n"
  ^ "  multigpu_core compile-pipeline  (reads JSON ShardedPipelineProgram from stdin)\n"
  ^ "  multigpu_core check-negatives\n"
  ^ "  multigpu_core verify-pipelines\n"

let run_compile (args : string list) =
  match args with
  | [ "twoshot_allreduce"; w_s; n_s; blocks_s; threads_s ] ->
    let w = parse_nonneg "W" w_s in
    let n = parse_nonneg "N" n_s in
    let blocks = parse_nonneg "blocks" blocks_s in
    let threads = parse_nonneg "threads" threads_s in
    let t0 = Unix.gettimeofday () in
    let label, mlir_coq = K.twoshot_allreduce_labelled_text w n blocks threads in
    let manifest_json = native_string (K.twoshot_allreduce_sync_manifest_json w blocks) in
    let t1 = Unix.gettimeofday () in
    emit_compile_json
      ~entry_point:"kcert_twoshot_allreduce_f32"
      ~argument_abi:[ "pointer"; "pointer"; "pointer"; "pointer"; "i32"; "i32" ]
      ~grid_dim:[ blocks; 1; 1 ]
      ~block_dim:[ threads; 1; 1 ]
      ~cooperative:(blocks > 1)
      ~requires_coresidency:true
      ~dynamic_smem_bytes:0
      ~max_ep_per_launch:2
      ~num_channels:1
      ~elapsed_ms:((t1 -. t0) *. 1000.0)
      ~label
      ~mlir_coq
      ~manifest_json
  | [ "tp_gemm_reducescatter"; w_s; m_s; n_s; k_s; bm_s; bn_s; bk_s; blocks_s ] ->
    let w = parse_nonneg "W" w_s in
    let m = parse_nonneg "M" m_s in
    let n = parse_nonneg "N" n_s in
    let k = parse_nonneg "K" k_s in
    let bm = parse_nonneg "BM" bm_s in
    let bn = parse_nonneg "BN" bn_s in
    let bk = parse_nonneg "BK" bk_s in
    let blocks = parse_nonneg "blocks" blocks_s in
    let t0 = Unix.gettimeofday () in
    let label, mlir_coq = K.tp_gemm_reducescatter_labelled_text w m n k bm bn bk blocks in
    let manifest_json = native_string (K.tp_gemm_reducescatter_sync_manifest_json w) in
    let t1 = Unix.gettimeofday () in
    emit_compile_json
      ~entry_point:"kcert_tp_gemm_reducescatter_f32"
      ~argument_abi:[ "pointer"; "pointer"; "pointer"; "pointer"; "pointer"; "i32"; "i32" ]
      ~grid_dim:[ blocks; 1; 1 ]
      ~block_dim:[ 128; 1; 1 ]
      ~cooperative:false
      ~requires_coresidency:true
      ~dynamic_smem_bytes:0
      ~max_ep_per_launch:2
      ~num_channels:(if bm > 0 && bn > 0 then 2 * (m / bm) * (n / bn) else 1)
      ~elapsed_ms:((t1 -. t0) *. 1000.0)
      ~label
      ~mlir_coq
      ~manifest_json
  | [ "tp_gemm_reducescatter_tf32"; w_s; m_s; n_s; k_s; bm_s; bn_s; bk_s; blocks_s ] ->
    let w = parse_nonneg "W" w_s in
    let m = parse_nonneg "M" m_s in
    let n = parse_nonneg "N" n_s in
    let k = parse_nonneg "K" k_s in
    let bm = parse_nonneg "BM" bm_s in
    let bn = parse_nonneg "BN" bn_s in
    let bk = parse_nonneg "BK" bk_s in
    let blocks = parse_nonneg "blocks" blocks_s in
    let threads = if bm = 128 then 256 else 128 in
    let t0 = Unix.gettimeofday () in
    let label, mlir_coq = K.tp_gemm_reducescatter_tf32_labelled_text w m n k bm bn bk blocks in
    let manifest_json = native_string (K.tp_gemm_reducescatter_tf32_sync_manifest_json w) in
    let t1 = Unix.gettimeofday () in
    emit_compile_json
      ~entry_point:"kcert_tp_gemm_reducescatter_tf32"
      ~argument_abi:[ "pointer"; "pointer"; "pointer"; "pointer"; "pointer"; "i32"; "i32" ]
      ~grid_dim:[ blocks; 1; 1 ]
      ~block_dim:[ threads; 1; 1 ]
      ~cooperative:false
      ~requires_coresidency:true
      ~dynamic_smem_bytes:0
      ~max_ep_per_launch:2
      ~num_channels:(if bm > 0 && bn > 0 then 2 * (m / bm) * (n / bn) else 1)
      ~elapsed_ms:((t1 -. t0) *. 1000.0)
      ~label
      ~mlir_coq
      ~manifest_json
  | [ "tp_gemm_rs_tf32_bk32"; w_s; m_s; n_s; k_s; bm_s; bn_s; blocks_s ] ->
    let w = parse_nonneg "W" w_s in
    let m = parse_nonneg "M" m_s in
    let n = parse_nonneg "N" n_s in
    let k = parse_nonneg "K" k_s in
    let bm = parse_nonneg "BM" bm_s in
    let bn = parse_nonneg "BN" bn_s in
    let blocks = parse_nonneg "blocks" blocks_s in
    let threads = K.bk32_threads bm bn in
    let smem_bytes = K.bk32_smem_bytes bm bn in
    let t0 = Unix.gettimeofday () in
    let label, mlir_coq = K.tp_gemm_rs_tf32_bk32_labelled_text w m n k bm bn blocks in
    let manifest_json = native_string (K.tp_gemm_rs_tf32_bk32_sync_manifest_json w) in
    let t1 = Unix.gettimeofday () in
    emit_compile_json
      ~entry_point:"kcert_tp_gemm_reducescatter_tf32_bk32"
      ~argument_abi:[ "pointer"; "pointer"; "pointer"; "pointer"; "pointer"; "i32"; "i32" ]
      ~grid_dim:[ blocks; 1; 1 ]
      ~block_dim:[ threads; 1; 1 ]
      ~cooperative:false
      ~requires_coresidency:true
      ~dynamic_smem_bytes:smem_bytes
      ~max_ep_per_launch:2
      ~num_channels:(if bm > 0 && bn > 0 then 2 * (m / bm) * (n / bn) else 1)
      ~elapsed_ms:((t1 -. t0) *. 1000.0)
      ~label
      ~mlir_coq
      ~manifest_json
  | [ "tp_allgather_gemm_tf32"; w_s; m_s; n_s; k_s; bm_s; bn_s; bk_s; blocks_s ] ->
    let w = parse_nonneg "W" w_s in
    let m = parse_nonneg "M" m_s in
    let n = parse_nonneg "N" n_s in
    let k = parse_nonneg "K" k_s in
    let bm = parse_nonneg "BM" bm_s in
    let bn = parse_nonneg "BN" bn_s in
    let bk = parse_nonneg "BK" bk_s in
    let blocks = parse_nonneg "blocks" blocks_s in
    let threads = K.bk32_threads bm bn in
    let smem_bytes = K.bk32_smem_bytes bm bn in
    let t0 = Unix.gettimeofday () in
    let label, mlir_coq = K.tp_allgather_gemm_tf32_labelled_text w m n k bm bn bk blocks in
    let manifest_json = native_string (K.tp_allgather_gemm_tf32_sync_manifest_json w) in
    let t1 = Unix.gettimeofday () in
    emit_compile_json
      ~entry_point:"kcert_tp_allgather_gemm_tf32"
      ~argument_abi:[ "pointer"; "pointer"; "pointer"; "pointer"; "pointer"; "i32"; "i32" ]
      ~grid_dim:[ blocks; 1; 1 ]
      ~block_dim:[ threads; 1; 1 ]
      ~cooperative:false
      ~requires_coresidency:true
      ~dynamic_smem_bytes:smem_bytes
      ~max_ep_per_launch:2
      ~num_channels:(if bm > 0 then 2 * (m / bm) else 1)
      ~elapsed_ms:((t1 -. t0) *. 1000.0)
      ~label
      ~mlir_coq
      ~manifest_json
  | [ "tp_gemm_allreduce_rmsnorm_tf32"; w_s; m_s; n_s; k_s; blocks_s ] ->
    let w = parse_nonneg "W" w_s in
    let m = parse_nonneg "M" m_s in
    let n = parse_nonneg "N" n_s in
    let k = parse_nonneg "K" k_s in
    let blocks = parse_nonneg "blocks" blocks_s in
    let bm = K.rmsnorm_bm w m n in
    let bn = K.rmsnorm_bn w m n in
    let threads = K.bk32_threads bm bn in
    let smem_bytes = K.rmsnorm_smem_bytes w m n in
    let t0 = Unix.gettimeofday () in
    let label, mlir_coq = K.tp_gemm_allreduce_rmsnorm_tf32_labelled_text w m n k blocks in
    let manifest_json = native_string (K.tp_gemm_allreduce_rmsnorm_tf32_sync_manifest_json w blocks) in
    let t1 = Unix.gettimeofday () in
    emit_compile_json
      ~entry_point:"kcert_tp_gemm_allreduce_rmsnorm_tf32"
      ~argument_abi:[ "pointer"; "pointer"; "pointer"; "pointer"; "pointer"; "pointer"; "f32"; "i32"; "i32" ]
      ~grid_dim:[ blocks; 1; 1 ]
      ~block_dim:[ threads; 1; 1 ]
      ~cooperative:(blocks > 1)
      ~requires_coresidency:true
      ~dynamic_smem_bytes:smem_bytes
      ~max_ep_per_launch:2
      ~num_channels:1
      ~elapsed_ms:((t1 -. t0) *. 1000.0)
      ~label
      ~mlir_coq
      ~manifest_json
  | [ "ring_allgather"; w_s; n_s; blocks_s; threads_s ] ->
    let w = parse_nonneg "W" w_s in
    let n = parse_nonneg "N" n_s in
    let blocks = parse_nonneg "blocks" blocks_s in
    let threads = parse_nonneg "threads" threads_s in
    let t0 = Unix.gettimeofday () in
    let label, mlir_coq = K.ring_allgather_labelled_text w n blocks threads in
    let manifest_json = native_string (K.ring_allgather_sync_manifest_json w blocks) in
    let t1 = Unix.gettimeofday () in
    emit_compile_json
      ~entry_point:"kcert_ring_allgather_f32"
      ~argument_abi:[ "pointer"; "pointer"; "pointer"; "i32"; "i32" ]
      ~grid_dim:[ blocks; 1; 1 ]
      ~block_dim:[ threads; 1; 1 ]
      ~cooperative:(blocks > 1)
      ~requires_coresidency:true
      ~dynamic_smem_bytes:0
      ~max_ep_per_launch:(if w = 2 then 1 else w)
      ~num_channels:1
      ~elapsed_ms:((t1 -. t0) *. 1000.0)
      ~label
      ~mlir_coq
      ~manifest_json
  | [ "hopper_tma_twoshot_allreduce_f32"; w_s; n_s; blocks_s; threads_s ] ->
    let w = parse_nonneg "W" w_s in
    let n = parse_nonneg "N" n_s in
    let blocks = parse_nonneg "blocks" blocks_s in
    let threads = parse_nonneg "threads" threads_s in
    let t0 = Unix.gettimeofday () in
    let label, mlir_coq = K.hopper_tma_twoshot_allreduce_f32_labelled_text w n blocks threads in
    let manifest_json = native_string (K.hopper_tma_twoshot_allreduce_f32_sync_manifest_json w blocks) in
    let t1 = Unix.gettimeofday () in
    emit_compile_json_for_target
      ~target_arch:"sm_90a"
      ~target_profile:"h100@v0"
      ~entry_point:"kcert_hopper_tma_twoshot_allreduce_f32"
      ~argument_abi:[ "pointer"; "pointer"; "pointer"; "pointer"; "i32"; "i32" ]
      ~grid_dim:[ blocks; 1; 1 ]
      ~block_dim:[ threads; 1; 1 ]
      ~cooperative:(blocks > 1)
      ~requires_coresidency:true
      ~dynamic_smem_bytes:0
      ~max_ep_per_launch:2
      ~num_channels:1
      ~elapsed_ms:((t1 -. t0) *. 1000.0)
      ~label
      ~mlir_coq
      ~manifest_json
  | [ "hopper_wgmma_gemm_reducescatter_bf16"; w_s; m_s; n_s; k_s; blocks_s ] ->
    let w = parse_nonneg "W" w_s in
    let m = parse_nonneg "M" m_s in
    let n = parse_nonneg "N" n_s in
    let k = parse_nonneg "K" k_s in
    let blocks = parse_nonneg "blocks" blocks_s in
    let t0 = Unix.gettimeofday () in
    let label, mlir_coq = K.hopper_wgmma_gemm_reducescatter_bf16_labelled_text w m n k blocks in
    let manifest_json = native_string (K.hopper_wgmma_gemm_reducescatter_bf16_sync_manifest_json w) in
    let t1 = Unix.gettimeofday () in
    emit_compile_json_for_target
      ~target_arch:"sm_90a"
      ~target_profile:"h100@v0"
      ~entry_point:"kcert_hopper_wgmma_gemm_reducescatter_bf16"
      ~argument_abi:[ "pointer"; "pointer"; "pointer"; "pointer"; "pointer"; "i32"; "i32" ]
      ~grid_dim:[ blocks; 1; 1 ]
      ~block_dim:[ 128; 1; 1 ]
      ~cooperative:false
      ~requires_coresidency:true
      ~dynamic_smem_bytes:8192
      ~max_ep_per_launch:2
      ~num_channels:(2 * (m / 64) * (n / 64))
      ~elapsed_ms:((t1 -. t0) *. 1000.0)
      ~label
      ~mlir_coq
      ~manifest_json
  | [ "twoshot_allreduce_bf16"; w_s; n_s; blocks_s; threads_s ] ->
    let w = parse_nonneg "W" w_s in
    let n = parse_nonneg "N" n_s in
    let blocks = parse_nonneg "blocks" blocks_s in
    let threads = parse_nonneg "threads" threads_s in
    let t0 = Unix.gettimeofday () in
    let label, mlir_coq = K.twoshot_allreduce_bf16_labelled_text w n blocks threads in
    let manifest_json = native_string (K.twoshot_allreduce_bf16_sync_manifest_json w blocks) in
    let t1 = Unix.gettimeofday () in
    emit_compile_json
      ~entry_point:"kcert_twoshot_allreduce_bf16"
      ~argument_abi:[ "pointer"; "pointer"; "pointer"; "pointer"; "i32"; "i32" ]
      ~grid_dim:[ blocks; 1; 1 ]
      ~block_dim:[ threads; 1; 1 ]
      ~cooperative:(blocks > 1)
      ~requires_coresidency:true
      ~dynamic_smem_bytes:0
      ~max_ep_per_launch:2
      ~num_channels:1
      ~elapsed_ms:((t1 -. t0) *. 1000.0)
      ~label
      ~mlir_coq
      ~manifest_json
  | [ "twoshot_allreduce_f16"; w_s; n_s; blocks_s; threads_s; max_abs_s ] ->
    let w = parse_nonneg "W" w_s in
    let n = parse_nonneg "N" n_s in
    let blocks = parse_nonneg "blocks" blocks_s in
    let threads = parse_nonneg "threads" threads_s in
    let max_abs = parse_int "max_abs_sum" max_abs_s in
    let t0 = Unix.gettimeofday () in
    let label, mlir_coq = K.twoshot_allreduce_f16_labelled_text w n blocks threads (z_of_int max_abs) in
    let manifest_json = native_string (K.twoshot_allreduce_f16_sync_manifest_json w blocks) in
    let t1 = Unix.gettimeofday () in
    emit_compile_json
      ~entry_point:"kcert_twoshot_allreduce_f16"
      ~argument_abi:[ "pointer"; "pointer"; "pointer"; "pointer"; "i32"; "i32" ]
      ~grid_dim:[ blocks; 1; 1 ]
      ~block_dim:[ threads; 1; 1 ]
      ~cooperative:(blocks > 1)
      ~requires_coresidency:true
      ~dynamic_smem_bytes:0
      ~max_ep_per_launch:2
      ~num_channels:1
      ~elapsed_ms:((t1 -. t0) *. 1000.0)
      ~label
      ~mlir_coq
      ~manifest_json
  | [ "tree_allreduce_f32"; w_s; n_s; blocks_s; threads_s ] ->
    let w = parse_nonneg "W" w_s in
    let n = parse_nonneg "N" n_s in
    let blocks = parse_nonneg "blocks" blocks_s in
    let threads = parse_nonneg "threads" threads_s in
    let rounds = if w <= 2 then 1 else if w <= 4 then 2 else 3 in
    let t0 = Unix.gettimeofday () in
    let label, mlir_coq = K.tree_allreduce_f32_labelled_text w n blocks threads in
    let manifest_json = native_string (K.tree_allreduce_f32_sync_manifest_json w blocks) in
    let t1 = Unix.gettimeofday () in
    emit_compile_json
      ~entry_point:"kcert_tree_allreduce_f32"
      ~argument_abi:[ "pointer"; "pointer"; "pointer"; "pointer"; "i32"; "i32" ]
      ~grid_dim:[ blocks; 1; 1 ]
      ~block_dim:[ threads; 1; 1 ]
      ~cooperative:(blocks > 1)
      ~requires_coresidency:true
      ~dynamic_smem_bytes:0
      ~max_ep_per_launch:(rounds + 1)
      ~num_channels:1
      ~elapsed_ms:((t1 -. t0) *. 1000.0)
      ~label
      ~mlir_coq
      ~manifest_json
  | [ "moe_alltoall_f32"; w_s; max_tok_s; hidden_s; blocks_s; threads_s ] ->
    let w = parse_nonneg "W" w_s in
    let max_tok = parse_nonneg "max_tokens" max_tok_s in
    let hidden = parse_nonneg "hidden_dim" hidden_s in
    let blocks = parse_nonneg "blocks" blocks_s in
    let threads = parse_nonneg "threads" threads_s in
    let t0 = Unix.gettimeofday () in
    let label, mlir_coq = K.moe_alltoall_f32_labelled_text w max_tok hidden blocks threads in
    let manifest_json = native_string (K.moe_alltoall_f32_sync_manifest_json w blocks) in
    let t1 = Unix.gettimeofday () in
    emit_compile_json
      ~entry_point:"kcert_moe_alltoall_f32"
      ~argument_abi:[ "pointer"; "pointer"; "pointer"; "pointer"; "pointer"; "pointer"; "i32"; "i32" ]
      ~grid_dim:[ blocks; 1; 1 ]
      ~block_dim:[ threads; 1; 1 ]
      ~cooperative:(blocks > 1)
      ~requires_coresidency:true
      ~dynamic_smem_bytes:0
      ~max_ep_per_launch:1
      ~num_channels:1
      ~elapsed_ms:((t1 -. t0) *. 1000.0)
      ~label
      ~mlir_coq
      ~manifest_json
  (* Phase 7 Generic CollectiveIrPrinter subcommands *)
  | [ "allgather_bytes"; w_s; total_b_s; blocks_s; threads_s ] ->
    let w = parse_nonneg "W" w_s in
    let total_b = parse_nonneg "total_bytes" total_b_s in
    let blocks = parse_nonneg "blocks" blocks_s in
    let threads = parse_nonneg "threads" threads_s in
    let t0 = Unix.gettimeofday () in
    let (label, mlir_coq), manifest_coq = K.ckir_allgather_bytes_labelled w total_b blocks threads in
    let t1 = Unix.gettimeofday () in
    emit_compile_json
      ~entry_point:"kcert_allgather_bytes"
      ~argument_abi:[ "pointer"; "pointer"; "pointer"; "i32"; "i32" ]
      ~grid_dim:[ blocks; 1; 1 ]
      ~block_dim:[ threads; 1; 1 ]
      ~cooperative:(blocks > 1)
      ~requires_coresidency:true
      ~dynamic_smem_bytes:0
      ~max_ep_per_launch:1
      ~num_channels:1
      ~elapsed_ms:((t1 -. t0) *. 1000.0)
      ~label
      ~mlir_coq
      ~manifest_json:(native_string manifest_coq)
  | [ "alltoall_bytes"; w_s; max_b_s; blocks_s; threads_s ] ->
    let w = parse_nonneg "W" w_s in
    let max_b = parse_nonneg "max_bytes" max_b_s in
    let blocks = parse_nonneg "blocks" blocks_s in
    let threads = parse_nonneg "threads" threads_s in
    let t0 = Unix.gettimeofday () in
    let (label, mlir_coq), manifest_coq = K.ckir_alltoall_bytes_labelled w max_b blocks threads in
    let t1 = Unix.gettimeofday () in
    emit_compile_json
      ~entry_point:"kcert_alltoall_bytes"
      ~argument_abi:[ "pointer"; "pointer"; "pointer"; "pointer"; "pointer"; "pointer"; "i32"; "i32" ]
      ~grid_dim:[ blocks; 1; 1 ]
      ~block_dim:[ threads; 1; 1 ]
      ~cooperative:(blocks > 1)
      ~requires_coresidency:true
      ~dynamic_smem_bytes:0
      ~max_ep_per_launch:1
      ~num_channels:1
      ~elapsed_ms:((t1 -. t0) *. 1000.0)
      ~label
      ~mlir_coq
      ~manifest_json:(native_string manifest_coq)
  | [ "alltoall_varlen_bytes"; w_s; max_b_s; blocks_s; threads_s ] ->
    let w = parse_nonneg "W" w_s in
    let max_b = parse_nonneg "max_bytes" max_b_s in
    let blocks = parse_nonneg "blocks" blocks_s in
    let threads = parse_nonneg "threads" threads_s in
    let t0 = Unix.gettimeofday () in
    let (label, mlir_coq), manifest_coq = K.ckir_alltoall_varlen_bytes_labelled w max_b blocks threads in
    let t1 = Unix.gettimeofday () in
    emit_compile_json
      ~entry_point:"kcert_alltoall_varlen_bytes"
      ~argument_abi:[ "pointer"; "pointer"; "pointer"; "pointer"; "pointer"; "i32"; "i32" ]
      ~grid_dim:[ blocks; 1; 1 ]
      ~block_dim:[ threads; 1; 1 ]
      ~cooperative:(blocks > 1)
      ~requires_coresidency:true
      ~dynamic_smem_bytes:0
      ~max_ep_per_launch:2
      ~num_channels:1
      ~elapsed_ms:((t1 -. t0) *. 1000.0)
      ~label
      ~mlir_coq
      ~manifest_json:(native_string manifest_coq)
  | [ "broadcast_bytes"; w_s; total_b_s; root_s; blocks_s; threads_s ] ->
    let w = parse_nonneg "W" w_s in
    let total_b = parse_nonneg "total_bytes" total_b_s in
    let root = parse_nonneg "root" root_s in
    let blocks = parse_nonneg "blocks" blocks_s in
    let threads = parse_nonneg "threads" threads_s in
    let t0 = Unix.gettimeofday () in
    let (label, mlir_coq), manifest_coq = K.ckir_broadcast_bytes_labelled w total_b root blocks threads in
    let t1 = Unix.gettimeofday () in
    emit_compile_json
      ~entry_point:"kcert_broadcast_bytes"
      ~argument_abi:[ "pointer"; "pointer"; "pointer"; "i32"; "i32" ]
      ~grid_dim:[ blocks; 1; 1 ]
      ~block_dim:[ threads; 1; 1 ]
      ~cooperative:(blocks > 1)
      ~requires_coresidency:true
      ~dynamic_smem_bytes:0
      ~max_ep_per_launch:1
      ~num_channels:1
      ~elapsed_ms:((t1 -. t0) *. 1000.0)
      ~label
      ~mlir_coq
      ~manifest_json:(native_string manifest_coq)
  | [ "scatter_bytes"; w_s; shard_b_s; root_s; blocks_s; threads_s ] ->
    let w = parse_nonneg "W" w_s in
    let shard_b = parse_nonneg "shard_bytes" shard_b_s in
    let root = parse_nonneg "root" root_s in
    let blocks = parse_nonneg "blocks" blocks_s in
    let threads = parse_nonneg "threads" threads_s in
    let t0 = Unix.gettimeofday () in
    let (label, mlir_coq), manifest_coq = K.ckir_scatter_bytes_labelled w shard_b root blocks threads in
    let t1 = Unix.gettimeofday () in
    emit_compile_json
      ~entry_point:"kcert_scatter_bytes"
      ~argument_abi:[ "pointer"; "pointer"; "pointer"; "i32"; "i32" ]
      ~grid_dim:[ blocks; 1; 1 ]
      ~block_dim:[ threads; 1; 1 ]
      ~cooperative:(blocks > 1)
      ~requires_coresidency:true
      ~dynamic_smem_bytes:0
      ~max_ep_per_launch:1
      ~num_channels:1
      ~elapsed_ms:((t1 -. t0) *. 1000.0)
      ~label
      ~mlir_coq
      ~manifest_json:(native_string manifest_coq)
  | [ "gather_bytes"; w_s; shard_b_s; root_s; blocks_s; threads_s ] ->
    let w = parse_nonneg "W" w_s in
    let shard_b = parse_nonneg "shard_bytes" shard_b_s in
    let root = parse_nonneg "root" root_s in
    let blocks = parse_nonneg "blocks" blocks_s in
    let threads = parse_nonneg "threads" threads_s in
    let t0 = Unix.gettimeofday () in
    let (label, mlir_coq), manifest_coq = K.ckir_gather_bytes_labelled w shard_b root blocks threads in
    let t1 = Unix.gettimeofday () in
    emit_compile_json
      ~entry_point:"kcert_gather_bytes"
      ~argument_abi:[ "pointer"; "pointer"; "pointer"; "i32"; "i32" ]
      ~grid_dim:[ blocks; 1; 1 ]
      ~block_dim:[ threads; 1; 1 ]
      ~cooperative:(blocks > 1)
      ~requires_coresidency:true
      ~dynamic_smem_bytes:0
      ~max_ep_per_launch:1
      ~num_channels:1
      ~elapsed_ms:((t1 -. t0) *. 1000.0)
      ~label
      ~mlir_coq
      ~manifest_json:(native_string manifest_coq)
  | [ "p2p_exchange_bytes"; w_s; max_b_s; blocks_s; threads_s ] ->
    let w = parse_nonneg "W" w_s in
    let max_b = parse_nonneg "max_bytes" max_b_s in
    let blocks = parse_nonneg "blocks" blocks_s in
    let threads = parse_nonneg "threads" threads_s in
    let t0 = Unix.gettimeofday () in
    let (label, mlir_coq), manifest_coq = K.ckir_p2p_exchange_bytes_labelled w max_b blocks threads in
    let t1 = Unix.gettimeofday () in
    emit_compile_json
      ~entry_point:"kcert_p2p_exchange_bytes"
      ~argument_abi:[ "pointer"; "pointer"; "pointer"; "i32"; "i32"; "i32"; "i32"; "i32" ]
      ~grid_dim:[ blocks; 1; 1 ]
      ~block_dim:[ threads; 1; 1 ]
      ~cooperative:(blocks > 1)
      ~requires_coresidency:true
      ~dynamic_smem_bytes:0
      ~max_ep_per_launch:1
      ~num_channels:1
      ~elapsed_ms:((t1 -. t0) *. 1000.0)
      ~label
      ~mlir_coq
      ~manifest_json:(native_string manifest_coq)
  | [ "allreduce_typed"; w_s; n_s; blocks_s; threads_s; dt_s; op_s; fp16_s ] ->
    let w = parse_nonneg "W" w_s in
    let n = parse_nonneg "N" n_s in
    let blocks = parse_nonneg "blocks" blocks_s in
    let threads = parse_nonneg "threads" threads_s in
    let dt = parse_ckir_dtype dt_s in
    let rop = parse_ckir_reduce_op op_s in
    let fp16_max = parse_int "fp16_max_abs" fp16_s in
    let t0 = Unix.gettimeofday () in
    let (label, mlir_coq), manifest_coq =
      K.ckir_allreduce_typed_labelled w n blocks threads dt rop (z_of_int fp16_max)
    in
    let t1 = Unix.gettimeofday () in
    emit_compile_json
      ~entry_point:"kcert_allreduce_typed"
      ~argument_abi:[ "pointer"; "pointer"; "pointer"; "pointer"; "i32"; "i32" ]
      ~grid_dim:[ blocks; 1; 1 ]
      ~block_dim:[ threads; 1; 1 ]
      ~cooperative:(blocks > 1)
      ~requires_coresidency:true
      ~dynamic_smem_bytes:0
      ~max_ep_per_launch:2
      ~num_channels:1
      ~elapsed_ms:((t1 -. t0) *. 1000.0)
      ~label
      ~mlir_coq
      ~manifest_json:(native_string manifest_coq)
  | [ "reducescatter_typed"; w_s; n_s; blocks_s; threads_s; dt_s; op_s; fp16_s ] ->
    let w = parse_nonneg "W" w_s in
    let n = parse_nonneg "N" n_s in
    let blocks = parse_nonneg "blocks" blocks_s in
    let threads = parse_nonneg "threads" threads_s in
    let dt = parse_ckir_dtype dt_s in
    let rop = parse_ckir_reduce_op op_s in
    let fp16_max = parse_int "fp16_max_abs" fp16_s in
    let t0 = Unix.gettimeofday () in
    let (label, mlir_coq), manifest_coq =
      K.ckir_reducescatter_typed_labelled w n blocks threads dt rop (z_of_int fp16_max)
    in
    let t1 = Unix.gettimeofday () in
    emit_compile_json
      ~entry_point:"kcert_reducescatter_typed"
      ~argument_abi:[ "pointer"; "pointer"; "pointer"; "pointer"; "i32"; "i32" ]
      ~grid_dim:[ blocks; 1; 1 ]
      ~block_dim:[ threads; 1; 1 ]
      ~cooperative:(blocks > 1)
      ~requires_coresidency:true
      ~dynamic_smem_bytes:0
      ~max_ep_per_launch:2
      ~num_channels:1
      ~elapsed_ms:((t1 -. t0) *. 1000.0)
      ~label
      ~mlir_coq
      ~manifest_json:(native_string manifest_coq)
  | [ "reduce_typed"; w_s; n_s; root_s; blocks_s; threads_s; dt_s; op_s; fp16_s ] ->
    let w = parse_nonneg "W" w_s in
    let n = parse_nonneg "N" n_s in
    let root = parse_nonneg "root" root_s in
    let blocks = parse_nonneg "blocks" blocks_s in
    let threads = parse_nonneg "threads" threads_s in
    let dt = parse_ckir_dtype dt_s in
    let rop = parse_ckir_reduce_op op_s in
    let fp16_max = parse_int "fp16_max_abs" fp16_s in
    let t0 = Unix.gettimeofday () in
    let (label, mlir_coq), manifest_coq =
      K.ckir_reduce_typed_labelled w n root blocks threads dt rop (z_of_int fp16_max)
    in
    let t1 = Unix.gettimeofday () in
    emit_compile_json
      ~entry_point:"kcert_reduce_typed"
      ~argument_abi:[ "pointer"; "pointer"; "pointer"; "pointer"; "i32"; "i32" ]
      ~grid_dim:[ blocks; 1; 1 ]
      ~block_dim:[ threads; 1; 1 ]
      ~cooperative:(blocks > 1)
      ~requires_coresidency:true
      ~dynamic_smem_bytes:0
      ~max_ep_per_launch:2
      ~num_channels:1
      ~elapsed_ms:((t1 -. t0) *. 1000.0)
      ~label
      ~mlir_coq
      ~manifest_json:(native_string manifest_coq)
  | _ ->
    Printf.eprintf "%s" usage_text;
    exit 2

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

(* compile-ir: dispatches JSON CollectiveKernelIR spec to extracted CollectiveIrPrinter *)
let run_compile_ir () =
  let j = parse_json (read_all_stdin ()) in
  let kind = String.lowercase_ascii (jstr_def "kind" "" j) in
  let w = string_of_int (jint_def "world_size" 2 j) in
  let blocks = string_of_int (jint_def "blocks" 1 j) in
  let threads = string_of_int (jint_def "threads" 128 j) in
  let root = string_of_int (jint_def "root" 0 j) in
  let dt = jstr_def "dtype" "f32" j in
  let rop = jstr_def "reduce_op" "sum" j in
  let fp16_max = string_of_int (jint_def "fp16_max_abs" 32768 j) in
  match kind with
  | "allgather_bytes" ->
    run_compile [ "allgather_bytes"; w; string_of_int (jint_def "total_bytes" 0 j); blocks; threads ]
  | "alltoall_bytes" ->
    run_compile [ "alltoall_bytes"; w; string_of_int (jint_def "max_bytes" 0 j); blocks; threads ]
  | "alltoall_varlen_bytes" ->
    run_compile [ "alltoall_varlen_bytes"; w; string_of_int (jint_def "max_bytes" 0 j); blocks; threads ]
  | "broadcast_bytes" ->
    run_compile [ "broadcast_bytes"; w; string_of_int (jint_def "total_bytes" 0 j); root; blocks; threads ]
  | "scatter_bytes" ->
    run_compile [ "scatter_bytes"; w; string_of_int (jint_def "shard_bytes" 0 j); root; blocks; threads ]
  | "gather_bytes" ->
    run_compile [ "gather_bytes"; w; string_of_int (jint_def "shard_bytes" 0 j); root; blocks; threads ]
  | "p2p_exchange_bytes" ->
    run_compile [ "p2p_exchange_bytes"; w; string_of_int (jint_def "max_bytes" 0 j); blocks; threads ]
  | "allreduce_typed" | "allreduce" ->
    run_compile [ "allreduce_typed"; w; string_of_int (jint_def "N" 0 j); blocks; threads; dt; rop; fp16_max ]
  | "reducescatter_typed" | "reducescatter" ->
    run_compile [ "reducescatter_typed"; w; string_of_int (jint_def "N" 0 j); blocks; threads; dt; rop; fp16_max ]
  | "reduce_typed" | "reduce" ->
    run_compile [ "reduce_typed"; w; string_of_int (jint_def "N" 0 j); root; blocks; threads; dt; rop; fp16_max ]
  | "tree_allreduce_f32" ->
    run_compile [ "tree_allreduce_f32"; w; string_of_int (jint_def "N" 0 j); blocks; threads ]
  | "hopper_tma_twoshot_allreduce_f32" ->
    run_compile [ "hopper_tma_twoshot_allreduce_f32"; w; string_of_int (jint_def "N" 0 j); blocks; threads ]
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

let ckir_dtype_tag_str (dt : K.ckir_dtype) : string =
  match dt with
  | K.CkRawBytes -> "bytes"
  | K.CkF32 -> "f32"
  | K.CkBF16 -> "bf16"
  | K.CkF16 -> "f16"
  | K.CkI32 -> "i32"
  | K.CkI64 -> "i64"

let ckir_rop_tag_str (rop : K.ckir_reduce_op) : string =
  match rop with
  | K.CkSum -> "sum"
  | K.CkMax -> "max"
  | K.CkMin -> "min"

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

let ibgda_abi =
  [ "pointer"; "pointer"; "pointer"; "pointer"; "i64"; "i32"; "i32"; "i64" ]

let run_emit_ibgda_allgather_bytes (args : string list) =
  let kvs = parse_flag_kv args in
  let w = parse_nonneg "world-size" (require_flag kvs "--world-size") in
  let nbytes = parse_nonneg "bytes" (require_flag kvs "--bytes") in
  let blocks = parse_nonneg "blocks" (opt_flag kvs "--blocks" "1") in
  let threads = parse_nonneg "threads" (opt_flag kvs "--threads" "256") in
  let arch = opt_flag kvs "--arch" "sm_80" in
  let profile = if arch = "sm_90" || arch = "sm_90a" then "h100@v0" else "a100@v0" in
  let t0 = Unix.gettimeofday () in
  let (label, mlir_coq), manifest_coq =
    K.ckir_ibgda_allgather_bytes_labelled w nbytes blocks threads
  in
  let t1 = Unix.gettimeofday () in
  emit_compile_json_for_target
    ~target_arch:arch
    ~target_profile:profile
    ~entry_point:"kcert_ibgda_allgather_bytes"
    ~argument_abi:ibgda_abi
    ~grid_dim:[ blocks; 1; 1 ]
    ~block_dim:[ threads; 1; 1 ]
    ~cooperative:false
    ~requires_coresidency:false
    ~dynamic_smem_bytes:0
    ~max_ep_per_launch:1
    ~num_channels:w
    ~elapsed_ms:((t1 -. t0) *. 1000.0)
    ~label
    ~mlir_coq
    ~manifest_json:(native_string manifest_coq)

let run_emit_ibgda_alltoall_bytes (args : string list) =
  let kvs = parse_flag_kv args in
  let w = parse_nonneg "world-size" (require_flag kvs "--world-size") in
  let nbytes = parse_nonneg "bytes" (require_flag kvs "--bytes") in
  let blocks = parse_nonneg "blocks" (opt_flag kvs "--blocks" "1") in
  let threads = parse_nonneg "threads" (opt_flag kvs "--threads" "256") in
  let arch = opt_flag kvs "--arch" "sm_80" in
  let profile = if arch = "sm_90" || arch = "sm_90a" then "h100@v0" else "a100@v0" in
  let t0 = Unix.gettimeofday () in
  let (label, mlir_coq), manifest_coq =
    K.ckir_ibgda_alltoall_bytes_labelled w nbytes blocks threads
  in
  let t1 = Unix.gettimeofday () in
  emit_compile_json_for_target
    ~target_arch:arch
    ~target_profile:profile
    ~entry_point:"kcert_ibgda_alltoall_bytes"
    ~argument_abi:ibgda_abi
    ~grid_dim:[ blocks; 1; 1 ]
    ~block_dim:[ threads; 1; 1 ]
    ~cooperative:false
    ~requires_coresidency:false
    ~dynamic_smem_bytes:0
    ~max_ep_per_launch:1
    ~num_channels:w
    ~elapsed_ms:((t1 -. t0) *. 1000.0)
    ~label
    ~mlir_coq
    ~manifest_json:(native_string manifest_coq)

let run_emit_ibgda_allreduce (args : string list) =
  let kvs = parse_flag_kv args in
  let w = parse_nonneg "world-size" (require_flag kvs "--world-size") in
  let nelems = parse_nonneg "elems" (require_flag kvs "--elems") in
  let dt = parse_ckir_dtype (require_flag kvs "--dtype") in
  let rop = parse_ckir_reduce_op (require_flag kvs "--op") in
  let fp16_max = parse_int "fp16-max" (opt_flag kvs "--fp16-max" "32768") in
  let blocks = parse_nonneg "blocks" (opt_flag kvs "--blocks" "1") in
  let threads = parse_nonneg "threads" (opt_flag kvs "--threads" "256") in
  let arch = opt_flag kvs "--arch" "sm_80" in
  let profile = if arch = "sm_90" || arch = "sm_90a" then "h100@v0" else "a100@v0" in
  let entry =
    "kcert_ibgda_allreduce_" ^ ckir_dtype_tag_str dt ^ "_" ^ ckir_rop_tag_str rop
  in
  let t0 = Unix.gettimeofday () in
  let (label, mlir_coq), manifest_coq =
    K.ckir_ibgda_allreduce_typed_labelled w nelems dt rop (z_of_int fp16_max) blocks threads
  in
  let t1 = Unix.gettimeofday () in
  emit_compile_json_for_target
    ~target_arch:arch
    ~target_profile:profile
    ~entry_point:entry
    ~argument_abi:ibgda_abi
    ~grid_dim:[ blocks; 1; 1 ]
    ~block_dim:[ threads; 1; 1 ]
    ~cooperative:false
    ~requires_coresidency:false
    ~dynamic_smem_bytes:0
    ~max_ep_per_launch:1
    ~num_channels:w
    ~elapsed_ms:((t1 -. t0) *. 1000.0)
    ~label
    ~mlir_coq
    ~manifest_json:(native_string manifest_coq)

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
  | _ :: "emit-ibgda-allgather-bytes" :: rest -> run_emit_ibgda_allgather_bytes rest
  | _ :: "emit-ibgda-allreduce" :: rest -> run_emit_ibgda_allreduce rest
  | _ :: "emit-ibgda-alltoall-bytes" :: rest -> run_emit_ibgda_alltoall_bytes rest
  | [ _; "compile-ir" ] -> run_compile_ir ()
  | [ _; "compile-pipeline" ] -> run_compile_pipeline ()
  | [ _; "check-negatives" ] -> run_check_negatives ()
  | [ _; "verify-pipelines" ] -> run_verify_pipelines ()
  | _ ->
    Printf.eprintf "%s" usage_text;
    exit 2
