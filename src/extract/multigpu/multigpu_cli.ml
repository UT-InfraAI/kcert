(* Native OCaml CLI for KCert's verified Multi-GPU Collective emitters.
   Calls extracted Rocq code in Kcert_multigpu_core directly and prints JSON. *)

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
    ~(elapsed_ms : float)
    ~(label : K.mgpu_compile_label)
    ~(mlir_coq : K.string) =
  let certified =
    match label with
    | K.MgpuProtocolCertified -> true
    | K.MgpuRejected -> false
  in
  let status = if certified then "certified" else "rejected" in
  let mlir = if certified then native_string mlir_coq else "" in
  Printf.printf
    "{\n  \"status\": %s,\n  \"protocol_verified\": %b,\n  \"check_and_emit_ms\": %.6f,\n  \"entry_point\": %s,\n  \"binding\": {\n    \"entry_point\": %s,\n    \"argument_abi\": %s,\n    \"grid_dim\": %s,\n    \"block_dim\": %s,\n    \"cooperative\": %b,\n    \"requires_coresidency\": %b,\n    \"dynamic_smem_bytes\": %d,\n    \"target\": {\"architecture\": %s, \"profile\": %s}\n  },\n  \"mlir\": %s\n}\n"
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
    (json_escape target_arch)
    (json_escape target_profile)
    (json_escape mlir)

let emit_compile_json =
  emit_compile_json_for_target ~target_arch:"sm_80" ~target_profile:"a100@v0"

let run_compile (args : string list) =
  match args with
  | [ "twoshot_allreduce"; w_s; n_s; blocks_s; threads_s ] ->
    let w = parse_nonneg "W" w_s in
    let n = parse_nonneg "N" n_s in
    let blocks = parse_nonneg "blocks" blocks_s in
    let threads = parse_nonneg "threads" threads_s in
    let t0 = Unix.gettimeofday () in
    let label, mlir_coq = K.twoshot_allreduce_labelled_text w n blocks threads in
    let t1 = Unix.gettimeofday () in
    emit_compile_json
      ~entry_point:"kcert_twoshot_allreduce_f32"
      ~argument_abi:[ "pointer"; "pointer"; "pointer"; "pointer"; "i32"; "i32" ]
      ~grid_dim:[ blocks; 1; 1 ]
      ~block_dim:[ threads; 1; 1 ]
      ~cooperative:(blocks > 1)
      ~requires_coresidency:true
      ~dynamic_smem_bytes:0
      ~elapsed_ms:((t1 -. t0) *. 1000.0)
      ~label
      ~mlir_coq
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
    let t1 = Unix.gettimeofday () in
    emit_compile_json
      ~entry_point:"kcert_tp_gemm_reducescatter_f32"
      ~argument_abi:[ "pointer"; "pointer"; "pointer"; "pointer"; "pointer"; "i32"; "i32" ]
      ~grid_dim:[ blocks; 1; 1 ]
      ~block_dim:[ 128; 1; 1 ]
      ~cooperative:false
      ~requires_coresidency:true
      ~dynamic_smem_bytes:0
      ~elapsed_ms:((t1 -. t0) *. 1000.0)
      ~label
      ~mlir_coq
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
    let t1 = Unix.gettimeofday () in
    emit_compile_json
      ~entry_point:"kcert_tp_gemm_reducescatter_tf32"
      ~argument_abi:[ "pointer"; "pointer"; "pointer"; "pointer"; "pointer"; "i32"; "i32" ]
      ~grid_dim:[ blocks; 1; 1 ]
      ~block_dim:[ threads; 1; 1 ]
      ~cooperative:false
      ~requires_coresidency:true
      ~dynamic_smem_bytes:0
      ~elapsed_ms:((t1 -. t0) *. 1000.0)
      ~label
      ~mlir_coq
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
    let t1 = Unix.gettimeofday () in
    emit_compile_json
      ~entry_point:"kcert_tp_gemm_reducescatter_tf32_bk32"
      ~argument_abi:[ "pointer"; "pointer"; "pointer"; "pointer"; "pointer"; "i32"; "i32" ]
      ~grid_dim:[ blocks; 1; 1 ]
      ~block_dim:[ threads; 1; 1 ]
      ~cooperative:false
      ~requires_coresidency:true
      ~dynamic_smem_bytes:smem_bytes
      ~elapsed_ms:((t1 -. t0) *. 1000.0)
      ~label
      ~mlir_coq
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
    let t1 = Unix.gettimeofday () in
    emit_compile_json
      ~entry_point:"kcert_tp_allgather_gemm_tf32"
      ~argument_abi:[ "pointer"; "pointer"; "pointer"; "pointer"; "pointer"; "i32"; "i32" ]
      ~grid_dim:[ blocks; 1; 1 ]
      ~block_dim:[ threads; 1; 1 ]
      ~cooperative:false
      ~requires_coresidency:true
      ~dynamic_smem_bytes:smem_bytes
      ~elapsed_ms:((t1 -. t0) *. 1000.0)
      ~label
      ~mlir_coq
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
    let t1 = Unix.gettimeofday () in
    emit_compile_json
      ~entry_point:"kcert_tp_gemm_allreduce_rmsnorm_tf32"
      ~argument_abi:[ "pointer"; "pointer"; "pointer"; "pointer"; "pointer"; "pointer"; "f32"; "i32"; "i32" ]
      ~grid_dim:[ blocks; 1; 1 ]
      ~block_dim:[ threads; 1; 1 ]
      ~cooperative:(blocks > 1)
      ~requires_coresidency:true
      ~dynamic_smem_bytes:smem_bytes
      ~elapsed_ms:((t1 -. t0) *. 1000.0)
      ~label
      ~mlir_coq
  | [ "ring_allgather"; w_s; n_s; blocks_s; threads_s ] ->
    let w = parse_nonneg "W" w_s in
    let n = parse_nonneg "N" n_s in
    let blocks = parse_nonneg "blocks" blocks_s in
    let threads = parse_nonneg "threads" threads_s in
    let t0 = Unix.gettimeofday () in
    let label, mlir_coq = K.ring_allgather_labelled_text w n blocks threads in
    let t1 = Unix.gettimeofday () in
    emit_compile_json
      ~entry_point:"kcert_ring_allgather_f32"
      ~argument_abi:[ "pointer"; "pointer"; "pointer"; "i32"; "i32" ]
      ~grid_dim:[ blocks; 1; 1 ]
      ~block_dim:[ threads; 1; 1 ]
      ~cooperative:(blocks > 1)
      ~requires_coresidency:true
      ~dynamic_smem_bytes:0
      ~elapsed_ms:((t1 -. t0) *. 1000.0)
      ~label
      ~mlir_coq
  | [ "hopper_tma_twoshot_allreduce_f32"; w_s; n_s; blocks_s; threads_s ] ->
    let w = parse_nonneg "W" w_s in
    let n = parse_nonneg "N" n_s in
    let blocks = parse_nonneg "blocks" blocks_s in
    let threads = parse_nonneg "threads" threads_s in
    let t0 = Unix.gettimeofday () in
    let label, mlir_coq = K.hopper_tma_twoshot_allreduce_f32_labelled_text w n blocks threads in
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
      ~elapsed_ms:((t1 -. t0) *. 1000.0)
      ~label
      ~mlir_coq
  | [ "hopper_wgmma_gemm_reducescatter_bf16"; w_s; m_s; n_s; k_s; blocks_s ] ->
    let w = parse_nonneg "W" w_s in
    let m = parse_nonneg "M" m_s in
    let n = parse_nonneg "N" n_s in
    let k = parse_nonneg "K" k_s in
    let blocks = parse_nonneg "blocks" blocks_s in
    let t0 = Unix.gettimeofday () in
    let label, mlir_coq = K.hopper_wgmma_gemm_reducescatter_bf16_labelled_text w m n k blocks in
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
      ~elapsed_ms:((t1 -. t0) *. 1000.0)
      ~label
      ~mlir_coq
  | [ "twoshot_allreduce_bf16"; w_s; n_s; blocks_s; threads_s ] ->
    let w = parse_nonneg "W" w_s in
    let n = parse_nonneg "N" n_s in
    let blocks = parse_nonneg "blocks" blocks_s in
    let threads = parse_nonneg "threads" threads_s in
    let t0 = Unix.gettimeofday () in
    let label, mlir_coq = K.twoshot_allreduce_bf16_labelled_text w n blocks threads in
    let t1 = Unix.gettimeofday () in
    emit_compile_json
      ~entry_point:"kcert_twoshot_allreduce_bf16"
      ~argument_abi:[ "pointer"; "pointer"; "pointer"; "pointer"; "i32"; "i32" ]
      ~grid_dim:[ blocks; 1; 1 ]
      ~block_dim:[ threads; 1; 1 ]
      ~cooperative:(blocks > 1)
      ~requires_coresidency:true
      ~dynamic_smem_bytes:0
      ~elapsed_ms:((t1 -. t0) *. 1000.0)
      ~label
      ~mlir_coq
  | [ "twoshot_allreduce_f16"; w_s; n_s; blocks_s; threads_s; max_abs_s ] ->
    let w = parse_nonneg "W" w_s in
    let n = parse_nonneg "N" n_s in
    let blocks = parse_nonneg "blocks" blocks_s in
    let threads = parse_nonneg "threads" threads_s in
    let max_abs = parse_int "max_abs_sum" max_abs_s in
    let t0 = Unix.gettimeofday () in
    let label, mlir_coq = K.twoshot_allreduce_f16_labelled_text w n blocks threads (z_of_int max_abs) in
    let t1 = Unix.gettimeofday () in
    emit_compile_json
      ~entry_point:"kcert_twoshot_allreduce_f16"
      ~argument_abi:[ "pointer"; "pointer"; "pointer"; "pointer"; "i32"; "i32" ]
      ~grid_dim:[ blocks; 1; 1 ]
      ~block_dim:[ threads; 1; 1 ]
      ~cooperative:(blocks > 1)
      ~requires_coresidency:true
      ~dynamic_smem_bytes:0
      ~elapsed_ms:((t1 -. t0) *. 1000.0)
      ~label
      ~mlir_coq
  | [ "tree_allreduce_f32"; w_s; n_s; blocks_s; threads_s ] ->
    let w = parse_nonneg "W" w_s in
    let n = parse_nonneg "N" n_s in
    let blocks = parse_nonneg "blocks" blocks_s in
    let threads = parse_nonneg "threads" threads_s in
    let t0 = Unix.gettimeofday () in
    let label, mlir_coq = K.tree_allreduce_f32_labelled_text w n blocks threads in
    let t1 = Unix.gettimeofday () in
    emit_compile_json
      ~entry_point:"kcert_tree_allreduce_f32"
      ~argument_abi:[ "pointer"; "pointer"; "pointer"; "pointer"; "i32"; "i32" ]
      ~grid_dim:[ blocks; 1; 1 ]
      ~block_dim:[ threads; 1; 1 ]
      ~cooperative:(blocks > 1)
      ~requires_coresidency:true
      ~dynamic_smem_bytes:0
      ~elapsed_ms:((t1 -. t0) *. 1000.0)
      ~label
      ~mlir_coq
  | [ "moe_alltoall_f32"; w_s; max_tok_s; hidden_s; blocks_s; threads_s ] ->
    let w = parse_nonneg "W" w_s in
    let max_tok = parse_nonneg "max_tokens" max_tok_s in
    let hidden = parse_nonneg "hidden_dim" hidden_s in
    let blocks = parse_nonneg "blocks" blocks_s in
    let threads = parse_nonneg "threads" threads_s in
    let t0 = Unix.gettimeofday () in
    let label, mlir_coq = K.moe_alltoall_f32_labelled_text w max_tok hidden blocks threads in
    let t1 = Unix.gettimeofday () in
    emit_compile_json
      ~entry_point:"kcert_moe_alltoall_f32"
      ~argument_abi:[ "pointer"; "pointer"; "pointer"; "pointer"; "pointer"; "pointer"; "i32"; "i32" ]
      ~grid_dim:[ blocks; 1; 1 ]
      ~block_dim:[ threads; 1; 1 ]
      ~cooperative:(blocks > 1)
      ~requires_coresidency:true
      ~dynamic_smem_bytes:0
      ~elapsed_ms:((t1 -. t0) *. 1000.0)
      ~label
      ~mlir_coq
  | _ ->
    Printf.eprintf
      "Usage:\n  multigpu_core compile twoshot_allreduce <W> <N> <blocks> <threads>\n  multigpu_core compile tp_gemm_reducescatter <W> <M> <N> <K> <BM> <BN> <BK> <blocks>\n  multigpu_core compile tp_gemm_reducescatter_tf32 <W> <M> <N> <K> <BM> <BN> <BK> <blocks>\n  multigpu_core compile tp_gemm_rs_tf32_bk32 <W> <M> <N> <K> <BM> <BN> <blocks>\n  multigpu_core compile tp_allgather_gemm_tf32 <W> <M> <N> <K> <BM> <BN> <BK> <blocks>\n  multigpu_core compile tp_gemm_allreduce_rmsnorm_tf32 <W> <M> <N> <K> <blocks>\n  multigpu_core compile ring_allgather <W> <N> <blocks> <threads>\n  multigpu_core compile hopper_tma_twoshot_allreduce_f32 <W> <N> <blocks> <threads>\n  multigpu_core compile hopper_wgmma_gemm_reducescatter_bf16 <W> <M> <N> <K> <blocks>\n  multigpu_core compile twoshot_allreduce_bf16 <W> <N> <blocks> <threads>\n  multigpu_core compile twoshot_allreduce_f16 <W> <N> <blocks> <threads> <max_abs_sum>\n  multigpu_core compile tree_allreduce_f32 <W> <N> <blocks> <threads>\n  multigpu_core compile moe_alltoall_f32 <W> <max_tokens> <hidden_dim> <blocks> <threads>\n  multigpu_core check-negatives\n  multigpu_core verify-pipelines\n";
    exit 2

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
  | _ :: "compile" :: rest -> run_compile rest
  | [ _; "check-negatives" ] -> run_check_negatives ()
  | [ _; "verify-pipelines" ] -> run_verify_pipelines ()
  | _ ->
    Printf.eprintf
      "Usage:\n  multigpu_core compile twoshot_allreduce <W> <N> <blocks> <threads>\n  multigpu_core compile tp_gemm_reducescatter <W> <M> <N> <K> <BM> <BN> <BK> <blocks>\n  multigpu_core compile tp_gemm_reducescatter_tf32 <W> <M> <N> <K> <BM> <BN> <BK> <blocks>\n  multigpu_core compile tp_gemm_rs_tf32_bk32 <W> <M> <N> <K> <BM> <BN> <blocks>\n  multigpu_core compile tp_allgather_gemm_tf32 <W> <M> <N> <K> <BM> <BN> <BK> <blocks>\n  multigpu_core compile tp_gemm_allreduce_rmsnorm_tf32 <W> <M> <N> <K> <blocks>\n  multigpu_core compile ring_allgather <W> <N> <blocks> <threads>\n  multigpu_core compile hopper_tma_twoshot_allreduce_f32 <W> <N> <blocks> <threads>\n  multigpu_core compile hopper_wgmma_gemm_reducescatter_bf16 <W> <M> <N> <K> <blocks>\n  multigpu_core compile twoshot_allreduce_bf16 <W> <N> <blocks> <threads>\n  multigpu_core compile twoshot_allreduce_f16 <W> <N> <blocks> <threads> <max_abs_sum>\n  multigpu_core compile tree_allreduce_f32 <W> <N> <blocks> <threads>\n  multigpu_core compile moe_alltoall_f32 <W> <max_tokens> <hidden_dim> <blocks> <threads>\n  multigpu_core check-negatives\n  multigpu_core verify-pipelines\n";
    exit 2
