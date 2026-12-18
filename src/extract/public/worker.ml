(* Stateless --worker newline-delimited JSON stdio dispatcher with bounded LRU cache
   and structured diagnostics. *)
module K = Kcert_core
module J = Coq_conv.Json

let emit_stage (cache : Program.admitted_stage Cache.t) (req : J.t) : J.t =
  let prog_json = J.get "program" req in
  let profile = match J.optional "profile" req with Some (J.String p) -> p | _ -> "h100@v0" in
  let device = match J.optional "device" req with Some (J.String d) -> d | _ -> "pipeline-model" in
  let sid = J.field_s "stage" req in
  let arg_meta = match J.optional "argument_metadata" req with Some (J.String m) -> m | _ -> "contract-facts" in
  let min_blocks = J.optional "min_blocks_per_sm" req in
  let op = match arg_meta with
    | "none" -> "emit"
    | "contract-noalias" -> "emit-native"
    | "contract-bounds" -> "emit-native-bounds"
    | "contract-facts" -> "emit-native-facts"
    | m -> Program.fail_diag ~stage:(Some sid) ~code:"invalid_metadata" ~detail:("Unknown argument_metadata: " ^ m) "unknown argument_metadata"
  in
  let stages = J.array (J.get "stages" prog_json) in
  let idx = match Rewrites.find_stage_index stages sid with
    | Some i -> i
    | None -> Program.fail_diag ~stage:(Some sid) ~code:"unknown_stage" ~detail:("Unknown stage: " ^ sid) "unknown stage"
  in
  let st_json = List.nth stages idx in
  if Rewrites.is_native_launch st_json then begin
    let emission = J.get "emission" st_json in
    let st_id = match J.optional "stage_identity" st_json with Some s -> s | None -> J.String "" in
    let extra =
      (match J.optional "argument_abi" st_json with Some a -> [("argument_abi", a)] | None -> [])
      @ (match J.optional "bindings" st_json with Some b -> [("bindings", b)] | None -> [])
      @ (match J.optional "tensor_maps" st_json with Some tm -> [("tensor_maps", tm)] | None -> [])
      @ (match J.optional "tensor_map_passing" st_json with Some tmp -> [("tensor_map_passing", tmp)] | None -> [])
      @ (match J.optional "backend" st_json with Some b -> [("backend", b)] | None -> [])
      @ (match J.optional "artifact_ext" st_json with Some e -> [("artifact_ext", e)] | None -> [])
      @ (match J.optional "nki_source" st_json with Some s -> [("nki_source", s)] | None -> [])
      @ (match J.optional "mosaic_source" st_json with Some s -> [("mosaic_source", s)] | None -> [])
      @ (match J.optional "assurance_label" st_json with Some l -> [("assurance_label", l)] | None -> [])
      @ (match J.optional "theorem" st_json with Some t -> [("theorem", t)] | None -> [])
    in
    J.Object ([
      ("ok", J.Bool true);
      ("stage", J.String sid);
      ("stage_identity", st_id);
      ("emission", emission);
      (* Every subgraph family prints its launches by hand, except contraction.tf32_mma_bmm, whose text is labelled
         async-sync-proved where this process's Coq selection labelled it so (Subgraphs.launch_assurance, #1706
         review 055). The label does not come from the request. *)
      ("emission_assurance", Subgraphs.launch_assurance emission);
      ("description", J.Object [
        ("kind", J.String "native_launch");
        ("policy", match J.optional "policy" st_json with Some p -> p | None -> J.String "exact");
      ]);
    ] @ extra)
  end else begin
  let sym = J.field_s "symbol" st_json in
  let policy = match J.optional "policy" st_json with Some (J.String p) -> p | _ -> "exact" in
  let schedule = match J.optional "schedule" st_json with Some (J.Array s) -> s | _ -> [] in
  let norm_src = J.get sym (J.get "symbols" prog_json) in
  let coq_prog = Program.pipeline_program_of_json prog_json in
  let fast_idx = Program.build_fast_prog_index coq_prog in
  let st_coq = List.nth coq_prog.K.pp_stages idx in
  let derived_schema =
    match Program.fast_derive_stage_contract coq_prog fast_idx st_coq with
    | Some s -> s
    | None -> Program.fail_diag ~stage:(Some sid) ~code:"contract_derivation_failed" ~detail:"Failed to derive stage contract" "contract derivation failed"
  in
  let values_clauses = Program.derive_stage_values_clauses prog_json st_json in
  let contract_json = Program.contract_to_json derived_schema values_clauses in
  let prog_witness_opt = Program.optional_program_witness prog_json req in
  let witness_opt = Program.stage_witness_opt prog_json st_json prog_witness_opt in
  let adm = Program.admit_stage cache
    ~symbol:sym ~normalized_source:norm_src ~contract_json
    ~witness_opt ~profile ~policy ~device ~schedule ~labels_hint:None ~stage_id:(Some sid) () in
  let mb_key = match min_blocks with Some (J.Integer v) -> Some v | _ -> None in
  let emit_key = (op, mb_key) in
  (* "emit" and "emit-native" (argument_metadata "none" and "contract-noalias") print the generic source text
     of a stage whose last pass is contraction.ordered_fp32_tiles, never its tile kernel. Admission may have
     cached that text already, so its label comes from the schedule. *)
  let generic_tiles = (op = "emit" || op = "emit-native") && (match List.rev schedule with
    | last :: _ -> J.optional "name" last = Some (J.String (Coq_conv.native_string K.source_ordered_tile_pass_name)) | [] -> false) in
  let answer (emitted : Program.emitted) description =
    let stage0 = if generic_tiles then Some "generic-serial" else emitted.Program.stage0 in
    J.Object ([
      ("ok", J.Bool true);
      ("stage", J.String sid);
      ("stage_identity", J.String adm.Program.stage_identity);
      ("emission", J.String emitted.Program.text);
      ("emission_assurance", emitted.Program.assurance);
      ("description", description);
    ] @ (match stage0 with Some label -> [("stage0_assurance", J.String label)] | None -> [])) in
  match Hashtbl.find_opt adm.Program.emitted_cache emit_key with
  | Some emitted -> answer emitted adm.Program.description
  | None ->
    let base_fields = [
      ("operation", J.String op);
      ("device", J.String device);
      ("profile", J.String profile);
      ("normalized_source", adm.Program.normalized_source);
      ("contract", contract_json);
      ("witness", adm.Program.stage_witness);
      ("numerical_policy", J.String (Program.stage_admission_policy policy));
      ("schedule", J.Array schedule);
    ] in
    let fields = match min_blocks with
      | Some (J.Integer _ as mb) -> base_fields @ [("min_blocks_per_sm", mb)]
      | _ -> base_fields
    in
    let ans = Program.call_public_source_with adm.Program.ps_cmd (J.Object fields) in
    if J.optional "ok" ans <> Some (J.Bool true) then begin
      let reason = match J.optional "reason" ans with Some (J.String r) -> r | _ -> "emission rejected" in
      Program.fail_diag ~stage:(Some sid) ~code:"emission_rejected" ~detail:reason reason
    end;
    match Program.emitted_of_answer ans with
    | Some emitted ->
      Hashtbl.replace adm.Program.emitted_cache emit_key emitted;
      answer emitted (J.get "description" ans)
    | None -> Program.fail_diag ~stage:(Some sid) ~code:"emission_rejected" ~detail:"emission answer without text" "emission rejected"
  end

let stage_output_budgets (cache : Program.admitted_stage Cache.t) (req : J.t) : J.t =
  let prog_json = J.get "program" req in
  let id = J.field_s "stage" req in
  let stages = J.array (J.get "stages" prog_json) in
  let index = match Rewrites.find_stage_index stages id with
    | Some index -> index
    | None -> Program.fail_diag ~stage:(Some id) ~code:"unknown_stage" ~detail:id "unknown stage" in
  let stage = List.nth stages index in
  if Rewrites.is_native_launch stage then
    Program.fail_diag ~stage:(Some id) ~code:"numerical_budget_unavailable"
      ~detail:"No caller-bound output budget for this stage" "numerical-budget-unavailable";
  let symbol = J.field_s "symbol" stage in
  let profile = J.field_s "profile" req in
  let device = J.field_s "device" req in
  let policy = J.field_s "policy" stage in
  let schedule = J.array (J.get "schedule" stage) in
  let normalized_source = J.get symbol (J.get "symbols" prog_json) in
  let program = Program.pipeline_program_of_json prog_json in
  let index_of_program = Program.build_fast_prog_index program in
  let stage_coq = List.nth program.K.pp_stages index in
  let schema = match Program.fast_derive_stage_contract program index_of_program stage_coq with
    | Some schema -> schema
    | None -> Program.fail_diag ~stage:(Some id) ~code:"contract_derivation_failed"
        ~detail:"Failed to derive stage contract" "contract derivation failed" in
  let contract_json = Program.contract_to_json schema (Program.derive_stage_values_clauses prog_json stage) in
  let witness_opt = Program.stage_witness_opt prog_json stage (Program.optional_program_witness prog_json req) in
  let admitted = Program.admit_stage cache ~symbol ~normalized_source ~contract_json
    ~witness_opt ~profile ~policy ~device ~schedule ~labels_hint:None ~stage_id:(Some id) () in
  let caller = Program.stage_caller_of_program_caller prog_json stage (J.get "caller" req) in
  let result = Program.call_public_source_with admitted.Program.ps_cmd (J.Object [
    ("operation", J.String "output-budgets"); ("profile", J.String profile); ("device", J.String device);
    ("normalized_source", admitted.Program.normalized_source); ("contract", contract_json);
    ("witness", admitted.Program.stage_witness); ("numerical_policy", J.String (Program.stage_admission_policy policy));
    ("schedule", J.Array schedule); ("caller", caller)]) in
  match J.optional "output_budgets" result with
  | Some budgets -> J.Object [("ok", J.Bool true); ("output_budgets", budgets)]
  | None -> Program.fail_diag ~stage:(Some id) ~code:"numerical_budget_unavailable"
      ~detail:"The stage or caller is outside the checked numerical observation domain" "numerical-budget-unavailable"

let verify_pipeline_caller (cache : Program.admitted_stage Cache.t) (req : J.t) : J.t =
  let prog_json = J.get "program" req in
  let caller_json = J.get "caller" req in
  let profile = match J.optional "profile" req with Some (J.String p) -> p | _ -> "h100@v0" in
  let device = match J.optional "device" req with Some (J.String d) -> d | _ -> "pipeline-model" in
  match Program.validate_program_caller_precheck prog_json caller_json with
  | Error msg ->
    J.Object [
      ("ok", J.Bool true);
      ("accepted", J.Bool false);
      ("failed_stage", J.Null);
      ("reason", J.String msg);
    ]
  | Ok () ->
    let stages = J.array (J.get "stages" prog_json) in
    let coq_prog = Program.pipeline_program_of_json prog_json in
    let fast_idx = Program.build_fast_prog_index coq_prog in
    let symbols = J.get "symbols" prog_json in
    let prog_witness_opt = Program.optional_program_witness prog_json req in
    let all_ok = ref true in
    let failed_stage = ref None in
    List.iteri (fun _idx (st_json, st_coq) ->
      if !all_ok then begin
        let sid = J.field_s "id" st_json in
        if Rewrites.is_native_launch st_json then begin
          if not (Subgraphs.verify_native_subgraph_caller prog_json st_json caller_json) then begin
            all_ok := false;
            failed_stage := Some sid
          end
        end else begin
          let sym = J.field_s "symbol" st_json in
          let policy = match J.optional "policy" st_json with Some (J.String p) -> p | _ -> "exact" in
          let schedule = match J.optional "schedule" st_json with Some (J.Array s) -> s | _ -> [] in
          let norm_src = J.get sym symbols in
          let derived_schema =
            match Program.fast_derive_stage_contract coq_prog fast_idx st_coq with
            | Some s -> s
            | None -> Program.fail_diag ~stage:(Some sid) ~code:"contract_derivation_failed" ~detail:"Failed to derive stage contract" "contract derivation failed"
          in
          let values_clauses = Program.derive_stage_values_clauses prog_json st_json in
          let contract_json = Program.contract_to_json derived_schema values_clauses in
          let witness_opt = Program.stage_witness_opt prog_json st_json prog_witness_opt in
          let adm = Program.admit_stage cache
            ~symbol:sym ~normalized_source:norm_src ~contract_json
            ~witness_opt ~profile ~policy ~device ~schedule ~labels_hint:None ~stage_id:(Some sid) () in
          let st_caller = Program.stage_caller_of_program_caller prog_json st_json caller_json in
          let val_req = J.Object [
            ("operation", J.String "validate-caller");
            ("device", J.String device);
            ("profile", J.String profile);
            ("normalized_source", adm.Program.normalized_source);
            ("contract", contract_json);
            ("witness", adm.Program.stage_witness);
            ("numerical_policy", J.String (Program.stage_admission_policy policy));
            ("schedule", J.Array schedule);
            ("caller", st_caller);
          ] in
          let ans = Program.call_public_source_with adm.Program.ps_cmd val_req in
          if J.optional "ok" ans <> Some (J.Bool true) || J.optional "accepted" ans <> Some (J.Bool true) then begin
            all_ok := false;
            failed_stage := Some sid
          end
        end
      end
    ) (List.combine stages coq_prog.K.pp_stages);
    J.Object [
      ("ok", J.Bool true);
      ("accepted", J.Bool !all_ok);
      ("failed_stage", match !failed_stage with Some s -> J.String s | None -> J.Null);
    ]

(* Execute all stages of a program in order on a concrete caller, threading
   updated allocation bytes from stage to stage. *)
let execute_program (cache : Program.admitted_stage Cache.t) (req : J.t) : J.t =
  let prog_json = J.get "program" req in
  let caller_json = J.get "caller" req in
  (match Program.validate_program_caller_precheck prog_json caller_json with
   | Ok () -> ()
   | Error msg -> Program.fail_diag ~code:"caller_rejected" ~detail:msg msg);
  let original = match J.optional "original" req with Some (J.Bool b) -> b | _ -> false in
  let profile = match J.optional "profile" req with Some (J.String p) -> p | _ -> "h100@v0" in
  let device = match J.optional "device" req with Some (J.String d) -> d | _ -> "pipeline-model" in
  let stages = J.array (J.get "stages" prog_json) in
  if not original then begin
    match List.find_opt Rewrites.is_native_launch stages with
    | Some st_nat ->
      let sid = J.field_s "id" st_nat in
      Program.fail_diag ~stage:(Some sid) ~code:"native_execution_requires_gpu"
        ~detail:("Stage '" ^ sid ^ "' is a lowered native GPU launch and cannot be executed in the CPU reference interpreter; pass original=True to execute the generation-0 serial reference")
        ~hint:(Some "Call session.execute(caller, original=True) for CPU reference execution or session.build(...) for GPU deployment")
        "native_execution_requires_gpu"
    | None -> ()
  end;
  let coq_prog = Program.pipeline_program_of_json prog_json in
  let fast_idx = Program.build_fast_prog_index coq_prog in
  let symbols = J.get "symbols" prog_json in
  let prog_witness_opt = Program.optional_program_witness prog_json req in
  let cur_caller = ref caller_json in
  let op = if original then "source-execute" else "execute" in
  List.iteri (fun _idx (st_json, st_coq) ->
    let sid = J.field_s "id" st_json in
    let sym = J.field_s "symbol" st_json in
    let policy = match J.optional "policy" st_json with Some (J.String p) -> p | _ -> "exact" in
    let schedule = if original then [] else match J.optional "schedule" st_json with Some (J.Array s) -> s | _ -> [] in
    let norm_src = J.get sym symbols in
    let derived_schema =
      match Program.fast_derive_stage_contract coq_prog fast_idx st_coq with
      | Some s -> s
      | None -> Program.fail_diag ~stage:(Some sid) ~code:"contract_derivation_failed" ~detail:"Failed to derive stage contract" "contract derivation failed"
    in
    let values_clauses = Program.derive_stage_values_clauses prog_json st_json in
    let contract_json = Program.contract_to_json derived_schema values_clauses in
    let witness_opt = Program.stage_witness_opt prog_json st_json prog_witness_opt in
    let adm = Program.admit_stage cache
      ~symbol:sym ~normalized_source:norm_src ~contract_json
      ~witness_opt ~profile ~policy ~device ~schedule ~labels_hint:None ~stage_id:(Some sid) () in
    let st_caller = Program.stage_caller_of_program_caller prog_json st_json !cur_caller in
    let exec_req = J.Object [
      ("operation", J.String op);
      ("device", J.String device);
      ("profile", J.String profile);
      ("normalized_source", adm.Program.normalized_source);
      ("contract", contract_json);
      ("witness", adm.Program.stage_witness);
      ("numerical_policy", J.String (Program.stage_admission_policy policy));
      ("schedule", J.Array schedule);
      ("caller", st_caller);
    ] in
    let ans = Program.call_public_source_with adm.Program.ps_cmd exec_req in
    if J.optional "ok" ans <> Some (J.Bool true) then begin
      let reason = match J.optional "reason" ans with Some (J.String r) -> r | _ -> "caller-rejected" in
      Program.fail_diag ~stage:(Some sid) ~code:"caller_rejected" ~detail:("Stage '" ^ sid ^ "' execution refused: " ^ reason) reason
    end;
    let obs = J.get "observation" ans in
    let obs_allocs = J.array (J.get "allocations" obs) in
    let updated_by_id = Hashtbl.create 16 in
    List.iter (fun a ->
      Hashtbl.replace updated_by_id (J.field_int "identity" a) a
    ) obs_allocs;
    let prev_allocs = J.array (J.get "allocations" !cur_caller) in
    let merged_allocs = List.map (fun prev ->
      let id = J.field_int "identity" prev in
      match Hashtbl.find_opt updated_by_id id with
      | None -> prev
      | Some upd ->
        let new_bytes = J.get "bytes" upd in
        let kvs = List.filter (fun (k, _) -> k <> "bytes" && k <> "buffer") (J.object_fields prev) in
        J.Object (kvs @ [("bytes", new_bytes)])
    ) prev_allocs in
    cur_caller := J.Object [
      ("arguments", J.get "arguments" !cur_caller);
      ("allocations", J.Array merged_allocs);
    ]
  ) (List.combine stages coq_prog.K.pp_stages);
  J.Object [
    ("ok", J.Bool true);
    ("observation", J.Object [("allocations", J.get "allocations" !cur_caller)]);
  ]

(* Single source of truth for registered passes, profiles, and graph rewrite families *)
let registry_command (cache : Program.admitted_stage Cache.t) : J.t =
  let caps = Program.call_public_source (J.Object [("operation", J.String "capabilities")]) in
  let profs = Program.call_public_source (J.Object [("operation", J.String "profiles")]) in
  let dummy_norm = J.Object [
    ("schema", J.String "kcert.normalized-source/v1");
    ("gpu_symbol", J.String "device");
    ("kernel_symbol", J.String "noop");
    ("parameters", J.Array [J.Array [J.of_int 0; J.String "memref<4xf32>"]]);
    ("body", J.Object [
      ("arguments", J.Array [J.Array [J.of_int 0; J.String "memref<4xf32>"]]);
      ("operations", J.Array [
        J.Object [
          ("name", J.String "gpu.return");
          ("operands", J.Array []);
          ("results", J.Array []);
          ("attributes", J.Object []);
          ("regions", J.Array []);
          ("site", J.of_int 1);
        ]
      ]);
    ]);
    ("declarations", J.Object [("gpu.kernel", J.Object [("kind", J.String "unit")])]);
    ("text_binding", J.Object [
      ("source_sha256", J.String "0");
      ("canonical_sha256", J.String "0");
      ("pins_sha256", J.String "0");
      ("parser_sha256", J.String "0");
      ("converter_sha256", J.String "0");
    ]);
  ] in
  let dummy_contract = J.Object [
    ("schema", J.String "kcert.source-contract/v1");
    ("scalars", J.Array []);
    ("buffers", J.Array [
      J.Object [
        ("argument", J.of_int 0);
        ("alignment", J.of_int 16);
        ("readable", J.Bool false);
        ("writable", J.Bool false);
        ("initialized", J.Array []);
      ]
    ]);
    ("separations", J.Array []);
  ] in
  let adm = Program.admit_stage cache
    ~symbol:"noop" ~normalized_source:dummy_norm ~contract_json:dummy_contract
    ~witness_opt:None ~profile:"h100@v0" ~policy:"exact" ~device:"registry"
    ~schedule:[] ~labels_hint:None () in
  let (coq_target, coq_session, _) = Lazy.force adm.Program.coq_state in
  let entries = K.numerical_source_catalog_api_descriptions coq_target coq_session in
  let registry_entry extra d = J.Object ([
    ("name", J.String (Coq_conv.native_string d.K.catalog_entry_name));
    ("version", J.of_int d.K.catalog_entry_version)] @ extra) in
  let policy = J.String (Coq_conv.native_string K.bfloat_native_policy) in
  let fp8_policy = J.String (Coq_conv.native_string K.fp8_native_policy) in
  let passes = List.map (registry_entry []) entries @
    List.map (registry_entry [("policy", policy)]) (K.bfloat_native_descriptions coq_target coq_session) @
    List.map (registry_entry [("policy", fp8_policy)]) (K.fp8_native_descriptions coq_target coq_session) in
  J.Object [
    ("ok", J.Bool true);
    ("build_identity", J.String (Public_source.build_identity ()));
    ("graph_rewrites", J.of_string_list ["reorder"; "prune_dead"; "fuse"; "expand"]);
    ("fusion_families", J.of_string_list ["same_index"; "horizontal"]);
    ("expand_families", J.of_string_list ["split_k"; "nhwc_layout"; "bn_split_stats"; "winograd_f2x2"; "space_to_depth"; "collapse_conv_transpose_mean"; "pack_phase_weights"]);
    ("subgraph_lowerings", J.of_string_list ["cta.stable_row"; "cta.norm"; "contraction.strided_leaf"; "attention.online_softmax"; "attention.fused_online_sdpa"; "reduction.cta_row_reduce"; "contraction.tf32_mma_bmm"; "trn.bf16_gemm"; "trn.rmsnorm"; "trn.online_softmax"; "trn.fused_online_sdpa"; "trn.lnc2_bf16_gemm"; "trn.fp8_double_row_gemm"; "tpu.bf16_gemm"; "tpu.rmsnorm"; "tpu.online_softmax"; "tpu.fused_online_sdpa"]);
    ("passes", J.Array passes);
    ("profiles", match J.optional "profiles" profs with Some p -> p | None -> J.Array []);
    ("neuron_profiles", match J.optional "neuron_profiles" profs with Some p -> p | None -> J.Array []);
    ("tpu_profiles", match J.optional "tpu_profiles" profs with Some p -> p | None -> J.Array []);
    ("admission", match J.optional "admission" caps with Some a -> a | None -> J.Object []);
  ]

let cache_stats_json cache =
  let hits, misses, evictions, sz, cap = Cache.stats cache in
  J.Object [
    ("ok", J.Bool true);
    ("hits", J.of_int hits);
    ("misses", J.of_int misses);
    ("evictions", J.of_int evictions);
    ("size", J.of_int sz);
    ("capacity", J.of_int cap);
  ]

let worker_command () =
  let cache : Program.admitted_stage Cache.t = Cache.create () in
  fun (line : string) ->
    try
      if String.length line > 268435456 then
        J.to_string (J.Object [
          ("ok", J.Bool false);
          ("reason", J.String "request-too-large");
          ("diagnostic", J.Object [("code", J.String "request_too_large")]);
        ])
      else
        let req = J.parse line in
        (* Optional cache capacity reconfiguration for tests *)
        (match J.optional "cache_capacity" req with
         | Some v -> Cache.set_capacity cache (J.int v)
         | None -> ());
        let resp = match J.field_s "operation" req with
          | "admit-program" -> Program.admit_program cache req
          | "check-graph-rewrite" -> Rewrites.check_graph_rewrite cache req
          | "check-stage-pass" -> Rewrites.check_stage_pass cache req
          | "check-subgraph-lower" -> Subgraphs.check_subgraph_lower cache req
          | "emit-stage" -> emit_stage cache req
          | "stage-output-budgets" -> stage_output_budgets cache req
          | "verify-pipeline-caller" -> verify_pipeline_caller cache req
          | "execute-program" -> execute_program cache req
          | "registry" -> registry_command cache
          | "cache-stats" -> cache_stats_json cache
          | "emit-proved" -> Program.call_public_source req
          | "admit-extended" -> Program.call_public_source req
          | "emit-extended" -> Program.call_public_source req
          | "emit-hopper-wgmma" -> J.parse (Public_source.command line)
          | "emit-training-bwd" -> J.parse (Public_source.command line)
          | op ->
            Program.fail_diag ~code:"unknown_operation" ~detail:("Unknown worker operation: " ^ op) "unknown-operation"
        in
        J.to_string resp
    with
    | Program.Diagnostic (reason, diag) ->
      J.to_string (J.Object [
        ("ok", J.Bool false);
        ("reason", J.String reason);
        ("diagnostic", diag);
      ])
    | Public_source.Internal_error name ->
      J.to_string (J.Object [
        ("ok", J.Bool false);
        ("reason", J.String "internal-error");
        ("exception", J.String name);
      ])
    | (Stack_overflow | Out_of_memory) as exn ->
      J.to_string (J.Object [
        ("ok", J.Bool false);
        ("reason", J.String "internal-error");
        ("exception", J.String (Printexc.to_string exn));
      ])
    | Failure msg | Invalid_argument msg ->
      J.to_string (J.Object [
        ("ok", J.Bool false);
        ("reason", J.String msg);
        ("diagnostic", J.Object [("code", J.String "malformed_request"); ("detail", J.String msg)]);
      ])
    | exn ->
      J.to_string (J.Object [
        ("ok", J.Bool false);
        ("reason", J.String "internal-error");
        ("exception", J.String (Printexc.to_string exn));
      ])
