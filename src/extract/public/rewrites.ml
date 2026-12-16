(* Verified graph rewrites (reorder, prune_dead, fuse via same_index) and
   single-stage pass application (check-stage-pass) calling the Coq checkers. *)
module K = Kcert_core
module J = Coq_conv.Json

(* Map pipeline stage arguments to flat K.source_pipeline_argument indices,
   giving identical PScaledArg (p, stride) the same canonical index so
   pipeline_linked in Coq's SameIndexForm / SameIndexNestForm matches them.
   Also tracks reverse mapping for native_launch argument recovery. *)
type binding_table = {
  bt_bind : K.pipeline_stage_arg list -> K.source_pipeline_argument list;
  bt_num_bufs : int;
  bt_public_arity : int;
  bt_scaled_list : unit -> (int * int * int64) list; (* (slot, param, stride) *)
}

let make_binding_table_full (prog : K.pipeline_program) : binding_table =
  let num_bufs = List.length prog.K.pp_buffers in
  let base_pub = num_bufs in
  let base_scaled = num_bufs + prog.K.pp_public_arity in
  let scaled_tbl : ((int * int64), int) Hashtbl.t = Hashtbl.create 16 in
  let scaled_rev : (int * int * int64) list ref = ref [] in
  let next_scaled = ref base_scaled in
  let scaled_id p stride =
    let s64 = Coq_conv.int64_of_z stride in
    let key = (p, s64) in
    match Hashtbl.find_opt scaled_tbl key with
    | Some id -> id
    | None ->
      let id = !next_scaled in
      incr next_scaled;
      Hashtbl.replace scaled_tbl key id;
      scaled_rev := (id, p, s64) :: !scaled_rev;
      id
  in
  let bind_fn (args : K.pipeline_stage_arg list) =
    List.map (function
      | K.StageBufferArg b -> K.PipelineArgument b
      | K.StageIndexArg (K.PConst c) -> K.PipelineIndex c
      | K.StageIndexArg (K.PArg p) -> K.PipelineArgument (base_pub + p)
      | K.StageIndexArg (K.PScaledArg (p, stride)) -> K.PipelineArgument (scaled_id p stride)
      | K.StageFloatArg p -> K.PipelineArgument (base_pub + p)
    ) args
  in
  {
    bt_bind = bind_fn;
    bt_num_bufs = num_bufs;
    bt_public_arity = prog.K.pp_public_arity;
    bt_scaled_list = (fun () -> List.rev !scaled_rev);
  }

let make_binding_table (prog : K.pipeline_program) =
  (make_binding_table_full prog).bt_bind

let is_native_launch (st_json : J.t) : bool =
  match J.optional "kind" st_json with
  | Some (J.String "native_launch") -> true
  | _ -> false

(* Compute root-level separation pairs across all buffer handles 0 .. B-1. *)
let root_separations (prog : K.pipeline_program) : (int * int) list =
  let n = List.length prog.K.pp_buffers in
  let resolved = Array.init n (fun i -> K.resolve_buffer prog.K.pp_buffers i) in
  let pairs = ref [] in
  for i = 0 to n - 1 do
    for j = i + 1 to n - 1 do
      match resolved.(i), resolved.(j) with
      | Some r1, Some r2 ->
        if (r1.K.rb_is_internal <> r2.K.rb_is_internal || r1.K.rb_root_id <> r2.K.rb_root_id) && K.buffers_disjointb prog i j then
          pairs := (i, j) :: !pairs
      | _, _ -> ()
    done
  done;
  List.rev !pairs

let internal_buffer_handles (prog : K.pipeline_program) : int list =
  let n = List.length prog.K.pp_buffers in
  let acc = ref [] in
  for i = 0 to n - 1 do
    match K.resolve_buffer prog.K.pp_buffers i with
    | Some rb when rb.K.rb_is_internal -> acc := i :: !acc
    | _ -> ()
  done;
  List.rev !acc

let drop_tail n xs =
  let rec go k l = if k <= 0 then l else match l with [] -> [] | _ :: t -> go (k - 1) t in
  go n xs

let dead_flags_of_prog (coq_prog : K.pipeline_program) : J.t =
  let fast_idx = Program.build_fast_prog_index coq_prog in
  J.Array (List.mapi (fun idx _ ->
    J.Bool (Program.fast_stage_is_dead fast_idx idx)
  ) coq_prog.K.pp_stages)

let producers_of_prog (coq_prog : K.pipeline_program) (stage_ids : string array) : J.t =
  let fast_idx = Program.build_fast_prog_index coq_prog in
  J.Array (List.mapi (fun idx st_coq ->
    Program.fast_stage_producers_json fast_idx stage_ids idx st_coq
  ) coq_prog.K.pp_stages)

let find_stage_index (stages : J.t list) (sid : string) : int option =
  let rec go i = function
    | [] -> None
    | s :: rest -> if J.field_s "id" s = sid then Some i else go (i + 1) rest
  in go 0 stages

(* Admit serial stages into Coq components; already-lowered native_launch stages
   return None so graph rewrites treat their declared reads/writes as opaque barriers. *)
let admit_components_opt_with_binder (cache : Program.admitted_stage Cache.t)
    (prog_json : J.t) (coq_prog : K.pipeline_program)
    ~(prog_witness_opt : J.t option)
    ~(profile : string) ~(device : string) =
  let symbols = J.get "symbols" prog_json in
  let stage_jsons = J.array (J.get "stages" prog_json) in
  let bt = make_binding_table_full coq_prog in
  let admitted = List.map2 (fun st_json st_coq ->
    if is_native_launch st_json then begin
      ignore (bt.bt_bind st_coq.K.psc_args);
      None
    end else begin
      let sid = J.field_s "id" st_json in
      let sym = J.field_s "symbol" st_json in
      let policy = match J.optional "policy" st_json with Some (J.String p) -> p | _ -> "exact" in
      let schedule = match J.optional "schedule" st_json with Some (J.Array s) -> s | _ -> [] in
      let norm_src = J.get sym symbols in
      let derived_schema =
        match K.derive_stage_contract coq_prog st_coq with
        | Some s -> s
        | None -> Program.fail_diag ~stage:(Some sid) ~code:"contract_derivation_failed" ~detail:"Failed to derive stage contract" "contract derivation failed"
      in
      let values_clauses = Program.derive_stage_values_clauses prog_json st_json in
      let contract_json = Program.contract_to_json derived_schema values_clauses in
      let witness_opt = Program.stage_witness_opt prog_json st_json prog_witness_opt in
      let admitted = Program.admit_stage cache
        ~symbol:sym ~normalized_source:norm_src ~contract_json
        ~witness_opt ~profile ~policy ~device ~schedule ~labels_hint:None ~stage_id:(Some sid) () in
      let bindings = bt.bt_bind st_coq.K.psc_args in
      let (coq_target, coq_session, coq_handle) = Lazy.force admitted.Program.coq_state in
      let comp = K.make_source_pipeline_component coq_target coq_session coq_handle bindings in
      Some (admitted, comp, bindings)
    end
  ) stage_jsons coq_prog.K.pp_stages in
  (admitted, bt)

let admit_slice_with_lazy_retained (cache : Program.admitted_stage Cache.t)
    (prog_json : J.t) (coq_prog : K.pipeline_program)
    ~(prog_witness_opt : J.t option)
    ~(profile : string) ~(device : string)
    ~(start_idx : int) ~(k_len : int) =
  let symbols = J.get "symbols" prog_json in
  let stage_jsons = J.array (J.get "stages" prog_json) in
  let bt = make_binding_table_full coq_prog in
  (* Bind every stage's arguments in pipeline order first so the binding table
     is 100% identical to admit_components_opt_with_binder. *)
  let bound = List.map2 (fun st_json st_coq ->
    let bindings = bt.bt_bind st_coq.K.psc_args in
    (st_json, st_coq, bindings)
  ) stage_jsons coq_prog.K.pp_stages in
  let admit_one (st_json, st_coq, bindings) =
    let sid = J.field_s "id" st_json in
    let sym = J.field_s "symbol" st_json in
    let policy = match J.optional "policy" st_json with Some (J.String p) -> p | _ -> "exact" in
    let schedule = match J.optional "schedule" st_json with Some (J.Array s) -> s | _ -> [] in
    let norm_src = J.get sym symbols in
    let derived_schema =
      match K.derive_stage_contract coq_prog st_coq with
      | Some s -> s
      | None -> Program.fail_diag ~stage:(Some sid) ~code:"contract_derivation_failed" ~detail:"Failed to derive stage contract" "contract derivation failed"
    in
    let values_clauses = Program.derive_stage_values_clauses prog_json st_json in
    let contract_json = Program.contract_to_json derived_schema values_clauses in
    let witness_opt = Program.stage_witness_opt prog_json st_json prog_witness_opt in
    let admitted = Program.admit_stage cache
      ~symbol:sym ~normalized_source:norm_src ~contract_json
      ~witness_opt ~profile ~policy ~device ~schedule ~labels_hint:None ~stage_id:(Some sid) () in
    let (coq_target, coq_session, coq_handle) = Lazy.force admitted.Program.coq_state in
    let comp = K.make_source_pipeline_component coq_target coq_session coq_handle bindings in
    (admitted, comp, bindings)
  in
  let slice_adms = ref [] in
  let retained_serial_inputs = ref [] in
  let retained_native_coq = ref [] in
  List.iteri (fun i ((st_json, st_coq, _) as item) ->
    if i >= start_idx && i < start_idx + k_len then begin
      if is_native_launch st_json then
        Program.fail_diag ~stage:(Some (J.field_s "id" st_json)) ~code:"already_lowered"
          ~detail:"Slice contains already-lowered stage" "slice already lowered";
      slice_adms := admit_one item :: !slice_adms
    end else if is_native_launch st_json then
      retained_native_coq := st_coq :: !retained_native_coq
    else
      retained_serial_inputs := item :: !retained_serial_inputs
  ) bound;
  let slice_adms = List.rev !slice_adms in
  let retained_native_coq = List.rev !retained_native_coq in
  let retained_serial_inputs = List.rev !retained_serial_inputs in
  let retained_serial_lazy = lazy (List.map (fun item -> let (_, c, _) = admit_one item in c) retained_serial_inputs) in
  let admitted_opts_lazy = lazy (
    List.mapi (fun i ((st_json, _, _) as item) ->
      if i >= start_idx && i < start_idx + k_len then Some (List.nth slice_adms (i - start_idx))
      else if is_native_launch st_json then None
      else Some (admit_one item)
    ) bound
  ) in
  (slice_adms, retained_serial_lazy, retained_native_coq, admitted_opts_lazy, bt)

let admit_all_components_with_binder (cache : Program.admitted_stage Cache.t)
    (prog_json : J.t) (coq_prog : K.pipeline_program)
    ~(prog_witness_opt : J.t option)
    ~(profile : string) ~(device : string) =
  let opts, bt = admit_components_opt_with_binder cache prog_json coq_prog ~prog_witness_opt ~profile ~device in
  (opts, bt.bt_bind)

let admit_all_components cache prog_json coq_prog ~prog_witness_opt ~profile ~device =
  fst (admit_all_components_with_binder cache prog_json coq_prog ~prog_witness_opt ~profile ~device)

let buffer_name_of_id (prog_json : J.t) (b : int) : string =
  let bufs = J.array (J.get "buffers" prog_json) in
  match List.nth_opt bufs b with
  | Some obj ->
    (match J.optional "name" obj with
     | Some (J.String nm) -> nm
     | _ -> "buf#" ^ string_of_int b)
  | None -> "buf#" ^ string_of_int b

let stage_arg_bufs (st_coq : K.pipeline_stage_call) (positions : int list) : int list =
  List.filter_map (fun pos ->
    match List.nth_opt st_coq.K.psc_args pos with
    | Some (K.StageBufferArg b) -> Some b
    | _ -> None
  ) positions

(* ---- 1. reorder ---- *)
let check_reorder (cache : Program.admitted_stage Cache.t) (req : J.t) : J.t =
  let prog_json = J.get "program" req in
  let profile = match J.optional "profile" req with Some (J.String p) -> p | _ -> "h100@v0" in
  let device = match J.optional "device" req with Some (J.String d) -> d | _ -> "pipeline-model" in
  let first_id = J.field_s "first" req in
  let second_id = J.field_s "second" req in
  let stages = J.array (J.get "stages" prog_json) in
  let idx1 = match find_stage_index stages first_id with
    | Some i -> i
    | None -> Program.fail_diag ~stage:(Some first_id) ~code:"unknown_stage" ~detail:("Unknown stage: " ^ first_id) "unknown stage"
  in
  let idx2 = match find_stage_index stages second_id with
    | Some i -> i
    | None -> Program.fail_diag ~stage:(Some second_id) ~code:"unknown_stage" ~detail:("Unknown stage: " ^ second_id) "unknown stage"
  in
  if idx2 <> idx1 + 1 then
    Program.fail_diag ~stages:(Some [first_id; second_id]) ~code:"non_adjacent"
      ~detail:("Stages '" ^ first_id ^ "' and '" ^ second_id ^ "' are not adjacent (indices " ^ string_of_int idx1 ^ " and " ^ string_of_int idx2 ^ ")")
      ~hint:(Some "reorder requires adjacent stages (first immediately followed by second)")
      "stages are not adjacent";
  let coq_prog = Program.pipeline_program_of_json prog_json in
  let s1 = List.nth coq_prog.K.pp_stages idx1 in
  let s2 = List.nth coq_prog.K.pp_stages idx2 in
  (* Graph-level check (handles both root separations and subview interval disjointness) *)
  (match K.program_reorder_graph_check coq_prog idx1 with
   | None ->
     let w1 = stage_arg_bufs s1 s1.K.psc_writes in
     let r1 = stage_arg_bufs s1 s1.K.psc_reads in
     let w2 = stage_arg_bufs s2 s2.K.psc_writes in
     let r2 = stage_arg_bufs s2 s2.K.psc_reads in
     let find_conflict xs ys =
       List.concat_map (fun x ->
         List.filter_map (fun y ->
           if not (K.buffers_disjointb coq_prog x y) then Some (buffer_name_of_id prog_json x) else None
         ) ys
       ) xs
     in
     let raw = find_conflict w1 r2 in
     let war = find_conflict r1 w2 in
     let waw = find_conflict w1 w2 in
     let hazard, bufs =
       if raw <> [] then ("RAW", raw)
       else if war <> [] then ("WAR", war)
       else ("WAW", waw)
     in
     Program.fail_diag ~stages:(Some [first_id; second_id]) ~code:"aliasing_conflict"
       ~detail:("Cannot reorder '" ^ first_id ^ "' and '" ^ second_id ^ "': " ^ hazard ^ " hazard on " ^ String.concat ", " bufs)
       ~hint:(Some "Stages must have disjoint read/write footprints (no RAW, WAR, or WAW hazard)")
       ~extra:[("hazard", J.String hazard); ("buffers", J.of_string_list bufs)]
       ("reorder violates " ^ hazard ^ " dependency")
   | Some _ -> ());
  (* Always verify decoded Coq kernel AST load/store footprints (never trust JSON psc_reads/psc_writes
     for serial stages; native_launch stages act as opaque read/write barriers checked above). *)
  let prog_witness_opt = Program.optional_program_witness prog_json req in
  let admitted_list = admit_all_components cache prog_json coq_prog ~prog_witness_opt ~profile ~device in
  let seps = root_separations coq_prog in
  let bufs_disjoint_all xs ys =
    List.for_all (fun x -> List.for_all (fun y -> K.buffers_disjointb coq_prog x y) ys) xs
  in
  let ast_ok =
    match List.nth admitted_list idx1, List.nth admitted_list idx2 with
    | Some (adm1, c1, _), Some (_, c2, _) ->
      let (t1, _, _) = Lazy.force adm1.Program.coq_state in
      K.program_reorder_check t1 c1 c2 seps
      || K.program_reorder_ast_buffers_check t1 coq_prog c1 c2
    | Some (adm1, c1, _), None ->
      let (t1, _, _) = Lazy.force adm1.Program.coq_state in
      let w2 = stage_arg_bufs s2 s2.K.psc_writes in
      let r2 = stage_arg_bufs s2 s2.K.psc_reads in
      (match K.component_store_pipeline_args t1 c1,
             K.component_load_pipeline_args t1 c1 with
       | Some w1, Some r1 -> bufs_disjoint_all w1 r2 && bufs_disjoint_all r1 w2 && bufs_disjoint_all w1 w2
       | _, _ -> false)
    | None, Some (adm2, c2, _) ->
      let (t2, _, _) = Lazy.force adm2.Program.coq_state in
      let w1 = stage_arg_bufs s1 s1.K.psc_writes in
      let r1 = stage_arg_bufs s1 s1.K.psc_reads in
      (match K.component_store_pipeline_args t2 c2,
             K.component_load_pipeline_args t2 c2 with
       | Some w2, Some r2 -> bufs_disjoint_all w1 r2 && bufs_disjoint_all r1 w2 && bufs_disjoint_all w1 w2
       | _, _ -> false)
    | None, None ->
      (* Both are native_launch; program_reorder_graph_check already verified disjointness. *)
      true
  in
  if not ast_ok then
    Program.fail_diag ~stages:(Some [first_id; second_id]) ~code:"aliasing_conflict"
      ~detail:("Coq kernel AST reorder check refused swapping '" ^ first_id ^ "' and '" ^ second_id ^ "'")
      ~extra:[("hazard", J.String "AST_CONFLICT"); ("buffers", J.Array [])]
      "reorder refused by Coq AST checker";
  J.Object [
    ("ok", J.Bool true);
    ("rewrite", J.String "reorder");
    ("swapped", J.of_string_list [first_id; second_id]);
    ("index", J.of_int idx1);
  ]

(* ---- 2. prune_dead ---- *)
let check_prune_dead (cache : Program.admitted_stage Cache.t) (req : J.t) : J.t =
  let prog_json = J.get "program" req in
  let profile = match J.optional "profile" req with Some (J.String p) -> p | _ -> "h100@v0" in
  let device = match J.optional "device" req with Some (J.String d) -> d | _ -> "pipeline-model" in
  let stages = J.array (J.get "stages" prog_json) in
  let coq_prog = Program.pipeline_program_of_json prog_json in
  let requested =
    match J.optional "stages" req with
    | Some (J.Array xs) -> Some (List.map J.string xs)
    | _ -> None
  in
  let prog_witness_opt = Program.optional_program_witness prog_json req in
  let admitted_list = admit_all_components cache prog_json coq_prog ~prog_witness_opt ~profile ~device in
  let seps = root_separations coq_prog in
  let int_args = internal_buffer_handles coq_prog in
  let ast_prune_dead_ok cur_prog cur_admitted idx =
    match List.nth cur_admitted idx with
    | None ->
      (* Native launches are lowered opaque barriers; never auto-prune a native launch. *)
      false
    | Some (adm, comp, _) ->
      let (t, _, _) = Lazy.force adm.Program.coq_state in
      let later_adm = drop_tail (idx + 1) cur_admitted in
      let later_coq = drop_tail (idx + 1) cur_prog.K.pp_stages in
      let later_comps = List.filter_map (function Some (_, c, _) -> Some c | None -> None) later_adm in
      let serial_ok =
        K.program_prune_dead_check t comp later_comps int_args seps
        || K.program_prune_dead_ast_buffers_check t cur_prog comp later_comps
      in
      if not serial_ok then false
      else
        (* Also ensure the pruned stage's AST stores are disjoint from every later native_launch's reads! *)
        match K.component_store_pipeline_args t comp with
        | None -> false
        | Some writes ->
          List.for_all2 (fun adm_opt st_c ->
            match adm_opt with
            | Some _ -> true
            | None ->
              let nat_reads = stage_arg_bufs st_c st_c.K.psc_reads in
              List.for_all (fun w -> List.for_all (fun r -> K.buffers_disjointb cur_prog w r) nat_reads) writes
          ) later_adm later_coq
  in
  let verify_dead_at idx =
    let sid = J.field_s "id" (List.nth stages idx) in
    let st_coq = List.nth coq_prog.K.pp_stages idx in
    match K.program_prune_dead_graph_check coq_prog idx with
    | None ->
      let writes = stage_arg_bufs st_coq st_coq.K.psc_writes in
      let pub_write = List.find_opt (fun w ->
        match K.resolve_buffer coq_prog.K.pp_buffers w with
        | Some rb -> not rb.K.rb_is_internal
        | None -> true
      ) writes in
      (match pub_write with
       | Some w ->
         Program.fail_diag ~stage:(Some sid) ~code:"live_intermediate"
           ~detail:("Stage '" ^ sid ^ "' writes public buffer '" ^ buffer_name_of_id prog_json w ^ "' and cannot be pruned")
           ~hint:(Some "Only stages whose written buffers are all internal and unread by later stages may be pruned")
           ~extra:[("buffer", J.String (buffer_name_of_id prog_json w)); ("scope", J.String "public"); ("readers", J.Array [])]
           "cannot prune stage writing public buffer"
       | None ->
         let later_jsons = drop_tail (idx + 1) stages in
         let later_coq = drop_tail (idx + 1) coq_prog.K.pp_stages in
         let readers = List.filter_map (fun (lj, lc) ->
           let rds = stage_arg_bufs lc lc.K.psc_reads in
           if List.exists (fun w -> List.exists (fun r -> not (K.buffers_disjointb coq_prog w r)) rds) writes
           then Some (J.field_s "id" lj)
           else None
         ) (List.combine later_jsons later_coq) in
         let buf_nm = match writes with w :: _ -> buffer_name_of_id prog_json w | [] -> "" in
         Program.fail_diag ~stage:(Some sid) ~code:"live_intermediate"
           ~detail:("Stage '" ^ sid ^ "' writes live internal buffer '" ^ buf_nm ^ "' read by: " ^ String.concat ", " readers)
           ~hint:(Some "Prune or fuse downstream readers before pruning this stage")
           ~extra:[("buffer", J.String buf_nm); ("scope", J.String "internal"); ("readers", J.of_string_list readers)]
           "cannot prune stage with live downstream readers")
    | Some _ ->
      if not (ast_prune_dead_ok coq_prog admitted_list idx) then
        Program.fail_diag ~stage:(Some sid) ~code:"live_intermediate"
          ~detail:("Coq AST prune_dead check refused dropping stage '" ^ sid ^ "'")
          ~extra:[("buffer", J.String ""); ("scope", J.String "internal"); ("readers", J.Array [])]
          "prune_dead refused by Coq AST checker"
  in
  let pruned_ids, final_prog =
    match requested with
    | Some ids ->
      (* Verify each requested stage (in reverse order so removing later dead stages can unlock earlier ones) *)
      let indices = List.map (fun sid ->
        match find_stage_index stages sid with
        | Some i -> (i, sid)
        | None -> Program.fail_diag ~stage:(Some sid) ~code:"unknown_stage" ~detail:("Unknown stage: " ^ sid) "unknown stage"
      ) ids in
      (* Check each against current graph, iteratively pruning from back to front *)
      let cur_prog = ref coq_prog in
      let cur_stages = ref stages in
      let cur_admitted = ref admitted_list in
      let sorted_desc = List.sort (fun (a, _) (b, _) -> compare b a) indices in
      List.iter (fun (_, sid) ->
        let idx = match find_stage_index !cur_stages sid with Some i -> i | None -> assert false in
        match K.program_prune_dead_graph_check !cur_prog idx with
        | None -> verify_dead_at (Option.get (find_stage_index stages sid))
        | Some next_prog ->
          if not (ast_prune_dead_ok !cur_prog !cur_admitted idx) then
            Program.fail_diag ~stage:(Some sid) ~code:"live_intermediate"
              ~detail:("Coq AST prune_dead check refused dropping stage '" ^ sid ^ "'")
              ~extra:[("buffer", J.String ""); ("scope", J.String "internal"); ("readers", J.Array [])]
              "prune_dead refused by Coq AST checker";
          cur_prog := next_prog;
          cur_stages := List.filteri (fun i _ -> i <> idx) !cur_stages;
          cur_admitted := List.filteri (fun i _ -> i <> idx) !cur_admitted
      ) sorted_desc;
      (ids, !cur_prog)
    | None ->
      (* Fixed-point backward pass: prune every provably dead internal stage *)
      let cur_prog = ref coq_prog in
      let cur_stages = ref stages in
      let cur_admitted = ref admitted_list in
      let pruned = ref [] in
      let changed = ref true in
      while !changed do
        changed := false;
        let n = List.length !cur_stages in
        let i = ref (n - 1) in
        while !i >= 0 do
          let idx = !i in
          (match K.program_prune_dead_graph_check !cur_prog idx with
           | Some next_prog ->
             if ast_prune_dead_ok !cur_prog !cur_admitted idx then begin
               let sid = J.field_s "id" (List.nth !cur_stages idx) in
               pruned := sid :: !pruned;
               cur_prog := next_prog;
               cur_stages := List.filteri (fun j _ -> j <> idx) !cur_stages;
               cur_admitted := List.filteri (fun j _ -> j <> idx) !cur_admitted;
               changed := true
             end
           | None -> ());
          decr i
        done
      done;
      (!pruned, !cur_prog)
  in
  J.Object [
    ("ok", J.Bool true);
    ("rewrite", J.String "prune_dead");
    ("pruned", J.of_string_list pruned_ids);
    ("dead_flags", dead_flags_of_prog final_prog);
  ]

(* ---- 3. fuse (via same_index / same_group) ----
   Both families share this handler; [check] is the extracted Coq checker
   (program_same_index_fuse_check3 or program_same_group_fuse_check, #1639) and
   returns the intermediates' positions in the producer's parameters (same_index:
   exactly one; same_group drop: one per dropped intermediate, e.g. mean and denom). *)
let check_fuse_slice_family ~(family : string) ~slot_table ~check (cache : Program.admitted_stage Cache.t) (req : J.t) : J.t =
  let prog_json = J.get "program" req in
  let profile = match J.optional "profile" req with Some (J.String p) -> p | _ -> "h100@v0" in
  let device = match J.optional "device" req with Some (J.String d) -> d | _ -> "pipeline-model" in
  let pair_ids = List.map J.string (J.array (J.get "stages" req)) in
  let (id_a, id_b) = match pair_ids with
    | [a; b] -> (a, b)
    | _ -> Program.fail_diag ~stages:(Some pair_ids) ~code:"invalid_fuse_arity" ~detail:"check-graph-rewrite fuse expects a pair [a, b]" "fuse expects pair"
  in
  let mode_str = J.field_s "mode" req in
  let mode = match mode_str with
    | "keep" -> K.ProgramFuseKeep
    | "drop" -> K.ProgramFuseDrop
    | "inplace" -> K.ProgramFuseInplace
    | m -> Program.fail_diag ~stages:(Some [id_a; id_b]) ~code:"invalid_mode" ~detail:("Unknown fusion mode: " ^ m) "unknown fusion mode"
  in
  let fused_name = J.field_s "name" req in
  let fused_norm = J.get "candidate" req in
  let fused_args_json = J.array (J.get "fused_args" req) in
  let fused_reads = List.map J.int (J.array (J.get "fused_reads" req)) in
  let fused_writes = List.map J.int (J.array (J.get "fused_writes" req)) in
  let stages = J.array (J.get "stages" prog_json) in
  let idx_a = match find_stage_index stages id_a with
    | Some i -> i
    | None -> Program.fail_diag ~stage:(Some id_a) ~code:"unknown_stage" ~detail:("Unknown stage: " ^ id_a) "unknown stage"
  in
  let idx_b = match find_stage_index stages id_b with
    | Some i -> i
    | None -> Program.fail_diag ~stage:(Some id_b) ~code:"unknown_stage" ~detail:("Unknown stage: " ^ id_b) "unknown stage"
  in
  if idx_b <> idx_a + 1 then begin
    let intervening =
      if idx_a < idx_b then
        List.filteri (fun i _ -> i > idx_a && i < idx_b) stages
        |> List.map (fun s -> J.field_s "id" s)
      else []
    in
    Program.fail_diag ~stages:(Some [id_a; id_b]) ~code:"non_adjacent"
      ~detail:("Stages '" ^ id_a ^ "' and '" ^ id_b ^ "' are not adjacent")
      ~hint:(Some "Call s.reorder(...) first to make stages adjacent before fusing")
      ~extra:[("intervening", J.of_string_list intervening); ("conflicting_buffers", J.Array [])]
      "stages in fuse are not adjacent"
  end;
  let coq_prog = Program.pipeline_program_of_json prog_json in
  let prog_witness_opt = Program.optional_program_witness prog_json req in
  let admitted_list, bt = admit_components_opt_with_binder cache prog_json coq_prog ~prog_witness_opt ~profile ~device in
  let bind_fn = bt.bt_bind in
  let (adm_a, comp_a, bindings_a) = match List.nth admitted_list idx_a with
    | Some x -> x
    | None -> Program.fail_diag ~stages:(Some [id_a; id_b]) ~code:"already_lowered" ~detail:("Stage '" ^ id_a ^ "' is already lowered as native_launch") "stage already lowered"
  in
  let (adm_b, comp_b, _bindings_b) = match List.nth admitted_list idx_b with
    | Some x -> x
    | None -> Program.fail_diag ~stages:(Some [id_a; id_b]) ~code:"already_lowered" ~detail:("Stage '" ^ id_b ^ "' is already lowered as native_launch") "stage already lowered"
  in
  let later_adm = drop_tail (idx_b + 1) admitted_list in
  let later_coq = drop_tail (idx_b + 1) coq_prog.K.pp_stages in
  let later_comps = List.filter_map (function Some (_, c, _) -> Some c | None -> None) later_adm in
  (* Derive contract for fused candidate stage F using Coq's derive_stage_contract! *)
  let fused_call_coq = {
    K.psc_id = Coq_conv.coq_string fused_name;
    psc_symbol = Coq_conv.coq_string fused_name;
    psc_args = List.map Program.pipeline_stage_arg_of_json fused_args_json;
    psc_reads = fused_reads;
    psc_writes = fused_writes;
  } in
  let fused_schema =
    match K.derive_stage_contract coq_prog fused_call_coq with
    | Some s -> s
    | None -> Program.fail_diag ~stages:(Some [id_a; id_b]) ~code:"contract_derivation_failed" ~detail:"Failed to derive fused stage contract" "fused contract derivation failed"
  in
  let fused_stage_dummy = J.Object [("args", J.Array fused_args_json)] in
  let fused_values = Program.derive_stage_values_clauses prog_json fused_stage_dummy in
  let fused_contract_json = Program.contract_to_json fused_schema fused_values in
  let fused_labels =
    Labels.propagate_fuse id_a adm_a.Program.labels id_b adm_b.Program.labels (J.get "body" fused_norm)
  in
  let fused_witness_opt = Program.stage_witness_opt prog_json fused_stage_dummy prog_witness_opt in
  let adm_f = Program.admit_stage cache
    ~symbol:fused_name ~normalized_source:fused_norm ~contract_json:fused_contract_json
    ~witness_opt:fused_witness_opt ~profile ~policy:"exact" ~device ~schedule:[]
    ~labels_hint:(Some fused_labels) ~stage_id:(Some fused_name) () in
  let bindings_f = bind_fn fused_call_coq.K.psc_args in
  let (t_f, s_f, h_f) = Lazy.force adm_f.Program.coq_state in
  let comp_f = K.make_source_pipeline_component t_f s_f h_f bindings_f in
  let seps = root_separations coq_prog in
  let int_args = internal_buffer_handles coq_prog in
  let (target, _, _) = Lazy.force adm_a.Program.coq_state in
  (* #1637: scaled-slot table (slot, base slot, stride, contract upper bound of the base scalar);
     same_group (#1639) adds a stride-1 entry per bounded public scalar (group_slot_bounds). *)
  let slots = slot_table coq_prog.K.pp_scalars bt.bt_num_bufs
      (List.map (fun (slot, p, st) -> ((slot, p), Coq_conv.z_of_int64 st)) (bt.bt_scaled_list ())) in
  (* Call the family's verified Coq checker (same_index: program_same_index_fuse_check3, check2 then the
     scaled-count nest check; same_group: several intermediates, #1639). It returns the intermediates'
     positions and the scaled-slot facts the acceptance used. *)
  match check target comp_a comp_b comp_f mode later_comps int_args seps slots with
  | Some ((pos :: _ as positions), used) ->
    let buf_of p =
      match List.nth_opt bindings_a p with
      | Some (K.PipelineArgument k) -> Some k
      | _ -> None
    in
    let inter_buf = buf_of pos in
    (* For drop mode, also verify no intermediate is read by any later native_launch stage! *)
    List.iter (fun p ->
      match mode, buf_of p with
      | K.ProgramFuseDrop, Some k ->
        let native_readers = List.filter_map (fun (adm_opt, st_c) ->
          match adm_opt with
          | Some _ -> None
          | None ->
            let rds = stage_arg_bufs st_c st_c.K.psc_reads in
            if List.exists (fun r -> not (K.buffers_disjointb coq_prog k r)) rds then Some (Coq_conv.native_string st_c.K.psc_id) else None
        ) (List.combine later_adm later_coq) in
        if native_readers <> [] then
          let bname = buffer_name_of_id prog_json k in
          Program.fail_diag ~stages:(Some [id_a; id_b]) ~code:"live_intermediate"
            ~detail:("Cannot drop intermediate buffer '" ^ bname ^ "' still read by native_launch: " ^ String.concat ", " native_readers)
            ~extra:[("buffer", J.String bname); ("scope", J.String "internal"); ("readers", J.of_string_list native_readers)]
            ("live intermediate read by native launch: " ^ bname)
      | _, _ -> ()) positions;
    let rel = match mode with
      | K.ProgramFuseKeep | K.ProgramFuseInplace -> "bitwise/v1"
      | K.ProgramFuseDrop -> "bitwise-outside/v1"
    in
    let take n xs =
      let rec go k l acc = if k <= 0 then List.rev acc else match l with [] -> List.rev acc | h :: t -> go (k - 1) t (h :: acc) in
      go n xs []
    in
    let post_stages = take idx_a coq_prog.K.pp_stages @ [fused_call_coq] @ drop_tail (idx_b + 1) coq_prog.K.pp_stages in
    let post_prog = { coq_prog with K.pp_stages = post_stages } in
    let post_stage_ids =
      Array.of_list (
        List.map (fun s -> J.field_s "id" s) (take idx_a stages)
        @ [fused_name]
        @ List.map (fun s -> J.field_s "id" s) (drop_tail (idx_b + 1) stages)
      )
    in
    J.Object ([
      ("ok", J.Bool true);
      ("rewrite", J.String "fuse");
      ("via", J.String family);
      ("mode", J.String mode_str);
      ("relation", J.String rel);
      ("intermediate_position", J.of_int pos);
      ("intermediate_buffer", match inter_buf with Some k -> J.of_int k | None -> J.Null);
    ] @ (if family = "same_index" then [] else [
      ("intermediate_positions", J.Array (List.map J.of_int positions));
      ("intermediate_buffers", J.Array (List.map (fun p -> match buf_of p with Some k -> J.of_int k | None -> J.Null) positions));
    ]) @ [
      ("stage_identity", J.String adm_f.Program.stage_identity);
      ("derived_contract", fused_contract_json);
      ("labels", Labels.to_json adm_f.Program.labels);
      ("description", adm_f.Program.description);
      ("dead_flags", dead_flags_of_prog post_prog);
      ("producers", producers_of_prog post_prog post_stage_ids);
    ] @ (if used = [] then [] else [("value_premises", J.Array (List.map (fun (((slot, base), st), up) ->
      J.Object [("kind", J.String "scaled-slot"); ("slot", J.of_int slot); ("param", J.of_int (base - bt.bt_num_bufs));
                ("stride", J.Integer (Coq_conv.int64_of_z st)); ("upper", J.Integer (Coq_conv.int64_of_z up))]) used))]))
  | Some ([], _) | None ->
    (* Diagnose why it failed: live/public intermediate under drop vs body/aliasing refusal *)
    if mode = K.ProgramFuseDrop then begin
      let all_bufs = List.init (List.length coq_prog.K.pp_buffers) (fun i -> i) in
      match check target comp_a comp_b comp_f K.ProgramFuseDrop [] all_bufs seps slots with
      | Some ((_ :: _ as positions), _) ->
        let diag_of pos =
          let inter_k = match List.nth_opt bindings_a pos with Some (K.PipelineArgument k) -> k | _ -> -1 in
          let is_int = List.mem inter_k int_args in
          let later_ids =
            let rec drop n xs = if n <= 0 then xs else match xs with [] -> [] | _ :: t -> drop (n - 1) t in
            let later_st = drop (idx_b + 1) stages in
            let later_coq = drop (idx_b + 1) coq_prog.K.pp_stages in
            List.filter_map (fun (sj, sc) ->
              if List.mem inter_k (stage_arg_bufs sc sc.K.psc_reads) then Some (J.field_s "id" sj) else None
            ) (List.combine later_st later_coq)
          in
          (inter_k, is_int, later_ids)
        in
        let diags = List.map diag_of positions in
        (* Report the first intermediate that is public or read later (the only one for same_index). *)
        let (inter_k, is_int, later_ids) =
          match List.find_opt (fun (_, i, l) -> not i || l <> []) diags with
          | Some d -> d
          | None -> List.hd diags
        in
        let scope = if is_int then "internal" else "public" in
        let bname = buffer_name_of_id prog_json inter_k in
        Program.fail_diag ~stages:(Some [id_a; id_b]) ~code:"live_intermediate"
          ~detail:("Cannot drop " ^ scope ^ " intermediate buffer '" ^ bname ^ "' in fuse(" ^ id_a ^ ", " ^ id_b ^ ")")
          ~hint:(Some "Use mode='keep' to retain the store, or make the intermediate internal and dead after fusion")
          ~extra:[("buffer", J.String bname); ("scope", J.String scope); ("readers", J.of_string_list later_ids)]
          ("live or public intermediate cannot be dropped: " ^ bname)
      | Some ([], _) | None -> ()
    end;
    Program.fail_diag ~stages:(Some [id_a; id_b]) ~code:"template_refused"
      ~detail:("Coq " ^ family ^ " fusion checker refused candidate fusion of '" ^ id_a ^ "' and '" ^ id_b ^ "' in mode '" ^ mode_str ^ "'")
      ~hint:(Some "Check loop bounds/steps match, consumer reads intermediate at same index, and output does not alias inputs")
      ~extra:[("family", J.String family); ("reason", J.String (family ^ "_check_refused"))]
      (family ^ " fusion refused by Coq checker")

let check_fuse_same_index =
  check_fuse_slice_family ~family:"same_index" ~slot_table:K.scaled_slot_bounds
    ~check:(fun t a b f m l i s sl ->
      Option.map (fun (p, used) -> ([p], used)) (K.program_same_index_fuse_check3 t a b f m l i s sl))

let check_fuse_same_group =
  check_fuse_slice_family ~family:"same_group" ~slot_table:K.group_slot_bounds
    ~check:K.program_same_group_fuse_check3

(* ---- 3b. fuse (via horizontal) ---- *)
let check_fuse_horizontal (cache : Program.admitted_stage Cache.t) (req : J.t) : J.t =
  let prog_json = J.get "program" req in
  let profile = match J.optional "profile" req with Some (J.String p) -> p | _ -> "h100@v0" in
  let device = match J.optional "device" req with Some (J.String d) -> d | _ -> "pipeline-model" in
  let pair_ids = List.map J.string (J.array (J.get "stages" req)) in
  let (id_a, id_b) = match pair_ids with
    | [a; b] -> (a, b)
    | _ -> Program.fail_diag ~stages:(Some pair_ids) ~code:"invalid_fuse_arity" ~detail:"check-graph-rewrite fuse expects a pair [a, b]" "fuse expects pair"
  in
  let fused_name = J.field_s "name" req in
  let fused_norm = J.get "candidate" req in
  let fused_args_json = J.array (J.get "fused_args" req) in
  let fused_reads = List.map J.int (J.array (J.get "fused_reads" req)) in
  let fused_writes = List.map J.int (J.array (J.get "fused_writes" req)) in
  let stages = J.array (J.get "stages" prog_json) in
  let idx_a = match find_stage_index stages id_a with
    | Some i -> i
    | None -> Program.fail_diag ~stage:(Some id_a) ~code:"unknown_stage" ~detail:("Unknown stage: " ^ id_a) "unknown stage"
  in
  let idx_b = match find_stage_index stages id_b with
    | Some i -> i
    | None -> Program.fail_diag ~stage:(Some id_b) ~code:"unknown_stage" ~detail:("Unknown stage: " ^ id_b) "unknown stage"
  in
  if idx_b <> idx_a + 1 then begin
    let intervening =
      if idx_a < idx_b then
        List.filteri (fun i _ -> i > idx_a && i < idx_b) stages
        |> List.map (fun s -> J.field_s "id" s)
      else []
    in
    Program.fail_diag ~stages:(Some [id_a; id_b]) ~code:"non_adjacent"
      ~detail:("Stages '" ^ id_a ^ "' and '" ^ id_b ^ "' are not adjacent")
      ~hint:(Some "Call s.reorder(...) first to make stages adjacent before fusing")
      ~extra:[("intervening", J.of_string_list intervening); ("conflicting_buffers", J.Array [])]
      "stages in fuse are not adjacent"
  end;
  let coq_prog = Program.pipeline_program_of_json prog_json in
  let prog_witness_opt = Program.optional_program_witness prog_json req in
  let admitted_list, bind_fn = admit_all_components_with_binder cache prog_json coq_prog ~prog_witness_opt ~profile ~device in
  let (adm_a, comp_a, _) = match List.nth admitted_list idx_a with
    | Some x -> x
    | None -> Program.fail_diag ~stages:(Some [id_a; id_b]) ~code:"already_lowered" ~detail:("Stage '" ^ id_a ^ "' is already lowered as native_launch") "stage already lowered"
  in
  let (adm_b, comp_b, _) = match List.nth admitted_list idx_b with
    | Some x -> x
    | None -> Program.fail_diag ~stages:(Some [id_a; id_b]) ~code:"already_lowered" ~detail:("Stage '" ^ id_b ^ "' is already lowered as native_launch") "stage already lowered"
  in
  let fused_call_coq = {
    K.psc_id = Coq_conv.coq_string fused_name;
    psc_symbol = Coq_conv.coq_string fused_name;
    psc_args = List.map Program.pipeline_stage_arg_of_json fused_args_json;
    psc_reads = fused_reads;
    psc_writes = fused_writes;
  } in
  let fused_schema =
    match K.derive_stage_contract coq_prog fused_call_coq with
    | Some s -> s
    | None -> Program.fail_diag ~stages:(Some [id_a; id_b]) ~code:"contract_derivation_failed" ~detail:"Failed to derive fused stage contract" "fused contract derivation failed"
  in
  let fused_stage_dummy = J.Object [("args", J.Array fused_args_json)] in
  let fused_values = Program.derive_stage_values_clauses prog_json fused_stage_dummy in
  let fused_contract_json = Program.contract_to_json fused_schema fused_values in
  let fused_labels =
    Labels.propagate_fuse id_a adm_a.Program.labels id_b adm_b.Program.labels (J.get "body" fused_norm)
  in
  let fused_witness_opt = Program.stage_witness_opt prog_json fused_stage_dummy prog_witness_opt in
  let adm_f = Program.admit_stage cache
    ~symbol:fused_name ~normalized_source:fused_norm ~contract_json:fused_contract_json
    ~witness_opt:fused_witness_opt ~profile ~policy:"exact" ~device ~schedule:[]
    ~labels_hint:(Some fused_labels) ~stage_id:(Some fused_name) () in
  let bindings_f = bind_fn fused_call_coq.K.psc_args in
  let (t_f, s_f, h_f) = Lazy.force adm_f.Program.coq_state in
  let comp_f = K.make_source_pipeline_component t_f s_f h_f bindings_f in
  let seps = root_separations coq_prog in
  let (target, _, _) = Lazy.force adm_a.Program.coq_state in
  if K.program_horizontal_fuse_check target comp_a comp_b comp_f seps then begin
    let take n xs =
      let rec go k l acc = if k <= 0 then List.rev acc else match l with [] -> List.rev acc | h :: t -> go (k - 1) t (h :: acc) in
      go n xs []
    in
    let post_stages = take idx_a coq_prog.K.pp_stages @ [fused_call_coq] @ drop_tail (idx_b + 1) coq_prog.K.pp_stages in
    let post_prog = { coq_prog with K.pp_stages = post_stages } in
    let post_stage_ids =
      Array.of_list (
        List.map (fun s -> J.field_s "id" s) (take idx_a stages)
        @ [fused_name]
        @ List.map (fun s -> J.field_s "id" s) (drop_tail (idx_b + 1) stages)
      )
    in
    J.Object [
      ("ok", J.Bool true);
      ("rewrite", J.String "fuse");
      ("via", J.String "horizontal");
      ("mode", J.String "horizontal");
      ("relation", J.String "bitwise/v1");
      ("intermediate_position", J.Null);
      ("intermediate_buffer", J.Null);
      ("stage_identity", J.String adm_f.Program.stage_identity);
      ("derived_contract", fused_contract_json);
      ("labels", Labels.to_json adm_f.Program.labels);
      ("description", adm_f.Program.description);
      ("dead_flags", dead_flags_of_prog post_prog);
      ("producers", producers_of_prog post_prog post_stage_ids);
    ]
  end else
    Program.fail_diag ~stages:(Some [id_a; id_b]) ~code:"template_refused"
      ~detail:("Coq horizontal fusion checker refused candidate fusion of '" ^ id_a ^ "' and '" ^ id_b ^ "'")
      ~hint:(Some "Check both loops are flat with matching bounds/step/index-width and disjoint write footprints")
      ~extra:[("family", J.String "horizontal"); ("reason", J.String "horizontal_check_refused")]
      "horizontal fusion refused by Coq checker"

(* ---- 3c. fuse (via inline_multi): multi-consumer producer inlining (#1638) ----
   [A; S1; ...; Sm] -> [S1'; ...; Sm'] in one step: every listed consumer Si (it reads A's output T)
   becomes the given candidate (parameters A ++ Si), guarded (F3g) or unguarded (F3 at a runtime bound,
   proved from the scaled-argument table of #1637); every other stage between A and the last consumer
   is kept unchanged. A and T are dropped. Checked by Coq's program_inline_multi_check
   (core/ProgramInlineMulti.v, program_inline_multi_check_sound, premise scaled_slots_hold of
   program_inline_multi_slots), relation bitwise-outside/v1 on the internal allocations. *)
let check_fuse_inline_multi (cache : Program.admitted_stage Cache.t) (req : J.t) : J.t =
  let prog_json = J.get "program" req in
  let profile = match J.optional "profile" req with Some (J.String p) -> p | _ -> "h100@v0" in
  let device = match J.optional "device" req with Some (J.String d) -> d | _ -> "pipeline-model" in
  let id_a = J.field_s "producer" req in
  let mode_str = J.field_s "mode" req in
  let consumers_json = J.array (J.get "consumers" req) in
  let consumer_ids = List.map (fun c -> J.field_s "stage" c) consumers_json in
  let all_ids = id_a :: consumer_ids in
  if mode_str <> "drop" then
    Program.fail_diag ~stages:(Some all_ids) ~code:"invalid_mode"
      ~detail:("inline_multi supports mode 'drop' only, got '" ^ mode_str ^ "'") "inline_multi mode must be drop";
  if consumer_ids = [] then
    Program.fail_diag ~stages:(Some all_ids) ~code:"invalid_fuse_arity"
      ~detail:"inline_multi needs at least one consumer" "inline_multi needs a consumer";
  let p_t = J.int (J.get "producer_position" req) in
  let stages = J.array (J.get "stages" prog_json) in
  let index_of sid = match find_stage_index stages sid with
    | Some i -> i
    | None -> Program.fail_diag ~stage:(Some sid) ~code:"unknown_stage" ~detail:("Unknown stage: " ^ sid) "unknown stage"
  in
  let idx_a = index_of id_a in
  let consumer_idx = List.map index_of consumer_ids in
  let rec increasing prev = function [] -> true | i :: rest -> i > prev && increasing i rest in
  if not (increasing idx_a consumer_idx) then
    Program.fail_diag ~stages:(Some all_ids) ~code:"invalid_stage_order"
      ~detail:"inline_multi consumers must follow the producer, in pipeline order" "consumers out of order";
  let idx_last = List.fold_left max idx_a consumer_idx in
  let coq_prog = Program.pipeline_program_of_json prog_json in
  let prog_witness_opt = Program.optional_program_witness prog_json req in
  let admitted_list, bt = admit_components_opt_with_binder cache prog_json coq_prog ~prog_witness_opt ~profile ~device in
  let bind_fn = bt.bt_bind in
  let lowered sid = Program.fail_diag ~stages:(Some all_ids) ~code:"already_lowered"
      ~detail:("Stage '" ^ sid ^ "' is already lowered as native_launch") "stage already lowered" in
  let (adm_a, comp_a, bindings_a) = match List.nth admitted_list idx_a with Some x -> x | None -> lowered id_a in
  let consumer_of i =
    let rec go ids idxs cs = match ids, idxs, cs with
      | sid :: ids', j :: idxs', c :: cs' -> if j = i then Some (sid, c) else go ids' idxs' cs'
      | _ -> None in
    go consumer_ids consumer_idx consumers_json
  in
  (* the window: one (original, Some fused | None) pair per stage strictly after A up to the last consumer *)
  let window = List.init (idx_last - idx_a) (fun d -> idx_a + 1 + d) in
  let fused_info = ref [] in
  let steps = List.map (fun i ->
    let sid = J.field_s "id" (List.nth stages i) in
    let (adm_c, comp_c, _) = match List.nth admitted_list i with Some x -> x | None -> lowered sid in
    match consumer_of i with
    | None -> (comp_c, None)
    | Some (_, cj) ->
      let fused_name = J.field_s "name" cj in
      let fused_norm = J.get "candidate" cj in
      let fused_args_json = J.array (J.get "fused_args" cj) in
      let fused_call_coq = {
        K.psc_id = Coq_conv.coq_string fused_name;
        psc_symbol = Coq_conv.coq_string fused_name;
        psc_args = List.map Program.pipeline_stage_arg_of_json fused_args_json;
        psc_reads = List.map J.int (J.array (J.get "fused_reads" cj));
        psc_writes = List.map J.int (J.array (J.get "fused_writes" cj));
      } in
      let fused_schema =
        match K.derive_stage_contract coq_prog fused_call_coq with
        | Some s -> s
        | None -> Program.fail_diag ~stages:(Some [id_a; sid]) ~code:"contract_derivation_failed"
                    ~detail:"Failed to derive fused stage contract" "fused contract derivation failed"
      in
      let fused_stage_dummy = J.Object [("args", J.Array fused_args_json)] in
      let fused_values = Program.derive_stage_values_clauses prog_json fused_stage_dummy in
      let fused_contract_json = Program.contract_to_json fused_schema fused_values in
      let fused_labels =
        Labels.propagate_fuse id_a adm_a.Program.labels sid adm_c.Program.labels (J.get "body" fused_norm) in
      let fused_witness_opt = Program.stage_witness_opt prog_json fused_stage_dummy prog_witness_opt in
      let adm_f = Program.admit_stage cache
        ~symbol:fused_name ~normalized_source:fused_norm ~contract_json:fused_contract_json
        ~witness_opt:fused_witness_opt ~profile ~policy:"exact" ~device ~schedule:[]
        ~labels_hint:(Some fused_labels) ~stage_id:(Some fused_name) () in
      let (t_f, s_f, h_f) = Lazy.force adm_f.Program.coq_state in
      let comp_f = K.make_source_pipeline_component t_f s_f h_f (bind_fn fused_call_coq.K.psc_args) in
      fused_info := (i, fused_name, fused_call_coq, adm_f, fused_contract_json) :: !fused_info;
      (comp_c, Some comp_f)
  ) window in
  let fused_info = List.rev !fused_info in
  let later_adm = drop_tail (idx_last + 1) admitted_list in
  let later_coq = drop_tail (idx_last + 1) coq_prog.K.pp_stages in
  let later_comps = List.filter_map (function Some (_, c, _) -> Some c | None -> None) later_adm in
  let seps = root_separations coq_prog in
  let int_args = internal_buffer_handles coq_prog in
  let (target, _, _) = Lazy.force adm_a.Program.coq_state in
  (* #1638 part 2: the slot table (slot, base slot, stride, contract upper bound of the base scalar) of
     #1637's scaled arguments, plus the slot v * 1 of every public scalar v. *)
  let slots = K.scaled_slot_bounds coq_prog.K.pp_scalars bt.bt_num_bufs
      (List.map (fun (slot, p, st) -> ((slot, p), Coq_conv.z_of_int64 st)) (bt.bt_scaled_list ())
       @ List.init bt.bt_public_arity (fun p -> ((bt.bt_num_bufs + p, p), Coq_conv.z_of_int64 1L))) in
  let inter_buf = match List.nth_opt bindings_a p_t with Some (K.PipelineArgument k) -> Some k | _ -> None in
  (* a later native_launch stage is not a checked component: it must not read T *)
  (match inter_buf with
   | Some k ->
     let native_readers = List.filter_map (fun (adm_opt, st_c) ->
       match adm_opt with
       | Some _ -> None
       | None ->
         let rds = stage_arg_bufs st_c st_c.K.psc_reads in
         if List.exists (fun r -> not (K.buffers_disjointb coq_prog k r)) rds then Some (Coq_conv.native_string st_c.K.psc_id) else None
     ) (List.combine later_adm later_coq) in
     if native_readers <> [] then
       let bname = buffer_name_of_id prog_json k in
       Program.fail_diag ~stages:(Some all_ids) ~code:"live_intermediate"
         ~detail:("Cannot drop intermediate buffer '" ^ bname ^ "' still read by native_launch: " ^ String.concat ", " native_readers)
         ~extra:[("buffer", J.String bname); ("scope", J.String "internal"); ("readers", J.of_string_list native_readers)]
         ("live intermediate read by native launch: " ^ bname)
   | None -> ());
  if K.program_inline_multi_check target comp_a steps later_comps int_args seps p_t slots then begin
    let used = List.sort_uniq compare (K.program_inline_multi_slots target comp_a slots steps) in
    let take n xs =
      let rec go k l acc = if k <= 0 then List.rev acc else match l with [] -> List.rev acc | h :: t -> go (k - 1) t (h :: acc) in
      go n xs []
    in
    let fused_at i = List.find_opt (fun (j, _, _, _, _) -> j = i) fused_info in
    let window_calls = List.map (fun i ->
      match fused_at i with Some (_, _, call, _, _) -> call | None -> List.nth coq_prog.K.pp_stages i) window in
    let window_ids = List.map (fun i ->
      match fused_at i with Some (_, name, _, _, _) -> name | None -> J.field_s "id" (List.nth stages i)) window in
    let post_stages = take idx_a coq_prog.K.pp_stages @ window_calls @ drop_tail (idx_last + 1) coq_prog.K.pp_stages in
    let post_prog = { coq_prog with K.pp_stages = post_stages } in
    let post_stage_ids =
      Array.of_list (
        List.map (fun s -> J.field_s "id" s) (take idx_a stages)
        @ window_ids
        @ List.map (fun s -> J.field_s "id" s) (drop_tail (idx_last + 1) stages)
      )
    in
    J.Object ([
      ("ok", J.Bool true);
      ("rewrite", J.String "fuse");
      ("via", J.String "inline_multi");
      ("mode", J.String "drop");
      ("relation", J.String "bitwise-outside/v1");
      ("intermediate_position", J.of_int p_t);
      ("intermediate_buffer", match inter_buf with Some k -> J.of_int k | None -> J.Null);
      ("fused", J.Array (List.map (fun (_, name, _, adm_f, contract_json) ->
        J.Object [
          ("name", J.String name);
          ("stage_identity", J.String adm_f.Program.stage_identity);
          ("derived_contract", contract_json);
          ("labels", Labels.to_json adm_f.Program.labels);
          ("description", adm_f.Program.description);
        ]) fused_info));
      ("dead_flags", dead_flags_of_prog post_prog);
      ("producers", producers_of_prog post_prog post_stage_ids);
    ] @ (if used = [] then [] else [("value_premises", J.Array (List.map (fun (((slot, base), st), up) ->
      J.Object [("kind", J.String "scaled-slot"); ("slot", J.of_int slot); ("param", J.of_int (base - bt.bt_num_bufs));
                ("stride", J.Integer (Coq_conv.int64_of_z st)); ("upper", J.Integer (Coq_conv.int64_of_z up))]) used))]))
  end else
    Program.fail_diag ~stages:(Some all_ids) ~code:"template_refused"
      ~detail:("Coq inline_multi checker refused dropping '" ^ id_a ^ "' into consumers " ^ String.concat ", " consumer_ids)
      ~hint:(Some "Every reader of the intermediate up to the last consumer must be listed; kept stages must not read it or write the producer's inputs; no later stage may read it; the intermediate must be internal")
      ~extra:[("family", J.String "inline_multi"); ("reason", J.String "inline_multi_check_refused")]
      "inline_multi fusion refused by Coq checker"

(* ---- 3d. drop_param: remove an unused internal buffer from every stage that binds it (#1638) ----
   Every stage that binds pipeline argument k (an internal buffer) becomes the given candidate: the same
   body, with the parameters bound to k removed (and their bindings). Every other stage is kept and must not
   bind k. Checked by Coq's program_drop_param_check (core/ProgramDropParam.v,
   program_drop_param_check_sound), relation bitwise/v1. Afterwards no stage binds k, so the launch glue
   does not reserve its allocation. *)
let check_drop_param (cache : Program.admitted_stage Cache.t) (req : J.t) : J.t =
  let prog_json = J.get "program" req in
  let profile = match J.optional "profile" req with Some (J.String p) -> p | _ -> "h100@v0" in
  let device = match J.optional "device" req with Some (J.String d) -> d | _ -> "pipeline-model" in
  let k = J.int (J.get "buffer" req) in
  let cands_json = J.array (J.get "stages" req) in
  let cand_ids = List.map (fun c -> J.field_s "stage" c) cands_json in
  let stages = J.array (J.get "stages" prog_json) in
  let coq_prog = Program.pipeline_program_of_json prog_json in
  let prog_witness_opt = Program.optional_program_witness prog_json req in
  let admitted_list, bt = admit_components_opt_with_binder cache prog_json coq_prog ~prog_witness_opt ~profile ~device in
  let bind_fn = bt.bt_bind in
  let bname = buffer_name_of_id prog_json k in
  if cand_ids = [] then
    Program.fail_diag ~code:"invalid_fuse_arity" ~detail:"drop_param needs at least one stage" "drop_param needs a stage";
  (* a native_launch stage is not a checked component: it must not bind k *)
  List.iter2 (fun st_json (adm_opt, st_c) ->
    match adm_opt with
    | Some _ -> ()
    | None ->
      if List.exists (function K.StageBufferArg b -> b = k | _ -> false) st_c.K.psc_args then
        Program.fail_diag ~stage:(Some (J.field_s "id" st_json)) ~code:"live_intermediate"
          ~detail:("Cannot drop buffer '" ^ bname ^ "': it is bound by native_launch stage '" ^ J.field_s "id" st_json ^ "'")
          ("buffer bound by native launch: " ^ bname)
  ) stages (List.combine admitted_list coq_prog.K.pp_stages);
  let target = ref None in
  let replaced = ref [] in
  let steps = List.concat (List.map2 (fun st_json adm_opt ->
    match adm_opt with
    | None -> []
    | Some (adm_c, comp_c, _) ->
      let sid = J.field_s "id" st_json in
      (match !target with None -> (let (t, _, _) = Lazy.force adm_c.Program.coq_state in target := Some t) | Some _ -> ());
      match List.find_opt (fun c -> J.field_s "stage" c = sid) cands_json with
      | None -> [(comp_c, None)]
      | Some cj ->
        let name = J.field_s "name" cj in
        let cand_norm = J.get "candidate" cj in
        let args_json = J.array (J.get "args" cj) in
        let call_coq = {
          K.psc_id = Coq_conv.coq_string sid;
          psc_symbol = Coq_conv.coq_string name;
          psc_args = List.map Program.pipeline_stage_arg_of_json args_json;
          psc_reads = List.map J.int (J.array (J.get "reads" cj));
          psc_writes = List.map J.int (J.array (J.get "writes" cj));
        } in
        let schema =
          match K.derive_stage_contract coq_prog call_coq with
          | Some s -> s
          | None -> Program.fail_diag ~stage:(Some sid) ~code:"contract_derivation_failed"
                      ~detail:"Failed to derive the contract of the stage without the dropped buffer" "contract derivation failed"
        in
        let dummy = J.Object [("args", J.Array args_json)] in
        let values = Program.derive_stage_values_clauses prog_json dummy in
        let contract_json = Program.contract_to_json schema values in
        let witness_opt = Program.stage_witness_opt prog_json dummy prog_witness_opt in
        let policy = match J.optional "policy" st_json with Some (J.String p) -> p | _ -> "exact" in
        let adm_f = Program.admit_stage cache
          ~symbol:name ~normalized_source:cand_norm ~contract_json
          ~witness_opt ~profile ~policy ~device ~schedule:[]
          ~labels_hint:(Some adm_c.Program.labels) ~stage_id:(Some name) () in
        let (t_f, s_f, h_f) = Lazy.force adm_f.Program.coq_state in
        let comp_f = K.make_source_pipeline_component t_f s_f h_f (bind_fn call_coq.K.psc_args) in
        replaced := (sid, name, call_coq, adm_f, contract_json) :: !replaced;
        [(comp_c, Some comp_f)]
  ) stages admitted_list) in
  let replaced = List.rev !replaced in
  List.iter (fun sid ->
    if not (List.exists (fun (s, _, _, _, _) -> s = sid) replaced) then
      Program.fail_diag ~stage:(Some sid) ~code:"unknown_stage" ~detail:("Unknown or lowered stage: " ^ sid) "unknown stage"
  ) cand_ids;
  let target = match !target with Some t -> t | None ->
    Program.fail_diag ~code:"already_lowered" ~detail:"drop_param needs serial stages" "no serial stage" in
  let int_args = internal_buffer_handles coq_prog in
  if K.program_drop_param_check target steps k int_args then begin
    let post_stages = List.map2 (fun st_json st_c ->
      match List.find_opt (fun (s, _, _, _, _) -> s = J.field_s "id" st_json) replaced with
      | Some (_, _, call, _, _) -> call
      | None -> st_c) stages coq_prog.K.pp_stages in
    let post_prog = { coq_prog with K.pp_stages = post_stages } in
    let post_stage_ids = Array.of_list (List.map (fun st_json ->
      match List.find_opt (fun (s, _, _, _, _) -> s = J.field_s "id" st_json) replaced with
      | Some (sid, _, _, _, _) -> sid
      | None -> J.field_s "id" st_json) stages) in
    J.Object [
      ("ok", J.Bool true);
      ("rewrite", J.String "drop_param");
      ("relation", J.String "bitwise/v1");
      ("buffer", J.of_int k);
      ("stages", J.Array (List.map (fun (sid, name, _, adm_f, contract_json) ->
        J.Object [
          ("stage", J.String sid);
          ("name", J.String name);
          ("stage_identity", J.String adm_f.Program.stage_identity);
          ("derived_contract", contract_json);
          ("labels", Labels.to_json adm_f.Program.labels);
          ("description", adm_f.Program.description);
        ]) replaced));
      ("dead_flags", dead_flags_of_prog post_prog);
      ("producers", producers_of_prog post_prog post_stage_ids);
    ]
  end else
    Program.fail_diag ~stages:(Some cand_ids) ~code:"template_refused"
      ~detail:("Coq drop_param checker refused dropping buffer '" ^ bname ^ "'")
      ~hint:(Some "Every stage that binds the buffer must be listed with the same body and the parameters bound to it removed; the body must not mention them; the buffer must be internal")
      ~extra:[("family", J.String "drop_param"); ("reason", J.String "drop_param_check_refused")]
      "drop_param refused by Coq checker"

(* ---- 4. check-stage-pass (1 -> 1 lowering / GPU pass) ---- *)
let check_stage_pass (cache : Program.admitted_stage Cache.t) (req : J.t) : J.t =
  let prog_json = J.get "program" req in
  let profile = match J.optional "profile" req with Some (J.String p) -> p | _ -> "h100@v0" in
  let device = match J.optional "device" req with Some (J.String d) -> d | _ -> "pipeline-model" in
  let allowed_policies =
    match J.optional "allowed_policies" req with
    | Some (J.Array xs) -> List.map J.string xs
    | _ -> ["exact"]
  in
  let sid = J.field_s "stage" req in
  let pass_name = J.field_s "pass" req in
  let version = match J.optional "version" req with Some v -> J.int v | None -> 1 in
  let req_policy = match J.optional "policy" req with Some (J.String p) -> Some p | _ -> None in
  let at_opt = J.optional "at" req in
  let integers = match J.optional "integers" req with Some (J.Array xs) -> xs | _ -> [] in
  let strings = match J.optional "strings" req with Some (J.Array xs) -> xs | _ -> [] in
  let stages = J.array (J.get "stages" prog_json) in
  let idx = match find_stage_index stages sid with
    | Some i -> i
    | None -> Program.fail_diag ~stage:(Some sid) ~code:"unknown_stage" ~detail:("Unknown stage: " ^ sid) "unknown stage"
  in
  let st_json = List.nth stages idx in
  let sym = J.field_s "symbol" st_json in
  let cur_policy = match J.optional "policy" st_json with Some (J.String p) -> p | _ -> "exact" in
  let eff_policy = match req_policy with Some p -> p | None -> cur_policy in
  if not (List.mem eff_policy allowed_policies) then
    Program.fail_diag ~stage:(Some sid) ~code:"policy_not_allowed"
      ~detail:("Policy '" ^ eff_policy ^ "' is not in allowed_policies")
      ~hint:(Some ("Pass allowed_policies=(..., '" ^ eff_policy ^ "') when constructing Session"))
      ~extra:[("required_policy", J.String eff_policy); ("allowed_policies", J.of_string_list allowed_policies)]
      ("policy not allowed: " ^ eff_policy);
  let schedule = match J.optional "schedule" st_json with Some (J.Array s) -> s | _ -> [] in
  let symbols = J.get "symbols" prog_json in
  let norm_src = J.get sym symbols in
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
  let labels_hint =
    match J.optional "labels" st_json with
    | Some (J.Object _ as lobj) ->
      if schedule = [] then Some (Labels.of_json lobj (Some (J.get "body" norm_src)))
      else Some (Labels.of_json lobj None)
    | _ -> None
  in
  let prog_witness_opt = Program.optional_program_witness prog_json req in
  let witness_opt = Program.stage_witness_opt prog_json st_json prog_witness_opt in
  let adm = Program.admit_stage cache
    ~symbol:sym ~normalized_source:norm_src ~contract_json
    ~witness_opt ~profile ~policy:eff_policy ~device ~schedule ~labels_hint ~stage_id:(Some sid) () in
  (* Refresh current loop paths from emitted MLIR when schedule is non-empty so
     at=None sees exact post-pass loops. *)
  let current_labels =
    if schedule = [] then adm.Program.labels
    else
      let mlir_opt =
        match Hashtbl.find_opt adm.Program.emitted_cache ("emit", None) with
        | Some emitted -> Some emitted.Program.text
        | None ->
          let emit_req = J.Object [
            ("operation", J.String "emit");
            ("device", J.String device);
            ("profile", J.String profile);
            ("normalized_source", adm.Program.normalized_source);
            ("contract", contract_json);
            ("witness", adm.Program.stage_witness);
            ("numerical_policy", J.String (Program.stage_admission_policy eff_policy));
            ("schedule", J.Array schedule);
          ] in
          let emit_ans = Program.call_public_source_with adm.Program.ps_cmd emit_req in
          (match Program.emitted_of_answer emit_ans with
           | Some emitted ->
             Hashtbl.replace adm.Program.emitted_cache ("emit", None) emitted;
             Some emitted.Program.text
           | None -> None)
      in
      match mlir_opt with
      | Some mlir_text ->
        let paths = Labels.scan_emitted_loop_paths mlir_text in
        let loops = List.map (fun p ->
          { Labels.cand_id = Labels.label_of_path adm.Program.labels p; cand_path = p; cand_op = "scf.for" }
        ) paths in
        { adm.Program.labels with Labels.loops = loops; ops = loops }
      | None -> adm.Program.labels
  in
  (* Resolve target `at` -> canonical `sites` *)
  let sites, resolved_lbl =
    match Labels.resolve_target current_labels pass_name at_opt with
    | Labels.Resolved (path, lbl) -> (path, lbl)
    | Labels.Ambiguous cands ->
      Program.fail_diag ~stage:(Some sid) ~code:"ambiguous_target"
        ~detail:("Target at=None for pass '" ^ pass_name ^ "' in stage '" ^ sid ^ "' matched " ^ string_of_int (List.length cands) ^ " candidates")
        ~hint:(Some "Specify at=\"<kcert.id>\" or at=[path] to disambiguate")
        ~extra:[("pass", J.String pass_name); ("candidates", Labels.candidates_json cands)]
        "ambiguous pass target"
    | Labels.Unknown_label (lbl, avail) ->
      Program.fail_diag ~stage:(Some sid) ~code:"unknown_target"
        ~detail:("Label '" ^ lbl ^ "' not found in stage '" ^ sid ^ "'")
        ~hint:(Some ("Available labels: " ^ String.concat ", " avail))
        ~extra:[("at", J.String lbl); ("available_ids", J.of_string_list avail)]
        ("unknown target label: " ^ lbl)
  in
  let candidate_id = J.field_s "identity" adm.Program.description in
  let generation = J.field_int "generation" adm.Program.description in
  let proposal = J.Object [
    ("candidate", J.String candidate_id);
    ("generation", J.of_int generation);
    ("name", J.String pass_name);
    ("version", J.of_int version);
    ("stage", J.String "normalized-gpu");
    ("sites", J.of_int_list sites);
    ("integers", J.Array integers);
    ("strings", J.Array strings);
  ] in
  let new_schedule = schedule @ [proposal] in
  let new_sched_hash = Coq_conv.content_hash (J.canonical_string (J.Array new_schedule)) in
  let new_cache_key = (adm.Program.stage_hash, adm.Program.contract_hash, profile, device, eff_policy, new_sched_hash, adm.Program.witness_hash) in
  let new_desc, next_adm =
    match Cache.get cache new_cache_key with
    | Some hit ->
      let mlir_opt =
        match Hashtbl.find_opt hit.Program.emitted_cache ("emit", None) with
        | Some emitted -> Some emitted.Program.text
        | None ->
          let emit_req = J.Object [
            ("operation", J.String "emit");
            ("device", J.String device);
            ("profile", J.String profile);
            ("normalized_source", hit.Program.normalized_source);
            ("contract", contract_json);
            ("witness", hit.Program.stage_witness);
            ("numerical_policy", J.String (Program.stage_admission_policy eff_policy));
            ("schedule", J.Array new_schedule);
          ] in
          let emit_ans = Program.call_public_source_with hit.Program.ps_cmd emit_req in
          (match Program.emitted_of_answer emit_ans with
           | Some emitted ->
             Hashtbl.replace hit.Program.emitted_cache ("emit", None) emitted;
             Some emitted.Program.text
           | None -> None)
      in
      let new_labels =
        match mlir_opt with
        | Some mlir_text ->
          let new_paths = Labels.scan_emitted_loop_paths mlir_text in
          Labels.propagate_pass current_labels pass_name sites resolved_lbl new_paths
        | None -> current_labels
      in
      (hit.Program.description, { hit with Program.labels = new_labels })
    | None ->
      let apply_req = J.Object [
        ("operation", J.String "apply");
        ("device", J.String device);
        ("profile", J.String profile);
        ("normalized_source", adm.Program.normalized_source);
        ("contract", contract_json);
        ("witness", adm.Program.stage_witness);
        ("numerical_policy", J.String (Program.stage_admission_policy eff_policy));
        ("schedule", J.Array schedule);
        ("proposal", proposal);
      ] in
      let apply_ans = Program.call_public_source_with adm.Program.ps_cmd apply_req in
      if J.optional "ok" apply_ans <> Some (J.Bool true) then begin
        let reason = match J.optional "reason" apply_ans with Some (J.String r) -> r | _ -> "pass rejected" in
        let code =
          if String.length pass_name >= 12 && String.sub pass_name 0 12 = "contraction." then "template_refused"
          else if reason = "unproved-premise" then "premise_missing"
          else "pass_rejected"
        in
        Program.fail_diag ~stage:(Some sid) ~code ~detail:("Pass '" ^ pass_name ^ "' refused: " ^ reason)
          ~extra:[("family", J.String pass_name); ("site", J.of_int_list sites); ("reason", J.String reason)]
          reason
      end;
      let new_desc = J.get "description" apply_ans in
      (* Emit updated stage to track shifted / split loop paths for deterministic label propagation *)
      let emit_req = J.Object [
        ("operation", J.String "emit");
        ("device", J.String device);
        ("profile", J.String profile);
        ("normalized_source", adm.Program.normalized_source);
        ("contract", contract_json);
        ("witness", adm.Program.stage_witness);
        ("numerical_policy", J.String (Program.stage_admission_policy eff_policy));
        ("schedule", J.Array new_schedule);
      ] in
      let emit_ans = Program.call_public_source_with adm.Program.ps_cmd emit_req in
      let initial_emission, new_labels =
        match Program.emitted_of_answer emit_ans with
        | Some emitted ->
          let new_paths = Labels.scan_emitted_loop_paths emitted.Program.text in
          (Some emitted, Labels.propagate_pass current_labels pass_name sites resolved_lbl new_paths)
        | _ -> (None, current_labels)
      in
      let next_adm = Program.admit_stage_from_applied cache
        ~prev:adm ~policy:eff_policy ~new_schedule ~new_description:new_desc
        ~new_labels ~initial_emission ~stage_id:(Some sid) () in
      (new_desc, next_adm)
  in
  J.Object [
    ("ok", J.Bool true);
    ("stage", J.String sid);
    ("pass", J.String pass_name);
    ("version", J.of_int version);
    ("sites", J.of_int_list sites);
    ("proposal", proposal);
    ("policy", J.String eff_policy);
    ("stage_identity", J.String next_adm.Program.stage_identity);
    ("launch", Program.launch_json_of_desc new_desc true);
    ("labels", Labels.to_json next_adm.Program.labels);
    ("description", new_desc);
  ]

(* Extract Coq value_premise & normal_premise lists from a stage's derived values clauses. *)
let extract_value_premises_for_clauses (clauses : J.t list) : K.value_premise list * K.normal_premise list =
  let powers = ref [] in
  let normals = ref [] in
  List.iter (fun c ->
    match J.optional "kind" c with
    | Some (J.String "finite-magnitude") ->
      let arg = Coq_conv.nat (J.field_int "argument" c) in
      let pow = Coq_conv.z_of_int64 (J.field_i64 "magnitude_below_power" c) in
      powers := { K.premise_argument = arg; premise_magnitude_power = pow } :: !powers
    | Some (J.String "no-subnormal") ->
      let arg = Coq_conv.nat (J.field_int "argument" c) in
      normals := arg :: !normals
    | _ -> ()
  ) clauses;
  (List.rev !powers, List.rev !normals)

let extract_value_premises_for_stage (prog_json : J.t) (st_json : J.t) =
  extract_value_premises_for_clauses (Program.derive_stage_values_clauses prog_json st_json)

(* The tf32-rna/v1 step and the caller precondition its refinement (rna_stage_refinement) is stated under (#1618). *)
let rna_numerical_step (policy : string) (facts : K.rna_pair_facts) : J.t =
  let positions = facts.K.rp_positions in
  J.Object [
    ("policy", J.String policy);
    ("relation", J.String "tf32-rna-operand-rounding-budget/v1");
    ("refinement", J.String "Kcert.Forms.round_tf32_rna.Refinement.rna_stage_refinement");
    ("composition", J.String "Kcert.Numerics.output.RoundTf32RnaComposition.rna_a100_tf32_mma_outputs");
    ("operand_precision", J.String "tf32-rna/v1");
    ("input_domain", J.Object [
      ("schema", J.String "kcert.tf32-rna-operands/v1");
      ("arguments", J.Array [J.of_int positions.K.gpos_a; J.of_int positions.K.gpos_b]);
      ("finite_magnitude_below_power", J.of_int 54);
      ("contraction_steps_at_most", J.of_int 65536);
      ("condition_status", J.String "caller-precondition")]);
  ]

(* ---- 5. expand (1 -> K source-to-source decomposition) ---- *)
let check_expand (cache : Program.admitted_stage Cache.t) (req : J.t) : J.t =
  let prog_json = J.get "program" req in
  let profile = match J.optional "profile" req with Some (J.String p) -> p | _ -> "h100@v0" in
  let device = match J.optional "device" req with Some (J.String d) -> d | _ -> "pipeline-model" in
  let allowed_policies =
    match J.optional "allowed_policies" req with
    | Some (J.Array xs) -> List.map J.string xs
    | _ -> ["exact"]
  in
  let sid = J.field_s "stage" req in
  let via = J.field_s "via" req in
  let params = match J.optional "params" req with Some (J.Object _ as o) -> o | _ -> J.Object [] in
  let default_policy =
    match via with
    | "split_k" -> "fp32-split-k/v1"
    | "nhwc_layout" ->
      let ic = match J.optional "ic" params with Some v -> J.int v | None -> 2 in
      if ic = 1 then "exact" else "fp32-reassociated-conv/v1"
    | "bn_split_stats" -> "fp32-reassociated-stats/v1"
    | "space_to_depth" -> "fp32-reassociated-conv/v1"
    | "collapse_conv_transpose_mean" -> "fp32-reassociated-conv/v1"
    | "winograd_f2x2" -> "fp32-winograd-f2x2/v1"
    | "round_tf32_rna" -> "tf32-rna/v1"
    | "pack_phase_weights" -> "exact"
    | other ->
      Program.fail_diag ~stage:(Some sid) ~code:"unknown_expand_family"
        ~detail:("Unsupported expand family: " ^ other) "unsupported expand family"
  in
  let eff_policy =
    match J.optional "policy" req with
    | Some (J.String p) -> p
    | _ -> default_policy
  in
  if not (List.mem eff_policy allowed_policies) then
    Program.fail_diag ~stage:(Some sid) ~code:"policy_not_allowed"
      ~detail:("Expand policy '" ^ eff_policy ^ "' is not in allowed_policies")
      ~hint:(Some ("Pass allowed_policies=(..., '" ^ eff_policy ^ "') when constructing Session"))
      ~extra:[("required_policy", J.String eff_policy); ("allowed_policies", J.of_string_list allowed_policies)]
      ("policy not allowed: " ^ eff_policy);
  let stages = J.array (J.get "stages" prog_json) in
  let idx = match find_stage_index stages sid with
    | Some i -> i
    | None -> Program.fail_diag ~stage:(Some sid) ~code:"unknown_stage" ~detail:("Unknown stage: " ^ sid) "unknown stage"
  in
  let st_json = List.nth stages idx in
  (* Number of contiguous stages replaced: 1, or 2 for collapse_conv_transpose_mean (#1636). *)
  let span = match J.optional "span" req with Some v -> J.int v | None -> 1 in
  if span < 1 || idx + span > List.length stages || (span <> 1 && via <> "collapse_conv_transpose_mean")
     || (via = "collapse_conv_transpose_mean" && span <> 2) then
    Program.fail_diag ~stage:(Some sid) ~code:"invalid_params"
      ~detail:("expand via '" ^ via ^ "' does not accept span " ^ string_of_int span) "invalid expand span";
  List.iteri (fun i st ->
    if i >= idx && i < idx + span &&
       (is_native_launch st || (match J.optional "schedule" st with Some (J.Array (_ :: _)) -> true | _ -> false)) then
      Program.fail_diag ~stage:(Some (J.field_s "id" st)) ~code:"already_lowered"
        ~detail:("Stage '" ^ J.field_s "id" st ^ "' must be serial (unlowered) for expand")
        "expand requires serial stage"
  ) stages;
  let coq_prog = Program.pipeline_program_of_json prog_json in
  let st_coq = List.nth coq_prog.K.pp_stages idx in
  let symbols = J.get "symbols" prog_json in
  let orig_sym = J.field_s "symbol" st_json in
  let orig_norm = J.get orig_sym symbols in
  let orig_schema =
    match K.derive_stage_contract coq_prog st_coq with
    | Some s -> s
    | None -> Program.fail_diag ~stage:(Some sid) ~code:"contract_derivation_failed" ~detail:"Failed to derive original stage contract" "contract derivation failed"
  in
  let orig_values_clauses = Program.derive_stage_values_clauses prog_json st_json in
  let orig_contract_json = Program.contract_to_json orig_schema orig_values_clauses in
  let prog_witness_opt = Program.optional_program_witness prog_json req in
  let orig_witness_opt = Program.stage_witness_opt prog_json st_json prog_witness_opt in
  let orig_adm = Program.admit_stage cache
    ~symbol:orig_sym ~normalized_source:orig_norm ~contract_json:orig_contract_json
    ~witness_opt:orig_witness_opt ~profile ~policy:"exact" ~device ~schedule:[] ~labels_hint:None ~stage_id:(Some sid) () in

  (* Special Coq-synthesized mode: winograd_f2x2 with mode="direct" and omitted candidates *)
  let mode_str = match J.optional "mode" params with Some (J.String m) -> m | _ -> "gemm" in
  let cands_opt = match J.optional "candidates" req with Some (J.Array xs) when xs <> [] -> Some xs | _ -> None in
  if via = "round_tf32_rna" && cands_opt = None then begin
    (* Coq-synthesized 1 -> 1 tf32-rna/v1 rounding of the FMA operands of an FP32 GEMM stage (#1618). *)
    let powers, _ = extract_value_premises_for_clauses orig_values_clauses in
    let (orig_target, initial, _) = Lazy.force orig_adm.Program.coq_state in
    match K.rna_prepare_auto orig_target initial.K.session_original
            initial.K.session_selector initial.K.session_schema initial.K.session_admission powers with
    | K.Inr _why ->
      Program.fail_diag ~stage:(Some sid) ~code:"template_refused"
        ~detail:"Coq rna_prepare refused tf32-rna/v1 operand rounding (needs the FP32 GEMM template with a strict FMA, Index64, contract bounds with kact <= 2^16, and finite-magnitude premises of power <= 54 on A and B)"
        ~extra:[("family", J.String "round_tf32_rna"); ("reason", J.String "rna_prepare_refused")]
        "rna_prepare refused stage"
    | K.Inl plan ->
      let rounded_mlir =
        match K.print_normalized_module_checked_with_transport (Coq_conv.zi 64) None plan.K.rc_source with
        | Some txt -> Coq_conv.native_string txt
        | None -> Program.fail_diag ~stage:(Some sid) ~code:"template_refused" ~detail:"Failed printing the rounded module" "round_tf32_rna print failed"
      in
      J.Object [
        ("ok", J.Bool true);
        ("rewrite", J.String "expand");
        ("via", J.String "round_tf32_rna");
        ("policy", J.String eff_policy);
        ("relation", J.String eff_policy);
        ("synthesized_by_coq", J.Bool true);
        ("consumer_mlir", J.String rounded_mlir);
        ("pack_mlir", J.Null);
        ("numerical_step", rna_numerical_step eff_policy plan.K.rc_facts);
      ]
  end else if via = "winograd_f2x2" && mode_str = "direct" && cands_opt = None then begin
    let powers, _ = extract_value_premises_for_clauses orig_values_clauses in
    let (orig_target, initial, _) = Lazy.force orig_adm.Program.coq_state in
    match K.winograd_prepare orig_target initial.K.session_original
            initial.K.session_selector initial.K.session_schema initial.K.session_admission powers with
    | K.Inr _why ->
      Program.fail_diag ~stage:(Some sid) ~code:"template_refused"
        ~detail:"Coq winograd_prepare refused direct Winograd F(2x2, 3x3) expansion"
        ~extra:[("family", J.String "winograd_f2x2"); ("reason", J.String "winograd_prepare_refused")]
        "winograd_prepare refused stage"
    | K.Inl plan ->
      let shape = plan.K.wc_shape in
      let (((inp, wt), outp), rows) = plan.K.wc_roles in
      let pack_mlir =
        match plan.K.wc_layout with
        | K.WinogradTransposed -> J.Null
        | K.WinogradForward ->
          (match K.winograd_pack_module (K.tc_fast_z shape.K.wg_ic) (K.tc_fast_z shape.K.wg_oc) initial.K.session_original with
           | Some m ->
             (match K.print_normalized_module_checked_with_transport (Coq_conv.zi 64) None m with
              | Some txt -> J.String (Coq_conv.native_string txt)
              | None -> Program.fail_diag ~stage:(Some sid) ~code:"template_refused" ~detail:"Failed printing winograd pack module" "winograd pack print failed")
           | None -> Program.fail_diag ~stage:(Some sid) ~code:"template_refused" ~detail:"Failed generating winograd pack module" "winograd pack failed")
      in
      let consumer_mlir =
        match K.print_normalized_module_checked_with_transport (Coq_conv.zi 64) None plan.K.wc_source with
        | Some txt -> Coq_conv.native_string txt
        | None -> Program.fail_diag ~stage:(Some sid) ~code:"template_refused" ~detail:"Failed printing winograd consumer module" "winograd consumer print failed"
      in
      J.Object [
        ("ok", J.Bool true);
        ("rewrite", J.String "expand");
        ("via", J.String "winograd_f2x2");
        ("mode", J.String "direct");
        ("policy", J.String eff_policy);
        ("relation", J.String eff_policy);
        ("synthesized_by_coq", J.Bool true);
        ("consumer_mlir", J.String consumer_mlir);
        ("pack_mlir", pack_mlir);
        ("channels", J.Array [J.of_int shape.K.wg_ic; J.of_int shape.K.wg_oc]);
        ("roles", J.Array [J.of_int inp; J.of_int wt; J.of_int outp; J.of_int rows]);
      ]
  end else begin
    let cand_jsons = match cands_opt with
      | Some xs -> xs
      | None -> Program.fail_diag ~stage:(Some sid) ~code:"malformed_request" ~detail:"expand requires non-empty candidates list" "missing expand candidates"
    in
    let new_buf_jsons = match J.optional "new_buffers" req with Some (J.Array xs) -> xs | _ -> [] in
    let new_bufs_coq = List.map Program.pipeline_buffer_of_json new_buf_jsons in
    let new_stage_calls_coq = List.map (fun c ->
      {
        K.psc_id = Coq_conv.coq_string (J.field_s "id" c);
        psc_symbol = Coq_conv.coq_string (J.field_s "symbol" c);
        psc_args = List.map Program.pipeline_stage_arg_of_json (J.array (J.get "args" c));
        psc_reads = List.map (fun x -> Coq_conv.nat (J.int x)) (J.array (J.get "reads" c));
        psc_writes = List.map (fun x -> Coq_conv.nat (J.int x)) (J.array (J.get "writes" c));
      }
    ) cand_jsons in
    (* The range's intermediates: buffers it writes that no candidate writes (#1636). *)
    let dropped =
      if span = 1 then [] else begin
        let range_writes = List.concat (List.filteri (fun i _ -> i >= idx && i < idx + span)
          (List.map (fun s -> stage_arg_bufs s s.K.psc_writes) coq_prog.K.pp_stages)) in
        let cand_writes = List.concat_map (fun s -> stage_arg_bufs s s.K.psc_writes) new_stage_calls_coq in
        List.sort_uniq compare (List.filter (fun b -> not (List.mem b cand_writes)) range_writes)
      end
    in
    let graph_checked =
      if span = 1 then K.program_expand_graph_check coq_prog idx new_bufs_coq new_stage_calls_coq
      else K.program_expand_range_graph_check coq_prog idx span dropped new_bufs_coq new_stage_calls_coq
    in
    let prog' =
      match graph_checked with
      | Some p -> p
      | None ->
        Program.fail_diag ~stage:(Some sid) ~code:"template_refused"
          ~detail:("Coq program_expand_graph_check refused 1->K expansion of '" ^ sid ^ "' via '" ^ via ^ "' (check fresh unique internal alloc_ids, confinement, and stage well-formedness)")
          ~extra:[("family", J.String via); ("reason", J.String "expand_graph_check_refused")]
          "expand graph check refused"
    in
    (* Construct expanded program JSON for value-clause derivation and stage admission *)
    let all_bufs_json = J.Array (J.array (J.get "buffers" prog_json) @ new_buf_jsons) in
    (* The post-expansion stages and symbols, so that the candidates' value clauses are derived as they
       are for the expanded program (premise forwarding through a checked pack stage, Program). *)
    let post_stages_json =
      J.Array (List.filteri (fun i _ -> i < idx) stages @ cand_jsons
               @ List.filteri (fun i _ -> i >= idx + span) stages) in
    let post_symbols_json =
      J.Object (J.object_fields symbols
                @ List.map (fun cj -> (J.field_s "symbol" cj, J.get "candidate" cj)) cand_jsons) in
    let post_prog_json = J.Object [
      ("public_arity", J.get "public_arity" prog_json);
      ("buffers", all_bufs_json);
      ("public_buffers", J.get "public_buffers" prog_json);
      ("scalars", J.get "scalars" prog_json);
      ("separations", J.get "separations" prog_json);
      ("values", match J.optional "values" prog_json with Some v -> v | None -> J.Array []);
      ("stages", post_stages_json);
      ("symbols", post_symbols_json);
    ] in
    let bind_fn = make_binding_table prog' in
    let orig_bindings = bind_fn st_coq.K.psc_args in
    let (target, orig_sess, orig_handle) = Lazy.force orig_adm.Program.coq_state in
    let orig_comp = K.make_source_pipeline_component target orig_sess orig_handle orig_bindings in
    (* Range expansion: the other replaced stages, and the liveness of the dropped
       intermediates against every retained stage (#1636). *)
    let range_comps =
      if span = 1 then [orig_comp] else begin
        let admitted_opts, _ = admit_components_opt_with_binder cache prog_json coq_prog
          ~prog_witness_opt ~profile ~device in
        let retained_serial = ref [] and retained_native = ref [] and in_range = ref [] in
        List.iteri (fun i (adm_opt, st_c) ->
          let inside = i >= idx && i < idx + span in
          match adm_opt with
          | Some (_, c, _) -> if inside then in_range := c :: !in_range else retained_serial := c :: !retained_serial
          | None -> if not inside then retained_native := st_c :: !retained_native
        ) (List.combine admitted_opts coq_prog.K.pp_stages);
        if not (K.program_subgraph_liveness_check target coq_prog dropped (List.rev !retained_serial)) then
          Program.fail_diag ~stage:(Some sid) ~code:"live_intermediate"
            ~detail:"Coq program_subgraph_liveness_check refused dropping a non-internal or downstream-read intermediate"
            ~extra:[("dropped", J.of_int_list dropped)]
            "expand range intermediate is public or live";
        if List.exists (fun st_c ->
             let rds = stage_arg_bufs st_c st_c.K.psc_reads in
             List.exists (fun d -> List.exists (fun r -> not (K.buffers_disjointb coq_prog d r)) rds) dropped)
           !retained_native then
          Program.fail_diag ~stage:(Some sid) ~code:"live_intermediate"
            ~detail:"An expand range intermediate is read by a retained native_launch stage"
            ~extra:[("dropped", J.of_int_list dropped)]
            "expand range intermediate read by native launch";
        List.rev !in_range
      end
    in
    let post_witness_opt =
      match prog_witness_opt with
      | None -> None
      | Some w ->
        (match Program.validate_program_caller_precheck post_prog_json w with
         | Ok () -> Some w
         | Error _ -> None)
    in
    let cand_admitted = List.map2 (fun cj sc ->
      let c_id = J.field_s "id" cj in
      let c_sym = J.field_s "symbol" cj in
      let c_norm = J.get "candidate" cj in
      let c_schema =
        match K.derive_stage_contract prog' sc with
        | Some s -> s
        | None -> Program.fail_diag ~stage:(Some c_id) ~code:"contract_derivation_failed" ~detail:("Failed to derive contract for expanded stage '" ^ c_id ^ "'") "expanded contract derivation failed"
      in
      let c_values = Program.derive_stage_values_clauses post_prog_json cj in
      let c_contract_json = Program.contract_to_json c_schema c_values in
      let c_witness_opt = Program.stage_witness_opt post_prog_json cj post_witness_opt in
      let c_adm = Program.admit_stage cache
        ~symbol:c_sym ~normalized_source:c_norm ~contract_json:c_contract_json
        ~witness_opt:c_witness_opt ~profile ~policy:"exact" ~device ~schedule:[] ~labels_hint:None ~stage_id:(Some c_id) () in
      let c_bindings = bind_fn sc.K.psc_args in
      let (c_target, c_sess, c_handle) = Lazy.force c_adm.Program.coq_state in
      let c_comp = K.make_source_pipeline_component c_target c_sess c_handle c_bindings in
      (c_id, c_sym, c_adm, c_comp, c_contract_json)
    ) cand_jsons new_stage_calls_coq in
    let cand_comps = List.map (fun (_, _, _, c, _) -> c) cand_admitted in
    let pint k = Coq_conv.nat (J.field_int k params) in
    let semantic_ok =
      match via with
      | "split_k" ->
        (match cand_comps, new_stage_calls_coq with
         | [c_part; c_red], [sc_part; sc_red] ->
           K.program_expand_split_k_check target prog' orig_comp c_part c_red sc_part sc_red
             (pint "m") (pint "n") (pint "k") (pint "slices")
         | _, _ -> false)
      | "nhwc_layout" ->
        K.program_expand_nhwc_check target prog' orig_comp cand_comps new_stage_calls_coq
          (pint "b") (pint "ic") (pint "oc") (pint "h") (pint "w")
          (pint "kh") (pint "kw") (pint "oh") (pint "ow")
      | "bn_split_stats" ->
        K.program_expand_bn_split_stats_check target prog' orig_comp cand_comps new_stage_calls_coq
          (pint "c") (pint "d") (pint "split")
      | "space_to_depth" ->
        K.program_expand_space_to_depth_check target prog' orig_comp cand_comps new_stage_calls_coq
          (pint "b") (pint "ic") (pint "oc") (pint "h") (pint "w")
          (pint "kh") (pint "kw") (pint "s") (pint "ph") (pint "pw") (pint "oh") (pint "ow")
      | "collapse_conv_transpose_mean" ->
        (match range_comps with
         | [c_conv; c_mean] ->
           let has_bias = match J.optional "bias" params with Some (J.Bool b) -> b | _ -> true in
           K.program_expand_collapse_ctm_check target prog' c_conv c_mean cand_comps new_stage_calls_coq
             (pint "b") (pint "ic") (pint "oc") (pint "d") (pint "h") (pint "w")
             (pint "kd") (pint "kh") (pint "kw") (pint "sd") (pint "sh") (pint "sw")
             (pint "pd") (pint "ph") (pint "pw") (pint "dd") (pint "dh") (pint "dw")
             (pint "opd") (pint "oph") (pint "opw") has_bias
             (eff_policy = "fp32-collapse-tf32-conv/v1")
         | _ -> false)
      | "winograd_f2x2" ->
        if mode_str = "direct" then
          let powers, _ = extract_value_premises_for_clauses orig_values_clauses in
          let initial = orig_sess in
          K.program_expand_winograd_direct_check target initial.K.session_original
            initial.K.session_selector initial.K.session_schema initial.K.session_admission powers
        else
          K.program_expand_winograd_gemm_check target prog' orig_comp cand_comps new_stage_calls_coq
            (pint "b") (pint "ic") (pint "oc") (pint "h") (pint "w")
            (pint "ph") (pint "pw") (pint "oh") (pint "ow")
      | "pack_phase_weights" ->
        (* The block-tap weight permutation (study/compiler_requests/tf32-phase-opt/CONTRACT_blocktap.md):
           core/ProgramExpandPhasePack.v rebuilds packed_conv from the decoded original and checks the
           pack candidate with the verified indexed-gather checker. *)
        K.program_expand_phase_pack_check target prog' st_coq orig_comp cand_comps new_stage_calls_coq
      | "round_tf32_rna" ->
        (match cand_admitted with
         | [(_, _, c_adm, _, _)] ->
           let powers, _ = extract_value_premises_for_clauses orig_values_clauses in
           let (_, c_sess, _) = Lazy.force c_adm.Program.coq_state in
           K.program_expand_round_tf32_rna_check target orig_sess.K.session_original
             orig_sess.K.session_selector orig_sess.K.session_schema orig_sess.K.session_admission powers
             c_sess.K.session_original
         | _ -> false)
      | _ -> false
    in
    if not semantic_ok then
      Program.fail_diag ~stage:(Some sid) ~code:"template_refused"
        ~detail:("Coq program_expand_" ^ via ^ "_check refused candidate expansion of '" ^ sid ^ "'")
        ~extra:[("family", J.String via); ("reason", J.String (via ^ "_check_refused"))]
        ("expand refused by Coq " ^ via ^ " checker");
    let numerical_step_fields =
      match via, cand_admitted with
      | "round_tf32_rna", [(_, _, c_adm, _, _)] ->
        (* The facts of the admitted candidate itself, as decided by the check above. *)
        let powers, _ = extract_value_premises_for_clauses orig_values_clauses in
        let (_, c_sess, _) = Lazy.force c_adm.Program.coq_state in
        (match K.rna_check target orig_sess.K.session_original orig_sess.K.session_selector
                 orig_sess.K.session_schema orig_sess.K.session_admission c_sess.K.session_original powers with
         | K.Inl (K.ExistT (_, facts)) -> [("numerical_step", rna_numerical_step eff_policy facts)]
         | K.Inr _ -> Program.fail_diag ~stage:(Some sid) ~code:"template_refused" ~detail:"rna_check refused after the check" "round_tf32_rna inconsistent")
      | _ -> []
    in
    let take n xs =
      let rec go k l acc = if k <= 0 then List.rev acc else match l with [] -> List.rev acc | h :: t -> go (k - 1) t (h :: acc) in
      go n xs []
    in
    let post_stage_ids =
      Array.of_list (
        List.map (fun s -> J.field_s "id" s) (take idx stages)
        @ List.map (fun (cid, _, _, _, _) -> cid) cand_admitted
        @ List.map (fun s -> J.field_s "id" s) (drop_tail (idx + span) stages)
      )
    in
    let stage_objs = List.map (fun (cid, csym, cadm, _, ccon) ->
      J.Object [
        ("id", J.String cid);
        ("symbol", J.String csym);
        ("state", J.String "serial");
        ("policy", J.String eff_policy);
        ("dead", J.Bool false);
        ("stage_identity", J.String cadm.Program.stage_identity);
        ("launch", J.Null);
        ("derived_contract", ccon);
        ("producers", J.Array []);
        ("labels", Labels.to_json cadm.Program.labels);
        ("description", cadm.Program.description);
      ]
    ) cand_admitted in
    J.Object ([
      ("ok", J.Bool true);
      ("rewrite", J.String "expand");
      ("via", J.String via);
      ("policy", J.String eff_policy);
      ("relation", J.String (if eff_policy = "exact" then "bitwise-outside/v1" else eff_policy));
      ("stages", J.Array stage_objs);
      ("dead_flags", dead_flags_of_prog prog');
      ("producers", producers_of_prog prog' post_stage_ids);
    ] @ numerical_step_fields)
  end

let check_graph_rewrite (cache : Program.admitted_stage Cache.t) (req : J.t) : J.t =
  match J.field_s "rewrite" req with
  | "reorder" -> check_reorder cache req
  | "prune_dead" -> check_prune_dead cache req
  | "fuse" ->
    let via = match J.optional "via" req with Some (J.String v) -> v | _ -> "same_index" in
    if via = "same_index" then check_fuse_same_index cache req
    else if via = "same_group" then check_fuse_same_group cache req
    else if via = "horizontal" then check_fuse_horizontal cache req
    else if via = "inline_multi" then check_fuse_inline_multi cache req
    else Program.fail_diag ~code:"unknown_fusion_family" ~detail:("Unsupported fusion family: " ^ via) "unsupported fusion family"
  | "expand" -> check_expand cache req
  | "drop_param" -> check_drop_param cache req
  | other ->
    Program.fail_diag ~code:"unknown_rewrite" ~detail:("Unknown graph rewrite: " ^ other) "unknown graph rewrite"
