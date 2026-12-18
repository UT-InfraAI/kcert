(* @pipeline intake, Coq well-formedness & contract/provenance derivation, and
   LRU-cached per-stage admission for the stateless --worker protocol. *)
module K = Kcert_core
module J = Coq_conv.Json

exception Diagnostic of string * J.t

let fail_diag ?(stage = None) ?(stages = None) ?(hint = None) ?(extra = []) ~code ~detail reason =
  let fields = ref [("code", J.String code); ("detail", J.String detail)] in
  (match stage with Some s -> fields := !fields @ [("stage", J.String s)] | None -> ());
  (match stages with Some ss -> fields := !fields @ [("stages", J.of_string_list ss)] | None -> ());
  (match hint with Some h -> fields := !fields @ [("hint", J.String h)] | None -> ());
  fields := !fields @ extra;
  raise (Diagnostic (reason, J.Object !fields))

(* Strip {kcert.id} pure metadata attributes before passing normalized source to
   Coq / Public_source admission. *)
let rec strip_region (reg : J.t) : J.t =
  let args = J.get "arguments" reg in
  let ops = List.map strip_op (J.array (J.get "operations" reg)) in
  J.Object [("arguments", args); ("operations", J.Array ops)]
and strip_op (op : J.t) : J.t =
  let attrs =
    List.filter (fun (k, _) -> k <> "kcert.id") (J.object_fields (J.get "attributes" op))
  in
  let regs = List.map strip_region (J.array (J.get "regions" op)) in
  J.Object [
    ("name", J.get "name" op);
    ("operands", J.get "operands" op);
    ("results", J.get "results" op);
    ("attributes", J.Object attrs);
    ("regions", J.Array regs);
    ("site", J.get "site" op);
  ]

let strip_kdsl_id (norm : J.t) : J.t =
  let kvs = J.object_fields norm in
  J.Object (List.map (fun (k, v) ->
    if k = "body" then (k, strip_region v) else (k, v)
  ) kvs)

(* ---- Low-level JSON -> Coq converters (data only; Coq verifies all terms) ---- *)
let storage_of_elem = function
  | "i8" | "f8E4M3FN" | "f8E5M2" -> K.Store8
  | "i16" | "f16" | "bf16" -> K.Store16
  | "i32" | "f32" -> K.Store32
  | "i64" -> K.Store64
  | s -> failwith ("unsupported element type: " ^ s)

let elem_bytes = function
  | "i8" | "f8E4M3FN" | "f8E5M2" -> 1L
  | "i16" | "f16" | "bf16" -> 2L
  | "i32" | "f32" -> 4L
  | "i64" -> 8L
  | s -> failwith ("unsupported element type: " ^ s)

let storage_of_width = function
  | 8 -> K.Store8 | 16 -> K.Store16 | 32 -> K.Store32 | 64 -> K.Store64
  | _ -> failwith "unsupported memory width"

let integer_width_of_bits = function
  | 1 -> K.W1 | 8 -> K.W8 | 16 -> K.W16 | 32 -> K.W32 | 64 -> K.W64
  | _ -> failwith "unsupported integer width"

let type_parts text =
  if text = "f16" then `Floating K.Binary16
  else if text = "bf16" then `Floating K.BFloat16
  else if text = "f8E4M3FN" then `Floating K.Float8E4M3FN
  else if text = "f8E5M2" then `Floating K.Float8E5M2
  else if text = "f32" then `Floating K.Binary32
  else if text = "index" then `Index
  else if String.length text > 1 && text.[0] = 'i' then
    `Integer (int_of_string (String.sub text 1 (String.length text - 1)))
  else if String.length text > 8 && String.sub text 0 7 = "memref<" && text.[String.length text - 1] = '>' then
    let inner = String.sub text 7 (String.length text - 8) in
    (* Support optional strided<[1], offset: N> suffix by stripping after ',' *)
    let shape_part =
      match String.index_opt inner ',' with
      | Some idx -> String.trim (String.sub inner 0 idx)
      | None -> inner
    in
    match String.split_on_char 'x' shape_part with
    | [extent; element] when String.length element > 1 && element.[0] = 'i' ->
      `Memref (Int64.of_string extent, int_of_string (String.sub element 1 (String.length element - 1)))
    | [extent; "f16"] -> `Floating_memref (Int64.of_string extent, K.Binary16)
    | [extent; "bf16"] -> `Floating_memref (Int64.of_string extent, K.BFloat16)
    | [extent; "f8E4M3FN"] -> `Floating_memref (Int64.of_string extent, K.Float8E4M3FN)
    | [extent; "f8E5M2"] -> `Floating_memref (Int64.of_string extent, K.Float8E5M2)
    | [extent; "f32"] -> `Floating_memref (Int64.of_string extent, K.Binary32)
    | _ -> failwith ("unsupported memref type: " ^ text)
  else failwith ("unsupported source type: " ^ text)

let normalized_type text =
  match type_parts text with
  | `Index -> K.NormalizedIndex
  | `Integer w -> K.NormalizedInteger (Coq_conv.nat w, K.Signless)
  | `Memref (ext, w) -> K.NormalizedMemref (Coq_conv.nat w, K.GlobalSpace, [Some (Coq_conv.z_of_int64 ext)], K.NormalizedIdentity)
  | `Floating fmt -> K.NormalizedFloating fmt
  | `Floating_memref (ext, fmt) -> K.NormalizedFloatingMemref (fmt, K.GlobalSpace, [Some (Coq_conv.z_of_int64 ext)], K.NormalizedIdentity)

let binding_of_json = function
  | J.Array [id; ty] -> (Coq_conv.nat (J.int id), normalized_type (J.string ty))
  | _ -> failwith "malformed typed SSA binding"

let bindings_of_json obj key = List.map binding_of_json (J.array (J.get key obj))

let predicate_of_int = function
  | 0 -> K.Eq0 | 1 -> K.Ne | 2 -> K.SLt | 3 -> K.SLe | 4 -> K.SGt | 5 -> K.SGe
  | 6 -> K.ULt | 7 -> K.ULe | 8 -> K.UGt | 9 -> K.UGe
  | _ -> failwith "unsupported integer predicate"

let attribute_of_json key obj =
  let cs = Coq_conv.coq_string in
  let zf k o = Coq_conv.z_of_int64 (J.field_i64 k o) in
  match J.field_s "kind" obj with
  | "string" when key = "kcert.arithmetic" ->
    (cs key, K.FloatingAttribute (K.FloatingSoftwareProfile (cs (J.field_s "value" obj))))
  | "loop_unroll_count" when key = "loop_annotation" ->
    (cs key, K.LoopUnrollCount (zf "count" obj))
  | "dimension" when key = "dimension" && J.field_s "axis" obj = "x" ->
    (cs key, K.DimensionAttribute K.AxisX)
  | "floating" when key = "value" ->
    (cs key, K.FloatingAttribute (K.FloatingLiteral (zf "raw" obj, normalized_type (J.field_s "type" obj))))
  | "floating_predicate" when key = "predicate" ->
    let p = match J.field_int "value" obj with
      | 0 -> K.FloatAlwaysFalse | 1 -> K.FloatOrderedEqual | 2 -> K.FloatOrderedGreater
      | 3 -> K.FloatOrderedGreaterEqual | 4 -> K.FloatOrderedLess | 5 -> K.FloatOrderedLessEqual
      | 6 -> K.FloatOrderedNotEqual | 7 -> K.FloatOrdered | 8 -> K.FloatUnorderedEqual
      | 9 -> K.FloatUnorderedGreater | 10 -> K.FloatUnorderedGreaterEqual | 11 -> K.FloatUnorderedLess
      | 12 -> K.FloatUnorderedLessEqual | 13 -> K.FloatUnorderedNotEqual | 14 -> K.FloatUnordered
      | 15 -> K.FloatAlwaysTrue
      | _ -> failwith "unsupported floating predicate"
    in (cs key, K.FloatingAttribute (K.FloatingPredicate p))
  | "fastmath" when key = "fastmath" ->
    (cs key, K.FloatingAttribute (K.FloatingFastMath []))
  | "integer" when key = "value" || key = "kcert.phase_staging" || key = "kcert.row_packed"
                   || key = "kcert.window_narrow" || key = "kcert.window_prerounded"
                   || key = "kcert.wgmma_tma" || key = "kcert.wgmma_split" || key = "kcert.split_tf32_conv" ->
    (cs key, K.IntegerLiteral (zf "value" obj, normalized_type (J.field_s "type" obj)))
  | "integer" when key = "predicate" && J.field_s "type" obj = "i64" ->
    (cs key, K.ComparisonPredicate (predicate_of_int (J.field_int "value" obj)))
  | "overflow" when key = "overflowFlags" ->
    (cs key, K.IntegerOverflowFlags (J.field_b "nsw" obj, J.field_b "nuw" obj))
  | _ -> failwith ("unsupported operation attribute: " ^ key)

let primitive_of_json obj =
  let attrs = List.filter (fun (k, _) -> k <> "kcert.id") (J.object_fields (J.get "attributes" obj)) in
  {
    K.primitive_name = Coq_conv.coq_string (J.field_s "name" obj);
    primitive_operands = bindings_of_json obj "operands";
    primitive_results = bindings_of_json obj "results";
    primitive_attributes = List.map (fun (k, v) -> attribute_of_json k v) attrs;
    primitive_region_count = Coq_conv.nat (List.length (J.array (J.get "regions" obj)));
    primitive_static_site = Coq_conv.coq_n (J.field_int "site" obj);
  }

let empty_yield_region site =
  K.NormalizedRegion (
    {
      K.normalized_block_count = Coq_conv.nat 1;
      normalized_block_arguments = [];
      normalized_region_attributes = [];
    },
    K.NormalizedEnd {
      K.primitive_name = Coq_conv.coq_string "scf.yield";
      primitive_operands = [];
      primitive_results = [];
      primitive_attributes = [];
      primitive_region_count = Coq_conv.nat 0;
      primitive_static_site = Coq_conv.coq_n site;
    })

let rec region_of_json obj =
  K.NormalizedRegion (
    {
      K.normalized_block_count = Coq_conv.nat 1;
      normalized_block_arguments = bindings_of_json obj "arguments";
      normalized_region_attributes = [];
    },
    body_of_json (J.array (J.get "operations" obj)))
and body_of_json = function
  | [] -> failwith "missing region terminator"
  | [op] -> K.NormalizedEnd (primitive_of_json op)
  | op :: rest ->
    let regs = J.array (J.get "regions" op) in
    let instr = match regs with
      | [] -> K.NormalizedPrimitiveInstruction (primitive_of_json op)
      | [nested] when J.field_s "name" op = "scf.for" -> K.NormalizedForInstruction (primitive_of_json op, region_of_json nested)
      | [yes; no] when J.field_s "name" op = "scf.if" ->
        let p = primitive_of_json op in
        let no_reg =
          if p.K.primitive_results = [] && J.array (J.get "arguments" no) = [] && J.array (J.get "operations" no) = []
          then empty_yield_region (J.field_int "site" op)
          else region_of_json no
        in
        K.NormalizedIfInstruction (p, region_of_json yes, no_reg)
      | _ -> failwith "unsupported structured operation"
    in K.NormalizedDo (instr, body_of_json rest)

let envelope name = {
  K.envelope_operation = Coq_conv.coq_string name;
  envelope_region_count = Coq_conv.nat 1;
  envelope_block_count = Coq_conv.nat 1;
  envelope_block_arguments = [];
  envelope_operands = [];
  envelope_results = [];
  envelope_extra_fields = [];
}

let declaration_of_json key obj =
  let cs = Coq_conv.coq_string in
  match J.field_s "kind" obj with
  | "unit" when key = "gpu.kernel" -> (cs key, K.UnitDeclaration)
  | "dimensions" when key = "known_block_size" || key = "known_grid_size" ->
    (cs key, K.I32DimensionsDeclaration (List.map (fun x -> Coq_conv.z_of_int64 (J.integer x)) (J.array (J.get "value" obj))))
  | _ -> failwith ("unsupported declaration: " ^ key)

let source_of_json obj =
  let cs = Coq_conv.coq_string in
  let gpu = J.field_s "gpu_symbol" obj and kernel = J.field_s "kernel_symbol" obj in
  let fn = {
    K.function_operation = cs "gpu.func";
    function_symbol = cs kernel;
    function_parameters = bindings_of_json obj "parameters";
    function_returns = [];
    function_workgroup = [];
    function_private = [];
    function_attributes = List.map (fun (k, v) -> declaration_of_json k v) (J.object_fields (J.get "declarations" obj));
    function_region_count = Coq_conv.nat 1;
    function_extra_fields = [];
    function_operands = [];
    function_results = [];
    function_body = region_of_json (J.get "body" obj);
  } in
  let m = {
    K.module_header = envelope "builtin.module";
    module_symbol = None;
    module_attributes = [(cs "gpu.container_module", K.UnitDeclaration)];
    module_items = [K.GpuModuleItem {
      K.gpu_module_header = envelope "gpu.module";
      gpu_module_symbol = cs gpu;
      gpu_module_attributes = [];
      gpu_module_functions = [fn];
    }];
  } in
  let sel = { K.selector_module = cs gpu; selector_function = cs kernel } in
  (m, sel, fn)

let rec expr_of_json = function
  | J.Array [J.String "constant"; v] -> K.ContractConstant (Coq_conv.z_of_int64 (J.integer v))
  | J.Array [J.String "argument"; v] -> K.ContractArgument (Coq_conv.nat (J.int v))
  | J.Array [J.String "view_offset"; v] -> K.ContractViewOffset (Coq_conv.nat (J.int v))
  | J.Array [J.String "add"; l; r] -> K.ContractAdd (expr_of_json l, expr_of_json r)
  | J.Array [J.String "scale"; f; v] -> K.ContractScale (Coq_conv.z_of_int64 (J.integer f), expr_of_json v)
  | _ -> failwith "unsupported contract expression"

let rec expr_to_json = function
  | K.ContractConstant v -> J.Array [J.String "constant"; J.Integer (Coq_conv.int64_of_z v)]
  | K.ContractArgument p -> J.Array [J.String "argument"; J.of_int p]
  | K.ContractViewOffset p -> J.Array [J.String "view_offset"; J.of_int p]
  | K.ContractAdd (l, r) -> J.Array [J.String "add"; expr_to_json l; expr_to_json r]
  | K.ContractScale (f, v) -> J.Array [J.String "scale"; J.Integer (Coq_conv.int64_of_z f); expr_to_json v]

let buffer_req_of_json obj =
  {
    K.buffer_argument = Coq_conv.nat (J.field_int "argument" obj);
    buffer_alignment = Coq_conv.z_of_int64 (J.field_i64 "alignment" obj);
    buffer_readable = J.field_b "readable" obj;
    buffer_writable = J.field_b "writable" obj;
    buffer_initialized = List.map (fun init ->
      {
        K.initialized_start = expr_of_json (J.get "start" init);
        initialized_length = expr_of_json (J.get "length" init);
      }
    ) (J.array (J.get "initialized" obj));
  }

let scalar_req_of_json obj =
  {
    K.scalar_argument = Coq_conv.nat (J.field_int "argument" obj);
    scalar_lower = Coq_conv.z_of_int64 (J.field_i64 "lower" obj);
    scalar_upper = Coq_conv.z_of_int64 (J.field_i64 "upper" obj);
  }

let contract_of_json obj =
  {
    K.contract_scalars = List.map scalar_req_of_json (J.array (J.get "scalars" obj));
    contract_buffers = List.map buffer_req_of_json (J.array (J.get "buffers" obj));
    contract_separations = List.map (function
      | J.Array [a; b] -> (Coq_conv.nat (J.int a), Coq_conv.nat (J.int b))
      | _ -> failwith "malformed separation"
    ) (J.array (J.get "separations" obj));
  }

let contract_to_json (schema : K.input_contract_schema) (values_clauses : J.t list) : J.t =
  let scalars = List.map (fun r ->
    J.Object [
      ("argument", J.of_int r.K.scalar_argument);
      ("lower", J.Integer (Coq_conv.int64_of_z r.K.scalar_lower));
      ("upper", J.Integer (Coq_conv.int64_of_z r.K.scalar_upper));
    ]
  ) schema.K.contract_scalars in
  let buffers = List.map (fun b ->
    J.Object [
      ("argument", J.of_int b.K.buffer_argument);
      ("alignment", J.Integer (Coq_conv.int64_of_z b.K.buffer_alignment));
      ("readable", J.Bool b.K.buffer_readable);
      ("writable", J.Bool b.K.buffer_writable);
      ("initialized", J.Array (List.map (fun r ->
        J.Object [
          ("start", expr_to_json r.K.initialized_start);
          ("length", expr_to_json r.K.initialized_length);
        ]
      ) b.K.buffer_initialized));
    ]
  ) schema.K.contract_buffers in
  let seps = List.map (fun (a, b) -> J.Array [J.of_int a; J.of_int b]) schema.K.contract_separations in
  if values_clauses = [] then
    J.Object [
      ("schema", J.String "kcert.source-contract/v1");
      ("scalars", J.Array scalars);
      ("buffers", J.Array buffers);
      ("separations", J.Array seps);
    ]
  else
    J.Object [
      ("schema", J.String "kcert.source-contract/v2");
      ("scalars", J.Array scalars);
      ("buffers", J.Array buffers);
      ("separations", J.Array seps);
      ("values", J.Array values_clauses);
    ]

(* Build Coq pipeline_program from JSON *)
let pipeline_buffer_of_json obj =
  match J.field_s "kind" obj with
  | "public" ->
    K.PublicBuffer (
      Coq_conv.nat (J.field_int "param" obj),
      storage_of_elem (J.field_s "elem" obj),
      Coq_conv.z_of_int64 (J.field_i64 "extent" obj))
  | "internal" ->
    K.InternalAlloc (
      Coq_conv.nat (J.field_int "alloc_id" obj),
      storage_of_elem (J.field_s "elem" obj),
      Coq_conv.z_of_int64 (J.field_i64 "extent" obj))
  | "subview" ->
    K.SubviewSlice (
      Coq_conv.nat (J.field_int "base" obj),
      Coq_conv.z_of_int64 (J.field_i64 "offset" obj),
      Coq_conv.z_of_int64 (J.field_i64 "len" obj))
  | k -> failwith ("unknown buffer kind: " ^ k)

let pipeline_stage_arg_of_json obj =
  match J.field_s "kind" obj with
  | "buffer" -> K.StageBufferArg (Coq_conv.nat (J.field_int "buf" obj))
  | "index" ->
    (match J.field_s "index_kind" obj with
     | "const" -> K.StageIndexArg (K.PConst (Coq_conv.z_of_int64 (J.field_i64 "value" obj)))
     | "arg" -> K.StageIndexArg (K.PArg (Coq_conv.nat (J.field_int "param" obj)))
     | "scaled" -> K.StageIndexArg (K.PScaledArg (Coq_conv.nat (J.field_int "param" obj), Coq_conv.z_of_int64 (J.field_i64 "stride" obj)))
     | k -> failwith ("unknown index_kind: " ^ k))
  | "float" -> K.StageFloatArg (Coq_conv.nat (J.field_int "param" obj))
  | k -> failwith ("unknown stage arg kind: " ^ k)

let pipeline_stage_call_of_json obj =
  {
    K.psc_id = Coq_conv.coq_string (J.field_s "id" obj);
    psc_symbol = Coq_conv.coq_string (J.field_s "symbol" obj);
    psc_args = List.map pipeline_stage_arg_of_json (J.array (J.get "args" obj));
    psc_reads = List.map (fun x -> Coq_conv.nat (J.int x)) (J.array (J.get "reads" obj));
    psc_writes = List.map (fun x -> Coq_conv.nat (J.int x)) (J.array (J.get "writes" obj));
  }

let pipeline_program_of_json obj =
  {
    K.pp_public_arity = Coq_conv.nat (J.field_int "public_arity" obj);
    pp_buffers = List.map pipeline_buffer_of_json (J.array (J.get "buffers" obj));
    pp_public_buffers = List.map buffer_req_of_json (J.array (J.get "public_buffers" obj));
    pp_scalars = List.map scalar_req_of_json (J.array (J.get "scalars" obj));
    pp_separations = List.map (function
      | J.Array [a; b] -> (Coq_conv.nat (J.int a), Coq_conv.nat (J.int b))
      | _ -> failwith "malformed separation"
    ) (J.array (J.get "separations" obj));
    pp_stages = List.map pipeline_stage_call_of_json (J.array (J.get "stages" obj));
  }

(* Floating check for target selection *)
let floating_type = function
  | K.NormalizedFloating _ | K.NormalizedFloatingMemref _ -> true
  | _ -> false

let rec floating_region (K.NormalizedRegion (_, body)) = floating_body body
and floating_body = function
  | K.NormalizedEnd p -> floating_prim p
  | K.NormalizedDo (i, rest) -> floating_instr i || floating_body rest
  | _ -> false
and floating_instr = function
  | K.NormalizedPrimitiveInstruction p -> floating_prim p
  | K.NormalizedForInstruction (p, b) -> floating_prim p || floating_region b
  | K.NormalizedIfInstruction (p, y, n) -> floating_prim p || floating_region y || floating_region n
  | _ -> false
and floating_prim p =
  List.exists (fun (_, ty) -> floating_type ty) p.K.primitive_operands
  || List.exists (fun (_, ty) -> floating_type ty) p.K.primitive_results

let select_coq_target profile uses_floating device =
  let dev = Coq_conv.coq_string device in
  match profile, uses_floating with
  | "h100@v0", true -> K.h100_floating_default_target dev
  | "h100@v0", false -> K.h100_default_target dev
  | "a100@v0", true -> K.a100_floating_default_target dev
  | "a100@v0", false -> K.a100_default_target dev
  | "trn1@v0", true -> K.trn1_floating_default_target dev
  | "trn1@v0", false -> K.trn1_default_target dev
  | "trn2@v0", true -> K.trn2_floating_default_target dev
  | "trn2@v0", false -> K.trn2_default_target dev
  | "tpu_v5e@v0", true -> K.tpu_v5e_floating_default_target dev
  | "tpu_v5e@v0", false -> K.tpu_v5e_default_target dev
  | "tpu_v6e@v0", true -> K.tpu_v6e_floating_default_target dev
  | "tpu_v6e@v0", false -> K.tpu_v6e_default_target dev
  | _ -> fail_diag ~code:"unknown_target_profile" ~detail:("Unknown target profile: " ^ profile) "unknown target profile"

(* Compact caller conversion for Coq intake *)
let rec buffer_source_of_json size obj =
  match J.field_s "kind" obj with
  | "holes" -> K.HoleBytes (Coq_conv.zi size)
  | "pattern" ->
    let pat = Array.of_list (List.map (fun x -> J.int x) (J.array (J.get "bytes" obj))) in
    let n = Array.length pat in
    K.TotalBytes (Coq_conv.zi size, fun off ->
      let idx = Int64.to_int (Int64.rem (Coq_conv.int64_of_z off) (Int64.of_int n)) in
      Coq_conv.zi pat.(idx))
  | _ -> failwith "unsupported witness buffer kind"

let dense_source_of_json size arr =
  let bytes = Array.of_list (List.map (function J.Null -> None | v -> Some (J.int v)) arr) in
  if Array.length bytes <> size then failwith "allocation byte count differs from size";
  let all_some = Array.for_all (function Some _ -> true | None -> false) bytes in
  if all_some then
    K.TotalBytes (Coq_conv.zi size, fun off ->
      match bytes.(Int64.to_int (Coq_conv.int64_of_z off)) with Some b -> Coq_conv.zi b | None -> K.Z0)
  else
    let rec concat = function
      | [] -> K.HoleBytes K.Z0
      | [x] -> x
      | a :: b :: rest -> concat (K.ConcatBytes (a, b) :: rest)
    in
    let rec runs i acc =
      if i = size then concat (List.rev acc)
      else
        let is_def = bytes.(i) <> None in
        let j = ref (i + 1) in
        while !j < size && (bytes.(!j) <> None) = is_def do incr j done;
        let len = !j - i in
        let piece =
          if is_def then
            K.TotalBytes (Coq_conv.zi len, fun off ->
              match bytes.(i + Int64.to_int (Coq_conv.int64_of_z off)) with Some b -> Coq_conv.zi b | None -> K.Z0)
          else K.HoleBytes (Coq_conv.zi len)
        in
        runs !j (piece :: acc)
    in runs 0 []

let caller_of_json (fn : K.normalized_function) (obj : J.t) =
  let args = J.array (J.get "arguments" obj) in
  let values = List.map2 (fun (_, ty) arg ->
    match ty with
    | K.NormalizedIndex ->
      K.ScalarBinding (K.Bits (K.Index, Coq_conv.z_of_int64 (J.field_i64 "integer" arg)))
    | K.NormalizedInteger (w, K.Signless) ->
      K.ScalarBinding (K.Bits (K.Integer (integer_width_of_bits w), Coq_conv.z_of_int64 (J.field_i64 "integer" arg)))
    | K.NormalizedFloating fmt ->
      K.FloatingBinding (K.FloatBits (fmt, Coq_conv.z_of_int64 (J.field_i64 "float_bits" arg)))
    | K.NormalizedMemref (w, K.GlobalSpace, [Some ext], K.NormalizedIdentity) ->
      let def k v = match J.optional k arg with None -> v | Some x -> Coq_conv.z_of_int64 (J.integer x) in
      K.MemrefBinding {
        K.view_allocation = Coq_conv.nat (J.field_int "allocation" arg);
        view_element = storage_of_width w;
        view_space = K.GlobalSpace;
        view_offset = def "offset" K.Z0;
        view_extents = [def "extent" ext];
        view_strides = [def "stride" (Coq_conv.zi 1)];
      }
    | K.NormalizedFloatingMemref (fmt, K.GlobalSpace, [Some ext], K.NormalizedIdentity) ->
      let def k v = match J.optional k arg with None -> v | Some x -> Coq_conv.z_of_int64 (J.integer x) in
      let elem = K.storage_representation (K.FloatingStorage fmt) in
      K.FloatingMemrefBinding (fmt, {
        K.view_allocation = Coq_conv.nat (J.field_int "allocation" arg);
        view_element = elem;
        view_space = K.GlobalSpace;
        view_offset = def "offset" K.Z0;
        view_extents = [def "extent" ext];
        view_strides = [def "stride" (Coq_conv.zi 1)];
      })
    | _ -> failwith "unsupported caller argument type"
  ) fn.K.function_parameters args in
  let compact = List.map (fun entry ->
    let size = J.field_int "size" entry in
    let src = match J.optional "bytes" entry, J.optional "buffer" entry with
      | Some b, None -> dense_source_of_json size (J.array b)
      | None, Some buf -> buffer_source_of_json size buf
      | _ -> failwith "specify bytes or buffer in allocation"
    in
    {
      K.compact_identity = Coq_conv.nat (J.field_int "identity" entry);
      compact_virtual_base = Coq_conv.z_of_int64 (J.field_i64 "virtual_base" entry);
      compact_source = src;
      compact_header = {
        K.allocation_domain = K.GlobalDomain;
        allocation_base = Coq_conv.z_of_int64 (J.field_i64 "base" entry);
        allocation_size = Coq_conv.zi size;
        allocation_live = J.field_b "live" entry;
        allocation_readable = J.field_b "readable" entry;
        allocation_writable = J.field_b "writable" entry;
        allocation_cells = (fun _ -> None);
      };
    }
  ) (J.array (J.get "allocations" obj)) in
  (values, K.compact_entries compact, K.compact_initialization_evidence compact)

(* Synthesize a minimal valid witness JSON for one stage directly from its
   normalized signature and derived contract. *)
let minimal_stage_witness (norm_source : J.t) (contract_json : J.t) : J.t =
  let params = J.array (J.get "parameters" norm_source) in
  let scalar_bounds = Hashtbl.create 8 in
  List.iter (fun s ->
    Hashtbl.replace scalar_bounds (J.field_int "argument" s) (J.field_i64 "lower" s)
  ) (J.array (J.get "scalars" contract_json));
  let buf_reqs = Hashtbl.create 8 in
  List.iter (fun b ->
    Hashtbl.replace buf_reqs (J.field_int "argument" b) b
  ) (J.array (J.get "buffers" contract_json));
  let next_alloc = ref 0 in
  let next_base = ref (Int64.shift_left 1L 36) in
  let step_base = Int64.shift_left 1L 36 in
  let allocs = ref [] in
  let args = List.mapi (fun pos param ->
    match param with
    | J.Array [_; J.String ty_str] ->
      (match type_parts ty_str with
       | `Index | `Integer _ ->
         let v = Option.value ~default:0L (Hashtbl.find_opt scalar_bounds pos) in
         J.Object [("integer", J.Integer v)]
       | `Memref (ext, w) ->
         let id = !next_alloc in
         incr next_alloc;
         let base = !next_base in
         next_base := Int64.add !next_base step_base;
         let bytes = Int64.mul ext (Int64.of_int (w / 8)) in
         let size = max 32L bytes in
         let br = Hashtbl.find_opt buf_reqs pos in
         let readable = match br with Some b -> J.field_b "readable" b | None -> true in
         let writable = match br with Some b -> J.field_b "writable" b | None -> true in
         allocs := J.Object [
           ("identity", J.of_int id);
           ("base", J.Integer base);
           ("virtual_base", J.Integer base);
           ("size", J.Integer size);
           ("live", J.Bool true);
           ("readable", J.Bool (readable || true));
           ("writable", J.Bool (writable || true));
           ("buffer", J.Object [("kind", J.String "pattern"); ("bytes", J.Array [J.of_int 0])]);
         ] :: !allocs;
         J.Object [("allocation", J.of_int id); ("offset", J.of_int 0); ("extent", J.Integer ext); ("stride", J.of_int 1)]
       | `Floating_memref (ext, fmt) ->
         let id = !next_alloc in
         incr next_alloc;
         let base = !next_base in
         next_base := Int64.add !next_base step_base;
         let bw = Int64.of_int (K.floating_bytes fmt) in
         let bytes = Int64.mul ext bw in
         let size = max 32L bytes in
         allocs := J.Object [
           ("identity", J.of_int id);
           ("base", J.Integer base);
           ("virtual_base", J.Integer base);
           ("size", J.Integer size);
           ("live", J.Bool true);
           ("readable", J.Bool true);
           ("writable", J.Bool true);
           ("buffer", J.Object [("kind", J.String "pattern"); ("bytes", J.Array [J.of_int 0])]);
         ] :: !allocs;
         J.Object [("allocation", J.of_int id); ("offset", J.of_int 0); ("extent", J.Integer ext); ("stride", J.of_int 1)]
       | `Floating _ ->
         J.Object [("float_bits", J.of_int 0)])
    | _ -> failwith "malformed parameter"
  ) params in
  J.Object [("arguments", J.Array args); ("allocations", J.Array (List.rev !allocs))]

(* Cached admitted stage entry *)
(* Emitted text with the labels of the answer that printed it (#1649, #1704), so a cached text keeps them. *)
type emitted = { text : string; assurance : J.t; stage0 : string option }

(* The label of any text no emitter classified (unconditionally rejected by Session). *)
let unverified_assurance = J.Object [("label", J.String "unverified")]

let emitted_of_answer (ans : J.t) : emitted option =
  match J.optional "emission" ans with
  | Some (J.String text) ->
    Some { text;
      assurance = (match J.optional "emission_assurance" ans with Some a -> a | None -> unverified_assurance);
      stage0 = (match J.optional "stage0_assurance" ans with Some (J.String label) -> Some label | _ -> None) }
  | _ -> None

type admitted_stage = {
  stage_identity : string;
  stage_hash : string;
  contract_hash : string;
  witness_hash : string;
  symbol : string;
  normalized_source : J.t;
  derived_contract : J.t;
  stage_witness : J.t;
  profile : string;
  policy : string;
  device : string;
  schedule : J.t list;
  description : J.t;
  ps_cmd : string -> string;
  emitted_cache : ((string * int64 option), emitted) Hashtbl.t;
  coq_target : K.baseline_target;
  coq_state : (K.baseline_target * K.source_session * K.source_handle) Lazy.t;
  labels : Labels.index;
}

let json_uses_floating (norm : J.t) : bool =
  let ty_is_fp = function
    | J.Array [_; J.String ty] ->
      (match type_parts ty with
       | `Floating _ | `Floating_memref _ -> true
       | _ -> false)
    | _ -> false
  in
  let rec reg_fp reg =
    List.exists op_fp (J.array (J.get "operations" reg))
  and op_fp op =
    List.exists ty_is_fp (J.array (J.get "operands" op))
    || List.exists ty_is_fp (J.array (J.get "results" op))
    || List.exists reg_fp (J.array (J.get "regions" op))
  in
  List.exists ty_is_fp (J.array (J.get "parameters" norm))
  || reg_fp (J.get "body" norm)

let call_public_source (req : J.t) : J.t =
  let resp = Public_source.command (J.to_string req) in
  J.parse resp

let call_public_source_with (cmd : string -> string) (req : J.t) : J.t =
  let resp = cmd (J.to_string req) in
  J.parse resp

let make_lazy_coq_state
    ~(clean_source : J.t)
    ~(contract_json : J.t)
    ~(witness_json : J.t)
    ~(profile : string)
    ~(adm_policy : string)
    ~(device : string)
    ~(schedule : J.t list)
    ~(stage_id : string option)
    ~(coq_proposal_of_json : J.t -> K.source_pass_proposal) () =
  lazy (
    let src_mod, sel, fn = source_of_json clean_source in
    let schema = contract_of_json contract_json in
    let uses_fp =
      List.exists (fun (_, ty) -> floating_type ty) fn.K.function_parameters
      || floating_region fn.K.function_body
    in
    let target = select_coq_target profile uses_fp device in
    let values, entries, evidence = caller_of_json fn witness_json in
    let coq_session, coq_initial =
      match K.source_api_intake_evidence target src_mod sel schema values entries evidence with
      | Some (K.ExistT (s, h)) -> (s, h)
      | None ->
        fail_diag ~stage:stage_id ~code:"stage_admission_rejected"
          ~detail:"Coq source_api_intake_evidence rejected stage" "stage admission rejected"
    in
    let coq_handle =
      if schedule = [] || (adm_policy <> "exact" && adm_policy <> "a100-tf32-mma/v1") then coq_initial
      else
        let props = List.map coq_proposal_of_json schedule in
        if adm_policy = "a100-tf32-mma/v1" then
          match K.source_api_replay target coq_session props with
          | K.ExtensionAccepted h -> h
          | K.ExtensionRejected _ ->
            fail_diag ~stage:stage_id ~code:"schedule_replay_rejected"
              ~detail:"Coq TF32 schedule replay rejected stage schedule"
              "TF32 schedule replay rejected"
        else
          let replay_res =
            if uses_fp then K.numerical_source_catalog_api_replay target coq_session props
            else K.source_api_replay target coq_session props
          in
          match replay_res with
          | K.ExtensionAccepted h -> h
          | K.ExtensionRejected _ ->
            if uses_fp then
              match K.certify_exact_source_context target coq_session K.SourceExactPolicy with
              | Some ctx ->
                (match K.registered_exact_execution_replay target coq_session K.SourceExactPolicy ctx props with
                 | K.ExtensionAccepted tracked ->
                   (match K.tracked_execution_checked target coq_session K.SourceExactPolicy K.exact_source_relations ctx tracked with
                    | K.ExistingExecutionStage checked ->
                      {
                        K.stage_source =
                          K.tracked_execution_source target coq_session K.SourceExactPolicy K.exact_source_relations ctx tracked;
                        stage_checked = checked;
                        stage_generation =
                          K.tracked_execution_generation target coq_session K.SourceExactPolicy K.exact_source_relations ctx tracked;
                      }
                    | K.OwnedExecutionStage (original, _, previous, _, _) ->
                      {
                        K.stage_source = original;
                        stage_checked = previous;
                        stage_generation = coq_initial.K.stage_generation;
                      })
                 | K.ExtensionRejected _ ->
                   fail_diag ~stage:stage_id ~code:"schedule_replay_rejected"
                     ~detail:"Coq exact schedule replay rejected stage schedule"
                     "exact schedule replay rejected")
              | None ->
                fail_diag ~stage:stage_id ~code:"schedule_replay_rejected"
                  ~detail:"Coq exact schedule replay rejected stage schedule"
                  "exact schedule replay rejected"
            else
              fail_diag ~stage:stage_id ~code:"schedule_replay_rejected"
                ~detail:"Coq exact schedule replay rejected stage schedule"
                "exact schedule replay rejected"
    in
    (target, coq_session, coq_handle)
  )

let coq_proposal_of_json (p : J.t) : K.source_pass_proposal =
  let stage = match J.field_s "stage" p with
    | "normalized-gpu" -> K.NormalizedGpuStage
    | "lowered-gpu" -> K.LoweredGpuStage
    | s -> failwith ("unknown stage: " ^ s)
  in
  {
    K.source_proposal_generation = Coq_conv.nat (J.field_int "generation" p);
    source_proposal_request = {
      K.requested_pass = Coq_conv.coq_string (J.field_s "name" p);
      requested_version = Coq_conv.nat (J.field_int "version" p);
      requested_stage = stage;
      requested_parameters = {
        K.parameter_sites = List.map (fun x -> Coq_conv.nat (J.int x)) (J.array (J.get "sites" p));
        parameter_integers = List.map (fun x -> Coq_conv.z_of_int64 (J.integer x)) (J.array (J.get "integers" p));
        parameter_strings = List.map (fun x -> Coq_conv.coq_string (J.string x)) (J.array (J.get "strings" p));
      };
    };
  }

let stage_admission_policy (p : string) : string =
  match p with
  | "fp32-split-k/v1"
  | "fp32-reassociated-conv/v1"
  | "fp32-collapse-tf32-conv/v1"
  | "fp32-reassociated-stats/v1"
  | "fp32-winograd-f2x2/v1"
  | "tf32-mma-fused-online-sdpa/v1"
  | "tf32-rna-fused-online-sdpa-wide/v1"
  | "tf32-rna-fused-online-sdpa/v1"
  | "fp32-fused-online-sdpa/v1"
  | "fp32-online-softmax/v1"
  | "tf32-rne/v1"
  | "tf32-rna/v1" -> "exact"
  | other -> other

let admit_stage (cache : admitted_stage Cache.t)
    ~(symbol : string)
    ~(normalized_source : J.t)
    ~(contract_json : J.t)
    ~(witness_opt : J.t option)
    ~(profile : string)
    ~(policy : string)
    ~(device : string)
    ~(schedule : J.t list)
    ~(labels_hint : Labels.index option)
    ?(stage_id : string option = None) () : admitted_stage =
  let adm_policy = stage_admission_policy policy in
  let initial_labels =
    match labels_hint with
    | Some idx -> idx
    | None -> Labels.of_normalized_body (J.get "body" normalized_source)
  in
  let clean_source = strip_kdsl_id normalized_source in
  let stage_hash = Coq_conv.content_hash (J.canonical_string clean_source) in
  let contract_hash = Coq_conv.content_hash (J.canonical_string contract_json) in
  let sched_hash = Coq_conv.content_hash (J.canonical_string (J.Array schedule)) in
  let witness_hash =
    match witness_opt with
    | None -> ""
    | Some w -> Coq_conv.content_hash (J.canonical_string w)
  in
  let cache_key = (stage_hash, contract_hash, profile, device, policy, sched_hash, witness_hash) in
  match Cache.get cache cache_key with
  | Some hit -> { hit with labels = initial_labels }
  | None ->
    let witness_json =
      match witness_opt with
      | Some w -> w
      | None -> minimal_stage_witness clean_source contract_json
    in
    let describe_req = J.Object [
      ("operation", J.String "describe");
      ("device", J.String device);
      ("profile", J.String profile);
      ("normalized_source", clean_source);
      ("contract", contract_json);
      ("witness", witness_json);
      ("numerical_policy", J.String adm_policy);
      ("schedule", J.Array schedule);
    ] in
    let ps_cmd = Public_source.session_command () in
    let ans = call_public_source_with ps_cmd describe_req in
    if J.optional "ok" ans <> Some (J.Bool true) then begin
      let reason = match J.optional "reason" ans with Some (J.String r) -> r | _ -> "stage admission rejected" in
      let detail = match J.optional "diagnostic" ans with Some d -> J.to_string d | None -> reason in
      fail_diag ~stage:stage_id ~code:"stage_admission_rejected" ~detail reason
    end;
    let description = J.get "description" ans in
    let coq_target = select_coq_target profile (json_uses_floating clean_source) device in
    let coq_state =
      make_lazy_coq_state ~clean_source ~contract_json ~witness_json
        ~profile ~adm_policy ~device ~schedule ~stage_id ~coq_proposal_of_json ()
    in
    let stage_identity =
      Coq_conv.content_hash (stage_hash ^ ":" ^ contract_hash ^ ":" ^ profile ^ ":" ^ policy ^ ":" ^ sched_hash)
    in
    let entry = {
      stage_identity;
      stage_hash;
      contract_hash;
      witness_hash;
      symbol;
      normalized_source = clean_source;
      derived_contract = contract_json;
      stage_witness = witness_json;
      profile;
      policy;
      device;
      schedule;
      description;
      ps_cmd;
      emitted_cache = Hashtbl.create 4;
      coq_target;
      coq_state;
      labels = initial_labels;
    } in
    Cache.put cache cache_key entry;
    entry

(* Record an already-applied stage transition in the cache, reusing the retained
   Public_source.session_command so subsequent emit / pass calls avoid replaying
   the entire schedule from scratch. *)
let admit_stage_from_applied (cache : admitted_stage Cache.t)
    ~(prev : admitted_stage)
    ~(policy : string)
    ~(new_schedule : J.t list)
    ~(new_description : J.t)
    ~(new_labels : Labels.index)
    ?(initial_emission : emitted option = None)
    ?(stage_id : string option = None) () : admitted_stage =
  let adm_policy = stage_admission_policy policy in
  let clean_source = prev.normalized_source in
  let contract_json = prev.derived_contract in
  let stage_hash = prev.stage_hash in
  let contract_hash = prev.contract_hash in
  let sched_hash = Coq_conv.content_hash (J.canonical_string (J.Array new_schedule)) in
  let cache_key = (stage_hash, contract_hash, prev.profile, prev.device, policy, sched_hash, prev.witness_hash) in
  let stage_identity =
    Coq_conv.content_hash (stage_hash ^ ":" ^ contract_hash ^ ":" ^ prev.profile ^ ":" ^ policy ^ ":" ^ sched_hash)
  in
  let coq_state =
    make_lazy_coq_state ~clean_source ~contract_json ~witness_json:prev.stage_witness
      ~profile:prev.profile ~adm_policy ~device:prev.device ~schedule:new_schedule
      ~stage_id ~coq_proposal_of_json ()
  in
  let emitted_cache = Hashtbl.create 4 in
  (match initial_emission with
   | Some emitted -> Hashtbl.replace emitted_cache ("emit", None) emitted
   | None -> ());
  let entry = {
    stage_identity;
    stage_hash;
    contract_hash;
    witness_hash = prev.witness_hash;
    symbol = prev.symbol;
    normalized_source = clean_source;
    derived_contract = contract_json;
    stage_witness = prev.stage_witness;
    profile = prev.profile;
    policy;
    device = prev.device;
    schedule = new_schedule;
    description = new_description;
    ps_cmd = prev.ps_cmd;
    emitted_cache;
    coq_target = prev.coq_target;
    coq_state;
    labels = new_labels;
  } in
  Cache.put cache cache_key entry;
  entry

(* Filter program-level `values` premises down to a stage's local parameter positions.

   Premise forwarding through the block-tap weight permutation (expand.pack_phase_weights,
   study/compiler_requests/tf32-phase-opt/CONTRACT_blocktap.md, user-approved): a stage argument
   bound to an internal buffer [wp] gets, with exactly the same clauses, the premises of the public
   parameter [w] when, and only when,
   - [wp] is a whole internal allocation (not a subview) of [N] words, written by exactly one stage
     [P] of the program (no other stage writes [wp] or a subview of it);
   - [P]'s normalized source is accepted by the extracted Coq recognizer [pk_pack_recognize] of the
     canonical pack_weights stage (core/ProgramExpandPhasePack.v), a non-rounding gather of
     [N = 64*KC*NT*TAPS] words;
   - [P] is called as [P(src, wp)], reading position 0 and writing position 1, and [src] is rooted at
     the public parameter [w].
   Every word the pack stores is then a word of [w] ([pk_pack_recognized_words],
   [phase_pack_premise_transfer]), so the clauses of [w] hold word for word, at the same power.
   Only a reading argument (not a write position of the stage) receives them; no other internal
   buffer receives premises. *)
let derive_stage_values_clauses (prog_json : J.t) (stage_json : J.t) : J.t list =
  let prog_values =
    match J.optional "values" prog_json with
    | Some (J.Array xs) -> xs
    | _ -> []
  in
  if prog_values = [] then []
  else
    let buffers = Array.of_list (J.array (J.get "buffers" prog_json)) in
    let stage_args = J.array (J.get "args" stage_json) in
    let rec root_public_param buf_idx =
      if buf_idx < 0 || buf_idx >= Array.length buffers then None
      else
        let b = buffers.(buf_idx) in
        match J.field_s "kind" b with
        | "public" -> Some (J.field_int "param" b)
        | "subview" -> root_public_param (J.field_int "base" b)
        | _ -> None
    in
    (* The buffer [buf_idx] or a subview chain rooted at [root]. *)
    let rec rooted_at root buf_idx =
      if buf_idx < 0 || buf_idx >= Array.length buffers then false
      else if buf_idx = root then true
      else
        let b = buffers.(buf_idx) in
        J.field_s "kind" b = "subview" && rooted_at root (J.field_int "base" b)
    in
    let arg_buf arg = if J.field_s "kind" arg = "buffer" then Some (J.field_int "buf" arg) else None in
    let int_list j = match j with Some (J.Array xs) -> List.map J.int xs | _ -> [] in
    let forwarded_public_param wp =
      if wp < 0 || wp >= Array.length buffers || J.field_s "kind" buffers.(wp) <> "internal" then None
      else
        match J.optional "stages" prog_json, J.optional "symbols" prog_json with
        | Some (J.Array stages), Some symbols ->
          let writes_wp st =
            let args = Array.of_list (J.array (J.get "args" st)) in
            List.exists (fun pos ->
              pos >= 0 && pos < Array.length args &&
              (match arg_buf args.(pos) with Some b -> rooted_at wp b | None -> false))
              (int_list (J.optional "writes" st))
          in
          (match List.filter writes_wp stages with
           | [p] ->
             (match J.array (J.get "args" p), int_list (J.optional "reads" p), int_list (J.optional "writes" p) with
              | [src_arg; dst_arg], [0], [1] when arg_buf dst_arg = Some wp ->
                (match arg_buf src_arg with
                 | None -> None
                 | Some src ->
                   (match root_public_param src, J.optional (J.field_s "symbol" p) symbols with
                    | Some pub, Some norm ->
                      let recognized =
                        try
                          let _, _, fn = source_of_json norm in
                          K.pk_pack_recognize fn
                        with _ -> None
                      in
                      (match recognized with
                       | Some (((kc, nt), _oc), taps) ->
                         let n = Int64.(mul (mul (mul 64L (Coq_conv.int64_of_z kc)) (Coq_conv.int64_of_z nt))
                                          (Coq_conv.int64_of_z taps)) in
                         let wp_extent = J.integer (J.get "extent" buffers.(wp)) in
                         if wp_extent = n then Some pub else None
                       | None -> None)
                    | _ -> None))
              | _ -> None)
           | _ -> None)
        | _ -> None
    in
    let stage_writes = int_list (J.optional "writes" stage_json) in
    let clauses = ref [] in
    List.iteri (fun pos arg ->
      if J.field_s "kind" arg = "buffer" then
        let buf = J.field_int "buf" arg in
        let source_param =
          match root_public_param buf with
          | Some pub_param -> Some pub_param
          | None ->
            (* Only a stage that reads [wp] (and does not write it) receives forwarded premises. *)
            if List.mem pos stage_writes then None else forwarded_public_param buf
        in
        match source_param with
        | Some pub_param ->
          List.iter (fun clause ->
            if J.field_int "argument" clause = pub_param then
              let rewritten =
                J.Object (List.map (fun (k, v) ->
                  if k = "argument" then (k, J.of_int pos) else (k, v)
                ) (J.object_fields clause))
              in
              clauses := rewritten :: !clauses
          ) prog_values
        | None -> ()
    ) stage_args;
    List.rev !clauses

let launch_json_of_desc (desc : J.t) (is_lowered : bool) : J.t =
  if not is_lowered then J.Null
  else
    J.Object [
      ("grid", J.get "grid_dim" desc);
      ("block", J.get "block_dim" desc);
      ("dynamic_smem", J.get "dynamic_smem_bytes" desc);
    ]

let diagnose_program_wf_failure (coq_prog : K.pipeline_program) (prog_json : J.t) =
  (* Check PScaledArg overflow specifically *)
  let stages = J.array (J.get "stages" prog_json) in
  List.iter2 (fun st_json st_coq ->
    let sid = J.field_s "id" st_json in
    List.iter (function
      | K.StageIndexArg idx ->
        (match K.derive_index_bounds coq_prog.K.pp_scalars idx with
         | None ->
           fail_diag ~stage:(Some sid) ~code:"index_overflow"
             ~detail:("Index argument in stage '" ^ sid ^ "' fails bounds or 64-bit overflow check")
             ~hint:(Some "Ensure 0 <= lower, stride > 0, and upper * stride < 2^64 in contract scalars")
             "scaled index argument overflow or missing scalar bound"
         | Some _ -> ())
      | K.StageBufferArg b ->
        (match K.resolve_buffer coq_prog.K.pp_buffers b with
         | None ->
           fail_diag ~stage:(Some sid) ~code:"invalid_buffer"
             ~detail:("Buffer reference " ^ string_of_int b ^ " in stage '" ^ sid ^ "' failed resolution or subview bounds check")
             ~hint:(Some "Check memref.subview offset >= 0, len > 0, and offset + len <= base extent")
             "invalid buffer or subview slice"
         | Some _ -> ())
      | K.StageFloatArg p ->
        if p >= coq_prog.K.pp_public_arity then
          fail_diag ~stage:(Some sid) ~code:"invalid_float_arg"
            ~detail:("Float scalar parameter " ^ string_of_int p ^ " in stage '" ^ sid ^ "' exceeds public arity")
            "float parameter out of range"
    ) st_coq.K.psc_args
  ) stages coq_prog.K.pp_stages;
  fail_diag ~code:"program_invalid"
    ~detail:"Program failed Coq program_admit_check (check unique stage IDs, unique internal alloc IDs, buffer requirements, and arg bounds)"
    "program well-formedness check failed"

(* Indexed O(1) view of a Coq pipeline_program's resolved buffers and separations,
   mathematically identical to PipelineProgram.v's roots_separatedb / buffers_disjointb /
   derive_stage_contract / derive_stage_producers / stage_is_internal_deadb without
   O(N^2 * |separations|) linked-list scans on 500+ stage programs. *)
type fast_prog_index = {
  fpi_resolved : K.resolved_buffer option array;
  fpi_seps : ((int * int), unit) Hashtbl.t;
  fpi_stage_reads : int array array;
  fpi_stage_writes : int array array;
}

let build_fast_prog_index (coq_prog : K.pipeline_program) : fast_prog_index =
  let num_bufs = List.length coq_prog.K.pp_buffers in
  let fpi_resolved = Array.init num_bufs (fun i -> K.resolve_buffer coq_prog.K.pp_buffers i) in
  let fpi_seps = Hashtbl.create (max 16 (List.length coq_prog.K.pp_separations * 2)) in
  List.iter (fun (a, b) ->
    Hashtbl.replace fpi_seps (a, b) ();
    Hashtbl.replace fpi_seps (b, a) ()
  ) coq_prog.K.pp_separations;
  let stage_bufs_of (st : K.pipeline_stage_call) (positions : int list) : int array =
    let args = Array.of_list st.K.psc_args in
    let n = Array.length args in
    let acc = ref [] in
    List.iter (fun pos ->
      if pos >= 0 && pos < n then
        match args.(pos) with
        | K.StageBufferArg b -> acc := b :: !acc
        | K.StageIndexArg _ | K.StageFloatArg _ -> ()
    ) positions;
    Array.of_list (List.rev !acc)
  in
  let stages = Array.of_list coq_prog.K.pp_stages in
  let fpi_stage_reads = Array.map (fun st -> stage_bufs_of st st.K.psc_reads) stages in
  let fpi_stage_writes = Array.map (fun st -> stage_bufs_of st st.K.psc_writes) stages in
  { fpi_resolved; fpi_seps; fpi_stage_reads; fpi_stage_writes }

let fast_roots_separatedb (idx : fast_prog_index) (r1 : K.resolved_buffer) (r2 : K.resolved_buffer) : bool =
  if r1.K.rb_root_id = r2.K.rb_root_id then false
  else if r1.K.rb_is_internal || r2.K.rb_is_internal then true
  else
    match r1.K.rb_public_param, r2.K.rb_public_param with
    | Some p1, Some p2 -> Hashtbl.mem idx.fpi_seps (p1, p2)
    | _, _ -> false

let fast_buffers_disjointb (idx : fast_prog_index) (b1 : int) (b2 : int) : bool =
  let n = Array.length idx.fpi_resolved in
  if b1 < 0 || b1 >= n || b2 < 0 || b2 >= n then false
  else
    match idx.fpi_resolved.(b1), idx.fpi_resolved.(b2) with
    | Some r1, Some r2 ->
      if fast_roots_separatedb idx r1 r2 then true
      else if r1.K.rb_root_id = r2.K.rb_root_id then
        K.intervals_disjointb r1.K.rb_offset r1.K.rb_len r2.K.rb_offset r2.K.rb_len
      else false
    | _, _ -> false

let fast_derive_stage_contract (coq_prog : K.pipeline_program) (idx : fast_prog_index) (st_coq : K.pipeline_stage_call)
    : K.input_contract_schema option =
  let base_prog = { coq_prog with K.pp_separations = [] } in
  match K.derive_stage_contract base_prog st_coq with
  | None -> None
  | Some base_schema ->
    let bargs = ref [] in
    List.iteri (fun pos arg ->
      match arg with
      | K.StageBufferArg b -> bargs := (pos, b) :: !bargs
      | K.StageIndexArg _ | K.StageFloatArg _ -> ()
    ) st_coq.K.psc_args;
    let arr = Array.of_list (List.rev !bargs) in
    let m = Array.length arr in
    let n_bufs = Array.length idx.fpi_resolved in
    let seps = ref [] in
    for i = 0 to m - 1 do
      let (p1, b1) = arr.(i) in
      if b1 >= 0 && b1 < n_bufs then
        match idx.fpi_resolved.(b1) with
        | Some r1 ->
          for j = i + 1 to m - 1 do
            let (p2, b2) = arr.(j) in
            if b2 >= 0 && b2 < n_bufs then
              match idx.fpi_resolved.(b2) with
              | Some r2 ->
                if fast_roots_separatedb idx r1 r2 then
                  seps := (p1, p2) :: !seps
              | None -> ()
          done
        | None -> ()
    done;
    Some { base_schema with K.contract_separations = List.rev !seps }

let fast_stage_producers_json (idx : fast_prog_index) (stage_ids : string array)
    (st_idx : int) (st_coq : K.pipeline_stage_call) : J.t =
  let args = Array.of_list st_coq.K.psc_args in
  let n_args = Array.length args in
  let out = ref [] in
  List.iter (fun pos ->
    if pos >= 0 && pos < n_args then
      match args.(pos) with
      | K.StageBufferArg b ->
        let found = ref (-1) in
        let j = ref (st_idx - 1) in
        while !j >= 0 && !found < 0 do
          let writes = idx.fpi_stage_writes.(!j) in
          let wn = Array.length writes in
          let k = ref 0 in
          while !k < wn && !found < 0 do
            if not (fast_buffers_disjointb idx b writes.(!k)) then
              found := !j;
            incr k
          done;
          decr j
        done;
        let pval =
          if !found < 0 then J.String "caller"
          else
            let prev_id = if !found < Array.length stage_ids then stage_ids.(!found) else string_of_int !found in
            J.Object [("stage", J.String prev_id); ("index", J.of_int !found)]
        in
        out := J.Object [("argument", J.of_int pos); ("producer", pval)] :: !out
      | K.StageIndexArg _ | K.StageFloatArg _ -> ()
  ) st_coq.K.psc_reads;
  J.Array (List.rev !out)

let fast_stage_is_dead (idx : fast_prog_index) (st_idx : int) : bool =
  let writes = idx.fpi_stage_writes.(st_idx) in
  let wn = Array.length writes in
  let n_bufs = Array.length idx.fpi_resolved in
  let all_internal = ref true in
  let k = ref 0 in
  while !k < wn && !all_internal do
    let w = writes.(!k) in
    if w < 0 || w >= n_bufs then all_internal := false
    else
      (match idx.fpi_resolved.(w) with
       | Some rb when rb.K.rb_is_internal -> ()
       | _ -> all_internal := false);
    incr k
  done;
  if not !all_internal then false
  else
    let n_stages = Array.length idx.fpi_stage_reads in
    let dead = ref true in
    let j = ref (st_idx + 1) in
    while !j < n_stages && !dead do
      let reads = idx.fpi_stage_reads.(!j) in
      let rn = Array.length reads in
      let wi = ref 0 in
      while !wi < wn && !dead do
        let w = writes.(!wi) in
        let ri = ref 0 in
        while !ri < rn && !dead do
          if not (fast_buffers_disjointb idx w reads.(!ri)) then
            dead := false;
          incr ri
        done;
        incr wi
      done;
      incr j
    done;
    !dead

(* Overflow-safe non-negative 64-bit multiplication (prevents Int64.mul wraparound). *)
let safe_mul_nonneg_i64 (v : int64) (stride : int64) : int64 option =
  if v < 0L || stride < 0L then None
  else if v = 0L || stride = 0L then Some 0L
  else if v > Int64.div Int64.max_int stride then None
  else Some (Int64.mul v stride)

(* Validate program-level caller/witness invariants before constructing per-stage callers:
   - public arity and allocation table integrity,
   - every public scalar bound (lo <= v <= hi) without wraparound,
   - every public buffer argument references an existing allocation,
   - every internal buffer has a caller argument at public_arity + alloc_id referencing a
     distinct existing allocation disjoint from all public and other internal allocations,
   - every cross-stage public buffer separation pair [p1, p2] (alloc(p1) <> alloc(p2)),
   - overflow-free scaling for every PScaledArg (p, stride). *)
let validate_program_caller_precheck (prog_json : J.t) (caller_json : J.t) : (unit, string) result =
  let prog_args = Array.of_list (J.array (J.get "arguments" caller_json)) in
  let allocs = J.array (J.get "allocations" caller_json) in
  let public_arity = J.field_int "public_arity" prog_json in
  if Array.length prog_args < public_arity then
    Error "caller has fewer arguments than pipeline public_arity"
  else
    let alloc_ids = Hashtbl.create (List.length allocs) in
    let dup_alloc = ref false in
    List.iter (fun a ->
      match J.optional "identity" a with
      | Some idv ->
        let id = J.int idv in
        if Hashtbl.mem alloc_ids id then dup_alloc := true
        else Hashtbl.replace alloc_ids id ()
      | None -> dup_alloc := true
    ) allocs;
    if !dup_alloc then Error "caller allocations have missing or duplicate identities"
    else
      let err = ref None in
      let fail_if_none msg = if !err = None then err := Some msg in
      (* 1. Validate every public scalar requirement *)
      List.iter (fun sc ->
        let p = J.field_int "argument" sc in
        let lo = J.field_i64 "lower" sc in
        let hi = J.field_i64 "upper" sc in
        if p < 0 || p >= Array.length prog_args then
          fail_if_none ("scalar argument index out of range: " ^ string_of_int p)
        else
          match J.optional "integer" prog_args.(p) with
          | Some (J.Integer v) ->
            if v < lo || v > hi then
              fail_if_none (Printf.sprintf "public scalar arg %d value %Ld outside [%Ld, %Ld]" p v lo hi)
          | _ ->
            fail_if_none ("public scalar arg " ^ string_of_int p ^ " missing integer value")
      ) (J.array (J.get "scalars" prog_json));
      (* 2. Validate every public buffer argument references an existing allocation *)
      let pub_alloc_ids = Hashtbl.create 16 in
      List.iter (fun br ->
        let p = J.field_int "argument" br in
        if p < 0 || p >= Array.length prog_args then
          fail_if_none ("buffer argument index out of range: " ^ string_of_int p)
        else
          match J.optional "allocation" prog_args.(p) with
          | Some (J.Integer aid64) ->
            let aid = Int64.to_int aid64 in
            if not (Hashtbl.mem alloc_ids aid) then
              fail_if_none ("public buffer arg " ^ string_of_int p ^ " references unknown allocation " ^ string_of_int aid)
            else
              Hashtbl.replace pub_alloc_ids aid ()
          | _ ->
            fail_if_none ("public buffer arg " ^ string_of_int p ^ " missing allocation")
      ) (J.array (J.get "public_buffers" prog_json));
      (* 2b. Validate every internal buffer has an explicit, disjoint allocation *)
      let int_slot_by_alloc = Hashtbl.create 16 in
      List.iter (fun b ->
        if J.field_s "kind" b = "internal" then begin
          let aid_idx = J.field_int "alloc_id" b in
          let pos = public_arity + aid_idx in
          if aid_idx < 0 || pos >= Array.length prog_args then
            fail_if_none (Printf.sprintf "internal buffer alloc_id %d missing argument at position %d" aid_idx pos)
          else
            match J.optional "allocation" prog_args.(pos) with
            | Some (J.Integer aid64) ->
              let aid = Int64.to_int aid64 in
              if not (Hashtbl.mem alloc_ids aid) then
                fail_if_none (Printf.sprintf "internal buffer alloc_id %d references unknown allocation %d" aid_idx aid)
              else if Hashtbl.mem pub_alloc_ids aid then
                fail_if_none (Printf.sprintf "internal buffer alloc_id %d aliases public allocation %d" aid_idx aid)
              else
                (match Hashtbl.find_opt int_slot_by_alloc aid with
                 | Some other when other <> aid_idx ->
                   fail_if_none (Printf.sprintf "internal buffer alloc_id %d aliases internal alloc_id %d (allocation %d)" aid_idx other aid)
                 | _ -> Hashtbl.replace int_slot_by_alloc aid aid_idx)
            | _ ->
              fail_if_none (Printf.sprintf "internal buffer alloc_id %d at position %d missing allocation" aid_idx pos)
        end
      ) (J.array (J.get "buffers" prog_json));
      (* 3. Validate every public separation pair [p1, p2] (including cross-stage pairs) *)
      List.iter (fun sep ->
        match J.array sep with
        | [a; b] ->
          let p1 = J.int a and p2 = J.int b in
          if p1 < 0 || p1 >= Array.length prog_args || p2 < 0 || p2 >= Array.length prog_args then
            fail_if_none "separation pair index out of range"
          else
            (match J.optional "allocation" prog_args.(p1), J.optional "allocation" prog_args.(p2) with
             | Some (J.Integer aid1), Some (J.Integer aid2) ->
               if aid1 = aid2 then
                 fail_if_none (Printf.sprintf "public separation violated between args %d and %d (shared allocation %Ld)" p1 p2 aid1)
             | _ ->
               fail_if_none "separation pair references non-buffer argument")
        | _ -> fail_if_none "malformed separation pair"
      ) (J.array (J.get "separations" prog_json));
      (* 4. Validate overflow-free PScaledArg scaling across all stages *)
      let stage_list =
        match J.optional "stages" prog_json with
        | Some (J.Array xs) -> xs
        | _ -> []
      in
      List.iter (fun st ->
        List.iter (fun arg ->
          if J.field_s "kind" arg = "index" && J.field_s "index_kind" arg = "scaled" then begin
            let p = J.field_int "param" arg in
            let stride = J.field_i64 "stride" arg in
            if p < 0 || p >= Array.length prog_args then
              fail_if_none ("scaled arg index out of range: " ^ string_of_int p)
            else
              match J.optional "integer" prog_args.(p) with
              | Some (J.Integer v) ->
                if safe_mul_nonneg_i64 v stride = None then
                  fail_if_none (Printf.sprintf "scaled arg %d value %Ld * stride %Ld overflows 64-bit bounds" p v stride)
              | _ ->
                fail_if_none ("scaled arg " ^ string_of_int p ^ " missing integer value")
          end
        ) (J.array (J.get "args" st))
      ) stage_list;
      match !err with
      | None -> Ok ()
      | Some msg -> Error msg

(* Extract per-stage caller/witness slice from a program caller JSON.
   Fails closed if any internal buffer allocation is missing from caller.arguments. *)
let stage_caller_of_program_caller (prog_json : J.t) (stage_json : J.t) (caller_json : J.t) : J.t =
  let prog_args = Array.of_list (J.array (J.get "arguments" caller_json)) in
  let allocs = J.get "allocations" caller_json in
  let buffers = Array.of_list (J.array (J.get "buffers" prog_json)) in
  let public_arity = J.field_int "public_arity" prog_json in
  let rec resolve_buf_view b_idx =
    let b = buffers.(b_idx) in
    match J.field_s "kind" b with
    | "public" ->
      let p = J.field_int "param" b in
      let ext = J.field_i64 "extent" b in
      let base_arg = prog_args.(p) in
      let aid = J.field_int "allocation" base_arg in
      let off = match J.optional "offset" base_arg with Some x -> J.integer x | None -> 0L in
      (aid, off, ext)
    | "internal" ->
      let aid_idx = J.field_int "alloc_id" b in
      let ext = J.field_i64 "extent" b in
      let pos = public_arity + aid_idx in
      if aid_idx < 0 || pos >= Array.length prog_args then
        fail_diag ~code:"caller_rejected"
          ~detail:(Printf.sprintf "Internal buffer alloc_id %d missing from caller arguments (expected at position %d, got %d args)" aid_idx pos (Array.length prog_args))
          "missing-internal-allocation"
      else
        let a = prog_args.(pos) in
        let aid = match J.optional "allocation" a with
          | Some (J.Integer v) -> Int64.to_int v
          | _ ->
            fail_diag ~code:"caller_rejected"
              ~detail:(Printf.sprintf "Internal buffer argument at position %d missing allocation identity" pos)
              "missing-internal-allocation"
        in
        let off = match J.optional "offset" a with Some x -> J.integer x | None -> 0L in
        (aid, off, ext)
    | "subview" ->
      let base = J.field_int "base" b in
      let off = J.field_i64 "offset" b in
      let len = J.field_i64 "len" b in
      let (aid, base_off, _) = resolve_buf_view base in
      (aid, Int64.add base_off off, len)
    | k -> failwith ("unknown buffer kind: " ^ k)
  in
  let stage_args = List.map (fun arg ->
    match J.field_s "kind" arg with
    | "buffer" ->
      let (aid, off, ext) = resolve_buf_view (J.field_int "buf" arg) in
      J.Object [
        ("allocation", J.of_int aid);
        ("offset", J.Integer off);
        ("extent", J.Integer ext);
        ("stride", J.of_int 1);
      ]
    | "index" ->
      (match J.field_s "index_kind" arg with
       | "const" -> J.Object [("integer", J.Integer (J.field_i64 "value" arg))]
       | "arg" ->
         let p = J.field_int "param" arg in
         prog_args.(p)
       | "scaled" ->
         let p = J.field_int "param" arg in
         let stride = J.field_i64 "stride" arg in
         let v = J.field_i64 "integer" prog_args.(p) in
         (match safe_mul_nonneg_i64 v stride with
          | Some prod -> J.Object [("integer", J.Integer prod)]
          | None ->
            fail_diag ~code:"caller_rejected"
              ~detail:(Printf.sprintf "Scaled argument %d value %Ld * stride %Ld overflows 64-bit bounds" p v stride)
              "scaled-index-overflow")
       | k -> failwith ("unknown index_kind: " ^ k))
    | "float" ->
      let p = J.field_int "param" arg in
      prog_args.(p)
    | k -> failwith ("unknown arg kind: " ^ k)
  ) (J.array (J.get "args" stage_json)) in
  J.Object [("arguments", J.Array stage_args); ("allocations", allocs)]

let optional_program_witness (prog_json : J.t) (req : J.t) : J.t option =
  match J.optional "witness" req with
  | Some (J.Object _ as w) ->
    (match validate_program_caller_precheck prog_json w with
     | Ok () -> Some w
     | Error msg ->
       fail_diag ~code:"witness_rejected" ~detail:("Program witness rejected: " ^ msg) msg)
  | Some J.Null | None -> None
  | Some _ ->
    fail_diag ~code:"witness_rejected" ~detail:"Program witness must be a JSON object" "malformed-witness"

let stage_witness_opt (prog_json : J.t) (st_json : J.t) (prog_witness_opt : J.t option) : J.t option =
  match prog_witness_opt with
  | None -> None
  | Some w -> Some (stage_caller_of_program_caller prog_json st_json w)

let admit_program (cache : admitted_stage Cache.t) (req : J.t) : J.t =
  let prog_json = J.get "program" req in
  let profile = match J.optional "profile" req with Some (J.String p) -> p | _ -> "h100@v0" in
  let device = match J.optional "device" req with Some (J.String d) -> d | _ -> "pipeline-model" in
  let allowed_policies =
    match J.optional "allowed_policies" req with
    | Some (J.Array xs) -> List.map J.string xs
    | _ -> ["exact"]
  in
  let symbols = J.get "symbols" prog_json in
  let coq_prog = pipeline_program_of_json prog_json in
  if not (K.pipeline_program_wfb coq_prog) then
    diagnose_program_wf_failure coq_prog prog_json;
  let prog_witness_opt = optional_program_witness prog_json req in
  let fast_idx = build_fast_prog_index coq_prog in
  let stage_jsons = J.array (J.get "stages" prog_json) in
  let stage_ids = Array.of_list (List.map (fun s -> J.field_s "id" s) stage_jsons) in
  let coq_stages = coq_prog.K.pp_stages in
  let stage_infos = List.mapi (fun idx (st_json, st_coq) ->
    let sid = J.field_s "id" st_json in
    let sym = J.field_s "symbol" st_json in
    let policy = match J.optional "policy" st_json with Some (J.String p) -> p | _ -> "exact" in
    if not (List.mem policy allowed_policies) then
      fail_diag ~stage:(Some sid) ~code:"policy_not_allowed"
        ~detail:("Stage '" ^ sid ^ "' requests policy '" ^ policy ^ "' not in allowed_policies")
        ~extra:[("required_policy", J.String policy); ("allowed_policies", J.of_string_list allowed_policies)]
        "numerical policy not allowed";
    let schedule = match J.optional "schedule" st_json with Some (J.Array s) -> s | _ -> [] in
    let norm_src = J.get sym symbols in
    let labels_hint =
      match J.optional "labels" st_json with
      | Some (J.Object _ as lobj) -> Some (Labels.of_json lobj (Some (J.get "body" norm_src)))
      | _ -> None
    in
    let derived_schema =
      match fast_derive_stage_contract coq_prog fast_idx st_coq with
      | Some s -> s
      | None -> fail_diag ~stage:(Some sid) ~code:"contract_derivation_failed" ~detail:"Failed to derive stage contract" "contract derivation failed"
    in
    let values_clauses = derive_stage_values_clauses prog_json st_json in
    let derived_contract_json = contract_to_json derived_schema values_clauses in
    let producers_json = fast_stage_producers_json fast_idx stage_ids idx st_coq in
    let is_dead = fast_stage_is_dead fast_idx idx in
    let witness_opt = stage_witness_opt prog_json st_json prog_witness_opt in
    let admitted = admit_stage cache
      ~symbol:sym ~normalized_source:norm_src ~contract_json:derived_contract_json
      ~witness_opt ~profile ~policy ~device ~schedule ~labels_hint ~stage_id:(Some sid) () in
    let is_lowered = schedule <> [] in
    J.Object [
      ("id", J.String sid);
      ("symbol", J.String sym);
      ("state", J.String (if is_lowered then "lowered" else "serial"));
      ("policy", J.String policy);
      ("dead", J.Bool is_dead);
      ("stage_identity", J.String admitted.stage_identity);
      ("launch", launch_json_of_desc admitted.description is_lowered);
      ("derived_contract", derived_contract_json);
      ("producers", producers_json);
      ("labels", Labels.to_json admitted.labels);
      ("description", admitted.description);
    ]
  ) (List.combine stage_jsons coq_stages) in
  let problem_identity =
    Coq_conv.content_hash (J.canonical_string prog_json ^ ":" ^ profile ^ ":" ^ Public_source.build_identity ())
  in
  let hits, misses, evictions, sz, cap = Cache.stats cache in
  J.Object [
    ("ok", J.Bool true);
    ("problem_identity", J.String problem_identity);
    ("build_identity", J.String (Public_source.build_identity ()));
    ("stages", J.Array stage_infos);
    ("cache", J.Object [
      ("hits", J.of_int hits);
      ("misses", J.of_int misses);
      ("evictions", J.of_int evictions);
      ("size", J.of_int sz);
      ("capacity", J.of_int cap);
    ]);
  ]
