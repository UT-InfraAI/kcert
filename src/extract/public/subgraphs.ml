(* Certified K -> M and 1 -> 1 native subgraph lowering dispatcher (`check-subgraph-lower`)
   and deployment caller re-verification (`verify_native_subgraph_caller`).

   Layer-8 OCaml dispatch calling Layer-6 [Kcert.Core.SubgraphRegistry] for
   `cta.stable_row`, `cta.norm`, and `contraction.strided_leaf`, and calling
   Layer-7 [Kcert.Numerics.registry.OnlineSoftmaxKernel.online_softmax_kernel] for `attention.online_softmax` (row mode). *)
module K = Kcert_core
module J = Coq_conv.Json

(* ---- Helper: TMA tensor map serialization matching kcert.tensor-maps/v1 ---- *)
let conv_tensor_maps_json ?(im2col_strides : int list option) (first : int) maps : J.t option =
  match maps with
  | [] -> None
  | _ ->
    let ints l = J.Array (List.map J.of_int l) in
    let swizzle m =
      match m.K.wcm_swizzle with
      | K.WgSwizzleNone -> "none"
      | K.WgSwizzle32 -> "32B"
      | K.WgSwizzle64 -> "64B"
      | K.WgSwizzle128 -> "128B"
    in
    let items = List.mapi (fun j m ->
      let rank = List.length m.K.wcm_dims in
      let estrides =
        match m.K.wcm_im2col, im2col_strides with
        | true, Some es when List.length es = rank -> ints es
        | _ -> J.Array (List.map (fun _ -> J.of_int 1) m.K.wcm_dims)
      in
      J.Object (
        [
          ("operand", J.String (Coq_conv.native_string m.K.wcm_operand));
          ("argument", J.of_int (first + j));
          ("view", J.of_int m.K.wcm_view);
          ("element", J.String "f32");
          ("rank", J.of_int rank);
          ("layout", J.String "general");
          ("extents", J.Array (List.map (fun v -> J.Object [("constant", J.of_int v)]) m.K.wcm_dims));
          ("strides_bytes", J.Array (List.map (fun v -> J.of_int (4 * v)) m.K.wcm_strides));
          ("box", ints m.K.wcm_box);
          ("element_strides", estrides);
          ("interleave", J.String "none");
          ("swizzle", J.String (swizzle m));
          ("l2_promotion", J.String "128B");
          ("oob_fill", J.String "zero");
          ("shared_offset_bytes", J.of_int (4 * m.K.wcm_stage_word));
        ]
        @ (if m.K.wcm_im2col then [
             ("mode", J.String "im2col");
             ("lower_corner", J.Array (List.map (fun v -> J.Integer (Coq_conv.int64_of_z v)) m.K.wcm_lower));
             ("upper_corner", J.Array (List.map (fun v -> J.Integer (Coq_conv.int64_of_z v)) m.K.wcm_upper));
           ] else []))
    ) maps in
    Some (J.Object [
      ("schema", J.String "kcert.tensor-maps/v1");
      ("encoding", J.String "cuTensorMapEncodeTiled: general tiled maps of the direct wgmma convolution, FP32, constant extents (innermost first) and strides_bytes (of the dimensions after the first), element strides 1, no interleave, the described swizzle, L2 promotion 128B, out-of-bounds elements +0 (fill none)");
      ("maps", J.Array items);
    ])

let wg_tensor_maps_json ?(element = "f32") ?stream_x (first : int) (maps : K.wg_tma_map list) : J.t =
  let extent = function
    | K.WgTmaArgument p -> J.Object [("argument", J.of_int p)]
    | K.WgTmaConstant n -> J.Object [("constant", J.of_int n)]
  in
  let planes m = m.K.wgm_plane_stride in
  let batches m = m.K.wgm_batches in
  let swizzle m =
    match m.K.wgm_swizzle with
    | K.WgSwizzleNone -> "none"
    | K.WgSwizzle32 -> "32B"
    | K.WgSwizzle64 -> "64B"
    | K.WgSwizzle128 -> "128B"
  in
  let general m = m.K.wgm_box_depth <> 0 in
  let map_element m =
    let operand = Coq_conv.native_string m.K.wgm_operand in
    if operand = "O" || (element = "tf32-rne" && operand = "X") then "f32" else element
  in
  let plain = List.for_all (fun m -> planes m = 0 && swizzle m = "none" && not (general m)) maps in
  let raw_batched m = planes m = 0 && batches m <> 0 && not (general m) in
  let encoding =
    if Option.is_some stream_x then
      "cuTensorMapEncodeTiled: TFLOAT32 operands with SW128 and OOB +0. X has an additional image dimension."
    else if element = "tf32-rne" then
      "cuTensorMapEncodeTiled: non-FTZ TFLOAT32 operands with SW128, unswizzled FP32 output when present, packed rank 3, element strides 1, no interleave, L2 promotion 128B, OOB +0"
    else if List.exists general maps then
      "cuTensorMapEncodeTiled: FP32, element strides 1, no interleave; rank-3 packed tiles for cluster multicast or bulk stores"
    else if List.exists raw_batched maps then
      "cuTensorMapEncodeTiled: rank 2, or rank 3 without planes ([inner, outer, batches], layout batched, box extent 1 in the batches), FP32, element strides 1, no interleave, the described swizzle, L2 promotion 128B, out-of-bounds elements +0 (fill none); extents in elements (an argument names a caller integer), strides in bytes; L2 promotion 256B for the 128-byte-swizzled [32, 160] B map"
    else if plain then
      "cuTensorMapEncodeTiled: rank 2, FP32, element strides 1, no interleave, no swizzle, L2 promotion 128B, out-of-bounds elements +0 (fill none); extents in elements (an argument names a caller integer), outer stride in bytes; L2 promotion 256B for the 128-byte-swizzled [32, 160] B map"
    else if List.for_all (fun m -> batches m = 0) maps then
      "cuTensorMapEncodeTiled: rank 2, or rank 3 with a plane dimension of extent 2 (plane_stride_bytes), FP32, element strides 1, no interleave, the described swizzle, L2 promotion 128B, out-of-bounds elements +0 (fill none); extents in elements (an argument names a caller integer), strides in bytes; L2 promotion 256B for the 128-byte-swizzled [32, 160] B map"
    else
      "cuTensorMapEncodeTiled: rank 2, rank 3 with a plane dimension of extent 2 (plane_stride_bytes), or rank 4 with a batch dimension (batch_stride_bytes, box extent 1) before the planes, FP32, element strides 1, no interleave, the described swizzle, L2 promotion 128B, out-of-bounds elements +0 (fill none); extents in elements (an argument names a caller integer), strides in bytes; L2 promotion 256B for the 128-byte-swizzled [32, 160] B map"
  in
  let items = List.mapi (fun j m ->
    let operand = Coq_conv.native_string m.K.wgm_operand in
    let image_dims, image_strides, image_box =
      match stream_x with
      | Some (images, stride) when operand = "X" ->
        [J.Object [("constant", J.of_int images)]], [J.of_int (4 * stride)], [J.of_int 1]
      | _ -> [], [], []
    in
    let pl = planes m in
    let ba = batches m in
    let gen = general m in
    let rank3 = pl <> 0 in
    let rank4 = rank3 && ba <> 0 in
    let rawb = raw_batched m in
    if gen then
      J.Object [
        ("operand", J.String (Coq_conv.native_string m.K.wgm_operand));
        ("argument", J.of_int (first + j));
        ("view", J.of_int m.K.wgm_view);
        ("element", J.String (map_element m));
        ("rank", J.of_int (3 + List.length image_dims));
        ("layout", J.String "general");
        ("extents", J.Array ([extent m.K.wgm_inner; extent m.K.wgm_outer; J.Object [("constant", J.of_int ba)]] @ image_dims));
        ("strides_bytes", J.Array ([J.of_int (4 * m.K.wgm_stride); J.of_int (4 * m.K.wgm_batch_stride)] @ image_strides));
        ("box", J.Array ([J.of_int m.K.wgm_box_inner; J.of_int m.K.wgm_box_outer; J.of_int m.K.wgm_box_depth] @ image_box));
        ("element_strides", J.Array ([J.of_int 1; J.of_int 1; J.of_int 1] @ image_box));
        ("interleave", J.String "none");
        ("swizzle", J.String (swizzle m));
        ("l2_promotion", J.String "128B");
        ("oob_fill", J.String "zero");
        ("shared_offset_bytes", J.of_int (4 * m.K.wgm_stage_word));
      ]
    else
      let l2_promo =
        if pl = 0 && ba = 0 && swizzle m = "128B" && Coq_conv.native_string m.K.wgm_operand = "B"
           && m.K.wgm_box_inner = 32 && m.K.wgm_box_outer = 160
        then "256B"
        else "128B"
      in
      J.Object (
        [
          ("operand", J.String (Coq_conv.native_string m.K.wgm_operand));
          ("argument", J.of_int (first + j));
          ("view", J.of_int m.K.wgm_view);
          ("element", J.String element);
          ("rank", J.of_int (if rank4 then 4 else if rank3 || rawb then 3 else 2));
        ]
        @ (if rawb then [("layout", J.String "batched")] else [])
        @ [
          ("extents", J.Array (
            [extent m.K.wgm_inner; extent m.K.wgm_outer]
            @ (if rank4 || rawb then [J.Object [("constant", J.of_int ba)]] else [])
            @ (if rank3 then [J.Object [("constant", J.of_int 2)]] else [])));
          ("outer_stride_bytes", J.of_int (4 * m.K.wgm_stride));
        ]
        @ (if rank4 || rawb then [("batch_stride_bytes", J.of_int (4 * m.K.wgm_batch_stride))] else [])
        @ (if rank3 then [("plane_stride_bytes", J.of_int (4 * pl))] else [])
        @ [
          ("box", J.Array (
            [J.of_int m.K.wgm_box_inner; J.of_int m.K.wgm_box_outer]
            @ (if rank4 || rawb then [J.of_int 1] else [])
            @ (if rank3 then [J.of_int 2] else [])));
          ("element_strides", J.Array (
            [J.of_int 1; J.of_int 1]
            @ (if rank4 || rawb then [J.of_int 1] else [])
            @ (if rank3 then [J.of_int 1] else [])));
          ("interleave", J.String "none");
          ("swizzle", J.String (swizzle m));
          ("l2_promotion", J.String l2_promo);
          ("oob_fill", J.String "zero");
          ("shared_offset_bytes", J.of_int (4 * m.K.wgm_stage_word));
        ])
  ) maps in
  J.Object [
    ("schema", J.String "kcert.tensor-maps/v1");
    ("encoding", J.String encoding);
    ("maps", J.Array items);
  ]

(* ---- Helper: Build flat Coq pipeline caller (values, entries) matching binding_table ---- *)
let build_pipeline_caller_values_entries (prog_json : J.t) (bt : Rewrites.binding_table) (caller_json : J.t)
    : K.runtime_binding list * K.allocation_entry list =
  let prog_args = Array.of_list (J.array (J.get "arguments" caller_json)) in
  let allocs_json = J.array (J.get "allocations" caller_json) in
  let buffers = Array.of_list (J.array (J.get "buffers" prog_json)) in
  let public_arity = J.field_int "public_arity" prog_json in
  let rec resolve_buf b_idx =
    let b = buffers.(b_idx) in
    match J.field_s "kind" b with
    | "public" ->
      let p = J.field_int "param" b in
      let elem = J.field_s "elem" b in
      let ext = J.field_i64 "extent" b in
      let base_arg = prog_args.(p) in
      let aid = J.field_int "allocation" base_arg in
      let off = match J.optional "offset" base_arg with Some x -> J.integer x | None -> 0L in
      (aid, elem, off, ext)
    | "internal" ->
      let aid_idx = J.field_int "alloc_id" b in
      let elem = J.field_s "elem" b in
      let ext = J.field_i64 "extent" b in
      let pos = public_arity + aid_idx in
      if pos < Array.length prog_args then
        let a = prog_args.(pos) in
        let aid = J.field_int "allocation" a in
        let off = match J.optional "offset" a with Some x -> J.integer x | None -> 0L in
        (aid, elem, off, ext)
      else
        (public_arity + aid_idx, elem, 0L, ext)
    | "subview" ->
      let base = J.field_int "base" b in
      let off = J.field_i64 "offset" b in
      let len = J.field_i64 "len" b in
      let (aid, elem, base_off, _) = resolve_buf base in
      (aid, elem, Int64.add base_off off, len)
    | k -> failwith ("unknown buffer kind: " ^ k)
  in
  let buf_values = Array.to_list (Array.init (Array.length buffers) (fun b_idx ->
    let (aid, elem, off, ext) = resolve_buf b_idx in
    let view = {
      K.view_allocation = Coq_conv.nat aid;
      view_element = Program.storage_of_elem elem;
      view_space = K.GlobalSpace;
      view_offset = Coq_conv.z_of_int64 off;
      view_extents = [Coq_conv.z_of_int64 ext];
      view_strides = [Coq_conv.zi 1];
    } in
    match elem with
    | "f32" -> K.FloatingMemrefBinding (K.Binary32, view)
    | "f16" -> K.FloatingMemrefBinding (K.Binary16, view)
    | "bf16" -> K.FloatingMemrefBinding (K.BFloat16, view)
    | "f8E4M3FN" -> K.FloatingMemrefBinding (K.Float8E4M3FN, view)
    | "f8E5M2" -> K.FloatingMemrefBinding (K.Float8E5M2, view)
    | _ -> K.MemrefBinding view
  )) in
  let pub_scalar_values = List.init public_arity (fun p ->
    let v =
      if p < Array.length prog_args then
        match J.optional "integer" prog_args.(p) with
        | Some (J.Integer n) -> n
        | _ -> 0L
      else 0L
    in
    K.ScalarBinding (K.Bits (K.Index, Coq_conv.z_of_int64 v))
  ) in
  let scaled_values = List.map (fun (_slot, p, stride) ->
    let v =
      if p < Array.length prog_args then
        match J.optional "integer" prog_args.(p) with
        | Some (J.Integer n) -> n
        | _ -> 0L
      else 0L
    in
    K.ScalarBinding (K.Bits (K.Index, Coq_conv.z_of_int64 (Int64.mul v stride)))
  ) (bt.Rewrites.bt_scaled_list ()) in
  let compact = List.map (fun entry ->
    let size = J.field_int "size" entry in
    let src = match J.optional "bytes" entry, J.optional "buffer" entry with
      | Some b, None -> Program.dense_source_of_json size (J.array b)
      | None, Some buf -> Program.buffer_source_of_json size buf
      | _ -> K.TotalBytes (Coq_conv.zi size, fun _ -> K.Z0)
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
  ) allocs_json in
  (buf_values @ pub_scalar_values @ scaled_values, K.compact_entries compact)

(* Synthesize a minimal program-level witness if caller omitted one (with 256B aligned bases
   and upper-bound scalar values so tile-divisibility checks pass). *)
let synthesize_program_witness (prog_json : J.t) : J.t =
  let buffers = J.array (J.get "buffers" prog_json) in
  let pub_arity = J.field_int "public_arity" prog_json in
  let scalar_upper = Hashtbl.create 8 in
  List.iter (fun sc ->
    Hashtbl.replace scalar_upper (J.field_int "argument" sc) (J.field_i64 "upper" sc)
  ) (J.array (J.get "scalars" prog_json));
  let pub_buf_by_param = Hashtbl.create 16 in
  let internals = ref [] in
  List.iter (fun b ->
    match J.field_s "kind" b with
    | "public" -> Hashtbl.replace pub_buf_by_param (J.field_int "param" b) b
    | "internal" -> internals := b :: !internals
    | _ -> ()
  ) buffers;
  let next_id = ref 0 in
  let step = Int64.shift_left 1L 36 in
  let next_base = ref step in
  let allocs = ref [] in
  let add_alloc elem ext =
    let id = !next_id in
    incr next_id;
    let bytes = Int64.mul ext (Program.elem_bytes elem) in
    let size = max 32L bytes in
    let base = !next_base in
    next_base := Int64.add !next_base step;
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
  in
  let pub_args = List.init pub_arity (fun p ->
    match Hashtbl.find_opt pub_buf_by_param p with
    | Some b -> add_alloc (J.field_s "elem" b) (J.field_i64 "extent" b)
    | None ->
      let v = Option.value ~default:0L (Hashtbl.find_opt scalar_upper p) in
      J.Object [("integer", J.Integer v)]
  ) in
  let sorted_int = List.sort (fun a b -> compare (J.field_int "alloc_id" a) (J.field_int "alloc_id" b)) !internals in
  let max_aid = List.fold_left (fun acc b -> max acc (J.field_int "alloc_id" b)) (-1) sorted_int in
  let int_by_aid = Hashtbl.create 16 in
  List.iter (fun b -> Hashtbl.replace int_by_aid (J.field_int "alloc_id" b) b) sorted_int;
  let int_args =
    if max_aid < 0 then []
    else List.init (max_aid + 1) (fun aid ->
      match Hashtbl.find_opt int_by_aid aid with
      | Some b -> add_alloc (J.field_s "elem" b) (J.field_i64 "extent" b)
      | None -> J.Object [("integer", J.of_int 0)]
    )
  in
  J.Object [("arguments", J.Array (pub_args @ int_args)); ("allocations", J.Array (List.rev !allocs))]

(* Reverse-map a Coq source_pipeline_argument back to @pipeline stage_arg JSON and binding JSON. *)
let stage_arg_of_coq_binding (bt : Rewrites.binding_table) (arg : K.source_pipeline_argument) : J.t =
  match arg with
  | K.PipelineIndex z ->
    J.Object [("kind", J.String "index"); ("index_kind", J.String "const"); ("value", J.Integer (Coq_conv.int64_of_z z))]
  | K.PipelineArgument slot ->
    if slot < bt.Rewrites.bt_num_bufs then
      J.Object [("kind", J.String "buffer"); ("buf", J.of_int slot)]
    else if slot < bt.Rewrites.bt_num_bufs + bt.Rewrites.bt_public_arity then
      J.Object [("kind", J.String "index"); ("index_kind", J.String "arg"); ("param", J.of_int (slot - bt.Rewrites.bt_num_bufs))]
    else
      let scaled = bt.Rewrites.bt_scaled_list () in
      (match List.find_opt (fun (s, _, _) -> s = slot) scaled with
       | Some (_, p, stride) ->
         J.Object [("kind", J.String "index"); ("index_kind", J.String "scaled"); ("param", J.of_int p); ("stride", J.Integer stride)]
       | None ->
         J.Object [("kind", J.String "index"); ("index_kind", J.String "const"); ("value", J.of_int 0)])

let binding_json_of_coq (arg : K.source_pipeline_argument) : J.t =
  match arg with
  | K.PipelineArgument p -> J.Object [("argument", J.of_int p)]
  | K.PipelineIndex z -> J.Object [("index", J.Integer (Coq_conv.int64_of_z z))]

(* Small bounded cache of live Coq caller-check closures for deployment caller re-verification. *)
let caller_check_cache : (string, (K.runtime_binding list -> K.allocation_entry list -> bool) * Rewrites.binding_table) Hashtbl.t =
  Hashtbl.create 64

let register_caller_checker (key : string) (bt : Rewrites.binding_table)
    (fn : K.runtime_binding list -> K.allocation_entry list -> bool) =
  if Hashtbl.length caller_check_cache > 256 then Hashtbl.clear caller_check_cache;
  Hashtbl.replace caller_check_cache key (fn, bt)

(* The launches whose text an extracted Coq selection labelled proved in this process (#1706 Wave 1/3/4, review 055):
   contraction.tf32_mma_bmm (Tf32MmaBmmEmission.bmm_labelled_native), cta.norm/instance_norm, attention.fused_online_sdpa,
   and Hopper S3 direct-RNE / compact-volume routes (WgmmaDirectRneCompositeEmission.*_labelled_native,
   WgmmaConvCompositeEmission.cvb_emit_phase_labelled). Keyed by the text, so the label of an emit-stage answer never comes
   from the request; a text not found here (another process, a cleared table) keeps the legacy label. The text itself is
   compared (the key is an MD5); the table holds at most 256 texts. *)
let proved_launches : (string, string * string * string) Hashtbl.t = Hashtbl.create 1024
let proved_launches_order : string Queue.t = Queue.create ()
let proved_launches_cap = 16384

let register_proved_launch ?(label = "async-sync-proved") (emission : string) (theorem : string) =
  let key = Coq_conv.content_hash emission in
  if not (Hashtbl.mem proved_launches key) then begin
    while Hashtbl.length proved_launches >= proved_launches_cap && not (Queue.is_empty proved_launches_order) do
      let old = Queue.pop proved_launches_order in
      Hashtbl.remove proved_launches old
    done;
    Queue.push key proved_launches_order
  end;
  Hashtbl.replace proved_launches key (emission, label, theorem)

let refuse_legacy ?stages detail =
  Program.fail_diag ~stages ~code:"template_refused"
    ~detail:("Verified emission required; legacy printers removed (" ^ detail ^ ")")
    "verified emission required"

let register_wrd_proved (label : K.wrd_label) (emission : string) (theorem : string) =
  match label with
  | K.WrdAsyncSyncProved -> register_proved_launch emission theorem
  | K.WrdLegacy -> refuse_legacy "wrd"

let launch_assurance (emission : J.t) : J.t =
  match emission with
  | J.String text ->
    (match Hashtbl.find_opt proved_launches (Coq_conv.content_hash text) with
     | Some (proved, label, theorem) when String.equal proved text ->
       J.Object [("label", J.String label); ("theorem", J.String theorem)]
     | _ -> Program.unverified_assurance)
  | _ -> Program.unverified_assurance

(* Check liveness of discarded buffers against BOTH retained serial stages (via Coq
   program_subgraph_liveness_check) AND retained native_launch stages (via buffers_disjointb). *)
let check_discarded_liveness (target : K.baseline_target) (coq_prog : K.pipeline_program)
    (discarded : int list) (retained_serial_comps : K.source_pipeline_component list Lazy.t)
    (retained_native_coq : K.pipeline_stage_call list) (stages_ids : string list) =
  if discarded <> [] then begin
    if not (K.program_subgraph_liveness_check target coq_prog discarded (Lazy.force retained_serial_comps)) then
      Program.fail_diag ~stages:(Some stages_ids) ~code:"live_intermediate"
        ~detail:"Coq program_subgraph_liveness_check refused dropping non-internal or downstream-read scratch buffer"
        ~extra:[("discarded", J.of_int_list discarded)]
        "discarded subgraph intermediate is public or live";
    let native_conflict = List.exists (fun st_c ->
      let rds = Rewrites.stage_arg_bufs st_c st_c.K.psc_reads in
      List.exists (fun d -> List.exists (fun r -> not (K.buffers_disjointb coq_prog d r)) rds) discarded
    ) retained_native_coq in
    if native_conflict then
      Program.fail_diag ~stages:(Some stages_ids) ~code:"live_intermediate"
        ~detail:"Discarded subgraph intermediate is still read by a retained native_launch stage"
        ~extra:[("discarded", J.of_int_list discarded)]
        "discarded subgraph intermediate read by retained native launch"
  end

(* Base alignment, in bytes, of every buffer a native subgraph kernel binds. The Coq caller checks require it
   (wgn_view_bytes, wcs_view_bytes_z, sdpa_gpt_byte_range); kcert.build copies it into the receipt contract, so
   kcert.launch enforces it. compact_volume checks only its TMA inputs, but stores its outputs as vectors too. *)
let native_buffer_alignment = 16

(* Helper to build one native_launch stage JSON record *)
let make_native_launch_stage
    ~(id : string) ~(entry : string) ~(policy : string) ~(relation : string)
    ~(family : string) ~(variant : string) ~(device_premises : string list)
    ~(grid : int) ?(grid_z = 1) ~(block : int) ~(smem : int)
    ~(bt : Rewrites.binding_table) ~(coq_args : K.source_pipeline_argument list)
    ~(written_bufs : int list) ~(abi : string list) ~(tensor_maps : J.t option)
    ?(tensor_map_passing : string option = None)
    ?(backend : string option = None)
    ?(artifact_ext : string option = None)
    ?(nki_source : string option = None)
    ?(mosaic_source : string option = None)
    ?(lifecycle_manifest : string option = None)
    ?(assurance_label : string option = None)
    ?(theorem : string option = None)
    ~(emission : string) ~(discarded : int list) ~(plan_key : string)
    ~(source_identities : string list) ~(params : J.t) () : J.t * K.pipeline_stage_call =
  let stage_args_json =
    if List.length coq_args = List.length abi then
      List.map2 (fun arg abi_ty ->
        match arg, abi_ty with
        | K.PipelineArgument slot, "f32" when slot >= bt.Rewrites.bt_num_bufs ->
          J.Object [("kind", J.String "float"); ("param", J.of_int (slot - bt.Rewrites.bt_num_bufs))]
        | _, _ -> stage_arg_of_coq_binding bt arg
      ) coq_args abi
    else
      List.map (stage_arg_of_coq_binding bt) coq_args
  in
  let reads = ref [] in
  let writes = ref [] in
  List.iteri (fun pos arg ->
    match arg with
    | K.PipelineArgument b when b < bt.Rewrites.bt_num_bufs ->
      if List.mem b written_bufs then writes := pos :: !writes
      else reads := pos :: !reads
    | _ -> ()
  ) coq_args;
  let reads = List.rev !reads in
  let writes = List.rev !writes in
  let stage_identity =
    Coq_conv.content_hash (
      J.canonical_string (J.Object [
        ("family", J.String family);
        ("variant", J.String variant);
        ("id", J.String id);
        ("entry", J.String entry);
        ("policy", J.String policy);
        ("sources", J.of_string_list source_identities);
        ("emission", J.String emission);
      ]))
  in
  let launch_json = J.Object [
    ("grid", J.Array [J.of_int grid; J.of_int 1; J.of_int grid_z]);
    ("block", J.Array [J.of_int block; J.of_int 1; J.of_int 1]);
    ("dynamic_smem", J.of_int smem);
  ] in
  let base_fields = [
    ("id", J.String id);
    ("symbol", J.String entry);
    ("state", J.String "lowered");
    ("kind", J.String "native_launch");
    ("policy", J.String policy);
    ("relation", J.String relation);
    ("device_premises", J.of_string_list device_premises);
    ("launch", launch_json);
    ("argument_abi", J.of_string_list abi);
    ("args", J.Array stage_args_json);
    ("reads", J.of_int_list reads);
    ("writes", J.of_int_list writes);
    ("bindings", J.Array (List.map binding_json_of_coq coq_args));
    ("emission", J.String emission);
    ("stage_identity", J.String stage_identity);
    ("subgraph_binding", J.Object [
      ("family", J.String family);
      ("variant", J.String variant);
      ("plan_key", J.String plan_key);
      ("params", params);
      ("discarded_buffers", J.of_int_list discarded);
      ("required_alignment", J.of_int native_buffer_alignment);
    ]);
  ] in
  let fields =
    base_fields
    @ (match tensor_maps with Some tm -> [("tensor_maps", tm)] | None -> [])
    @ (match tensor_map_passing with Some tmp -> [("tensor_map_passing", J.String tmp)] | None -> [])
    @ (match backend with Some b -> [("backend", J.String b)] | None -> [])
    @ (match artifact_ext with Some ext -> [("artifact_ext", J.String ext)] | None -> [])
    @ (match nki_source with Some src -> [("nki_source", J.String src)] | None -> [])
    @ (match mosaic_source with Some src -> [("mosaic_source", J.String src)] | None -> [])
    @ (match lifecycle_manifest with Some lm -> [("lifecycle_manifest", J.String lm)] | None -> [])
    @ (match assurance_label with Some lbl -> [("assurance_label", J.String lbl)] | None -> [])
    @ (match theorem with Some thm -> [("theorem", J.String thm)] | None -> [])
  in
  let coq_call = {
    K.psc_id = Coq_conv.coq_string id;
    psc_symbol = Coq_conv.coq_string entry;
    psc_args = List.map Program.pipeline_stage_arg_of_json stage_args_json;
    psc_reads = reads;
    psc_writes = writes;
  } in
  (J.Object fields, coq_call)

let stable_row_exp_profile = function
  | "fp32-exp-approx/v1" -> Some K.SoftwareFP32ExpApproxV1
  | "fp32-exp-software/v2" -> Some K.SoftwareFP32ExpV2
  | _ -> None

(* ---- Main entry: check-subgraph-lower ---- *)
let check_subgraph_lower (cache : Program.admitted_stage Cache.t) (req : J.t) : J.t =
  let prog_json = J.get "program" req in
  let profile = match J.optional "profile" req with Some (J.String p) -> p | _ -> "h100@v0" in
  let device = match J.optional "device" req with Some (J.String d) -> d | _ -> "pipeline-model" in
  let allowed_policies =
    match J.optional "allowed_policies" req with
    | Some (J.Array xs) -> List.map J.string xs
    | _ -> ["exact"]
  in
  let family = J.field_s "family" req in
  let variant = match J.optional "variant" req with Some (J.String v) -> v | _ -> "" in
  let params = match J.optional "params" req with Some (J.Object _ as o) -> o | _ -> J.Object [] in
  let req_policy = match J.optional "policy" req with Some (J.String p) -> Some p | _ -> None in
  let names_opt = match J.optional "names" req with Some (J.Array xs) -> Some (List.map J.string xs) | _ -> None in
  let slice_ids = List.map J.string (J.array (J.get "stages" req)) in
  if slice_ids = [] then
    Program.fail_diag ~code:"invalid_params" ~detail:"stages must be a non-empty list" "empty stage slice";
  let all_stages = J.array (J.get "stages" prog_json) in
  let indices = List.map (fun sid ->
    match Rewrites.find_stage_index all_stages sid with
    | Some i -> i
    | None -> Program.fail_diag ~stage:(Some sid) ~code:"unknown_stage" ~detail:("Unknown stage: " ^ sid) "unknown stage"
  ) slice_ids in
  let start_idx = List.hd indices in
  let k_len = List.length indices in
  let contiguous = List.mapi (fun offset idx -> idx = start_idx + offset) indices |> List.for_all Fun.id in
  if not contiguous then
    Program.fail_diag ~stages:(Some slice_ids) ~code:"non_adjacent"
      ~detail:"Stages passed to subgraph lowering must form a contiguous slice in pipeline order"
      ~hint:(Some "Reorder stages first so the target subgraph is contiguous")
      "subgraph stages are not contiguous";
  let slice_jsons = List.map (List.nth all_stages) indices in
  List.iter (fun st ->
    let sid = J.field_s "id" st in
    if Rewrites.is_native_launch st then
      Program.fail_diag ~stage:(Some sid) ~stages:(Some slice_ids) ~code:"already_lowered"
        ~detail:("Stage '" ^ sid ^ "' is already a native_launch") "subgraph stage already lowered"
  ) slice_jsons;

  let coq_prog = Program.pipeline_program_of_json prog_json in
  let prog_witness_opt = Program.optional_program_witness prog_json req in
  let slice_adms, retained_serial_lazy, retained_native_coq, admitted_opts_lazy, bt =
    Rewrites.admit_slice_with_lazy_retained cache prog_json coq_prog ~prog_witness_opt ~profile ~device ~start_idx ~k_len in
  let witness_json = match prog_witness_opt with
    | Some w -> w
    | None -> synthesize_program_witness prog_json
  in
  let values, entries = build_pipeline_caller_values_entries prog_json bt witness_json in

  let slice_comps = List.map (fun (_, c, _) -> c) slice_adms in
  let source_identities = List.map (fun (a, _, _) -> a.Program.stage_identity) slice_adms in
  let (first_adm, _, _) = List.hd slice_adms in
  let target = first_adm.Program.coq_target in
  let first_st_json = List.hd slice_jsons in
  let powers, normals = Rewrites.extract_value_premises_for_stage prog_json first_st_json in

  

  let check_policy req_p =
    let p = match req_policy with Some rp -> rp | None -> req_p in
    if not (List.mem p allowed_policies) then
      Program.fail_diag ~stages:(Some slice_ids) ~code:"policy_not_allowed"
        ~detail:("Subgraph lowering '" ^ family ^ "' requires policy '" ^ p ^ "' not in allowed_policies")
        ~hint:(Some ("Pass allowed_policies=(..., '" ^ p ^ "') when constructing Session"))
        ~extra:[("required_policy", J.String p); ("allowed_policies", J.of_string_list allowed_policies)]
        ("policy not allowed: " ^ p);
    p
  in

  let name_at i default_name =
    match names_opt with
    | Some ns when i < List.length ns -> List.nth ns i
    | _ -> default_name
  in

  let pint_opt k = match J.optional k params with Some v -> Some (J.int v) | None -> None in
  let pint k def = Option.value ~default:def (pint_opt k) in
  let pstr k def = match J.optional k params with Some (J.String s) -> s | _ -> def in
  let pbool k def = match J.optional k params with Some (J.Bool b) -> b | _ -> def in
  let pint_list k = match J.optional k params with Some (J.Array xs) -> List.map J.int xs | _ -> [] in

  let plan_key = Coq_conv.content_hash (J.canonical_string (J.Object [
    ("family", J.String family); ("variant", J.String variant);
    ("sources", J.of_string_list source_identities); ("params", params);
  ])) in
  let slice_key = J.canonical_string (J.Object [
    ("ids", J.of_string_list slice_ids);
    ("args", J.Array (List.map (fun s -> J.get "args" s) slice_jsons));
    ("public_arity", J.get "public_arity" prog_json);
    ("buffers", J.get "buffers" prog_json);
    ("stage_args", J.Array (List.map (fun s -> J.get "args" s) all_stages));
  ]) in

  let require_h100 () =
    if profile <> "h100@v0" then
      Program.fail_diag ~stages:(Some slice_ids) ~code:"template_refused"
        ~detail:("Subgraph family '" ^ family ^ "' requires h100@v0 profile (got " ^ profile ^ ")")
        ~extra:[("family", J.String family); ("reason", J.String "requires_h100")]
        "subgraph lowering requires h100@v0"
  in

  let replace_range = ref (start_idx, start_idx + k_len) in

  let lowered_pairs : (J.t * K.pipeline_stage_call) list =
    match family with
    | "contraction.tf32_mma_bmm" ->
      (* One batched product stage (#1688). Coq recognizes the source, picks the tile and prints the kernel. *)
      let pol = check_policy "a100-tf32-mma/v1" in
      let v = if variant <> "" then variant else pstr "variant" "guarded" in
      let schedule = match K.bmm_schedule_of (Coq_conv.coq_string (pstr "schedule" "auto")) with
        | Some s when k_len = 1 && pol = "a100-tf32-mma/v1" && List.mem v ["guarded"; "premised"]
                      && Option.fold ~none:true ~some:(fun g -> g >= 1 && g <= 65535) (pint_opt "grid") -> s
        | _ -> Program.fail_diag ~stages:(Some slice_ids) ~code:"invalid_params"
                 ~detail:"contraction.tf32_mma_bmm takes one stage, variant guarded or premised, schedule auto, default or small-64x64w2, grid 1..65535 and policy a100-tf32-mma/v1"
                 "invalid batched TF32 product request"
      in
      let bound_plan =
        match K.bmm_bind target (List.hd slice_comps) powers normals (v = "premised") schedule (pint_opt "grid") with
        | Some plan -> Some (plan, "Kcert.Core.Tf32MmaBmmEmission.bmm_bind_emit_bmm_proved")
        | None ->
          Option.map (fun plan -> (plan, "Kcert.Core.Tf32MmaBmmEmission.bmm_bind_pred_emit_bmm_proved"))
            (K.bmm_bind_pred target (List.hd slice_comps) powers normals (v = "premised") schedule (pint_opt "grid"))
      in
      (match bound_plan with
       | None ->
         Program.fail_diag ~stages:(Some slice_ids) ~code:"template_refused"
           ~detail:"Coq bmm_bind refused the stage: it needs an A100/H100 TF32 MMA target, C[b*SC+m*N+n] = sum_k A[b*SA+..]*B[(b/g)*SB+..] with a zero-based unit-step K loop, g >= 1, SC >= M*N, every index of the admitted batches inside A, B and C, a noalias C, K <= 16384 (premised: 65536) and, for the premised variant, |x| < 2^54 and no-subnormal clauses on A and B"
           ~extra:[("family", J.String family); ("reason", J.String "bmm_bind_refused")]
           "batched TF32 product refused"
       | Some (plan, proved_thm) ->
         let fp32_source = K.bmm_fp32_sourceb plan in
         if fp32_source && not (List.mem "tf32-rna/v1" allowed_policies) then
           Program.fail_diag ~stages:(Some slice_ids) ~code:"policy_not_allowed"
             ~detail:"Lowering an FP32 batched product rounds its operands to TF32 and requires policy 'tf32-rna/v1'"
             ~hint:(Some "Pass allowed_policies=(..., 'tf32-rna/v1', 'a100-tf32-mma/v1') when constructing Session")
             ~extra:[("required_policy", J.String "tf32-rna/v1"); ("allowed_policies", J.of_string_list allowed_policies)]
             "policy not allowed: tf32-rna/v1";
         if not (K.bmm_caller_check plan values entries) then
           Program.fail_diag ~stages:(Some slice_ids) ~code:"template_refused"
             ~detail:"Coq bmm_caller_check refused the witness (extents, 16-byte alignment, C apart from A and B, batch bound)"
             ~extra:[("family", J.String family); ("reason", J.String "bmm_caller_check_refused")]
             "bmm_caller_check refused";
         let plan_key = Coq_conv.content_hash (plan_key ^ slice_key) in
         register_caller_checker plan_key bt (fun vs es -> K.bmm_caller_check plan vs es);
         let args = K.bmm_launch_arguments plan in
         (* The text is bmm_native's (bmm_labelled_native_text); the label is proved where it is the module around the
            plan's gate-checked composite (bmm_bind_emit_bmm_proved / bmm_bind_pred_emit_bmm_proved). *)
         let label, text = K.bmm_labelled_native plan in
         let emission = Coq_conv.native_string text in
         (match label with
          | K.BmmAsyncSyncProved -> register_proved_launch emission proved_thm
          | K.BmmLegacy -> refuse_legacy ~stages:slice_ids "bmm");
         [make_native_launch_stage
            ~id:(name_at 0 (List.hd slice_ids)) ~entry:(Coq_conv.native_string K.bmm_entry)
            ~policy:pol ~relation:(if fp32_source then "tf32-rna/v1+a100-tf32-mma/v1" else "a100-tf32-mma/v1")
            ~family ~variant:v
            ~device_premises:("a100_mma_tf32_numerical_conformance" ::
                              (if fp32_source || v = "premised" then ["tf32-input-precondition"] else []))
            ~grid:(K.bmm_launch_grid plan) ~block:(K.bmm_threads plan.K.bmb_plan) ~smem:0
            ~bt ~coq_args:args ~written_bufs:[plan.K.bmb_c]
            ~abi:(List.mapi (fun i _ -> if i < 3 then "pointer" else "index64") args) ~tensor_maps:None
            ~emission
            ~discarded:[] ~plan_key ~source_identities ~params ()])

    | "cta.stable_row" ->
      require_h100 ();
      let v = if variant <> "" then variant else pstr "variant" "tail" in
      let vw = pint "vector_width" 1 in
      let exp_name = pstr "exp_profile" "fp32-exp-approx/v1" in
      let leaves = pint "leaf_columns" (32 * pint "warps" 8) in
      let tile = pint "row_tile" 1 in
      (match v with
       | "tail" ->
         let pol = check_policy "exact" in
         let exp = match stable_row_exp_profile exp_name with
           | Some e -> e
           | None -> Program.fail_diag ~stages:(Some slice_ids) ~code:"invalid_params" ~detail:("Unsupported exp_profile: " ^ exp_name) "unsupported exp_profile"
         in
         let cap = pint "capacity" 0 and width = pint "width" 0 and matrix = pint "matrix" 0 in
         let sg_req = K.SgReqStableRowTail (cap, width, matrix, leaves, tile, exp, vw) in
         (match K.sg_bind_stable_row target slice_comps powers normals sg_req with
          | Some (K.SgPlanStableRowTail (row_plan, _)) ->
            let discarded = K.srb_discarded row_plan in
            check_discarded_liveness target coq_prog discarded retained_serial_lazy retained_native_coq slice_ids;
            if not (K.srb_tail_caller_check target row_plan (Lazy.force retained_serial_lazy) values entries) then
              Program.fail_diag ~stages:(Some slice_ids) ~code:"template_refused"
                ~detail:"Coq srb_tail_caller_check refused witness alignment, activity, or liveness"
                ~extra:[("family", J.String family); ("reason", J.String "srb_tail_caller_check_refused")]
                "srb_tail_caller_check refused";
            let row_text = match K.srbc_labelled_row row_plan vw with
              | Some (lbl, t) ->
                let s = Coq_conv.native_string t in
                (match lbl with
                 | K.SrbcAsyncSyncProved -> register_proved_launch s "Kcert.Core.StableRowCompositeEmission.srbc_emit_proved"
                 | K.SrbcLegacy -> refuse_legacy ~stages:slice_ids "stable_row");
                s
              | None ->
                Program.fail_diag ~stages:(Some slice_ids) ~code:"template_refused"
                  ~detail:(Printf.sprintf "Coq stable_row emission refused (vector_width=%d requires width mod 4 = 0 and normalize finalization)" vw)
                  ~extra:[("family", J.String family); ("reason", J.String "srb_row_emission_refused")]
                  "stable_row emission refused"
            in
            register_caller_checker plan_key bt (fun vs es ->
              K.srb_tail_caller_check target row_plan (Lazy.force retained_serial_lazy) vs es);
            let args = K.srb_row_arguments row_plan in
            let abi = ["pointer"; "pointer"; "index64"] @ List.map (fun _ -> "pointer") (K.srb_readonly_layout row_plan) in
            let st_out = make_native_launch_stage
              ~id:(name_at 0 "stable_row") ~entry:(Coq_conv.native_string K.srb_row_entry)
              ~policy:pol ~relation:"fp32-stable-source-order-word/v1"
              ~family ~variant:"tail" ~device_premises:[]
              ~grid:(K.srb_capacity row_plan) ~block:leaves ~smem:0
              ~bt ~coq_args:args ~written_bufs:[row_plan.K.srb_output] ~abi ~tensor_maps:None
              ~emission:row_text ~discarded ~plan_key ~source_identities ~params ()
            in
            [st_out]
          | _ ->
            Program.fail_diag ~stages:(Some slice_ids) ~code:"template_refused"
              ~detail:"Coq srb_bind_row refused cta.stable_row tail pattern"
              ~extra:[("family", J.String family); ("reason", J.String "srb_bind_row_refused")]
              "cta.stable_row tail bind refused")

       | "pipeline" ->
         let pol = check_policy "tf32-rne/v1" in
         let exp = match stable_row_exp_profile exp_name with
           | Some e -> e
           | None -> Program.fail_diag ~stages:(Some slice_ids) ~code:"invalid_params" ~detail:("Unsupported exp_profile: " ^ exp_name) "unsupported exp_profile"
         in
         let grid = pint "grid" 132 in
         let sg_req = K.SgReqStableRowPipeline (grid, leaves, tile, exp, vw) in
         (match K.sg_bind_stable_row target slice_comps powers normals sg_req with
          | Some (K.SgPlanStableRowPipeline (plan, _)) ->
            let row_plan = K.srb_row plan in
            let discarded = K.srb_discarded row_plan in
            check_discarded_liveness target coq_prog discarded retained_serial_lazy retained_native_coq slice_ids;
            if not (K.srb_caller_check target plan (Lazy.force retained_serial_lazy) values entries) then
              Program.fail_diag ~stages:(Some slice_ids) ~code:"template_refused"
                ~detail:"Coq srb_caller_check refused witness"
                ~extra:[("family", J.String family); ("reason", J.String "srb_caller_check_refused")]
                "srb_caller_check refused";
            let row_text = match K.srbc_labelled_row row_plan vw with
              | Some (lbl, t) ->
                let s = Coq_conv.native_string t in
                (match lbl with
                 | K.SrbcAsyncSyncProved -> register_proved_launch s "Kcert.Core.StableRowCompositeEmission.srbc_emit_proved"
                 | K.SrbcLegacy -> refuse_legacy ~stages:slice_ids "stable_row");
                s
              | None -> Program.fail_diag ~stages:(Some slice_ids) ~code:"template_refused" ~detail:"Coq stable_row emission refused" "stable_row emission refused"
            in
            register_caller_checker plan_key bt (fun vs es ->
              K.srb_caller_check target plan (Lazy.force retained_serial_lazy) vs es);
            let gemm_args = K.srb_gemm_arguments plan in
            let maps = K.srb_gemm_maps plan in
            let gemm_abi = ["pointer"; "pointer"; "pointer"; "index64"; "index64"] @ List.map (fun _ -> "tensormap") maps in
            let tm = wg_tensor_maps_json ~element:"tf32-rne" (List.length gemm_args) maps in
            let gemm_text = match K.orp_wide_labelled_native plan.K.srb_gemm with
              | (lbl, Some t) ->
                let s = Coq_conv.native_string t in
                register_wrd_proved lbl s "Kcert.Core.WgmmaDirectRneCompositeEmission.orp_wide_labelled_native_proved";
                s
              | _ -> Program.fail_diag ~stages:(Some slice_ids) ~code:"template_refused" ~detail:"Coq orp_wide_labelled_native refused" "orp_wide_labelled_native refused"
            in
            let gemm_st = make_native_launch_stage
              ~id:(name_at 0 "stable_row_gemm") ~entry:(Coq_conv.native_string K.srb_gemm_entry)
              ~policy:pol ~relation:"tf32-rne-wgmma-wide-output-budget/v1"
              ~family ~variant:"pipeline" ~device_premises:["h100_mma_tf32_numerical_conformance"]
              ~grid ~block:(K.wd_rne_threads plan.K.srb_gemm) ~smem:0
              ~bt ~coq_args:gemm_args ~written_bufs:[row_plan.K.srb_matrix] ~abi:gemm_abi
              ~tensor_maps:(Some tm) ~tensor_map_passing:(Some "grid-constant")
              ~emission:gemm_text ~discarded:[] ~plan_key ~source_identities ~params ()
            in
            let row_args = K.srb_row_arguments row_plan in
            let row_abi = ["pointer"; "pointer"; "index64"] @ List.map (fun _ -> "pointer") (K.srb_readonly_layout row_plan) in
            let row_st = make_native_launch_stage
              ~id:(name_at 1 "stable_row") ~entry:(Coq_conv.native_string K.srb_row_entry)
              ~policy:"exact" ~relation:"fp32-stable-source-order-word/v1"
              ~family ~variant:"pipeline" ~device_premises:[]
              ~grid:(K.srb_capacity row_plan) ~block:leaves ~smem:0
              ~bt ~coq_args:row_args ~written_bufs:[row_plan.K.srb_output] ~abi:row_abi ~tensor_maps:None
              ~emission:row_text ~discarded ~plan_key ~source_identities ~params ()
            in
            [gemm_st; row_st]
          | _ ->
            Program.fail_diag ~stages:(Some slice_ids) ~code:"template_refused"
              ~detail:"Coq srb_bind refused cta.stable_row pipeline pattern"
              ~extra:[("family", J.String family); ("reason", J.String "srb_bind_refused")]
              "cta.stable_row pipeline bind refused")

       | "ordered_tree" ->
         let pol = check_policy "tf32-rne/v1" in
         let grid = pint "grid" 132 and order = pint_list "step_order" and phys = pint "physical_warps" 8 in
         let sg_req = K.SgReqOrderedRowTree (grid, leaves, order, phys) in
         (match K.sg_bind_stable_row target slice_comps powers normals sg_req with
          | Some (K.SgPlanOrderedRowTree plan) ->
            let base = plan.K.orp_base in
            let discarded = [base.K.gr_output; plan.K.orp_warp_scratch] in
            check_discarded_liveness target coq_prog discarded retained_serial_lazy retained_native_coq slice_ids;
            if not (K.orp_caller_check target plan (Lazy.force retained_serial_lazy) values entries) then
              Program.fail_diag ~stages:(Some slice_ids) ~code:"template_refused" ~detail:"Coq orp_caller_check refused" "orp_caller_check refused";
            let row_text = match K.orp_row_nwp_emit target plan with
              | Some t ->
                let s = Coq_conv.native_string t in
                register_proved_launch s "Kcert.Core.WgmmaOrderedRowNwpEmission.orp_row_nwp_emit_sound";
                s
              | None -> Program.fail_diag ~stages:(Some slice_ids) ~code:"template_refused" ~detail:"Coq orp_row_nwp_emit refused" "orp_row_nwp_emit refused"
            in
            register_caller_checker plan_key bt (fun vs es ->
              K.orp_caller_check target plan (Lazy.force retained_serial_lazy) vs es);
            let gemm_args = K.orp_gemm_arguments plan and maps = K.orp_gemm_maps plan in
            let gemm_abi = ["pointer"; "pointer"; "pointer"; "index64"; "index64"] @ List.map (fun _ -> "tensormap") maps in
            let tm = wg_tensor_maps_json ~element:"tf32-rne" (List.length gemm_args) maps in
            let gemm_text = match K.orp_wide_labelled_native base.K.gr_gemm with
              | (lbl, Some t) ->
                let s = Coq_conv.native_string t in
                register_wrd_proved lbl s "Kcert.Core.WgmmaDirectRneCompositeEmission.orp_wide_labelled_native_proved";
                s
              | _ -> Program.fail_diag ~stages:(Some slice_ids) ~code:"template_refused" ~detail:"Coq orp_wide_labelled_native refused" "orp_wide_labelled_native refused"
            in
            let gemm_st = make_native_launch_stage
              ~id:(name_at 0 "ordered_row_gemm") ~entry:(Coq_conv.native_string K.orp_gemm_entry)
              ~policy:pol ~relation:"tf32-rne-wgmma-wide-output-budget/v1"
              ~family ~variant:"ordered_tree" ~device_premises:["h100_mma_tf32_numerical_conformance"]
              ~grid ~block:(K.wd_rne_threads base.K.gr_gemm) ~smem:0
              ~bt ~coq_args:gemm_args ~written_bufs:[base.K.gr_dropped] ~abi:gemm_abi
              ~tensor_maps:(Some tm) ~tensor_map_passing:(Some "grid-constant")
              ~emission:gemm_text ~discarded:[] ~plan_key ~source_identities ~params ()
            in
            let row_args = K.orp_row_arguments plan in
            let row_abi = ["pointer"; "pointer"; "index64"] @ List.map (fun _ -> "pointer") base.K.gr_reads in
            let row_st = make_native_launch_stage
              ~id:(name_at 1 "ordered_row") ~entry:(Coq_conv.native_string K.orp_row_entry)
              ~policy:"exact" ~relation:"fp32-ordered-row-tree/v1"
              ~family ~variant:"ordered_tree" ~device_premises:[]
              ~grid:(K.orp_rows_cap plan) ~block:(32 * phys) ~smem:(K.orp_row_shared_bytes plan)
              ~bt ~coq_args:row_args ~written_bufs:[plan.K.orp_output] ~abi:row_abi ~tensor_maps:None
              ~emission:row_text ~discarded ~plan_key ~source_identities ~params ()
            in
            [gemm_st; row_st]
          | _ -> Program.fail_diag ~stages:(Some slice_ids) ~code:"template_refused" ~detail:"Coq orp_bind refused" "orp_bind refused")

       | "serial_residual" ->
         let pol = check_policy "tf32-rne/v1" in
         let grid = pint "grid" 132 and order = pint_list "step_order" and threads = pint "threads" 128 in
         let sg_req = K.SgReqSerialRowResidual (grid, leaves, order, threads) in
         (match K.sg_bind_stable_row target slice_comps powers normals sg_req with
          | Some (K.SgPlanSerialRowResidual plan) ->
            let base = plan.K.osrp_base in
            let discarded = [base.K.gr_output; plan.K.osrp_activation_scratch] in
            check_discarded_liveness target coq_prog discarded retained_serial_lazy retained_native_coq slice_ids;
            if not (K.osrp_caller_check target plan (Lazy.force retained_serial_lazy) values entries) then
              Program.fail_diag ~stages:(Some slice_ids) ~code:"template_refused" ~detail:"Coq osrp_caller_check refused" "osrp_caller_check refused";
            let row_text = match K.osrpc_labelled_native plan with
              | Some (lbl, t) ->
                let s = Coq_conv.native_string t in
                (match lbl with
                 | K.OsrpcAsyncSyncProved -> register_proved_launch s "Kcert.Core.SerialRowCompositeEmission.osrpc_bind_emit_proved"
                 | K.OsrpcLegacy -> refuse_legacy ~stages:slice_ids "serial_row");
                s
              | None -> Program.fail_diag ~stages:(Some slice_ids) ~code:"template_refused" ~detail:"Coq osrp_row_native refused" "osrp_row_native refused"
            in
            register_caller_checker plan_key bt (fun vs es ->
              K.osrp_caller_check target plan (Lazy.force retained_serial_lazy) vs es);
            let gemm_args = K.orp_gemm_arguments_for base and maps = K.orp_gemm_maps_for base in
            let gemm_abi = ["pointer"; "pointer"; "pointer"; "index64"; "index64"] @ List.map (fun _ -> "tensormap") maps in
            let tm = wg_tensor_maps_json ~element:"tf32-rne" (List.length gemm_args) maps in
            let gemm_text = match K.orp_wide_labelled_native base.K.gr_gemm with
              | (lbl, Some t) ->
                let s = Coq_conv.native_string t in
                register_wrd_proved lbl s "Kcert.Core.WgmmaDirectRneCompositeEmission.orp_wide_labelled_native_proved";
                s
              | _ -> Program.fail_diag ~stages:(Some slice_ids) ~code:"template_refused" ~detail:"Coq orp_wide_labelled_native refused" "orp_wide_labelled_native refused"
            in
            let gemm_st = make_native_launch_stage
              ~id:(name_at 0 "serial_row_gemm") ~entry:(Coq_conv.native_string K.orp_gemm_entry)
              ~policy:pol ~relation:"tf32-rne-wgmma-wide-output-budget/v1"
              ~family ~variant:"serial_residual" ~device_premises:["h100_mma_tf32_numerical_conformance"]
              ~grid ~block:(K.wd_rne_threads base.K.gr_gemm) ~smem:0
              ~bt ~coq_args:gemm_args ~written_bufs:[base.K.gr_dropped] ~abi:gemm_abi
              ~tensor_maps:(Some tm) ~tensor_map_passing:(Some "grid-constant")
              ~emission:gemm_text ~discarded:[] ~plan_key ~source_identities ~params ()
            in
            let row_args = K.osrp_row_arguments plan in
            let row_abi = ["pointer"; "pointer"; "pointer"; "index64"] @ List.map (fun _ -> "pointer") base.K.gr_reads in
            let row_st = make_native_launch_stage
              ~id:(name_at 1 "serial_row") ~entry:(Coq_conv.native_string K.osrp_entry)
              ~policy:"exact" ~relation:"fp32-ordered-serial-row-residual/v1"
              ~family ~variant:"serial_residual" ~device_premises:[]
              ~grid:(K.osrp_rows plan) ~block:threads ~smem:0
              ~bt ~coq_args:row_args ~written_bufs:[plan.K.osrp_output] ~abi:row_abi ~tensor_maps:None
              ~emission:row_text ~discarded ~plan_key ~source_identities ~params ()
            in
            [gemm_st; row_st]
          | _ -> Program.fail_diag ~stages:(Some slice_ids) ~code:"template_refused" ~detail:"Coq osrp_bind refused" "osrp_bind refused")

       | "pooled_max" ->
         let pol = check_policy "tf32-rne/v1" in
         let grid = pint "grid" 132 in
         let sg_req = K.SgReqPooledRowMax grid in
         (match K.sg_bind_stable_row target slice_comps powers normals sg_req with
          | Some (K.SgPlanPooledRowMax plan) ->
            let discarded = [K.prm_intermediate plan] in
            let retained_with_gemm = List.hd slice_comps :: (Lazy.force retained_serial_lazy) in
            check_discarded_liveness target coq_prog discarded (Lazy.from_val retained_with_gemm) retained_native_coq slice_ids;
            if not (K.prm_caller_check plan values entries) then
              Program.fail_diag ~stages:(Some slice_ids) ~code:"template_refused" ~detail:"Coq prm_caller_check refused" "prm_caller_check refused";
            let text = match K.prmc_labelled_native plan with
              | Some (lbl, t) ->
                let s = Coq_conv.native_string t in
                (match lbl with
                 | K.PrmcAsyncSyncProved -> register_proved_launch s "Kcert.Core.PooledRowMaxCompositeEmission.prmc_bind_emit_proved"
                 | K.PrmcLegacy -> refuse_legacy ~stages:slice_ids "pooled_max");
                s
              | None -> Program.fail_diag ~stages:(Some slice_ids) ~code:"template_refused" ~detail:"Coq prm_native refused" "prm_native refused"
            in
            register_caller_checker plan_key bt (fun vs es -> K.prm_caller_check plan vs es);
            let args = K.prm_arguments plan in
            let abi = ["pointer"; "pointer"; "pointer"; "index64"] in
            let st_out = make_native_launch_stage
              ~id:(name_at 0 "pooled_max") ~entry:(Coq_conv.native_string K.prm_entry)
              ~policy:pol ~relation:"fp32-ordered-pooled-maximum-word/v1"
              ~family ~variant:"pooled_max" ~device_premises:["h100_mma_tf32_numerical_conformance"]
              ~grid:(K.prm_capacity plan) ~block:K.prm_threads ~smem:0
              ~bt ~coq_args:args ~written_bufs:[plan.K.prm_maximum.K.srb_fold_output] ~abi ~tensor_maps:None
              ~emission:text ~discarded ~plan_key ~source_identities ~params ()
            in
            replace_range := (start_idx + 1, start_idx + 3);
            [st_out]
          | _ -> Program.fail_diag ~stages:(Some slice_ids) ~code:"template_refused" ~detail:"Coq prm_bind refused" "prm_bind refused")

       | other ->
         Program.fail_diag ~stages:(Some slice_ids) ~code:"unsupported_variant"
           ~detail:("Unsupported cta.stable_row variant: " ^ other) "unsupported variant")

    | "cta.norm" ->
      let kind = if variant <> "" then variant else pstr "kind" "groupnorm_vector" in
      (* Retired legacy GroupNorm variants (#1701): refused with the reason of the extracted
         [sg_retired_norm] (core/SubgraphRegistry.v), before any other dispatch. *)
      (match K.sg_retired_norm (Coq_conv.coq_string kind) with
       | Some reason ->
         let reason = Coq_conv.native_string reason in
         Program.fail_diag ~stages:(Some slice_ids) ~code:"retired_variant" ~detail:reason reason
       | None -> ());
      if kind <> "nhwc_bn_stats" then require_h100 ();
      (match kind with
       | "groupnorm16" | "column_batchnorm" ->
         let reason = "an unused unverified per-thread variant of cta.norm; it was retired" in
         Program.fail_diag ~stages:(Some slice_ids) ~code:"retired_variant" ~detail:reason reason

       | "groupnorm512" ->
         let pol = check_policy "exact" in
         (match K.sg_bind_norm target slice_comps powers normals K.SgReqGroupNorm512 with
          | Some (K.SgPlanGroupNorm512 plan) ->
            let gemm_comp = List.hd slice_comps in
            check_discarded_liveness target coq_prog plan.K.gn512_scratch (lazy (gemm_comp :: Lazy.force retained_serial_lazy)) retained_native_coq slice_ids;
            if not (K.gn512_caller_check target plan gemm_comp values entries) then
              Program.fail_diag ~stages:(Some slice_ids) ~code:"template_refused" ~detail:"Coq gn512_caller_check refused" "gn512_caller_check refused";
            register_caller_checker plan_key bt (fun vs es -> K.gn512_caller_check target plan gemm_comp vs es);
            let args = K.gn512_arguments plan in
            let abi = List.init 5 (fun _ -> "pointer") @ ["index64"] in
            let out_buf = match List.rev plan.K.gn512_io with x :: _ -> [x] | [] -> [] in
            let gn_lbl, gn_text = K.gn512c_labelled_native in
            let gn_emission = Coq_conv.native_string gn_text in
            (match gn_lbl with
             | K.Gn512cAsyncSyncProved -> register_proved_launch gn_emission "Kcert.Core.GroupNorm512CompositeEmission.gn512c_bind_emit_proved"
             | K.Gn512cLegacy -> refuse_legacy ~stages:slice_ids "groupnorm512");
            let st_out = make_native_launch_stage
              ~id:(name_at 0 "groupnorm512") ~entry:(Coq_conv.native_string K.gn512_entry)
              ~policy:pol ~relation:"fp32-ordered-width512-groupnorm-word/v1"
              ~family ~variant:kind ~device_premises:[]
              ~grid:K.gn512_groups ~block:K.gn512_threads ~smem:0
              ~bt ~coq_args:args ~written_bufs:out_buf ~abi ~tensor_maps:None
              ~emission:gn_emission ~discarded:plan.K.gn512_scratch ~plan_key ~source_identities ~params ()
            in
            replace_range := (start_idx + 1, start_idx + 6);
            [st_out]
          | _ -> Program.fail_diag ~stages:(Some slice_ids) ~code:"template_refused" ~detail:"Coq gn512_bind refused" "gn512_bind refused")

       | "instance_norm" ->
         let with_gemm = pbool "with_gemm" false in
         let grid = pint "grid" 132 in
         let pol = check_policy (if with_gemm then "tf32-rne/v1" else "exact") in
         (match K.sg_bind_norm target slice_comps powers normals (K.SgReqInstanceNorm (with_gemm, grid)) with
          | Some (K.SgPlanInstanceNorm plan) ->
            check_discarded_liveness target coq_prog plan.K.rin_scratch retained_serial_lazy retained_native_coq slice_ids;
            if not (K.rin_caller_check target plan (Lazy.force retained_serial_lazy) values entries) then
              Program.fail_diag ~stages:(Some slice_ids) ~code:"template_refused" ~detail:"Coq rin_caller_check refused" "rin_caller_check refused";
            register_caller_checker plan_key bt (fun vs es -> K.rin_caller_check target plan (Lazy.force retained_serial_lazy) vs es);
            let args = K.rin_arguments plan in
            let abi = ["pointer"; "pointer"; "pointer"; "pointer"; "index64"] in
            let lbl, text = K.rin_labelled_native plan in
            let emission = Coq_conv.native_string text in
            (match lbl with
             | K.RncAsyncSyncProved -> register_proved_launch emission "Kcert.Core.RowNormCompositeEmission.rin_bind_emit_proved"
             | K.RncLegacy -> refuse_legacy ~stages:slice_ids "instance_norm");
            let st_out = make_native_launch_stage
              ~id:(name_at 0 "instance_norm") ~entry:(Coq_conv.native_string K.rnp_entry)
              ~policy:pol ~relation:"ordered-instance-norm/v1"
              ~family ~variant:kind ~device_premises:[]
              ~grid:(K.rin_rows plan) ~block:K.rnp_workers ~smem:0
              ~bt ~coq_args:args ~written_bufs:[plan.K.rin_result] ~abi ~tensor_maps:None
              ~emission ~discarded:plan.K.rin_scratch ~plan_key ~source_identities ~params ()
            in
            [st_out]
          | Some (K.SgPlanInstanceNormDirect (gemm_plan, norm_plan)) ->
            check_discarded_liveness target coq_prog norm_plan.K.rin_scratch retained_serial_lazy retained_native_coq slice_ids;
            let orig_comp = List.hd slice_comps in
            if not (K.rin_direct_caller_check target orig_comp gemm_plan norm_plan values entries) then
              Program.fail_diag ~stages:(Some slice_ids) ~code:"template_refused" ~detail:"Coq rin_direct_caller_check refused" "rin_direct_caller_check refused";
            register_caller_checker plan_key bt (fun vs es -> K.rin_direct_caller_check target orig_comp gemm_plan norm_plan vs es);
            let g_args = K.drg_arguments gemm_plan and g_maps = K.drg_maps gemm_plan in
            let g_abi = ["pointer"; "pointer"; "pointer"; "index64"; "index64"] @ List.map (fun _ -> "tensormap") g_maps in
            let tm = wg_tensor_maps_json ~element:"tf32-rne" (List.length g_args) g_maps in
            let (g_lbl, g_raw) = K.drg_labelled_native gemm_plan in
            let g_text = Coq_conv.native_string g_raw in
            register_wrd_proved g_lbl g_text
              "Kcert.Core.WgmmaDirectRneCompositeEmission.drg_labelled_native_with_store_proved";
            let g_st = make_native_launch_stage
              ~id:(name_at 0 "instance_norm_gemm") ~entry:(Coq_conv.native_string K.orp_gemm_entry)
              ~policy:pol ~relation:"tf32-rne-wgmma-wide-output-budget/v1"
              ~family ~variant:kind ~device_premises:["h100_mma_tf32_numerical_conformance"]
              ~grid ~block:(K.wd_rne_threads gemm_plan.K.drg_wide) ~smem:0
              ~bt ~coq_args:g_args ~written_bufs:[gemm_plan.K.drg_c] ~abi:g_abi
              ~tensor_maps:(Some tm) ~tensor_map_passing:(Some "grid-constant")
              ~emission:g_text ~discarded:[] ~plan_key ~source_identities ~params ()
            in
            let n_args = K.rin_arguments norm_plan in
            let n_lbl, n_text = K.rin_labelled_native norm_plan in
            let n_emission = Coq_conv.native_string n_text in
            (match n_lbl with
             | K.RncAsyncSyncProved -> register_proved_launch n_emission "Kcert.Core.RowNormCompositeEmission.rin_bind_emit_proved"
             | K.RncLegacy -> refuse_legacy ~stages:slice_ids "instance_norm");
            let n_st = make_native_launch_stage
              ~id:(name_at 1 "instance_norm") ~entry:(Coq_conv.native_string K.rnp_entry)
              ~policy:"exact" ~relation:"fp32-ordered-instance-norm/v1"
              ~family ~variant:kind ~device_premises:[]
              ~grid:(K.rin_rows norm_plan) ~block:K.rnp_workers ~smem:0
              ~bt ~coq_args:n_args ~written_bufs:[norm_plan.K.rin_result] ~abi:["pointer"; "pointer"; "pointer"; "pointer"; "index64"]
              ~tensor_maps:None ~emission:n_emission
              ~discarded:norm_plan.K.rin_scratch ~plan_key ~source_identities ~params ()
            in
            [g_st; n_st]
          | _ -> Program.fail_diag ~stages:(Some slice_ids) ~code:"template_refused" ~detail:"Coq rin_bind refused" "rin_bind refused")

       | "nhwc_bn_stats" ->
         let pol = check_policy "exact" in
         let d = pint "d" 0 and c = pint "c" 0 and blk = pint "block" 256 in
         let inv_d_hex = pstr "inv_d_hex" "" and eps_hex = pstr "eps_hex" "" in
         let mom_hex = pstr "mom_hex" "" and omm_hex = pstr "omm_hex" "" and bessel_hex = pstr "bessel_hex" "" in
         if k_len <> 1 then
           Program.fail_diag ~stages:(Some slice_ids) ~code:"invalid_params"
             ~detail:"nhwc_bn_stats requires a single stage" "invalid nhwc_bn_stats";
         let component = List.hd slice_comps in
         (match K.wbn_bind target component (Coq_conv.z_of_int64 (Int64.of_int d)) (Coq_conv.z_of_int64 (Int64.of_int c)) blk
                  (Coq_conv.coq_string inv_d_hex) (Coq_conv.coq_string eps_hex)
                  (Coq_conv.coq_string mom_hex) (Coq_conv.coq_string omm_hex)
                  (Coq_conv.coq_string bessel_hex) with
          | Some plan when K.wbn_caller_check plan values entries ->
            let plan_key = Coq_conv.content_hash (plan_key ^ slice_key) in
            register_caller_checker plan_key bt (K.wbn_caller_check plan);
            let args = K.wbn_arguments plan in
            let abi = ["pointer"; "pointer"; "pointer"; "pointer"; "pointer"; "pointer"; "index64"] in
            let bn_lbl, bn_text = K.wbnc_labelled_native plan in
            let bn_emission = Coq_conv.native_string bn_text in
            (match bn_lbl with
             | K.WcscAsyncSyncProved -> register_proved_launch bn_emission "Kcert.Core.ConvSplitKSmemCompositeEmission.wbnc_bind_emit_proved"
             | K.WcscLegacy -> refuse_legacy ~stages:slice_ids "nhwc_bn_stats");
            let st = make_native_launch_stage
              ~id:(name_at 0 (List.hd slice_ids)) ~entry:(Coq_conv.native_string K.wbn_entry)
              ~policy:pol ~relation:"exact" ~family ~variant:kind ~device_premises:[]
              ~grid:(K.wbn_grid plan) ~block:(K.wbn_block plan)
              ~smem:0
              ~bt ~coq_args:args
              ~written_bufs:[K.wbn_smean plan; K.wbn_sinv plan; K.wbn_var plan; K.wbn_rmean plan; K.wbn_rvar plan]
              ~abi ~tensor_maps:None ~emission:bn_emission
              ~discarded:[] ~plan_key ~source_identities ~params () in
            [st]
          | _ -> Program.fail_diag ~stages:(Some slice_ids) ~code:"template_refused"
                   ~detail:"Coq refused nhwc_bn_stats source or caller" "nhwc_bn_stats refused")

       | "krsc_pack" ->
         let pol = check_policy "exact" in
         let oc = pint "oc" 0 and ic = pint "ic" 0 and taps = pint "taps" 0 in
         if k_len <> 1 then
           Program.fail_diag ~stages:(Some slice_ids) ~code:"invalid_params"
             ~detail:"krsc_pack requires a single stage" "invalid krsc_pack";
         let component = List.hd slice_comps in
         (match K.wkrsc_bind target component oc ic taps with
          | Some plan when K.wkrsc_caller_check plan values entries ->
            let plan_key = Coq_conv.content_hash (plan_key ^ slice_key) in
            register_caller_checker plan_key bt (K.wkrsc_caller_check plan);
            let args = K.wkrsc_arguments plan in
            let abi = ["pointer"; "pointer"] in
            let kr_lbl, kr_text = K.wkrscc_labelled_native plan in
            let kr_emission = Coq_conv.native_string kr_text in
            (match kr_lbl with
             | K.WcscAsyncSyncProved -> register_proved_launch kr_emission "Kcert.Core.ConvSplitKSmemCompositeEmission.wkrscc_bind_emit_proved"
             | K.WcscLegacy -> refuse_legacy ~stages:slice_ids "krsc_pack");
            let st = make_native_launch_stage
              ~id:(name_at 0 (List.hd slice_ids)) ~entry:(Coq_conv.native_string K.wkrsc_entry)
              ~policy:pol ~relation:"exact" ~family ~variant:kind ~device_premises:[]
              ~grid:(K.wkrsc_grid plan) ~block:K.wkrsc_block
              ~smem:0
              ~bt ~coq_args:args ~written_bufs:[K.wkrsc_dst plan]
              ~abi ~tensor_maps:None ~emission:kr_emission
              ~discarded:[] ~plan_key ~source_identities ~params () in
            [st]
          | _ -> Program.fail_diag ~stages:(Some slice_ids) ~code:"template_refused"
                   ~detail:"Coq refused krsc_pack source or caller" "krsc_pack refused")

       | "stem_im2col" ->
         let pol = check_policy "exact" in
         let b = pint "b" 0 and ic = pint "ic" 0 and h = pint "h" 0 and w = pint "w" 0 in
         let oh = pint "oh" 0 and ow = pint "ow" 0 and kh = pint "kh" 0 and kw = pint "kw" 0 in
         let sh = pint "sh" 1 and sw = pint "sw" 1 and ph = pint "ph" 0 and pw = pint "pw" 0 and kpad = pint "kpad" 0 in
         if k_len <> 1 then
           Program.fail_diag ~stages:(Some slice_ids) ~code:"invalid_params"
             ~detail:"stem_im2col requires a single stage" "invalid stem_im2col";
         let component = List.hd slice_comps in
         (match K.wstem_bind target component b ic h w oh ow kh kw sh sw ph pw kpad with
          | Some plan when K.wstem_caller_check plan values entries ->
            let plan_key = Coq_conv.content_hash (plan_key ^ slice_key) in
            register_caller_checker plan_key bt (K.wstem_caller_check plan);
            let args = K.wstem_arguments plan in
            let abi = ["pointer"; "pointer"; "index64"] in
            let st_lbl, st_raw = K.wstemc_labelled_native plan in
            let st_emission = Coq_conv.native_string st_raw in
            (match st_lbl with
             | K.WcscAsyncSyncProved -> register_proved_launch st_emission "Kcert.Core.ConvSplitKSmemCompositeEmission.wstemc_emit_proved"
             | K.WcscLegacy -> refuse_legacy ~stages:slice_ids "stem_im2col");
            let st = make_native_launch_stage
              ~id:(name_at 0 (List.hd slice_ids)) ~entry:(Coq_conv.native_string K.wstem_entry)
              ~policy:pol ~relation:"exact" ~family ~variant:kind ~device_premises:[]
              ~grid:(K.wstem_grid plan) ~block:(K.wstem_block plan) ~smem:0
              ~bt ~coq_args:args ~written_bufs:[K.wstem_dst plan]
              ~abi ~tensor_maps:None ~emission:st_emission
              ~discarded:[] ~plan_key ~source_identities ~params () in
            [st]
          | _ -> Program.fail_diag ~stages:(Some slice_ids) ~code:"template_refused"
                   ~detail:"Coq refused stem_im2col source or caller" "stem_im2col refused")

       | other ->
         Program.fail_diag ~stages:(Some slice_ids) ~code:"unsupported_variant"
           ~detail:("Unsupported cta.norm kind: " ^ other) "unsupported variant")

    | "contraction.strided_leaf" ->
      require_h100 ();
      let v = if variant <> "" then variant else pstr "variant" (if k_len = 1 then "direct_rne" else "wide_pointwise") in
      let private_workspace purpose =
         let workspace_name = pstr "workspace" "" in
         let buffers = J.array (J.get "buffers" prog_json) in
         let workspace = match List.find_map (fun (idx, b) ->
           if J.optional "name" b = Some (J.String workspace_name) &&
              J.field_s "kind" b = "internal" && J.field_s "elem" b = "f32" then Some idx
           else None) (List.mapi (fun idx b -> idx, b) buffers) with
           | Some idx -> idx
           | None -> Program.fail_diag ~stages:(Some slice_ids) ~code:"invalid_params"
                       ~detail:(purpose ^ " requires a declared internal f32 workspace") "missing weight workspace"
         in
         let used = List.exists (fun st ->
           List.exists (function
             | K.StageBufferArg b -> not (K.buffers_disjointb coq_prog workspace b)
             | K.StageIndexArg _ | K.StageFloatArg _ -> false) st.K.psc_args
         ) coq_prog.K.pp_stages in
         if used then
           Program.fail_diag ~stages:(Some slice_ids) ~code:"live_intermediate"
             ~detail:(purpose ^ " workspace overlaps a live stage argument") "workspace is not private";
         workspace in

      if pint_opt "split_k" <> None && not (List.mem v ["direct_rne"; "direct_rne_epilogue"; "conv_nhwc_splitk"]) then
        Program.fail_diag ~stages:(Some slice_ids) ~code:"invalid_params" ~detail:"split_k requires direct_rne or conv_nhwc_splitk" "invalid split_k variant";
      if pint_opt "tile_columns" <> None && v <> "direct_rne" then
        Program.fail_diag ~stages:(Some slice_ids) ~code:"invalid_params"
          ~detail:"tile_columns requires direct_rne" "invalid tile selector";
      (match v with
       | "conv_nhwc_splitk" ->
         let pol = check_policy "a100-tf32-mma/v1" in
         let splits = pint "split_k" 1 and grid = pint "grid" 132 in
         let tile_m = pint "tile_m" 256 and tile_oc = pint "tile_oc" 0 and stride_w = pint "stride_w" 1 in
         let bn_chunks = pint_opt "bn_chunks" in
         if k_len <> 1 || pol <> "a100-tf32-mma/v1" || splits < 1 || splits > 1024 ||
            List.exists (fun (key, _) -> not (List.mem key ["grid"; "split_k"; "tile_m"; "tile_oc"; "stride_w"; "workspace"; "bn_chunks"; "bn_partial"; "bn_partial2"])) (J.object_fields params)
         then Program.fail_diag ~stages:(Some slice_ids) ~code:"invalid_params"
                ~detail:"Conv NHWC split-K requires one NHWC conv stage and grid, split_k, optional tile_m/tile_oc/stride_w/workspace/bn selectors" "invalid conv split-K";
         let find_internal key purpose =
           let ws_name = pstr key "" in
           let buffers = J.array (J.get "buffers" prog_json) in
           match List.find_map (fun (idx, b) ->
             if J.optional "name" b = Some (J.String ws_name) &&
                J.field_s "kind" b = "internal" && J.field_s "elem" b = "f32" then Some idx
             else None) (List.mapi (fun idx b -> idx, b) buffers) with
           | Some idx -> idx
           | None -> Program.fail_diag ~stages:(Some slice_ids) ~code:"invalid_params"
                       ~detail:(purpose ^ " requires a declared internal f32 workspace") "missing workspace" in
         let workspace = if splits >= 2 then private_workspace "Conv NHWC split-K" else 0 in
         let component = List.hd slice_comps in
         (match K.wcs_bind target component grid splits tile_m tile_oc stride_w workspace with
          | Some plan ->
            let bn_cfg = match bn_chunks with
              | Some bc when splits >= 2 ->
                let p1 = find_internal "bn_partial" "Conv NHWC split-K BN partial" in
                let p2 = find_internal "bn_partial2" "Conv NHWC split-K BN partial2" in
                Some (bc, p1, p2)
              | _ -> None in
            let caller_ok = match bn_cfg with
              | Some (bc, p1, p2) -> K.wcs_reduce_bn_caller_check plan bc p1 p2 values entries
              | None -> K.wcs_caller_check plan values entries in
            if not caller_ok then
              Program.fail_diag ~stages:(Some slice_ids) ~code:"template_refused"
                ~detail:"Coq refused the NHWC conv split-K caller" "conv split-K refused";
            let plan_key = Coq_conv.content_hash (plan_key ^ slice_key) in
            (match bn_cfg with
             | Some (bc, p1, p2) -> register_caller_checker plan_key bt (K.wcs_reduce_bn_caller_check plan bc p1 p2)
             | None -> register_caller_checker plan_key bt (K.wcs_caller_check plan));
            let args = K.wcs_partials_arguments plan and maps = K.wcs_partials_maps plan in
            let abi = ["pointer"; "pointer"; "pointer"; "index64"] @ List.map (fun _ -> "tensormap") maps in
            let sw = K.wcs_sw plan and sh = K.wcs_sh plan in
            let tm =
              if sw > 1 || sh > 1 then
                conv_tensor_maps_json ~im2col_strides:[1; sw; sh; 1] (List.length args) maps
              else
                conv_tensor_maps_json (List.length args) maps
            in
            let blk = K.wcs_partials_block plan in
            let p_text = match K.wcs_partials_labelled_native plan with
              | (K.WcsConvProved, p_raw) ->
                let s = Coq_conv.native_string p_raw in
                register_proved_launch s "Kcert.Core.WgmmaConvCompositeEmission.wcs_partials_labelled_native_proved";
                s
              | (K.WcsLegacy, _) ->
                Program.fail_diag ~stages:(Some slice_ids) ~code:"template_refused"
                  ~detail:"Coq wcs_partials_labelled_native refused (legacy split-K printer retired)"
                  "wcs_partials_labelled_native refused"
            in
            if splits = 1 then
              let direct = make_native_launch_stage
                ~id:(name_at 0 (List.hd slice_ids)) ~entry:(Coq_conv.native_string K.wcs_partials_entry)
                ~policy:pol ~relation:"a100-tf32-mma/v1" ~family ~variant:v
                ~device_premises:["h100_mma_tf32_numerical_conformance"; "tf32-input-precondition"]
                ~grid:(K.wcs_grid plan) ~grid_z:1 ~block:blk ~smem:0
                ~bt ~coq_args:args ~written_bufs:[K.wcs_output plan] ~abi ~tensor_maps:tm
                ~emission:p_text
                ~discarded:[] ~plan_key ~source_identities ~params () in
              [direct]
            else
              let partials = make_native_launch_stage
                ~id:(name_at 0 (List.hd slice_ids ^ "_partials")) ~entry:(Coq_conv.native_string K.wcs_partials_entry)
                ~policy:pol ~relation:"a100-tf32-mma/v1" ~family ~variant:v
                ~device_premises:["h100_mma_tf32_numerical_conformance"; "tf32-input-precondition"]
                ~grid:(K.wcs_grid plan) ~grid_z:(K.wcs_splits plan) ~block:blk ~smem:0
                ~bt ~coq_args:args ~written_bufs:[workspace] ~abi ~tensor_maps:tm
                ~emission:p_text
                ~discarded:[] ~plan_key ~source_identities ~params () in
              let reduce = match bn_cfg with
                | Some (bc, p1, p2) ->
                  make_native_launch_stage
                    ~id:(name_at 1 (List.hd slice_ids)) ~entry:(Coq_conv.native_string K.wcs_reduce_bn_entry)
                    ~policy:pol ~relation:"split-k-ordered-partials/v1" ~family ~variant:v ~device_premises:[]
                    ~grid:bc ~block:(K.wcs_reduce_bn_block (K.wcs_channels plan)) ~smem:0
                    ~bt ~coq_args:(K.wcs_reduce_bn_arguments plan p1 p2) ~written_bufs:[K.wcs_output plan; p1; p2]
                    ~abi:["pointer"; "pointer"; "pointer"; "pointer"; "index64"] ~tensor_maps:None
                    ~emission:(Coq_conv.native_string (K.wcs_reduce_bn_native plan bc))
                    ~discarded:[] ~plan_key ~source_identities ~params ()
                | None ->
                  let r_lbl, r_raw = K.wcs_reduce_labelled_native plan in
                  let r_emission = Coq_conv.native_string r_raw in
                  (match r_lbl with
                   | K.WcscAsyncSyncProved -> register_proved_launch r_emission "Kcert.Core.ConvSplitKSmemCompositeEmission.wcs_reduce_emit_proved"
                   | K.WcscLegacy -> refuse_legacy ~stages:slice_ids "conv_nhwc_splitk_reduce");
                  make_native_launch_stage
                    ~id:(name_at 1 (List.hd slice_ids)) ~entry:(Coq_conv.native_string K.wcs_reduce_entry)
                    ~policy:pol ~relation:"split-k-ordered-partials/v1" ~family ~variant:v ~device_premises:[]
                    ~grid:(K.wcs_reduce_grid plan) ~block:256 ~smem:0
                    ~bt ~coq_args:(K.wcs_reduce_arguments plan) ~written_bufs:[K.wcs_output plan]
                    ~abi:["pointer"; "pointer"; "index64"] ~tensor_maps:None
                    ~emission:r_emission
                    ~discarded:[] ~plan_key ~source_identities ~params () in
              [partials; reduce]
          | None -> Program.fail_diag ~stages:(Some slice_ids) ~code:"template_refused"
                      ~detail:"Coq refused the NHWC conv split-K source or geometry" "conv split-K refused")
       | "direct_rne_epilogue" when pint_opt "split_k" = None ->
         let pol = check_policy "tf32-rne/v1" and grid = pint "grid" 132 in
         let half = pint "tile_rows" 128 = 64 in
         if k_len <> 1 || pol <> "tf32-rne/v1" ||
            List.exists (fun (key, _) -> key <> "grid" && key <> "operand_path" && key <> "tile_rows") (J.object_fields params) ||
            (J.optional "operand_path" params <> None && pstr "operand_path" "" <> "register-a") then
           Program.fail_diag ~stages:(Some slice_ids) ~code:"invalid_params"
             ~detail:"Direct RNE epilogue requires one GEMM, a grid selector and the TF32 RNE policy" "invalid epilogue request";
         let component = List.hd slice_comps in
         let direct = if J.optional "operand_path" params <> None then None else
           Option.map (fun p ->
             let (lbl, em) = K.dre_labelled_native p in
             (p, K.dre_caller_check p, K.gfr_entry, K.drg_maps p.K.dre_gemm, lbl,
              "Kcert.Core.WgmmaDirectRneCompositeEmission.dre_labelled_native_proved", em))
             ((if half then K.dre_bind_half else K.dre_bind) target component powers normals grid) in
         let checked = match direct with
           | Some _ -> direct
           | None -> Option.map (fun p ->
                       let (lbl, em) = K.drer_labelled_native p in
                       (p.K.drer_tail, K.drer_caller_check p, K.drer_entry,
                        K.drg_rs_maps (K.drer_register_plan p), lbl,
                        "Kcert.Core.WgmmaDirectRneCompositeEmission.drer_labelled_native_proved", em))
                       (K.drer_bind target component powers normals grid) in
         (match checked with
          | Some (plan, caller, entry, maps, lbl, thm, emission) when caller values entries ->
            let base = plan.K.dre_gemm in
            let text = match emission with
              | Some text -> Coq_conv.native_string text
              | None -> Program.fail_diag ~stages:(Some slice_ids) ~code:"template_refused"
                          ~detail:"Coq refused to print the epilogue" "epilogue refused" in
            register_wrd_proved lbl text thm;
            register_caller_checker plan_key bt caller;
            let args = K.dre_arguments plan in
            let abi = ["pointer"; "pointer"; "pointer"; "index64"; "index64"] @
                      List.map (fun _ -> "pointer") plan.K.dre_reads @ List.map (fun _ -> "tensormap") maps in
            let tm = wg_tensor_maps_json ~element:"tf32-rne" (List.length args) maps in
            [make_native_launch_stage
               ~id:(name_at 0 (List.hd slice_ids)) ~entry:(Coq_conv.native_string entry)
               ~policy:pol ~relation:"tf32-rne-wgmma-wide-output-budget/v1" ~family ~variant:v
               ~device_premises:["h100_mma_tf32_numerical_conformance"]
               ~grid ~block:(K.wd_rne_threads base.K.drg_wide) ~smem:0 ~bt ~coq_args:args
               ~written_bufs:[base.K.drg_c] ~abi ~tensor_maps:(Some tm) ~tensor_map_passing:(Some "grid-constant")
               ~emission:text ~discarded:[] ~plan_key ~source_identities ~params ()]
          | _ -> Program.fail_diag ~stages:(Some slice_ids) ~code:"template_refused"
                   ~detail:"Coq refused the direct RNE epilogue source or caller" "epilogue refused")
       | ("direct_rne" | "direct_rne_epilogue") when pint_opt "split_k" <> None ->
         let pol = check_policy "tf32-rne/v1" in
         let splits = pint "split_k" 0 and grid = pint "grid" 132 in
         if k_len <> 1 || pol <> "tf32-rne/v1" || splits < 2 || splits > 1024 ||
            List.exists (fun (key, _) -> not (List.mem key ["grid"; "split_k"; "workspace"])) (J.object_fields params)
         then Program.fail_diag ~stages:(Some slice_ids) ~code:"invalid_params"
                ~detail:"TN split-K requires one TF32 RNE GEMM and the grid, split_k, workspace selectors" "invalid TN split-K";
         let workspace = private_workspace "TN split-K" in
         let component = List.hd slice_comps in
         let reduce_abi = ["pointer"; "pointer"; "index64"] in
         let selected =
           if v = "direct_rne_epilogue" then
             match K.dre_bind_tn_split target component powers normals grid splits workspace with
             | Some (ep, plan) ->
               let r_lbl, r_opt = K.dre_split_reduce_labelled_native ep plan in
               Option.map (fun text -> plan, K.dre_split_caller_check ep plan,
                 K.dre_split_reduce_arguments ep plan, reduce_abi @ List.map (fun _ -> "pointer") ep.K.dre_reads,
                 r_lbl, "Kcert.Core.ConvSplitKSmemCompositeEmission.dre_split_reduce_emit_proved", text)
                 r_opt
             | None -> None
           else Option.map (fun plan ->
             let r_lbl, text = K.drg_split_reduce_labelled_native plan in
             plan, K.drg_split_caller_layout true plan, K.drg_split_reduce_arguments plan, reduce_abi,
             r_lbl, "Kcert.Core.ConvSplitKSmemCompositeEmission.drg_split_reduce_emit_proved", text)
             (K.drg_bind_tn_split target component powers normals grid splits workspace) in
         (match selected with
          | Some (plan, check, reduce_args, abi_reduce, r_lbl, r_thm, reduce_text) when check values entries ->
            let base = plan.K.drgs_base in
            let plan_key = Coq_conv.content_hash (plan_key ^ slice_key) in
            register_caller_checker plan_key bt check;
            let args = K.drg_split_gemm_arguments plan and maps = K.drg_tn_split_maps plan in
            let abi = ["pointer"; "pointer"; "pointer"; "index64"; "index64"] @ List.map (fun _ -> "tensormap") maps in
            let tm = wg_tensor_maps_json ~element:"tf32-rne" (List.length args) maps in
            let (p_lbl, p_raw) = K.drg_tn_split_labelled_native plan in
            let p_text = Coq_conv.native_string p_raw in
            register_wrd_proved p_lbl p_text
              "Kcert.Core.WgmmaDirectRneCompositeEmission.drg_tn_split_labelled_native_proved";
            let partials = make_native_launch_stage
              ~id:(name_at 0 "tn_split_partials") ~entry:(Coq_conv.native_string K.drg_tn_split_entry)
              ~policy:pol ~relation:"tf32-rne-split-k-partials/v1" ~family ~variant:v
              ~device_premises:["h100_mma_tf32_numerical_conformance"]
              ~grid ~grid_z:splits ~block:(K.wd_rne_threads base.K.drg_wide) ~smem:0
              ~bt ~coq_args:args ~written_bufs:[workspace] ~abi ~tensor_maps:(Some tm)
              ~tensor_map_passing:(Some "grid-constant") ~emission:p_text
              ~discarded:[] ~plan_key ~source_identities ~params () in
            let r_emission = Coq_conv.native_string reduce_text in
            (match r_lbl with
             | K.WcscAsyncSyncProved -> register_proved_launch r_emission r_thm
             | K.WcscLegacy -> refuse_legacy ~stages:slice_ids "tn_split_reduce");
            let reduce = make_native_launch_stage
              ~id:(name_at 1 (List.hd slice_ids)) ~entry:(Coq_conv.native_string K.drg_split_reduce_entry)
              ~policy:pol ~relation:"split-k-ordered-partials/v1" ~family ~variant:v ~device_premises:[]
              ~grid:(K.drg_split_reduce_grid plan) ~block:256 ~smem:0
              ~bt ~coq_args:reduce_args ~written_bufs:[base.K.drg_c]
              ~abi:abi_reduce ~tensor_maps:None ~emission:r_emission
              ~discarded:[] ~plan_key ~source_identities ~params () in
            [partials; reduce]
          | _ -> Program.fail_diag ~stages:(Some slice_ids) ~code:"template_refused"
                   ~detail:"Coq refused the TN split-K source, geometry, or caller" "TN split-K refused")
       | "direct_rne" when pint_opt "tile_columns" <> None ->
         let pol = check_policy "tf32-rne/v1" in
         let grid = pint "grid" 132 in
         let bm = pint "tile_rows" 64 and bn = pint "tile_columns" 64 in
         if k_len <> 1 || pol <> "tf32-rne/v1" ||
            List.exists (fun (key, _) -> key <> "grid" && key <> "tile_rows" && key <> "tile_columns") (J.object_fields params)
         then Program.fail_diag ~stages:(Some slice_ids) ~code:"invalid_params"
                ~detail:"Small direct TN requires one GEMM and grid, tile_rows, tile_columns selectors" "invalid small TN";
         (match K.small_tn_bind target (List.hd slice_comps) powers normals grid bm bn with
          | Some plan ->
            if not (K.drg_caller_check plan values entries) then
              Program.fail_diag ~stages:(Some slice_ids) ~code:"template_refused"
                ~detail:"Coq drg_caller_check refused small direct TN witness"
                ~extra:[("family", J.String family); ("reason", J.String "drg_caller_check_refused")]
                "small_tn drg_caller_check refused";
            let (lbl, text_opt) = K.small_tn_labelled_native plan in
            let text = match text_opt with
              | Some t -> Coq_conv.native_string t
              | None -> Program.fail_diag ~stages:(Some slice_ids) ~code:"template_refused"
                          ~detail:"Coq small_tn_labelled_native gate refused" "small_tn_labelled_native refused"
            in
            register_wrd_proved lbl text
              "Kcert.Core.WgmmaDirectRneCompositeEmission.small_tn_labelled_native_proved";
            register_caller_checker plan_key bt (fun vs es -> K.drg_caller_check plan vs es);
            let args = K.drg_arguments plan in
            let maps = K.small_tn_maps plan in
            let abi = ["pointer"; "pointer"; "pointer"; "index64"; "index64"] @ List.map (fun _ -> "tensormap") maps in
            let tm = wg_tensor_maps_json ~element:"tf32-rne" (List.length args) maps in
            [make_native_launch_stage
               ~id:(name_at 0 (List.hd slice_ids)) ~entry:(Coq_conv.native_string K.orp_small_entry)
               ~policy:pol ~relation:"tf32-rne-wgmma-wide-output-budget/v1"
               ~family ~variant:v ~device_premises:["h100_mma_tf32_numerical_conformance"]
               ~grid ~block:(K.small_tn_threads plan) ~smem:0
               ~bt ~coq_args:args ~written_bufs:[plan.K.drg_c] ~abi
               ~tensor_maps:(Some tm) ~tensor_map_passing:(Some "grid-constant")
               ~emission:text ~discarded:[] ~plan_key ~source_identities ~params ()]
          | None ->
            Program.fail_diag ~stages:(Some slice_ids) ~code:"template_refused"
              ~detail:"Coq small_tn_bind refused contraction.strided_leaf direct_rne stage (requires small/batched TN shape & premises)"
              ~extra:[("family", J.String family); ("reason", J.String "small_tn_bind_refused")]
              "small_tn_bind refused")
       | "direct_rne" ->
         let pol = check_policy "tf32-rne/v1" in
         let grid = pint "grid" 132 in
         let wide_store = pbool "wide_store" false in
         let half = pint "tile_rows" 128 = 64 in
         let unroll = pint "k_unroll" 1 = 4 in
         let col_first = pstr "raster" "" = "column-first" in
         let six_stage = pint "operand_stages" 0 = 6 in
         let sg_req = K.SgReqDirectRne (grid, half) in
         (match K.sg_bind_contraction_leaf target slice_comps powers normals sg_req with
          | Some (K.SgPlanDirectRne plan) ->
            if not (K.drg_caller_check plan values entries) then
              Program.fail_diag ~stages:(Some slice_ids) ~code:"template_refused"
                ~detail:"Coq drg_caller_check refused witness"
                ~extra:[("family", J.String family); ("reason", J.String "drg_caller_check_refused")]
                "drg_caller_check refused";
            let (lbl, thm, emission_opt) =
              if six_stage then
                let (l, o) = K.drg_labelled_native_six_stage plan in
                (l, "Kcert.Emit.WgmmaRnaDirectCompositePrinter.wrdc_emit_module_proved", o)
              else if col_first then
                let (l, o) = K.drg_labelled_native_with_schedule plan wide_store true unroll in
                (l, "Kcert.Emit.WgmmaRnaDirectCompositePrinter.wrdc_emit_module_proved", o)
              else if unroll then
                let (l, o) = K.drg_labelled_native_with_unroll plan wide_store in
                (l, "Kcert.Emit.WgmmaRnaDirectCompositePrinter.wrdc_emit_module_proved", o)
              else
                let (l, s) = K.drg_labelled_native_with_store plan wide_store in
                (l, "Kcert.Core.WgmmaDirectRneCompositeEmission.drg_labelled_native_with_store_proved", Some s)
            in
            let text = match emission_opt with
              | Some t -> Coq_conv.native_string t
              | None -> Program.fail_diag ~stages:(Some slice_ids) ~code:"template_refused" ~detail:"Coq drg_native schedule refused" "drg_native refused"
            in
            register_wrd_proved lbl text thm;
            register_caller_checker plan_key bt (fun vs es -> K.drg_caller_check plan vs es);
            let args = K.drg_arguments plan in
            let maps = if six_stage then K.drg_maps_six_stage plan else K.drg_maps_with_store plan wide_store in
            let abi = ["pointer"; "pointer"; "pointer"; "index64"; "index64"] @ List.map (fun _ -> "tensormap") maps in
            let tm = wg_tensor_maps_json ~element:"tf32-rne" (List.length args) maps in
            let st_out = make_native_launch_stage
              ~id:(name_at 0 (List.hd slice_ids)) ~entry:(Coq_conv.native_string K.orp_gemm_entry)
              ~policy:pol ~relation:"tf32-rne-wgmma-wide-output-budget/v1"
              ~family ~variant:v ~device_premises:["h100_mma_tf32_numerical_conformance"]
              ~grid ~block:(K.wd_rne_threads plan.K.drg_wide) ~smem:0
              ~bt ~coq_args:args ~written_bufs:[plan.K.drg_c] ~abi
              ~tensor_maps:(Some tm) ~tensor_map_passing:(Some "grid-constant")
              ~emission:text ~discarded:[] ~plan_key ~source_identities ~params ()
            in
            [st_out]
          | _ ->
            Program.fail_diag ~stages:(Some slice_ids) ~code:"template_refused"
              ~detail:"Coq drg_bind refused contraction.strided_leaf direct_rne stage (requires Hopper TF32-RNE GEMM shape & value premises)"
              ~extra:[("family", J.String family); ("reason", J.String "drg_bind_refused")]
              "drg_bind refused")

       | "weight_stream_rne" ->
         let pol = check_policy "tf32-rne/v1" in
         if k_len <> 1 || pol <> "tf32-rne/v1" then
           Program.fail_diag ~stages:(Some slice_ids) ~code:"invalid_params"
             ~detail:"Weight streaming requires one exact shared-A GEMM and TF32 RNE policy" "invalid weight stream request";
         let workspace = private_workspace "Weight streaming" in
         let grid = pint "grid" 132 in
         (match K.drg_bind_stream target (List.hd slice_comps) powers normals grid workspace with
          | Some plan when K.drg_stream_caller_check plan values entries ->
            let base = plan.K.drgm_base in
            let plan_key = Coq_conv.content_hash (plan_key ^ slice_key) in
            register_caller_checker plan_key bt (fun vs es -> K.drg_stream_caller_check plan vs es);
            let pad_lbl, pad_raw = K.wspadc_labelled_native plan in
            let pad_emission = Coq_conv.native_string pad_raw in
            (match pad_lbl with
             | K.WcscAsyncSyncProved -> register_proved_launch pad_emission "Kcert.Core.ConvSplitKSmemCompositeEmission.wspadc_emit_proved"
             | K.WcscLegacy -> refuse_legacy ~stages:slice_ids "weight_stream_pad");
            let pad = make_native_launch_stage
              ~id:(name_at 0 "stream_pad_weight") ~entry:(Coq_conv.native_string K.drg_stream_pad_entry)
              ~policy:"exact" ~relation:"bitwise/v1" ~family ~variant:v ~device_premises:[]
              ~grid:(K.drg_stream_pad_grid plan) ~block:256 ~smem:0 ~bt
              ~coq_args:(K.drg_stream_pad_arguments plan) ~written_bufs:[workspace]
              ~abi:["pointer"; "pointer"] ~tensor_maps:None
              ~emission:pad_emission
              ~discarded:[] ~plan_key ~source_identities ~params () in
            let args = K.drg_stream_gemm_arguments plan in
            let maps = K.drg_stream_maps plan in
            let abi = ["pointer"; "pointer"; "pointer"; "index64"; "index64"] @ List.map (fun _ -> "tensormap") maps in
            let tm = wg_tensor_maps_json ~element:"tf32-rne" ~stream_x:(K.drg_stream_x_images plan) (List.length args) maps in
            let (g_lbl, g_raw) = K.drg_stream_gemm_labelled_native plan in
            let g_text = Coq_conv.native_string g_raw in
            register_wrd_proved g_lbl g_text
              "Kcert.Core.WgmmaDirectRneCompositeEmission.drg_stream_gemm_labelled_native_proved";
            let gemm = make_native_launch_stage
              ~id:(name_at 1 (List.hd slice_ids)) ~entry:(Coq_conv.native_string K.drg_rs_entry)
              ~policy:pol ~relation:"materialized-source-stages/v1"
              ~family ~variant:v ~device_premises:["h100_mma_tf32_numerical_conformance"]
              ~grid ~block:(K.wd_rne_threads base.K.drg_wide) ~smem:0 ~bt ~coq_args:args
              ~written_bufs:[base.K.drg_c] ~abi ~tensor_maps:(Some tm) ~tensor_map_passing:(Some "grid-constant")
              ~emission:g_text
              ~discarded:[] ~plan_key ~source_identities ~params () in
            [pad; gemm]
          | _ ->
            Program.fail_diag ~stages:(Some slice_ids) ~code:"template_refused"
              ~detail:"Coq refused the shared-A weight-streaming source or caller"
              ~extra:[("family", J.String family); ("reason", J.String "drg_bind_stream_refused")]
              "weight stream binding refused")

       | "wide_pointwise" ->
         let pol = check_policy "a100-tf32-mma/v1" in
         (match K.sg_bind_contraction_leaf target slice_comps powers normals K.SgReqWidePointwise with
          | Some (K.SgPlanWidePointwise (plan, _)) ->
            let discarded = [plan.K.gfw_intermediate] in
            check_discarded_liveness target coq_prog discarded retained_serial_lazy retained_native_coq slice_ids;
            if not (K.gfw_caller_check plan values entries) then
              Program.fail_diag ~stages:(Some slice_ids) ~code:"template_refused" ~detail:"Coq gfw_caller_check refused" "gfw_caller_check refused";
            let text = match K.gfw_labelled_native plan with
              | K.WwcAsyncSyncProved, Some t ->
                let s = Coq_conv.native_string t in
                register_proved_launch s "Kcert.Core.WgmmaWideCompositeEmission.gfw_labelled_native_proved";
                s
              | K.WwcLegacy, _ -> refuse_legacy ~stages:slice_ids "wide_pointwise"
              | _, None -> Program.fail_diag ~stages:(Some slice_ids) ~code:"template_refused" ~detail:"Coq gfw_native refused" "gfw_native refused"
            in
            register_caller_checker plan_key bt (fun vs es -> K.gfw_caller_check plan vs es);
            let args = K.gfw_arguments plan and maps = K.gfw_tensor_maps plan in
            let abi = ["pointer"; "pointer"; "pointer"; "index64"; "index64"] @ List.map (fun _ -> "pointer") plan.K.gfw_reads @ List.map (fun _ -> "tensormap") maps in
            let tm = wg_tensor_maps_json ~element:"f32" (List.length args) maps in
            let st_out = make_native_launch_stage
              ~id:(name_at 0 "wide_pointwise") ~entry:(Coq_conv.native_string K.gfw_entry)
              ~policy:pol ~relation:"tf32-wgmma-wide-output-budget/v1"
              ~family ~variant:v ~device_premises:["h100_mma_tf32_numerical_conformance"]
              ~grid:plan.K.gfw_gemm.K.wwp_grid ~block:384 ~smem:0
              ~bt ~coq_args:args ~written_bufs:[plan.K.gfw_output] ~abi ~tensor_maps:(Some tm)
              ~emission:text ~discarded ~plan_key ~source_identities ~params ()
            in
            [st_out]
          | _ -> Program.fail_diag ~stages:(Some slice_ids) ~code:"template_refused" ~detail:"Coq gfw_bind refused" "gfw_bind refused")

       | "wide_tma_rne" ->
         let pol = check_policy "tf32-rne/v1" in
         let grid = pint "grid" 132 in
         let wide_store = pbool "wide_store" false in
         let half = pint "tile_rows" 128 = 64 in
         let unroll = pint "k_unroll" 1 = 4 in
         let col_first = pstr "raster" "" = "column-first" in
         let op_stages = pint_opt "operand_stages" in
         let reg_ring = Option.map ((=) 6) op_stages in
         let local_tma = pstr "local_publication" "" = "tma" in
         (match K.sg_bind_contraction_leaf target slice_comps powers normals (K.SgReqWideTmaRne (grid, half)) with
          | Some (K.SgPlanWidePointwise (plan, _)) ->
            let discarded = [plan.K.gfw_intermediate] in
            check_discarded_liveness target coq_prog discarded retained_serial_lazy retained_native_coq slice_ids;
            if not (K.gfr_caller_check plan values entries) then
              Program.fail_diag ~stages:(Some slice_ids) ~code:"template_refused" ~detail:"Coq gfr_caller_check refused" "gfr_caller_check refused";
            let (lbl, text_opt), maps =
              if local_tma then K.gfr_labelled_native_local_tma plan unroll
              else K.gfr_labelled_native_with_operand_ring plan wide_store col_first unroll reg_ring
            in
            let text = match text_opt with
              | Some t ->
                let s = Coq_conv.native_string t in
                (match lbl with
                 | K.WcrClusterAsyncSyncProved ->
                   register_proved_launch s "Kcert.Core.WgmmaClusterRneCompositeEmission.gfr_labelled_native_cluster_proved"
                 | K.WcrAsyncSyncProved ->
                   register_proved_launch s "Kcert.Core.WgmmaClusterRneCompositeEmission.gfr_labelled_native_local_proved"
                 | K.WcrLegacy -> refuse_legacy ~stages:slice_ids "wide_tma_rne");
                s
              | None -> Program.fail_diag ~stages:(Some slice_ids) ~code:"template_refused" ~detail:"Coq gfr_native refused" "gfr_native refused"
            in
            register_caller_checker plan_key bt (fun vs es -> K.gfr_caller_check plan vs es);
            let args = K.gfw_arguments plan in
            let abi = ["pointer"; "pointer"; "pointer"; "index64"; "index64"] @ List.map (fun _ -> "pointer") plan.K.gfw_reads @ List.map (fun _ -> "tensormap") maps in
            let tm = wg_tensor_maps_json ~element:"tf32-rne" (List.length args) maps in
            let entry = if Option.is_some op_stages then K.gfr_register_ring_entry else K.gfr_entry in
            let st_out = make_native_launch_stage
              ~id:(name_at 0 "wide_tma_rne") ~entry:(Coq_conv.native_string entry)
              ~policy:pol ~relation:"tf32-rne-wgmma-wide-output-budget/v1"
              ~family ~variant:v ~device_premises:["h100_mma_tf32_numerical_conformance"]
              ~grid:plan.K.gfw_gemm.K.wwp_grid ~block:(K.wd_rne_threads plan.K.gfw_gemm) ~smem:0
              ~bt ~coq_args:args ~written_bufs:[plan.K.gfw_output] ~abi
              ~tensor_maps:(Some tm) ~tensor_map_passing:(Some "grid-constant")
              ~emission:text ~discarded ~plan_key ~source_identities ~params ()
            in
            [st_out]
          | _ -> Program.fail_diag ~stages:(Some slice_ids) ~code:"template_refused" ~detail:"Coq gfr_bind refused" "gfr_bind refused")

       | "fused_leaf" ->
         let pol = check_policy "tf32-rne/v1" in
         let grid = pint "grid" 132 and leaves = pint "leaf_columns" 128 and order = pint_list "step_order" in
         (match K.sg_bind_contraction_leaf target slice_comps powers normals (K.SgReqFusedLeaf (grid, leaves, order)) with
          | Some (K.SgPlanFusedLeaf plan) ->
            let discarded = [plan.K.gr_dropped] in
            check_discarded_liveness target coq_prog discarded retained_serial_lazy retained_native_coq slice_ids;
            if not (K.gr_caller_live_check target plan (Lazy.force retained_serial_lazy) values entries) then
              Program.fail_diag ~stages:(Some slice_ids) ~code:"template_refused" ~detail:"Coq gr_caller_live_check refused" "gr_caller_live_check refused";
            let (lbl, text_opt), maps = K.gr_labelled_native plan in
            let text = match text_opt with
              | Some t ->
                let s = Coq_conv.native_string t in
                (match lbl with
                 | K.WcrClusterAsyncSyncProved | K.WcrAsyncSyncProved ->
                   register_proved_launch s "Kcert.Core.WgmmaClusterRneCompositeEmission.gr_labelled_native_cluster_proved"
                 | K.WcrLegacy -> refuse_legacy ~stages:slice_ids "fused_leaf");
                s
              | None -> Program.fail_diag ~stages:(Some slice_ids) ~code:"template_refused" ~detail:"Coq gr_native refused" "gr_native refused"
            in
            register_caller_checker plan_key bt (fun vs es -> K.gr_caller_live_check target plan (Lazy.force retained_serial_lazy) vs es);
            let args = K.gr_arguments plan in
            let abi = ["pointer"; "pointer"; "pointer"; "index64"; "index64"] @ List.map (fun _ -> "pointer") plan.K.gr_reads @ List.map (fun _ -> "tensormap") maps in
            let tm = wg_tensor_maps_json ~element:"tf32-rne" (List.length args) maps in
            let st_out = make_native_launch_stage
              ~id:(name_at 0 "fused_leaf") ~entry:(Coq_conv.native_string K.gr_entry)
              ~policy:pol ~relation:"tf32-rne-wgmma-wide-output-budget/v1"
              ~family ~variant:v ~device_premises:["h100_mma_tf32_numerical_conformance"]
              ~grid:plan.K.gr_gemm.K.wwp_grid ~block:384 ~smem:0
              ~bt ~coq_args:args ~written_bufs:[plan.K.gr_output] ~abi
              ~tensor_maps:(Some tm) ~tensor_map_passing:(Some "grid-constant")
              ~emission:text ~discarded ~plan_key ~source_identities ~params ()
            in
            [st_out]
          | _ -> Program.fail_diag ~stages:(Some slice_ids) ~code:"template_refused" ~detail:"Coq gr_bind refused" "gr_bind refused")

       | "compact_volume" ->
         let pol = check_policy "a100-tf32-mma/v1" in
         (match K.sg_bind_contraction_leaf target slice_comps powers normals K.SgReqCompactVolume with
          | Some (K.SgPlanCompactVolume plan) ->
            if not (K.cvb_caller_check plan values entries) then
              Program.fail_diag ~stages:(Some slice_ids) ~code:"template_refused" ~detail:"Coq cvb_caller_check refused" "cvb_caller_check refused";
            register_caller_checker plan_key bt (fun vs es -> K.cvb_caller_check plan vs es);
            let n_phases = List.length plan.K.cvb_phases in
            let phase_adms = List.filteri (fun i _ -> i < n_phases) slice_adms in
            let tail_adm = List.nth slice_adms n_phases in
            let phase_out = List.mapi (fun i ((a, comp, binds), pstage) ->
              let ph = pstage.K.cvb_phase_plan in
              let lbl, text_opt = K.cvb_emit_phase_labelled target comp pstage in
              let text = match text_opt with
                | Some t ->
                  let s = Coq_conv.native_string t in
                  (match lbl with
                   | K.CvbConvProved -> register_proved_launch s "Kcert.Core.WgmmaConvCompositeEmission.cvb_emit_phase_labelled_proved"
                   | K.CvbLegacy -> refuse_legacy ~stages:slice_ids "compact_volume");
                  s
                | None -> Program.fail_diag ~stages:(Some slice_ids) ~code:"template_refused" ~detail:"Coq cvb_emit_phase refused" "cvb_emit_phase refused"
              in
              let st_c = List.nth coq_prog.K.pp_stages (start_idx + i) in
              let w_bufs = Rewrites.stage_arg_bufs st_c st_c.K.psc_writes in
              let maps = K.wcvc_maps ph in
              let abi = List.map (function K.PipelineArgument b when b < bt.Rewrites.bt_num_bufs -> "pointer" | _ -> "index64") binds
                        @ List.map (fun _ -> "tensormap") maps in
              let entry = J.field_s "entry_point" a.Program.description in
              let tm = conv_tensor_maps_json (List.length binds) maps in
              make_native_launch_stage
                ~id:(name_at i ("compact_phase_" ^ string_of_int i)) ~entry
                ~policy:pol ~relation:"a100-tf32-mma/v1"
                ~family ~variant:v ~device_premises:["h100_mma_tf32_numerical_conformance"]
                ~grid:(ph.K.wcp_grid / 2) ~block:ph.K.wcp_block ~smem:0
                ~bt ~coq_args:binds ~written_bufs:w_bufs ~abi ~tensor_maps:tm
                ~emission:text ~discarded:[] ~plan_key ~source_identities ~params ()
            ) (List.combine phase_adms plan.K.cvb_phases) in
            let (ta, tail_comp, tail_binds) = tail_adm in
            let fin_text = match K.cvb_emit_finish target tail_comp plan.K.cvb_finish_plan with
              | Some t ->
                let s = Coq_conv.native_string t in
                register_proved_launch s "Kcert.Core.CompactVolumeChannelNwpEmission.vcc_nwp_emit_separate_sound";
                s
              | None -> Program.fail_diag ~stages:(Some slice_ids) ~code:"template_refused" ~detail:"Coq cvb_emit_finish refused" "cvb_emit_finish refused"
            in
            let tail_c = List.nth coq_prog.K.pp_stages (start_idx + n_phases) in
            let tail_w = Rewrites.stage_arg_bufs tail_c tail_c.K.psc_writes in
            let fin_abi = List.map (function K.PipelineArgument b when b < bt.Rewrites.bt_num_bufs -> "pointer" | _ -> "index64") tail_binds in
            let fin_entry = J.field_s "entry_point" ta.Program.description in
            let fin_out = make_native_launch_stage
              ~id:(name_at n_phases "compact_finish") ~entry:fin_entry
              ~policy:"exact" ~relation:"bitwise/v1"
              ~family ~variant:v ~device_premises:[]
              ~grid:32768 ~block:256 ~smem:16640
              ~bt ~coq_args:tail_binds ~written_bufs:tail_w ~abi:fin_abi ~tensor_maps:None
              ~emission:fin_text ~discarded:[] ~plan_key ~source_identities ~params ()
            in
            phase_out @ [fin_out]
          | _ -> Program.fail_diag ~stages:(Some slice_ids) ~code:"template_refused" ~detail:"Coq cvb_bind_volume refused" "cvb_bind_volume refused")

       | other ->
         Program.fail_diag ~stages:(Some slice_ids) ~code:"unsupported_variant"
           ~detail:("Unsupported contraction.strided_leaf variant: " ^ other) "unsupported variant")

    | "attention.fused_online_sdpa" ->
      if profile <> "h100@v0" && profile <> "a100@v0" then
        Program.fail_diag ~stages:(Some slice_ids) ~code:"template_refused"
          ~detail:("Subgraph family '" ^ family ^ "' requires a100@v0 or h100@v0 profile (got " ^ profile ^ ")")
          ~extra:[("family", J.String family); ("reason", J.String "requires_ampere_or_hopper")]
          "subgraph lowering requires a100@v0 or h100@v0";
      (* The caller checker captures retained writes, public buffer positions and the source contract. *)
      let plan_key = Coq_conv.content_hash (plan_key ^ slice_key ^ string_of_int start_idx) in
      let pruned = variant = "strict_warp" || variant = "tf32_mma_pruned" in
      let use_mma = variant = "tf32_mma" || variant = "tf32_mma_pruned" in
      let warp_scratch = use_mma || pruned in
      let strict = variant = "strict" || variant = "strict_warp" in
      let round_qk = use_mma || variant = "tf32_qk" in
      let wide = pbool "wide_inputs" false in
      let norm_inputs = pbool "norm_inputs" false in
      let value_power = Coq_conv.zi (if norm_inputs then 2 else 0) in
      let required = if norm_inputs then
          (if use_mma then "tf32-mma-norm-fused-online-sdpa/v1" else "fp32-norm-fused-online-sdpa/v1")
        else if use_mma then "tf32-mma-fused-online-sdpa/v1"
        else if round_qk && wide then "tf32-rna-fused-online-sdpa-wide/v1"
        else if round_qk then "tf32-rna-fused-online-sdpa/v1" else "fp32-fused-online-sdpa/v1" in
      if req_policy <> None && req_policy <> Some required then
        Program.fail_diag ~stages:(Some slice_ids) ~code:"policy_not_allowed"
          ~detail:"Fused SDPA requires its signed-output numerical budget" "SDPA policy mismatch";
      let pol = check_policy required in
      let refused () = Program.fail_diag ~stages:(Some slice_ids) ~code:"template_refused"
          ~detail:"SDPA source bodies, dataflow, operand range, activity or geometry refused" "SDPA binding refused" in
      let pairs, length, dim = pint "pairs" 0, pint "length" 0, pint "dim" 0 in
      let p, l, d = Coq_conv.zi pairs, Coq_conv.zi length, Coq_conv.zi dim in
      if pbool "source_tf32" false && List.length slice_jsons <> 6 then refused ();
      if norm_inputs && (List.length slice_jsons <> 6 || not (strict || use_mma)) then refused ();
      if pruned && not (K.sdpa_warp_capacity target (List.hd slice_comps) d) then refused ();
      let emit scale causal packed mask original =
        if pruned then K.sdpa_warp_labelled_text p l d scale causal packed use_mma mask else original () in
      let inputs, out, discarded, coq_args, (sdpa_lbl, emission), grid, _smem, power, check_shape, check_words, mask_reads =
        match slice_jsons, slice_comps with
        | [_;_;_;pv], components when (strict || round_qk) &&
              not (pbool "causal" false) && pint_opt "scale_word" = None ->
          let vp, _ = Rewrites.extract_value_premises_for_stage prog_json pv in
          (match K.sdpa_bind target components powers vp normals wide use_mma p l d with
           | None -> refused ()
           | Some plan ->
             let dead = K.sdpa_discarded plan in
             check_discarded_liveness target coq_prog dead retained_serial_lazy retained_native_coq slice_ids;
             [plan.K.sdpa_q;plan.K.sdpa_k;plan.K.sdpa_v], plan.K.sdpa_out, dead,
             K.sdpa_arguments plan, emit None false true false (fun () -> K.sdpa_labelled_emission round_qk use_mma plan), K.sdpa_grid plan,
             K.sdpa_bytes warp_scratch plan, K.sdpa_input_power wide d None,
             K.sdpa_caller_check target plan (Lazy.force retained_serial_lazy), (fun _ _ -> true), [])
        | [_;_;_;_;_;pv], components when (strict || round_qk) && length = 512 &&
              pbool "causal" false && pint_opt "scale_word" <> None ->
          let scale = Coq_conv.zi (pint "scale_word" 0) in
          let vp, _ = Rewrites.extract_value_premises_for_stage prog_json pv in
          (match K.sdpa_gpt_bind target components powers vp normals wide use_mma (pbool "source_tf32" false) norm_inputs p d scale with
           | None -> refused ()
           | Some plan ->
             let mask = plan.K.gpt_mask in
             let buffers = [plan.K.gpt_q; plan.K.gpt_k; plan.K.gpt_v; plan.K.gpt_o] in
             let active = K.PipelineIndex (Coq_conv.zi (pairs*length)) in
             let arguments = List.map (fun b -> K.PipelineArgument b) buffers @ [active; K.PipelineArgument mask] in
             let dead = K.sdpa_gpt_discarded plan in
             check_discarded_liveness target coq_prog dead retained_serial_lazy retained_native_coq slice_ids;
             [plan.K.gpt_q;plan.K.gpt_k;plan.K.gpt_v], plan.K.gpt_o, dead, arguments,
             emit (Some scale) true true true (fun () -> K.sdpa_gpt_labelled_text p d scale round_qk use_mma), pairs*(length/64),
             Int64.to_int (Coq_conv.int64_of_z (K.sdpa_shared_bytes warp_scratch d)), (if norm_inputs then Coq_conv.zi 2 else K.sdpa_input_power wide d (Some scale)),
             K.sdpa_gpt_caller target plan (Lazy.force retained_serial_lazy), K.sdpa_gpt_mask_caller target plan, [mask])
        | [_], [c] when strict || round_qk ->
          let scale = Option.map Coq_conv.zi (pint_opt "scale_word") in
          (match K.sdpa_scalar_bind target c powers normals wide use_mma p l d scale (pbool "causal" false) with
           | None -> refused ()
           | Some plan ->
             [plan.K.sdpa_sq;plan.K.sdpa_sk;plan.K.sdpa_sv], plan.K.sdpa_so, [],
             K.sdpa_sargs plan, emit scale plan.K.sdpa_scausal false false (fun () -> K.sdpa_scalar_labelled_emission round_qk use_mma plan),
             pairs*((length+63)/64), Int64.to_int (Coq_conv.int64_of_z (K.sdpa_shared_bytes warp_scratch d)),
             K.sdpa_input_power wide d scale, K.sdpa_scalar_caller plan, (fun _ _ -> true), [])
        | _ -> refused () in
        let precedes = List.filteri (fun i _ -> i < start_idx) (List.combine (Lazy.force admitted_opts_lazy) coq_prog.K.pp_stages) in
        let stable values entries = List.for_all (fun (admission, stage) ->
          let writes = match admission with
          | Some (_, c, _) -> K.component_store_pipeline_args target c
          | None -> Some stage.K.psc_writes in
          match writes with
          | None -> false
          | Some ws -> List.for_all (fun w -> List.for_all (fun v ->
                K.gr_dead_binding values entries v (K.PipelineArgument w)) (inputs @ mask_reads)) ws) precedes in
        let permitted values entries arg access =
          match K.argument_view values arg with
          | None -> false
          | Some view -> (match K.listed_memory entries view.K.view_allocation with
              | None -> false | Some alloc -> access alloc) in
        let caller values entries =
          check_shape values entries &&
          stable values entries &&
          List.for_all (fun v -> permitted values entries v (fun a -> a.K.allocation_readable)) (inputs @ mask_reads) &&
          permitted values entries out (fun a -> a.K.allocation_writable) in
        if not (caller values entries) then
          Program.fail_diag ~stages:(Some slice_ids) ~code:"template_refused"
            ~detail:"SDPA allocation extents, separation or retained scratch liveness refused" "sdpa_caller_check refused";
        let clauses = List.map2 (fun arg power ->
            {K.premise_argument=arg; K.premise_magnitude_power=power}) inputs [power; power; value_power] in
        register_caller_checker plan_key bt (fun values entries ->
          caller values entries && check_words values entries &&
          (not norm_inputs || K.sdpa_norm_caller target p l d (List.nth inputs 0) (List.nth inputs 1) values entries) &&
          K.source_api_value_premises_check target values entries clauses &&
          (not use_mma || K.source_api_normal_premises_check target values entries [List.nth inputs 0;List.nth inputs 1]));
        let emission_str = Coq_conv.native_string emission in
        (match sdpa_lbl with
         | K.SdpcAsyncSyncProved -> register_proved_launch emission_str "Kcert.Core.FusedSdpaCompositeEmission.sdpa_emit_proved"
         | K.SdpcLegacy -> refuse_legacy ~stages:slice_ids "fused_online_sdpa");
        [make_native_launch_stage ~id:(name_at 0 "fused_online_sdpa") ~entry:"fused_online_sdpa" ~policy:pol ~relation:pol
           ~family ~variant ~device_premises:(if use_mma then
             (if profile = "a100@v0" then ["a100_mma_tf32_numerical_conformance";"mma_tf32_native_responds"]
              else ["h100_mma_tf32_numerical_conformance";"h100_mma_tf32_native_responds"])
             else [])
           ~grid ~block:64 ~smem:0
           ~bt ~coq_args ~written_bufs:[out]
           ~abi:(["pointer";"pointer";"pointer";"pointer";"index64"] @ List.map (fun _ -> "pointer") mask_reads) ~tensor_maps:None
           ~emission:emission_str ~discarded ~plan_key ~source_identities ~params ()]

    | "attention.online_softmax" ->
      let mode = pstr "mode" "row" in
      if mode <> "row" then
        Program.fail_diag ~stages:(Some slice_ids) ~code:"unsupported_variant"
          ~detail:("attention.online_softmax mode '" ^ mode ^ "' is scheduled for Phase 4; Phase 3 supports mode='row'")
          ~extra:[("family", J.String family); ("mode", J.String mode)]
          "unsupported attention.online_softmax mode";
      (* The caller checker captures the buffer positions and the retained stages. *)
      let plan_key = Coq_conv.content_hash (plan_key ^ slice_key ^ string_of_int start_idx) in
      let required = Coq_conv.native_string K.online_softmax_policy_name in
      let pol = check_policy required in
      if pol <> required then
        Program.fail_diag ~stages:(Some slice_ids) ~code:"policy_not_allowed"
          ~detail:("attention.online_softmax is accepted only under policy '" ^ required ^ "' (got '" ^ pol ^ "')")
          ~extra:[("required_policy", J.String required); ("policy", J.String pol)]
          ("policy not allowed: " ^ pol);
      let kind_str = pstr "kind" "softmax" in
      let kind = match kind_str with
        | "softmax" -> K.SoftmaxRows
        | "logsumexp" -> K.LogSumExpRows
        | "log_softmax" -> K.LogSoftmaxRows
        | other -> Program.fail_diag ~stages:(Some slice_ids) ~code:"invalid_params" ~detail:("Unknown online_softmax kind: " ^ other) "invalid online_softmax kind"
      in
      let exp_str = pstr "exp_profile" "fp32-exp-approx/v1" in
      let exp = match exp_str with
        | "fp32-exp-approx/v1" -> K.DeclaredExpApprox
        | "fp32-exp-software/v2" -> K.DeclaredExpSoftware
        | other -> Program.fail_diag ~stages:(Some slice_ids) ~code:"invalid_params" ~detail:("Unknown online_softmax exp_profile: " ^ other) "invalid online_softmax exp"
      in
      let rows = pint "rows" 0 and width = pint "width" 0 in
      let steps = pint "steps" 1 and lanes = pint "lanes" 32 and rows2 = pint "rows2" 1 in
      let os_req = {
        K.request_kind = kind;
        request_exp = exp;
        request_rows = Coq_conv.zi rows;
        request_width = Coq_conv.zi width;
        request_steps = Coq_conv.zi steps;
        request_lanes = Coq_conv.zi lanes;
        request_rows2 = Coq_conv.zi rows2;
      } in
      (* Tree validation, slice binding, scratch liveness, launch check and kernel text are one
         extracted decision (numerics/registry/OnlineSoftmaxKernel.v). *)
      let retained = Lazy.force retained_serial_lazy in
      (match K.online_softmax_kernel target coq_prog slice_comps retained retained_native_coq os_req values entries with
       | K.OnlineKernelRefused reason ->
         let rname = Coq_conv.native_string reason in
         Program.fail_diag ~stages:(Some slice_ids) ~code:"template_refused"
           ~detail:("Coq online_softmax_kernel refused the slice or parameters: " ^ rname)
           ~extra:[("family", J.String family); ("reason", J.String rname)]
           ("online_softmax_kernel refused: " ^ rname)
       | K.OnlineKernel (plan, schedule, text) ->
         let emission = Coq_conv.native_string text in
         register_proved_launch emission "Kcert.Core.OnlineSoftmaxNwpEmission.os_nwp_emit_sound";
         register_caller_checker plan_key bt (fun vs es -> K.os_caller_check target plan retained vs es);
         [make_native_launch_stage
            ~id:(name_at 0 ("online_" ^ kind_str)) ~entry:(Coq_conv.native_string (K.os_entry plan))
            ~policy:pol ~relation:pol ~family ~variant:"row" ~device_premises:[]
            ~grid:plan.K.os_rows ~block:(K.os_block schedule) ~smem:(K.os_shared_bytes schedule)
            ~bt ~coq_args:(K.os_arguments plan) ~written_bufs:[plan.K.os_output]
            ~abi:["pointer"; "pointer"; "index64"] ~tensor_maps:None
            ~emission ~discarded:(K.os_discarded plan) ~plan_key ~source_identities ~params ()])

    | "reduction.cta_row_reduce" ->
      (* Coq decides the slice, the live outputs, the kernel and the caller check. The fold order
         always changes, so a request for any other policy (including `exact`) is refused. *)
      (* The caller checker captures this slice's buffer positions. *)
      let plan_key = Coq_conv.content_hash (plan_key ^ slice_key ^ string_of_int start_idx) in
      let required = "fp32-reassociated-stats/v1" in
      (match req_policy with
       | Some p when p <> required ->
         Program.fail_diag ~stages:(Some slice_ids) ~code:"template_refused"
           ~detail:("reduction.cta_row_reduce reassociates the row fold and only lowers under " ^ required ^ " (got " ^ p ^ ")")
           ~extra:[("family", J.String family); ("reason", J.String "reassociated_order"); ("required_policy", J.String required)]
           "cta_row_reduce policy refused"
       | _ -> ());
      let pol = check_policy required in
      let refuse reason detail =
        Program.fail_diag ~stages:(Some slice_ids) ~code:"template_refused" ~detail
          ~extra:[("family", J.String family); ("reason", J.String reason)] ("cta_row_reduce refused: " ^ reason) in
      let positive k def =
        let v = pint k def in
        if v < 1 || v > 1024 then
          Program.fail_diag ~stages:(Some slice_ids) ~code:"invalid_params"
            ~detail:(Printf.sprintf "%s must be between 1 and 1024 (got %d)" k v) "invalid row reduction schedule";
        v in
      let request = {
        K.rrq_warps = positive "warps" 1;
        rrq_vector = positive "vector_width" 1;
        rrq_rows_per_block = positive "rows_per_block" 1;
      } in
      let scaled = List.map (fun (slot, p, stride) ->
        (slot, (bt.Rewrites.bt_num_bufs + p, Coq_conv.z_of_int64 stride))) (bt.Rewrites.bt_scaled_list ()) in
      (match K.sg_bind_row_reduce target coq_prog scaled slice_comps (Lazy.force retained_serial_lazy)
               retained_native_coq request with
       | None -> refuse "rr_bind_refused" "Coq sg_bind_row_reduce refused the slice or its schedule"
       | Some plan ->
         if K.rr_fused plan <> (k_len > 1) then refuse "rr_bind_refused" "slice arity mismatch";
         let discarded = K.rr_discarded plan in
         check_discarded_liveness target coq_prog discarded retained_serial_lazy retained_native_coq slice_ids;
         if not (K.rr_caller_check plan values entries) then
           refuse "rr_caller_check_refused" "Coq rr_caller_check refused witness activity, alignment, extents or separation";
         let emission = match K.rr_nwp_emit target plan with
           | Some text ->
             let s = Coq_conv.native_string text in
             register_proved_launch s "Kcert.Core.CtaRowReduceNwpEmission.rr_nwp_emit_sound";
             s
           | None -> refuse "rr_emission_refused" "Coq rr_nwp_emit refused emission" in
         register_caller_checker plan_key bt (K.rr_caller_check plan);
         let coq_args = K.rr_arguments plan in
         let abi = List.map (function
           | K.PipelineArgument b when b < bt.Rewrites.bt_num_bufs -> "pointer"
           | _ -> "index64") coq_args in
         [make_native_launch_stage
            ~id:(name_at 0 (List.nth slice_ids (k_len - 1)))
            ~entry:(Coq_conv.native_string K.rr_entry) ~policy:pol ~relation:pol
            ~family ~variant ~device_premises:[]
            ~grid:(K.rr_grid plan) ~block:(K.rr_block plan) ~smem:(K.rr_nwp_shared_bytes plan)
            ~bt ~coq_args ~written_bufs:(K.rr_written plan) ~abi ~tensor_maps:None
            ~emission ~discarded ~plan_key ~source_identities ~params ()])

    | "tile.compile" ->
      let req_pol = match req_policy with Some p -> p | None -> "bounded" in
      if req_pol <> "exact" && req_pol <> "bounded" then
        Program.fail_diag ~stages:(Some slice_ids) ~code:"policy_not_allowed"
          ~detail:("tile.compile supports only 'exact' or 'bounded' numerical policy (got '" ^ req_pol ^ "')")
          ~extra:[("family", J.String "tile.compile"); ("policy", J.String req_pol)]
          ("unsupported tile.compile policy: " ^ req_pol);
      let pol = check_policy req_pol in
      let tile_bool k def =
        match J.optional k params with
        | Some (J.Bool b) -> b
        | Some (J.Integer n) -> n <> 0L
        | _ -> def
      in
      let tile_opt_z k =
        match J.optional k params with
        | None | Some J.Null -> None
        | Some (J.Integer n) -> Some (Coq_conv.z_of_int64 n)
        | Some _ ->
          Program.fail_diag ~stages:(Some slice_ids) ~code:"invalid_params"
            ~detail:(k ^ " must be an integer or null") "invalid tile schedule parameter"
      in
      let superblock_m = pint "superblock_m" 1 in
      let superblock_n = pint "superblock_n" 1 in
      let psum_banks = pint "psum_banks" 1 in
      if superblock_m < 1 || superblock_n < 1 || psum_banks < 1 || psum_banks > 8 then
        Program.fail_diag ~stages:(Some slice_ids) ~code:"invalid_params"
          ~detail:"tile.compile requires superblock_m >= 1, superblock_n >= 1, and 1 <= psum_banks <= 8"
          "invalid tile schedule bounds";
      let double_buffer = tile_bool "double_buffer" false in
      let hoist_readonly = tile_bool "hoist_readonly" false in
      let dual_engine_split = tile_opt_z "dual_engine_split" in
      let offload_ve_to_se = tile_bool "offload_ve_to_se" false in
      let pack_128 = tile_bool "pack_128" false in
      let fuse_exp_scale = tile_bool "fuse_exp_scale" false in
      let spmd_lnc2 = tile_bool "spmd_lnc2" false in
      let fp8_double_row = tile_bool "fp8_double_row" false in
      let sbuf_ssa_unpin = tile_bool "sbuf_ssa_unpin" false in
      let default_sym = name_at 0 (List.nth slice_ids (k_len - 1)) in
      let sym = pstr "symbol" default_sym in
      let sched = K.mk_tile_schedule_spec
        (Coq_conv.nat superblock_m) (Coq_conv.nat superblock_n) double_buffer
        (Coq_conv.nat psum_banks) hoist_readonly dual_engine_split
        offload_ve_to_se pack_128 fuse_exp_scale spmd_lnc2 fp8_double_row sbuf_ssa_unpin
      in
      let symbols_obj = J.get "symbols" prog_json in
      let seen_syms = Hashtbl.create 8 in
      let norm_funcs = List.filter_map (fun st_json ->
        let s = J.field_s "symbol" st_json in
        if Hashtbl.mem seen_syms s then None
        else begin
          Hashtbl.replace seen_syms s ();
          let clean_src = Program.strip_kdsl_id (J.get s symbols_obj) in
          let (_, _, fn) = Program.source_of_json clean_src in
          Some { fn with K.function_symbol = Coq_conv.coq_string s }
        end
      ) slice_jsons in
      let all_bufs = Array.of_list (J.array (J.get "buffers" prog_json)) in
      let live_set = Hashtbl.create 16 in
      let rec mark_live depth b_idx =
        if depth > 0 && b_idx >= 0 && b_idx < Array.length all_bufs then begin
          Hashtbl.replace live_set b_idx ();
          let b = all_bufs.(b_idx) in
          if J.field_s "kind" b = "subview" then
            mark_live (depth - 1) (J.field_int "base" b)
        end
      in
      let rec buf_is_public depth b_idx =
        if depth <= 0 || b_idx < 0 || b_idx >= Array.length all_bufs then true
        else
          let b = all_bufs.(b_idx) in
          match J.field_s "kind" b with
          | "public" -> true
          | "subview" -> buf_is_public (depth - 1) (J.field_int "base" b)
          | _ -> false
      in
      Array.iteri (fun b_idx _ ->
        if buf_is_public 16 b_idx then mark_live 16 b_idx
      ) all_bufs;
      List.iteri (fun i st ->
        if i < start_idx || i >= start_idx + k_len then begin
          let st_args = Array.of_list (J.array (J.get "args" st)) in
          List.iter (fun pos ->
            if pos >= 0 && pos < Array.length st_args then
              let arg = st_args.(pos) in
              if J.field_s "kind" arg = "buffer" then
                mark_live 16 (J.field_int "buf" arg)
          ) (List.map J.int (J.array (J.get "reads" st)))
        end
      ) all_stages;
      let live_after_slice =
        Hashtbl.fold (fun b () acc -> b :: acc) live_set []
        |> List.sort compare
      in
      (match K.compile_verified_tile_slice target (Coq_conv.coq_string pol) sched
               (Coq_conv.coq_string sym) coq_prog norm_funcs indices live_after_slice with
       | None ->
         let is_tile_profile =
           profile = "trn1@v0" || profile = "trn2@v0" || profile = "tpu_v5e@v0" || profile = "tpu_v6e@v0"
         in
         let reason, detail =
           if not is_tile_profile then
             "non_tile_profile",
             "tile.compile requires a Trainium (trn1@v0, trn2@v0) or TPU (tpu_v5e@v0, tpu_v6e@v0) profile (got " ^ profile ^ ")"
           else if profile = "trn1@v0" && (spmd_lnc2 || fp8_double_row) then
             "requires_trn2",
             "tile.compile schedule flags spmd_lnc2/fp8_double_row require trn2@v0 (rejected on trn1@v0)"
           else if (profile = "tpu_v5e@v0" || profile = "tpu_v6e@v0") && (spmd_lnc2 || fp8_double_row) then
             "trn2_flags_on_tpu",
             "tile.compile Trainium2 flags spmd_lnc2/fp8_double_row are illegal on TPU profile " ^ profile
           else if pol = "exact" then
             "exact_policy_or_pattern_refused",
             "Coq compile_verified_tile_slice refused slice under policy 'exact' (contains non-exact/systolic/approximate ops, live intermediate, or unsupported scf.for body)"
           else
             "tile_compile_refused",
             "Coq compile_verified_tile_slice refused slice (unsupported scf.for body, illegal schedule/scratchpad bounds, or live intermediate buffer)"
         in
         Program.fail_diag ~stages:(Some slice_ids) ~code:"template_refused" ~detail
           ~extra:[("family", J.String "tile.compile"); ("profile", J.String profile);
                   ("policy", J.String pol); ("reason", J.String reason)]
           ("tile.compile refused: " ^ reason)
       | Some art ->
         let backend = Coq_conv.native_string (K.cta_backend art) in
         let ext = Coq_conv.native_string (K.cta_artifact_ext art) in
         let code = Coq_conv.native_string (K.cta_code art) in
         let manifest = Coq_conv.native_string (K.cta_manifest_json art) in
         let art_pol = Coq_conv.native_string (K.cta_policy art) in
         let dev_premises = List.map Coq_conv.native_string (K.cta_premises art) in
         let discarded = K.cta_discarded_bufs art in
         let arg_bufs = K.cta_arg_bufs art in
         let write_bufs = K.cta_write_bufs art in
         check_discarded_liveness target coq_prog discarded retained_serial_lazy retained_native_coq slice_ids;
         let theorem =
           if art_pol = "exact" then
             "Kcert.Numerics.output.TileNativeRefinement.compile_verified_tile_slice_exact_refinement"
           else if backend = "neuron-nki" then
             "Kcert.Numerics.output.TileNativeRefinement.compile_verified_tile_slice_nki_refinement"
           else
             "Kcert.Numerics.output.TileNativeRefinement.compile_verified_tile_slice_mosaic_refinement"
         in
         let assurance_label = if art_pol = "exact" then "proved" else "backend-proved" in
         register_proved_launch ~label:assurance_label code theorem;
         let scalar_positions = K.cta_scalar_arg_positions art in
         let scalar_coq_args, scalar_abi =
           if scalar_positions = [] then ([], [])
           else
             match slice_jsons with
             | [st_json] ->
               let st_args = Array.of_list (J.array (J.get "args" st_json)) in
               let resolved = List.map (fun pos ->
                 if pos < 0 || pos >= Array.length st_args then
                   Program.fail_diag ~stages:(Some slice_ids) ~code:"template_refused"
                     ~detail:(Printf.sprintf "tile.compile scalar parameter sp_%d out of range for stage args" pos)
                     "tile.compile scalar parameter ABI mismatch";
                 let arg = st_args.(pos) in
                 if J.field_s "kind" arg <> "float" then
                   Program.fail_diag ~stages:(Some slice_ids) ~code:"template_refused"
                     ~detail:(Printf.sprintf "tile.compile scalar parameter sp_%d is not a float stage argument" pos)
                     "tile.compile scalar parameter ABI mismatch";
                 let pub_p = J.field_int "param" arg in
                 (K.PipelineArgument (bt.Rewrites.bt_num_bufs + pub_p), "f32")
               ) scalar_positions in
               List.split resolved
             | _ ->
               Program.fail_diag ~stages:(Some slice_ids) ~code:"template_refused"
                 ~detail:"tile.compile scalar float parameters are only supported on single-stage slices"
                 "tile.compile scalar parameter ABI mismatch"
         in
         let coq_args = List.map (fun b -> K.PipelineArgument b) arg_bufs @ scalar_coq_args in
         let abi = List.map (fun _ -> "pointer") arg_bufs @ scalar_abi in
         let grid_cores = max 1 (Int64.to_int (Coq_conv.int64_of_z (K.cta_lnc_cores art))) in
         let default_variant = if backend = "neuron-nki" then "nki_beta2" else "mosaic_mlir" in
         let relation = if art_pol = "exact" then "exact" else "backend-refinement/v1" in
         let nki_source = if backend = "neuron-nki" then Some code else None in
         let mosaic_source = if backend = "mosaic-tpu" then Some code else None in
         let plan_key = Coq_conv.content_hash (
           "tile.compile:" ^ profile ^ ":" ^ backend ^ ":" ^ art_pol ^ ":" ^ sym ^ ":" ^ code
         ) in
         register_caller_checker plan_key bt (fun vs es ->
           let seen = Hashtbl.create (List.length arg_bufs) in
           List.for_all (fun b ->
             match List.nth_opt vs b with
             | Some (K.FloatingMemrefBinding (_, d)) | Some (K.MemrefBinding d) ->
               let aid = d.K.view_allocation in
               if Hashtbl.mem seen aid then false
               else begin
                 Hashtbl.replace seen aid ();
                 List.exists (fun e -> e.K.entry_identity = aid) es
               end
             | _ -> false
           ) arg_bufs);
         [make_native_launch_stage
            ~id:default_sym
            ~entry:sym ~policy:art_pol ~relation
            ~family:"tile.compile" ~variant:(if variant <> "" then variant else default_variant)
            ~device_premises:dev_premises
            ~grid:grid_cores ~block:1 ~smem:0
            ~bt ~coq_args ~written_bufs:write_bufs ~abi ~tensor_maps:None
            ~backend:(Some backend)
            ~artifact_ext:(Some ext)
            ~nki_source ~mosaic_source
            ~lifecycle_manifest:(Some manifest)
            ~assurance_label:(Some assurance_label)
            ~theorem:(Some theorem)
            ~emission:code ~discarded ~plan_key ~source_identities ~params ()])

    | other ->
      Program.fail_diag ~stages:(Some slice_ids) ~code:"unknown_subgraph_family"
        ~detail:("Unknown subgraph lowering family: " ^ other)
        ~extra:[("family", J.String other)]
        "unknown subgraph lowering family"
  in

  let (r_start, r_end) = !replace_range in
  let take n xs =
    let rec go k l acc = if k <= 0 then List.rev acc else match l with [] -> List.rev acc | h :: t -> go (k - 1) t (h :: acc) in
    go n xs []
  in
  let post_coq_stages =
    take r_start coq_prog.K.pp_stages
    @ List.map snd lowered_pairs
    @ Rewrites.drop_tail r_end coq_prog.K.pp_stages
  in
  let post_prog = { coq_prog with K.pp_stages = post_coq_stages } in
  let post_stage_ids =
    Array.of_list (
      List.map (fun s -> J.field_s "id" s) (take r_start all_stages)
      @ List.map (fun (sj, _) -> J.field_s "id" sj) lowered_pairs
      @ List.map (fun s -> J.field_s "id" s) (Rewrites.drop_tail r_end all_stages)
    )
  in
  J.Object [
    ("ok", J.Bool true);
    ("family", J.String family);
    ("variant", J.String variant);
    ("replace_range", J.Array [J.of_int r_start; J.of_int r_end]);
    ("stages", J.Array (List.map fst lowered_pairs));
    ("dead_flags", Rewrites.dead_flags_of_prog post_prog);
    ("producers", Rewrites.producers_of_prog post_prog post_stage_ids);
  ]

(* ---- Deployment caller re-verification for native_launch stages ---- *)
let verify_native_subgraph_caller (prog_json : J.t) (st_json : J.t) (caller_json : J.t) : bool =
  let plan_key_opt, needs_checker =
    match J.optional "subgraph_binding" st_json with
    | Some sb ->
      (match J.optional "plan_key" sb with Some (J.String k) -> Some k | _ -> None),
      (J.optional "variant" sb = Some (J.String "weight_stream_rne") ||
       J.optional "family" sb = Some (J.String "contraction.tf32_mma_bmm") ||
       J.optional "family" sb = Some (J.String "attention.fused_online_sdpa") ||
       J.optional "family" sb = Some (J.String "attention.online_softmax") ||
       J.optional "family" sb = Some (J.String "reduction.cta_row_reduce") ||
       J.optional "family" sb = Some (J.String "tile.compile"))
    | None -> None, false
  in
  (* 1. If the live Coq caller-checker is in cache, run the exact Coq *_caller_check on deployment caller! *)
  let coq_ok =
    match plan_key_opt with
    | Some key ->
      (match Hashtbl.find_opt caller_check_cache key with
       | Some (checker, bt) ->
         let values, entries = build_pipeline_caller_values_entries prog_json bt caller_json in
         checker values entries
       | None -> not needs_checker)
    | None -> not needs_checker
  in
  if not coq_ok then false
  else
    (* 2. Always verify 16B alignment and buffer extent coverage for every bound pointer argument. *)
    let prog_args = Array.of_list (J.array (J.get "arguments" caller_json)) in
    let allocs = J.array (J.get "allocations" caller_json) in
    let alloc_by_id = Hashtbl.create (List.length allocs) in
    List.iter (fun a -> Hashtbl.replace alloc_by_id (J.field_int "identity" a) a) allocs;
    let buffers = Array.of_list (J.array (J.get "buffers" prog_json)) in
    let public_arity = J.field_int "public_arity" prog_json in
    let rec resolve_buf b_idx =
      let b = buffers.(b_idx) in
      match J.field_s "kind" b with
      | "public" ->
        let p = J.field_int "param" b in
        let elem = J.field_s "elem" b and ext = J.field_i64 "extent" b in
        let a = prog_args.(p) in
        let aid = J.field_int "allocation" a in
        let off = match J.optional "offset" a with Some x -> J.integer x | None -> 0L in
        (aid, elem, off, ext)
      | "internal" ->
        let aid_idx = J.field_int "alloc_id" b in
        let elem = J.field_s "elem" b and ext = J.field_i64 "extent" b in
        let pos = public_arity + aid_idx in
        if pos < Array.length prog_args then
          let a = prog_args.(pos) in
          let aid = J.field_int "allocation" a in
          let off = match J.optional "offset" a with Some x -> J.integer x | None -> 0L in
          (aid, elem, off, ext)
        else (public_arity + aid_idx, elem, 0L, ext)
      | "subview" ->
        let base = J.field_int "base" b in
        let off = J.field_i64 "offset" b and len = J.field_i64 "len" b in
        let (aid, elem, base_off, _) = resolve_buf base in
        (aid, elem, Int64.add base_off off, len)
      | k -> failwith ("unknown buffer kind: " ^ k)
    in
    let is_tile_compile =
      match J.optional "subgraph_binding" st_json with
      | Some sb -> J.optional "family" sb = Some (J.String "tile.compile")
      | None -> false
    in
    let seen_tile_aids = Hashtbl.create 8 in
    List.for_all (fun (position, arg) ->
      if J.field_s "kind" arg <> "buffer" then true
      else
        let (aid, elem, off, ext) = resolve_buf (J.field_int "buf" arg) in
        let non_alias_ok =
          if not is_tile_compile then true
          else if Hashtbl.mem seen_tile_aids aid then false
          else (Hashtbl.replace seen_tile_aids aid (); true)
        in
        if not non_alias_ok then false
        else
        match Hashtbl.find_opt alloc_by_id aid with
        | None -> false
        | Some alloc ->
          let base = J.field_i64 "base" alloc in
          let size = J.field_i64 "size" alloc in
          let eb = Program.elem_bytes elem in
          let byte_off = Int64.mul off eb in
          let byte_len = Int64.mul ext eb in
          let actual_input = match J.optional "subgraph_binding" st_json with
            | Some sb when J.optional "family" sb = Some (J.String "attention.fused_online_sdpa") ->
              let read_ids = List.map J.int (J.array (J.get "reads" st_json)) in
              not (List.mem position read_ids) ||
              (match J.optional "bytes" alloc, J.optional "buffer" alloc with
              | Some _, None | None, Some _ -> true | _ -> false)
            | _ -> true in
          actual_input && J.field_b "live" alloc
          && Int64.rem (Int64.add base byte_off) 16L = 0L
          && Int64.add byte_off byte_len <= size
    ) (List.mapi (fun position arg -> position, arg) (J.array (J.get "args" st_json)))
