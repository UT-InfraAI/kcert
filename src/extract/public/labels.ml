(* {kcert.id} operation label index, unambiguous target resolution, and deterministic
   label propagation across loop transformations and fusion. *)
module J = Coq_conv.Json

type candidate = {
  cand_id : string option;
  cand_path : int list;
  cand_op : string;
}

type index = {
  (* label -> canonical instruction path *)
  by_label : (string * int list) list;
  (* all loop paths (scf.for) in DFS pre-order *)
  loops : candidate list;
  (* all ops with path + op name *)
  ops : candidate list;
}

let empty = { by_label = []; loops = []; ops = [] }

let label_of_path idx path =
  let rec go = function
    | [] -> None
    | (lbl, p) :: rest -> if p = path then Some lbl else go rest
  in go idx.by_label

(* Build label index from a normalized stage body JSON + explicit label map. *)
let of_normalized_body ?(explicit_labels = []) (body : J.t) : index =
  let labels = ref explicit_labels in
  let loops = ref [] in
  let ops = ref [] in
  let rec walk region prefix =
    let operations = J.array (J.get "operations" region) in
    List.iteri (fun i op ->
      let path = prefix @ [i] in
      let name = J.field_s "name" op in
      let attrs = J.get "attributes" op in
      let lbl_from_attr =
        match J.optional "kcert.id" attrs with
        | Some (J.Object _ as a) ->
          (match J.optional "value" a with Some (J.String s) -> Some s | _ -> None)
        | Some (J.String s) -> Some s
        | _ -> None
      in
      let lbl =
        match lbl_from_attr with
        | Some s ->
          if not (List.mem_assoc s !labels) then labels := (s, path) :: !labels;
          Some s
        | None ->
          let rec find = function
            | [] -> None
            | (l, p) :: rest -> if p = path then Some l else find rest
          in find !labels
      in
      let cand = { cand_id = lbl; cand_path = path; cand_op = name } in
      ops := cand :: !ops;
      if name = "scf.for" then loops := cand :: !loops;
      let regions = J.array (J.get "regions" op) in
      if name = "scf.for" then
        (match regions with [r] -> walk r path | _ -> ())
      else if name = "scf.if" then
        List.iteri (fun branch r -> walk r (path @ [branch])) regions
    ) operations
  in
  walk body [];
  {
    by_label = List.rev !labels;
    loops = List.rev !loops;
    ops = List.rev !ops;
  }

(* Parse scf.for / scf.if canonical paths directly from emitted generic MLIR text
   (matches runtime/search/source_structure.py walk order). *)
let scan_emitted_loop_paths (emitted_mlir : string) : int list list =
  (* Minimal recursive descent over generic MLIR inside gpu.func body. *)
  let len = String.length emitted_mlir in
  let pos = ref 0 in
  let skip_ws () =
    let rec go () =
      while !pos < len && (let c = emitted_mlir.[!pos] in c = ' ' || c = '\n' || c = '\r' || c = '\t') do
        incr pos
      done;
      if !pos + 1 < len && emitted_mlir.[!pos] = '/' && emitted_mlir.[!pos + 1] = '/' then begin
        while !pos < len && emitted_mlir.[!pos] <> '\n' do incr pos done;
        go ()
      end
    in go ()
  in
  let skip_string () =
    incr pos; (* opening quote *)
    while !pos < len do
      let c = emitted_mlir.[!pos] in
      incr pos;
      if c = '\\' && !pos < len then incr pos
      else if c = '"' then pos := !pos + 0;
      if c = '"' then (raise Exit)
    done
  in
  let safe_skip_string () = try skip_string () with Exit -> () in
  let skip_balanced open_c close_c =
    let depth = ref 0 in
    while !pos < len do
      let c = emitted_mlir.[!pos] in
      if c = '"' then safe_skip_string ()
      else if open_c = '<' && c = '-' && !pos + 1 < len && emitted_mlir.[!pos + 1] = '>' then
        pos := !pos + 2
      else begin
        incr pos;
        if c = open_c then incr depth
        else if c = close_c then begin
          decr depth;
          if !depth = 0 then raise Exit
        end
      end
    done
  in
  let safe_skip_balanced o c = try skip_balanced o c with Exit -> () in
  let read_quoted () =
    skip_ws ();
    if !pos >= len || emitted_mlir.[!pos] <> '"' then None
    else begin
      incr pos;
      let b = Buffer.create 32 in
      let rec go () =
        if !pos >= len then Some (Buffer.contents b)
        else
          let c = emitted_mlir.[!pos] in
          incr pos;
          if c = '"' then Some (Buffer.contents b)
          else if c = '\\' && !pos < len then (Buffer.add_char b emitted_mlir.[!pos]; incr pos; go ())
          else (Buffer.add_char b c; go ())
      in go ()
    end
  in
  (* Locate "gpu.func" and step to its body region '{'. *)
  let find_substr sub start =
    let sl = String.length sub in
    let rec go i =
      if i + sl > len then None
      else if String.sub emitted_mlir i sl = sub then Some i
      else go (i + 1)
    in go start
  in
  let rec walk_region prefix acc =
    skip_ws ();
    if !pos >= len || emitted_mlir.[!pos] <> '{' then acc
    else begin
      incr pos; (* '{' *)
      skip_ws ();
      (* Optional block header ^bb0(...): *)
      if !pos < len && emitted_mlir.[!pos] = '^' then begin
        while !pos < len && emitted_mlir.[!pos] <> ':' do
          if emitted_mlir.[!pos] = '(' then safe_skip_balanced '(' ')'
          else incr pos
        done;
        if !pos < len && emitted_mlir.[!pos] = ':' then incr pos
      end;
      let idx = ref 0 in
      let acc = ref acc in
      let done_region = ref false in
      while not !done_region do
        skip_ws ();
        if !pos >= len || emitted_mlir.[!pos] = '}' then begin
          if !pos < len then incr pos;
          done_region := true
        end else begin
          let start_pos = !pos in
          (* Skip optional "%x = " result list *)
          if emitted_mlir.[!pos] = '%' then begin
            while !pos < len && emitted_mlir.[!pos] <> '=' do incr pos done;
            if !pos < len then incr pos
          end;
          let op_name = Option.value ~default:"" (read_quoted ()) in
          skip_ws ();
          if !pos < len && emitted_mlir.[!pos] = '(' then safe_skip_balanced '(' ')';
          skip_ws ();
          if !pos < len && emitted_mlir.[!pos] = '<' then safe_skip_balanced '<' '>';
          skip_ws ();
          let path = prefix @ [!idx] in
          if op_name = "scf.for" then acc := path :: !acc;
          (* Regions list: '(' region (',' region)* ')' *)
          if !pos < len && emitted_mlir.[!pos] = '(' then begin
            incr pos; (* '(' *)
            let branch = ref 0 in
            let done_regs = ref false in
            while not !done_regs do
              skip_ws ();
              if !pos >= len || emitted_mlir.[!pos] = ')' then begin
                if !pos < len then incr pos;
                done_regs := true
              end else if emitted_mlir.[!pos] = '{' then begin
                let child_prefix =
                  if op_name = "scf.for" then path
                  else if op_name = "scf.if" then path @ [!branch]
                  else path
                in
                if op_name = "scf.for" || op_name = "scf.if" then
                  acc := walk_region child_prefix !acc
                else
                  safe_skip_balanced '{' '}';
                incr branch;
                skip_ws ();
                if !pos < len && emitted_mlir.[!pos] = ',' then incr pos
              end else incr pos
            done
          end;
          skip_ws ();
          if !pos < len && emitted_mlir.[!pos] = '{' then safe_skip_balanced '{' '}';
          skip_ws ();
          (* Skip type signature until next op start *)
          if !pos < len && emitted_mlir.[!pos] = ':' then begin
            incr pos;
            let stop = ref false in
            while !pos < len && not !stop do
              skip_ws ();
              if !pos >= len then stop := true
              else
                let c = emitted_mlir.[!pos] in
                if c = '%' || c = '"' || c = '}' then stop := true
                else if c = '(' then safe_skip_balanced '(' ')'
                else if c = '<' then safe_skip_balanced '<' '>'
                else if c = '{' then safe_skip_balanced '{' '}'
                else incr pos
            done
          end;
          if !pos = start_pos then incr pos;
          incr idx
        end
      done;
      !acc
    end
  in
  match find_substr "\"gpu.func\"" 0 with
  | None -> []
  | Some start ->
    pos := start + 10;
    (* Advance to '(' before body region '{' *)
    let found = ref false in
    while !pos < len && not !found do
      skip_ws ();
      if !pos >= len then found := true
      else if emitted_mlir.[!pos] = '<' then safe_skip_balanced '<' '>'
      else if emitted_mlir.[!pos] = '(' then begin
        let saved = !pos in
        incr pos; skip_ws ();
        if !pos < len && emitted_mlir.[!pos] = '{' then found := true
        else (pos := saved; safe_skip_balanced '(' ')')
      end else incr pos
    done;
    if !pos < len && emitted_mlir.[!pos] = '{' then
      List.rev (walk_region [] [])
    else []

(* Passes that operate on the whole stage without a site target. *)
let is_whole_stage_pass pass_name =
  String.length pass_name >= 12 && String.sub pass_name 0 12 = "contraction."
  || pass_name = "winograd.conv"
  || pass_name = "memory.cache_hint"

let is_loop_pass pass_name =
  (String.length pass_name >= 5 && String.sub pass_name 0 5 = "loop.")
  || (String.length pass_name >= 6 && String.sub pass_name 0 6 = "index.")

type target_resolution =
  | Resolved of int list * string option (* canonical path + resolved label if any *)
  | Ambiguous of candidate list
  | Unknown_label of string * string list (* requested label + available labels *)

let resolve_target (idx : index) (pass_name : string) (at : J.t option) : target_resolution =
  match at with
  | None | Some J.Null ->
    if is_whole_stage_pass pass_name then Resolved ([], None)
    else
      let cands = if is_loop_pass pass_name then idx.loops else idx.ops in
      (match cands with
       | [single] -> Resolved (single.cand_path, single.cand_id)
       | _ -> Ambiguous cands)
  | Some (J.String lbl) ->
    (match List.assoc_opt lbl idx.by_label with
     | Some path -> Resolved (path, Some lbl)
     | None -> Unknown_label (lbl, List.map fst idx.by_label))
  | Some (J.Array items) ->
    let path = List.map J.int items in
    Resolved (path, label_of_path idx path)
  | Some _ ->
    Unknown_label ("<invalid>", List.map fst idx.by_label)

(* Deterministic label propagation across single-stage passes.
   Given the pre-pass index, the pass name, the targeted path/label, and the
   post-pass list of scf.for paths from the emitted IR, compute the updated label index. *)
let propagate_pass (old_idx : index) (pass_name : string) (target_path : int list)
    (target_label : string option) (new_loop_paths : int list list) : index =
  let old_loop_paths = List.map (fun c -> c.cand_path) old_idx.loops in
  let find_pos x xs =
    let rec go i = function
      | [] -> None
      | h :: t -> if h = x then Some i else go (i + 1) t
    in go 0 xs
  in
  let old_pos = find_pos target_path old_loop_paths in
  let old_labels_by_idx =
    List.mapi (fun i c -> (i, c.cand_id)) old_idx.loops
  in
  let new_by_label = ref [] in
  let add_lbl l p =
    if not (List.mem_assoc l !new_by_label) then
      new_by_label := (l, p) :: !new_by_label
  in
  let base_lbl =
    match target_label with
    | Some l -> Some l
    | None -> label_of_path old_idx target_path
  in
  let old_n = List.length old_loop_paths in
  let new_n = List.length new_loop_paths in
  if pass_name = "loop.vectorize" then begin
    (* Vectorize keeps "L" on the main vector loop and labels the tail "L.tail" if added. *)
    match old_pos with
    | Some idx when new_n = old_n + 1 ->
      List.iteri (fun ni np ->
        if ni < idx then
          (match List.assoc_opt ni old_labels_by_idx with Some (Some l) -> add_lbl l np | _ -> ())
        else if ni = idx then
          (match base_lbl with Some l -> add_lbl l np | None -> ())
        else if ni = idx + 1 then
          (match base_lbl with Some l -> add_lbl (l ^ ".tail") np | None -> ())
        else
          (match List.assoc_opt (ni - 1) old_labels_by_idx with Some (Some l) -> add_lbl l np | _ -> ())
      ) new_loop_paths
    | _ ->
      List.iteri (fun ni np ->
        match List.assoc_opt ni old_labels_by_idx with Some (Some l) -> add_lbl l np | _ -> ()
      ) new_loop_paths
  end else if pass_name = "loop.tile_serial" || pass_name = "loop.tile_ordered" then begin
    (* Tile splits target loop into "L.outer", "L.inner", and optional "L.tail". *)
    match old_pos with
    | Some idx when new_n >= old_n + 1 ->
      let extra = new_n - old_n in
      List.iteri (fun ni np ->
        if ni < idx then
          (match List.assoc_opt ni old_labels_by_idx with Some (Some l) -> add_lbl l np | _ -> ())
        else if ni = idx then
          (match base_lbl with Some l -> add_lbl (l ^ ".outer") np | None -> ())
        else if ni = idx + 1 then
          (match base_lbl with Some l -> add_lbl (l ^ ".inner") np | None -> ())
        else if extra >= 2 && ni = idx + 2 then
          (match base_lbl with Some l -> add_lbl (l ^ ".tail") np | None -> ())
        else
          (match List.assoc_opt (ni - extra) old_labels_by_idx with Some (Some l) -> add_lbl l np | _ -> ())
      ) new_loop_paths
    | _ ->
      List.iteri (fun ni np ->
        match List.assoc_opt ni old_labels_by_idx with Some (Some l) -> add_lbl l np | _ -> ()
      ) new_loop_paths
  end else if pass_name = "loop.reindex" then begin
    (* loop.reindex (#1640). The mode is read off the loop shape:
       - split (n + 3 + d loops, d = loops inside L): one-trip wrapper "L", groups "L.outer",
         "L.inner" with the body loops under their own labels, cleanup "L.tail" with the body
         loops as "<label>.tail";
       - coalesce (same count, flat loop after the wrapper's product, not first in it):
         wrapper "L", flat loop "L.flat"; the inner label of the old nest is dropped;
       - interchange (same count, inner loop still first in the outer body): the outer
         loop takes the old inner label and the inner loop takes "L".
       Anything else falls back to positional labels. *)
    let rec strict_prefix p q = match p, q with
      | [], _ :: _ -> true
      | x :: p', y :: q' -> x = y && strict_prefix p' q'
      | _, _ -> false
    in
    let d = List.length (List.filter (fun p -> strict_prefix target_path p) old_loop_paths) in
    let old_label i = match List.assoc_opt i old_labels_by_idx with Some (Some l) -> Some l | _ -> None in
    let keep i np = match old_label i with Some l -> add_lbl l np | None -> () in
    let derived suffix np = match base_lbl with Some l -> add_lbl (l ^ suffix) np | None -> () in
    let nth_path i xs = List.nth_opt xs i in
    match old_pos with
    | Some idx when new_n = old_n + 3 + d ->
      List.iteri (fun ni np ->
        if ni < idx then keep ni np
        else if ni = idx then derived "" np
        else if ni = idx + 1 then derived ".outer" np
        else if ni = idx + 2 then derived ".inner" np
        else if ni < idx + 3 + d then keep (ni - 2) np
        else if ni = idx + 3 + d then derived ".tail" np
        else if ni < idx + 4 + 2 * d then
          (match old_label (ni - 3 - d) with Some l -> add_lbl (l ^ ".tail") np | None -> ())
        else keep (ni - 3 - d) np
      ) new_loop_paths
    | Some idx when new_n = old_n && d >= 1
                    && nth_path (idx + 1) old_loop_paths = Some (target_path @ [0]) ->
      let interchange = nth_path (idx + 1) new_loop_paths = Some (target_path @ [0]) in
      List.iteri (fun ni np ->
        if ni = idx then (if interchange then keep (idx + 1) np else derived "" np)
        else if ni = idx + 1 then (if interchange then derived "" np else derived ".flat" np)
        else keep ni np
      ) new_loop_paths
    | _ ->
      List.iteri (fun ni np -> keep ni np) new_loop_paths
  end else begin
    (* 1-to-1 loop transforms (loop.parallelize, loop.unroll_hint, index.narrow_readonly, etc.)
       preserve label "L" on the transformed loop even if prefix instructions shift its path. *)
    List.iteri (fun ni np ->
      match List.assoc_opt ni old_labels_by_idx with
      | Some (Some l) -> add_lbl l np
      | _ -> ()
    ) new_loop_paths
  end;
  let final_labels = List.rev !new_by_label in
  let new_loops =
    List.map (fun p ->
      let lbl =
        let rec find = function
          | [] -> None
          | (l, q) :: rest -> if q = p then Some l else find rest
        in find final_labels
      in
      { cand_id = lbl; cand_path = p; cand_op = "scf.for" }
    ) new_loop_paths
  in
  { by_label = final_labels; loops = new_loops; ops = new_loops }

(* Deterministic label propagation for fuse([a, b]):
   keeps producer's outer loop label and prefixes colliding inner labels with "<stage_id>.". *)
let propagate_fuse (prod_id : string) (prod_idx : index) (cons_id : string) (cons_idx : index)
    (fused_body : J.t) : index =
  let base = of_normalized_body fused_body in
  if base.by_label <> [] then base
  else
    let prod_loop_labels = List.map (fun c -> c.cand_id) prod_idx.loops in
    let cons_inner = match cons_idx.loops with _ :: rest -> rest | [] -> [] in
    let used = ref [] in
    let pick stage_prefix lbl_opt =
      match lbl_opt with
      | None -> None
      | Some l ->
        let chosen = if List.mem l !used then stage_prefix ^ "." ^ l else l in
        used := chosen :: !used;
        Some chosen
    in
    let assigned_labels =
      List.map (pick prod_id) prod_loop_labels @
      List.map (fun c -> pick cons_id c.cand_id) cons_inner
    in
    let rec pair loops lbls acc =
      match loops, lbls with
      | c :: ls, Some l :: rest -> pair ls rest ((l, c.cand_path) :: acc)
      | _ :: ls, None :: rest -> pair ls rest acc
      | _, _ -> List.rev acc
    in
    let by_label = pair base.loops assigned_labels [] in
    of_normalized_body ~explicit_labels:by_label fused_body

let to_json (idx : index) : J.t =
  J.Object (List.map (fun (l, p) -> (l, J.of_int_list p)) idx.by_label)

let of_json (obj : J.t) (body_opt : J.t option) : index =
  let explicit =
    List.map (fun (k, v) -> (k, List.map J.int (J.array v))) (J.object_fields obj)
  in
  match body_opt with
  | Some body -> of_normalized_body ~explicit_labels:explicit body
  | None ->
    let loops = List.map (fun (l, p) -> { cand_id = Some l; cand_path = p; cand_op = "scf.for" }) explicit in
    { by_label = explicit; loops; ops = loops }

let candidates_json (cands : candidate list) : J.t =
  J.Array (List.map (fun c ->
    J.Object [
      "id", (match c.cand_id with Some l -> J.String l | None -> J.Null);
      "path", J.of_int_list c.cand_path;
      "op", J.String c.cand_op;
    ]
  ) cands)
