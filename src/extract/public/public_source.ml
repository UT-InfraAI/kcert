module K = Kcert_core

(* Internal failures fail closed and are never reported as refusals (#420).
   Request decoding and interface budgets raise Failure, Invalid_argument,
   Sys_error or End_of_file; the handlers below turn only those into their
   protocol refusal. Every other exception (Stack_overflow, Out_of_memory,
   Assert_failure, Match_failure, Not_found, Division_by_zero, ...) and the
   extracted naturals' overflow guard (extract/Extraction.v) is internal: it
   propagates as Internal_error and the wire answers internal-error. *)
exception Internal_error of string
let internal_failure = function
  | Internal_error _ | Failure "natural overflow" -> true
  | Failure _ | Invalid_argument _ | Sys_error _ | End_of_file -> false
  | _ -> true
let internal_name = function
  | Internal_error name -> name | Stack_overflow -> "Stack_overflow" | Out_of_memory -> "Out_of_memory"
  | error -> Printexc.to_string error
(* The handler's refusal for a genuine request error; otherwise re-raise. *)
let refusal_or_internal refusal error =
  if internal_failure error then
    Printexc.raise_with_backtrace (Internal_error (internal_name error)) (Printexc.get_raw_backtrace ())
  else refusal

(* These conversions create data only. Every source, caller, and rewrite is
   checked by the extracted core. No external proof value is deserialized. *)
(* Extracted naturals are machine integers; see extract/Extraction.v. *)
let nat n = if n < 0 || n > 100000 then invalid_arg "natural outside interface budget" else n
let native_nat (n:int) = n
let ascii c = let v = Char.code c in let bit i = v land (1 lsl i) <> 0 in K.Ascii (bit 0,bit 1,bit 2,bit 3,bit 4,bit 5,bit 6,bit 7)
(* Built from the last character so that the recursion is a tail call: emissions handed to
   K.occupancy_emission are millions of characters long. *)
let coq_string s = let rec go i acc = if i < 0 then acc else go (i-1) (K.String (ascii s.[i],acc)) in go (String.length s - 1) K.EmptyString
let native_string s = let b = Buffer.create 128 in let rec go = function K.EmptyString -> Buffer.contents b
  | K.String (K.Ascii (a,c,d,e,f,g,h,i),rest) -> let _,v=List.fold_left (fun (n,v) bit -> n+1,v lor (if bit then 1 lsl n else 0)) (0,0) [a;c;d;e;f;g;h;i] in Buffer.add_char b (Char.chr v);go rest in go s
let positive = Coq_conv.positive
let z = Coq_conv.z_of_int64
let zi = Coq_conv.zi
let positive_value = Coq_conv.int64_of_positive
let native_z = Coq_conv.int64_of_z
let decimal_z value =
  let step text bit =
    let count=String.length text in let output=Bytes.make (count+1) '0' in let carry=ref bit in
    for index=count-1 downto 0 do
      let digit=2*(Char.code text.[index]-48)+ !carry in
      Bytes.set output (index+1) (Char.chr (48+digit mod 10));carry:=digit/10
    done;
    if !carry=0 then Bytes.sub_string output 1 count else
      (Bytes.set output 0 (Char.chr (48+ !carry));Bytes.to_string output) in
  let rec digits = function K.XH -> "1" | K.XO rest -> step (digits rest) 0 | K.XI rest -> step (digits rest) 1 in
  match value with K.Z0 -> "0" | K.Zpos value -> digits value | K.Zneg value -> "-"^digits value
let coq_n = Coq_conv.coq_n
let build = "SOURCE_BUILD_SOURCE_IDENTITY"
let build_identity () = build

module Json = struct
  type t = Object of (string*t) list | Array of t list | String of string | Integer of int64 | Bool of bool | Null
  let parse text =
    let at=ref 0 in let size=String.length text in
    let rec space () = while !at<size && List.mem text.[!at] [' ';'\n';'\r';'\t'] do incr at done
    and expect c = space ();if !at>=size || text.[!at]<>c then failwith "malformed JSON";incr at
    and hex_digit () =
      if !at>=size then failwith "unterminated JSON unicode escape";
      let c=text.[!at] in incr at;
      if c>='0' && c<='9' then Char.code c - Char.code '0'
      else if c>='a' && c<='f' then 10 + (Char.code c - Char.code 'a')
      else if c>='A' && c<='F' then 10 + (Char.code c - Char.code 'A')
      else failwith "invalid JSON unicode escape"
    and read_u4 () =
      let d0=hex_digit () in let d1=hex_digit () in let d2=hex_digit () in let d3=hex_digit () in
      (d0 lsl 12) lor (d1 lsl 8) lor (d2 lsl 4) lor d3
    and add_utf8 b cp =
      if cp<=0x7F then Buffer.add_char b (Char.chr cp)
      else if cp<=0x7FF then (Buffer.add_char b (Char.chr (0xC0 lor (cp lsr 6))); Buffer.add_char b (Char.chr (0x80 lor (cp land 0x3F))))
      else if cp<=0xFFFF then (Buffer.add_char b (Char.chr (0xE0 lor (cp lsr 12))); Buffer.add_char b (Char.chr (0x80 lor ((cp lsr 6) land 0x3F))); Buffer.add_char b (Char.chr (0x80 lor (cp land 0x3F))))
      else (Buffer.add_char b (Char.chr (0xF0 lor (cp lsr 18))); Buffer.add_char b (Char.chr (0x80 lor ((cp lsr 12) land 0x3F))); Buffer.add_char b (Char.chr (0x80 lor ((cp lsr 6) land 0x3F))); Buffer.add_char b (Char.chr (0x80 lor (cp land 0x3F))))
    and quoted () = expect '"';let b=Buffer.create 64 in
      let rec go () = if !at>=size then failwith "unterminated JSON string";
        let c=text.[!at] in incr at;if c='"' then Buffer.contents b else
        if c='\\' then (if !at>=size then failwith "unterminated JSON escape";let e=text.[!at] in incr at;
          (match e with
           | '"'|'\\'|'/' -> Buffer.add_char b e
           | 'b' -> Buffer.add_char b '\b' | 'f' -> Buffer.add_char b '\012'
           | 'n' -> Buffer.add_char b '\n' | 'r' -> Buffer.add_char b '\r' | 't' -> Buffer.add_char b '\t'
           | 'u' ->
             let u1=read_u4 () in
             if u1>=0xD800 && u1<=0xDBFF then (
               if !at+1>=size || text.[!at]<>'\\' || text.[!at+1]<>'u' then failwith "unpaired JSON high surrogate";
               at:= !at+2; let u2=read_u4 () in
               if u2<0xDC00 || u2>0xDFFF then failwith "invalid JSON low surrogate";
               add_utf8 b (0x10000 + (((u1 - 0xD800) lsl 10) lor (u2 - 0xDC00))))
             else if u1>=0xDC00 && u1<=0xDFFF then failwith "unpaired JSON low surrogate"
             else add_utf8 b u1
           | _ -> failwith "unsupported JSON escape");go ())
        else if Char.code c<32 then failwith "unsupported JSON character" else (Buffer.add_char b c;go ()) in go ()
    and literal word result = let n=String.length word in if !at+n>size || String.sub text !at n<>word then failwith "malformed JSON literal";at:=!at+n;result
    and value depth = if depth>128 then failwith "excessive JSON depth";space ();if !at>=size then failwith "missing JSON value";
      match text.[!at] with
      | '"' -> String (quoted ())
      | '{' -> incr at;space ();let rec members seen acc = if !at<size && text.[!at]='}' then (incr at;Object (List.rev acc)) else
          let key=quoted () in if List.mem key seen then failwith "duplicate JSON field";expect ':';let item=value (depth+1) in space ();
          let acc=(key,item)::acc in if !at<size && text.[!at]=',' then (incr at;space ();if !at<size && text.[!at]='}' then failwith "trailing comma";members (key::seen) acc)
          else (expect '}';Object (List.rev acc)) in members [] []
      | '[' -> incr at;space ();let rec items acc = if !at<size && text.[!at]=']' then (incr at;Array (List.rev acc)) else
          let item=value (depth+1) in space ();let acc=item::acc in if !at<size && text.[!at]=',' then (incr at;space ();if !at<size && text.[!at]=']' then failwith "trailing comma";items acc)
          else (expect ']';Array (List.rev acc)) in items []
      | 't' -> literal "true" (Bool true) | 'f' -> literal "false" (Bool false) | 'n' -> literal "null" Null
      | '-'|'0'..'9' -> let start= !at in if text.[!at]='-' then incr at;let digits= !at in
          while !at<size && text.[!at]>='0' && text.[!at]<='9' do incr at done;
          if !at=digits || !at-digits>1 && text.[digits]='0' then failwith "invalid JSON integer";
          Integer (Int64.of_string (String.sub text start (!at-start)))
      | _ -> failwith "unsupported JSON value" in
    let result=value 0 in space ();if !at<>size then failwith "trailing JSON bytes";result
  let object_fields = function Object fields -> fields | _ -> failwith "expected JSON object"
  let get key obj = match List.assoc_opt key (object_fields obj) with Some value -> value | None -> failwith ("missing field "^key)
  let optional key obj = List.assoc_opt key (object_fields obj)
  let array = function Array values -> values | _ -> failwith "expected JSON array"
  let string = function String value -> value | _ -> failwith "expected JSON string"
  let integer = function Integer value -> value | _ -> failwith "expected JSON integer"
  let bool = function Bool value -> value | _ -> failwith "expected JSON boolean"
  let int value = let v=integer value in if v<Int64.of_int min_int || v>Int64.of_int max_int then failwith "integer outside native range";Int64.to_int v
  let fields allowed obj = List.iter (fun (key,_) -> if not (List.mem key allowed) then failwith ("unknown field "^key)) (object_fields obj)
end
open Json
let field_s key obj = string (get key obj)
let field_z key obj = z (integer (get key obj))
let field_n key obj = nat (int (get key obj))
let storage = function 8 -> K.Store8 | 16 -> K.Store16 | 32 -> K.Store32 | 64 -> K.Store64 | _ -> failwith "unsupported memory width"
let integer_width = function 1 -> K.W1 | 8 -> K.W8 | 16 -> K.W16 | 32 -> K.W32 | 64 -> K.W64 | _ -> failwith "unsupported integer width"
let type_parts text =
  if text="f16" then `Floating K.Binary16 else if text="bf16" then `Floating K.BFloat16 else if text="f8E4M3FN" then `Floating K.Float8E4M3FN else if text="f8E5M2" then `Floating K.Float8E5M2 else if text="f32" then `Floating K.Binary32 else if text="index" then `Index else if String.length text>1 && text.[0]='i' then `Integer (int_of_string (String.sub text 1 (String.length text-1)))
  else if String.length text>8 && String.sub text 0 7="memref<" && text.[String.length text-1]='>' then
    match String.split_on_char 'x' (String.sub text 7 (String.length text-8)) with
    | [extent;element] when String.length element>1 && element.[0]='i' -> `Memref (Int64.of_string extent,int_of_string (String.sub element 1 (String.length element-1)))
    | [extent;"f16"] -> `Floating_memref (Int64.of_string extent,K.Binary16)
    | [extent;"bf16"] -> `Floating_memref (Int64.of_string extent,K.BFloat16)
    | [extent;"f8E4M3FN"] -> `Floating_memref (Int64.of_string extent,K.Float8E4M3FN)
    | [extent;"f8E5M2"] -> `Floating_memref (Int64.of_string extent,K.Float8E5M2)
    | [extent;"f32"] -> `Floating_memref (Int64.of_string extent,K.Binary32)
    | _ -> failwith "unsupported memref type" else failwith "unsupported source type"
let normalized_type text = match type_parts text with `Index -> K.NormalizedIndex | `Integer width -> K.NormalizedInteger (nat width,K.Signless)
  | `Memref (extent,width) -> K.NormalizedMemref (nat width,K.GlobalSpace,[Some (z extent)],K.NormalizedIdentity)
  | `Floating format -> K.NormalizedFloating format
  | `Floating_memref (extent,format) -> K.NormalizedFloatingMemref (format,K.GlobalSpace,[Some (z extent)],K.NormalizedIdentity)
let binding = function Array [id;ty] -> nat (int id),normalized_type (string ty) | _ -> failwith "malformed typed SSA binding"
let bindings obj key = List.map binding (array (get key obj))
let predicate = function 0 -> K.Eq0 | 1 -> K.Ne | 2 -> K.SLt | 3 -> K.SLe | 4 -> K.SGt | 5 -> K.SGe | 6 -> K.ULt | 7 -> K.ULe | 8 -> K.UGt | 9 -> K.UGe | _ -> failwith "unsupported integer predicate"
let attribute key obj = match field_s "kind" obj with
  | "string" when key="kcert.arithmetic" -> fields ["kind";"value"] obj;
      coq_string key,K.FloatingAttribute (K.FloatingSoftwareProfile (coq_string (field_s "value" obj)))
  | "loop_unroll_count" when key="loop_annotation" -> fields ["kind";"count"] obj;coq_string key,K.LoopUnrollCount (field_z "count" obj)
  | "dimension" when key="dimension" && field_s "axis" obj="x" -> coq_string key,K.DimensionAttribute K.AxisX
  | "floating" when key="value" -> coq_string key,K.FloatingAttribute (K.FloatingLiteral (field_z "raw" obj,normalized_type (field_s "type" obj)))
  | "floating_predicate" when key="predicate" ->
      fields ["kind";"value"] obj;
      let predicate=match int (get "value" obj) with
        | 0->K.FloatAlwaysFalse | 1->K.FloatOrderedEqual | 2->K.FloatOrderedGreater
        | 3->K.FloatOrderedGreaterEqual | 4->K.FloatOrderedLess | 5->K.FloatOrderedLessEqual
        | 6->K.FloatOrderedNotEqual | 7->K.FloatOrdered | 8->K.FloatUnorderedEqual
        | 9->K.FloatUnorderedGreater | 10->K.FloatUnorderedGreaterEqual | 11->K.FloatUnorderedLess
        | 12->K.FloatUnorderedLessEqual | 13->K.FloatUnorderedNotEqual | 14->K.FloatUnordered
        | 15->K.FloatAlwaysTrue
        | _->failwith "unsupported floating predicate" in
      coq_string key,K.FloatingAttribute (K.FloatingPredicate predicate)
  | "fastmath" when key="fastmath" && array (get "flags" obj)=[] -> coq_string key,K.FloatingAttribute (K.FloatingFastMath [])
  | "integer" when key="kcert.phase_staging" || key="kcert.row_packed" || key="kcert.window_narrow" || key="kcert.window_prerounded" || key="kcert.wgmma_tma" || key="kcert.wgmma_split" || key="kcert.split_tf32_conv" -> fields ["kind";"value";"type"] obj;coq_string key,K.IntegerLiteral (field_z "value" obj,normalized_type (field_s "type" obj))
  | "integer" when key="value" -> coq_string key,K.IntegerLiteral (field_z "value" obj,normalized_type (field_s "type" obj))
  | "integer" when key="predicate" && field_s "type" obj="i64" -> coq_string key,K.ComparisonPredicate (predicate (int (get "value" obj)))
  | "overflow" when key="overflowFlags" -> coq_string key,K.IntegerOverflowFlags (bool (get "nsw" obj),bool (get "nuw" obj))
  | _ -> failwith "unsupported operation attribute"
let primitive obj = fields ["name";"operands";"results";"attributes";"regions";"site"] obj; {K.primitive_name=coq_string (field_s "name" obj);primitive_operands=bindings obj "operands";primitive_results=bindings obj "results";
  primitive_attributes=List.map (fun (key,value) -> attribute key value) (object_fields (get "attributes" obj));
  primitive_region_count=nat (List.length (array (get "regions" obj)));primitive_static_site=coq_n (int (get "site" obj))}
let empty_yield_region site =
  K.NormalizedRegion ({K.normalized_block_count=nat 1;normalized_block_arguments=[];normalized_region_attributes=[]},
    K.NormalizedEnd {K.primitive_name=coq_string "scf.yield";primitive_operands=[];primitive_results=[];
      primitive_attributes=[];primitive_region_count=nat 0;primitive_static_site=coq_n site})
let rec region obj = fields ["arguments";"operations"] obj;
  K.NormalizedRegion ({K.normalized_block_count=nat 1;normalized_block_arguments=bindings obj "arguments";normalized_region_attributes=[]},body (array (get "operations" obj)))
and body = function
  | [] -> failwith "missing region terminator"
  | [operation] -> if array (get "regions" operation)<>[] then failwith "structured region terminator";K.NormalizedEnd (primitive operation)
  | operation::rest -> let regions=array (get "regions" operation) in
      let instruction=match regions with [] -> K.NormalizedPrimitiveInstruction (primitive operation)
        | [nested] when field_s "name" operation="scf.for" -> K.NormalizedForInstruction (primitive operation,region nested)
        | [yes;no] when field_s "name" operation="scf.if" ->
            let p=primitive operation in
            let no_reg =
              if p.K.primitive_results=[] && array (get "arguments" no)=[] && array (get "operations" no)=[]
              then empty_yield_region (int (get "site" operation))
              else region no
            in K.NormalizedIfInstruction (p,region yes,no_reg)
        | _ -> failwith "unsupported structured operation" in K.NormalizedDo (instruction,body rest)
let envelope name = {K.envelope_operation=coq_string name;envelope_region_count=nat 1;envelope_block_count=nat 1;
  envelope_block_arguments=[];envelope_operands=[];envelope_results=[];envelope_extra_fields=[]}
let declaration key obj = match field_s "kind" obj with
  | "unit" when key="gpu.kernel" -> coq_string key,K.UnitDeclaration
  | "dimensions" when key="known_block_size" || key="known_grid_size" -> coq_string key,K.I32DimensionsDeclaration (List.map (fun x -> z (integer x)) (array (get "value" obj)))
  | _ -> failwith "unsupported function declaration"
let source_of_json obj =
  fields ["schema";"gpu_symbol";"kernel_symbol";"parameters";"body";"declarations";"text_binding"] obj;
  if field_s "schema" obj<>"kcert.normalized-source/v1" then failwith "unknown normalized source schema";
  let gpu=field_s "gpu_symbol" obj and kernel=field_s "kernel_symbol" obj in
  let fn={K.function_operation=coq_string "gpu.func";function_symbol=coq_string kernel;function_parameters=bindings obj "parameters";
    function_returns=[];function_workgroup=[];function_private=[];function_attributes=List.map (fun (key,value) -> declaration key value) (object_fields (get "declarations" obj));
    function_region_count=nat 1;function_extra_fields=[];function_operands=[];function_results=[];function_body=region (get "body" obj)} in
  {K.module_header=envelope "builtin.module";module_symbol=None;module_attributes=[coq_string "gpu.container_module",K.UnitDeclaration];
    module_items=[K.GpuModuleItem {K.gpu_module_header=envelope "gpu.module";gpu_module_symbol=coq_string gpu;gpu_module_attributes=[];gpu_module_functions=[fn]}]},
  {K.selector_module=coq_string gpu;selector_function=coq_string kernel},fn
let rec expression = function
  | Array [String "constant";value] -> K.ContractConstant (z (integer value))
  | Array [String "argument";value] -> K.ContractArgument (nat (int value))
  | Array [String "view_offset";value] -> K.ContractViewOffset (nat (int value))
  | Array [String "add";lhs;rhs] -> K.ContractAdd (expression lhs,expression rhs)
  | Array [String "scale";factor;value] -> K.ContractScale (z (integer factor),expression value)
  | _ -> failwith "unsupported caller expression"
(* kcert.source-contract/v2 is v1 plus value premises (#462); its v1 fields decode unchanged. *)
let contract_version obj = match field_s "schema" obj with
  | "kcert.source-contract/v1" -> fields ["schema";"scalars";"buffers";"separations"] obj;1
  | "kcert.source-contract/v2" -> fields ["schema";"scalars";"buffers";"separations";"values"] obj;2
  | _ -> failwith "unknown caller contract schema"
let premise_of_json clause =
  fields ["argument";"kind";"format";"magnitude_below_power"] clause;
  if field_s "kind" clause<>"finite-magnitude" || field_s "format" clause<>"f32" then failwith "unsupported value premise";
  let power=int (get "magnitude_below_power" clause) in
  if power< -149 || power>128 then failwith "value premise power outside binary32";
  {K.premise_argument=field_n "argument" clause;premise_magnitude_power=zi power}
(* A flagged premise (design G2, Kcert.Spec.problem.ValuePremise.flag_premise): when element [flag_index] of the
   argument is the word 1.0, every element is a tf32-rna/v1 fixed point with |x| < 2^56. *)
let flag_premise_of_json clause =
  fields ["argument";"kind";"format";"flag_index"] clause;
  if field_s "format" clause<>"f32" then failwith "unsupported flagged premise";
  let index=integer (get "flag_index" clause) in
  if Int64.compare index 0L<0 then failwith "flagged premise index is negative";
  {K.flag_argument=field_n "argument" clause;flag_index=z index}
(* A no-subnormal premise (Kcert.Spec.problem.ValuePremise.normal_premise): every element is zero or not
   subnormal. A split-normal premise (split_normal_premise): every element is zero or |x| >= 2^-103. *)
let normal_premise_of_json clause =
  fields ["argument";"kind";"format"] clause;
  if field_s "format" clause<>"f32" then failwith "unsupported no-subnormal premise";
  (field_n "argument" clause : K.normal_premise)
let split_normal_premise_of_json clause =
  fields ["argument";"kind";"format"] clause;
  if field_s "format" clause<>"f32" then failwith "unsupported split-normal premise";
  (field_n "argument" clause : K.split_normal_premise)
let clause_kind clause = match clause with
  | Object _ -> (match List.assoc_opt "kind" (object_fields clause) with Some (String k) -> k | _ -> "")
  | _ -> ""
let flagged_clause clause = match clause with
  | Object _ -> (match List.assoc_opt "kind" (object_fields clause) with Some (String "tf32-flagged") -> true | _ -> false)
  | _ -> false
let half_premise_of_json clause =
  fields ["argument";"kind";"format";"magnitude_below_power"] clause;
  if field_s "kind" clause<>"finite-magnitude" || field_s "format" clause<>"f16" then failwith "unsupported value premise";
  let power=int (get "magnitude_below_power" clause) in
  if power< -24 || power>16 then failwith "value premise power outside binary16";
  {K.premise_argument=field_n "argument" clause;premise_magnitude_power=zi power}
let clause_format clause = match clause with
  | Object _ -> (match List.assoc_opt "format" (object_fields clause) with Some (String f) -> f | _ -> "")
  | _ -> ""
let contract_premises_of_json obj =
  if contract_version obj=1 then [] else
  List.map premise_of_json (List.filter (fun clause -> clause_kind clause="finite-magnitude" && clause_format clause<>"f16") (array (get "values" obj)))
let contract_half_premises_of_json obj =
  if contract_version obj=1 then [] else
  List.map half_premise_of_json (List.filter (fun clause -> clause_kind clause="finite-magnitude" && clause_format clause="f16") (array (get "values" obj)))
let contract_normal_premises_of_json obj =
  if contract_version obj=1 then [] else
  List.map normal_premise_of_json (List.filter (fun clause -> clause_kind clause="no-subnormal") (array (get "values" obj)))
let contract_split_normal_premises_of_json obj =
  if contract_version obj=1 then [] else
  List.map split_normal_premise_of_json (List.filter (fun clause -> clause_kind clause="split-normal") (array (get "values" obj)))
(* any other kind is refused at intake *)
let contract_clause_kinds_checked obj =
  if contract_version obj=2 then List.iter (fun clause -> match clause_kind clause with
    | "finite-magnitude" | "no-subnormal" | "split-normal" | "tf32-flagged" -> ()
    | _ -> failwith "unsupported value premise") (array (get "values" obj))
let contract_flag_premises_of_json obj =
  if contract_version obj=1 then [] else List.map flag_premise_of_json (List.filter flagged_clause (array (get "values" obj)))
let contract_of_json obj =
  ignore (contract_version obj);
  {K.contract_scalars=List.map (fun clause -> fields ["argument";"lower";"upper"] clause;
      {K.scalar_argument=field_n "argument" clause;scalar_lower=field_z "lower" clause;scalar_upper=field_z "upper" clause}) (array (get "scalars" obj));
    contract_buffers=List.map (fun clause -> fields ["argument";"alignment";"readable";"writable";"initialized"] clause;
      {K.buffer_argument=field_n "argument" clause;buffer_alignment=field_z "alignment" clause;buffer_readable=bool (get "readable" clause);buffer_writable=bool (get "writable" clause);
        buffer_initialized=List.map (fun initialized -> fields ["start";"length"] initialized;
          {K.initialized_start=expression (get "start" initialized);initialized_length=expression (get "length" initialized)}) (array (get "initialized" clause))}) (array (get "buffers" obj));
    contract_separations=List.map (function Array [lhs;rhs] -> nat (int lhs),nat (int rhs) | _ -> failwith "malformed separation clause") (array (get "separations" obj))}

(* Byte callbacks capture immutable native data. The core constructs the
   allocation cells and proves structural initialization from the same source. *)
let byte value = let value=int value in if value<0 || value>255 then failwith "invalid byte";value
let concat_sources sources =
  let rec merge = function [] -> K.HoleBytes K.Z0 | [source] -> source | sources ->
    let rec pairs = function lhs::rhs::rest -> K.ConcatBytes (lhs,rhs)::pairs rest | rest -> rest in
    merge (pairs sources) in merge sources
let rec buffer_source size depth obj =
  if size<0 || depth>64 then failwith "invalid buffer representation";
  match field_s "kind" obj with
  | "holes" -> fields ["kind"] obj;K.HoleBytes (zi size)
  | "pattern" -> fields ["kind";"bytes"] obj;
      let pattern=Array.of_list (List.map byte (array (get "bytes" obj))) in
      if Array.length pattern=0 || Array.length pattern>65536 then failwith "invalid byte pattern";
      K.TotalBytes (zi size,(fun offset -> zi pattern.(Int64.to_int (Int64.rem (native_z offset) (Int64.of_int (Array.length pattern))))))
  | "file" -> fields ["kind";"path";"offset"] obj;
      let offset=match optional "offset" obj with None -> 0 | Some value -> int value in
      if offset<0 || size>Sys.max_string_length then failwith "invalid binary range";
      let channel=open_in_bin (field_s "path" obj) in
      let contents=try seek_in channel offset;let contents=really_input_string channel size in close_in channel;contents
        with error -> close_in_noerr channel;raise error in
      K.TotalBytes (zi size,(fun offset -> zi (Char.code contents.[Int64.to_int (native_z offset)])))
  | "segments" -> fields ["kind";"segments"] obj;
      let remaining=ref size in
      let sources=List.map (fun segment -> fields ["size";"buffer"] segment;
        let count=int (get "size" segment) in if count<0 || count> !remaining then failwith "invalid segment size";
        remaining:= !remaining-count;buffer_source count (depth+1) (get "buffer" segment)) (array (get "segments" obj)) in
      if !remaining<>0 then failwith "segment sizes differ from allocation size";concat_sources sources
  | _ -> failwith "unknown buffer representation"
let dense_source size json =
  if size>1048576 then failwith "dense allocation outside interface budget";
  let bytes=Array.of_list (List.map (function Null -> None | value -> Some (byte value)) (array json)) in
  if Array.length bytes<>size then failwith "allocation byte count differs from size";
  let rec runs start acc = if start=size then concat_sources (List.rev acc) else
    let initialized=bytes.(start)<>None in let ending=ref (start+1) in
    while !ending<size && (bytes.(!ending)<>None)=initialized do incr ending done;
    let count= !ending-start in
    let source=if initialized then K.TotalBytes (zi count,(fun offset -> zi (Option.get bytes.(start+Int64.to_int (native_z offset)))))
      else K.HoleBytes (zi count) in runs !ending (source::acc) in runs 0 []
let caller_of_json fn obj =
  fields ["arguments";"allocations";"windows"] obj;
  let arguments=array (get "arguments" obj) in
  if List.length arguments<>List.length fn.K.function_parameters then failwith "caller arity mismatch";
  let values=List.map2 (fun (_,ty) arg -> match ty with
    | K.NormalizedIndex -> fields ["integer"] arg;K.ScalarBinding (K.Bits (K.Index,field_z "integer" arg))
    | K.NormalizedInteger (width,K.Signless) -> fields ["integer"] arg;
        K.ScalarBinding (K.Bits (K.Integer (integer_width (native_nat width)),field_z "integer" arg))
    | K.NormalizedFloating format -> fields ["float_bits"] arg;
        K.FloatingBinding (K.FloatBits (format,field_z "float_bits" arg))
    | K.NormalizedMemref (width,K.GlobalSpace,[Some extent],K.NormalizedIdentity) ->
        fields ["allocation";"offset";"extent";"stride"] arg;
        let default key value = match optional key arg with None -> value | Some v -> z (integer v) in
        K.MemrefBinding {K.view_allocation=field_n "allocation" arg;view_element=storage (native_nat width);view_space=K.GlobalSpace;
          view_offset=default "offset" K.Z0;view_extents=[default "extent" extent];view_strides=[default "stride" (zi 1)]}
    | K.NormalizedFloatingMemref (format,K.GlobalSpace,[Some extent],K.NormalizedIdentity) ->
        fields ["allocation";"offset";"extent";"stride"] arg;
        let default key value = match optional key arg with None -> value | Some v -> z (integer v) in
        K.FloatingMemrefBinding (format,{K.view_allocation=field_n "allocation" arg;view_element=K.storage_representation (K.FloatingStorage format);view_space=K.GlobalSpace;
          view_offset=default "offset" K.Z0;view_extents=[default "extent" extent];view_strides=[default "stride" (zi 1)]})
    | _ -> failwith "unsupported caller type") fn.K.function_parameters arguments in
  let compact=List.map (fun entry ->
    fields ["identity";"base";"virtual_base";"size";"live";"readable";"writable";"bytes";"buffer"] entry;
    let size=int (get "size" entry) in if size<0 then failwith "negative allocation size";
    let source=match optional "bytes" entry,optional "buffer" entry with
      | Some bytes,None -> dense_source size bytes | None,Some buffer -> buffer_source size 0 buffer
      | _ -> failwith "specify exactly one byte representation" in
    {K.compact_identity=field_n "identity" entry;compact_virtual_base=field_z "virtual_base" entry;compact_source=source;
     compact_header={K.allocation_domain=K.GlobalDomain;allocation_base=field_z "base" entry;allocation_size=zi size;
       allocation_live=bool (get "live" entry);allocation_readable=bool (get "readable" entry);allocation_writable=bool (get "writable" entry);
       allocation_cells=(fun _ -> None)}}) (array (get "allocations" obj)) in
  values,K.compact_entries compact,K.compact_initialization_evidence compact

(* Target profiles (#562). This table is trusted hand-written code: it maps each
   admitted profile id to its extracted targets, and to the names of the device
   premises and envelopes that the descriptive output reports. A request
   without "profile" selects the default; an unknown id is refused. The
   extracted target, not this table, carries every checked limit.
   A profile other than the default also names its FP32 approximate-instruction
   premise, its TF32 rounding allowances per instruction, and the theorem that
   states each reported TF32 result at its envelope (#577); the default keeps
   the extracted premise names and the A100 theorem names, so its output is
   unchanged. *)
type target_profile = {profile_id:string;
  integer_target:K.string -> K.baseline_target;floating_target:K.string -> K.baseline_target;
  f16_mma_envelope:string;tf32_mma_envelope:string;tf32_device_premise:string;tf32_progress_premise:string;
  mma_budget_definition:string;fp32_approx_premise:string option;tf32_allowances:int;
  tf32_theorem:string -> string;
  (* The TF32 wgmma GEMM kernel (#581): reported only by a profile with the wgmma capability. *)
  tf32_wgmma:(string*Json.t) list}
let a100_v0_profile = {profile_id="a100@v0";
  integer_target=K.a100_default_target;floating_target=K.a100_floating_default_target;
  f16_mma_envelope="a100-mma-f16-m16n8k16-envelope/v1";tf32_mma_envelope="a100-mma-f32-tf32-m16n8k8-envelope/v1";
  tf32_device_premise="a100_mma_tf32_numerical_conformance";tf32_progress_premise="mma_tf32_native_responds";
  mma_budget_definition="a100-sequential-mma-output-budget/v1";fp32_approx_premise=None;tf32_allowances=10;
  tf32_theorem=(fun name -> name);tf32_wgmma=[]}
(* The H100 profile (#577): sm_90a targets and premises (device premises
   measured on H100 (#588; see docs/TRUST_BOUNDARY.md and
   docs/TARGET_PROFILES.md). Its TF32 results are the profile theorems
   (_at) at h100_mma_tf32_envelope_parameters. The mixed-pipeline stage
   theorems of the Conv1d, split-TF32 GEMM, convolution, row-run (and narrow),
   phase, phase epilogue and three-component split convolution stages are
   profile theorems too (_at); a TF32 theorem without a profile statement is
   reported as not stated. The FP16 MMA policy
   does not bind on H100 (no f16 capability), so its envelope and budget names
   are reported but unused. *)
let not_stated_prefix = "not-stated-for-h100@v0"
let h100_tf32_theorem name =
  let at=" at Kcert.Spec.profiles.h100_v0.MmaTf32Numerics.h100_mma_tf32_envelope_parameters" in
  match name with
  | "Kcert.Numerics.output.Tf32MmaNativeRefinement.source_api_tf32_mma_refinement"
  | "Kcert.Numerics.output.Tf32ConvNativeRefinement.source_api_tf32_conv_refinement"
  | "Kcert.Numerics.output.Tf32ConvPremisedRefinement.source_api_tf32_conv_premised_refinement"
  | "Kcert.Numerics.output.Tf32PipelineStage.tc_mixed_stage_sound"
  | "Kcert.Numerics.output.Tf32PipelineStage.sg_mixed_stage_sound"
  | "Kcert.Numerics.output.Tf32PipelineStage.tg_mixed_stage_sound"
  | "Kcert.Numerics.output.Tf32PipelineStage.tq_mixed_stage_sound"
  | "Kcert.Numerics.output.Tf32PipelineStage.tr_mixed_stage_sound"
  | "Kcert.Numerics.output.Tf32PipelineStage.tn_mixed_stage_sound"
  | "Kcert.Numerics.output.Tf32PipelineStage.tqe_mixed_stage_sound"
  | "Kcert.Numerics.output.Tf32PipelineStage.tre_mixed_stage_sound"
  | "Kcert.Numerics.output.Tf32PipelineStage.tri_mixed_stage_sound"
  | "Kcert.Numerics.output.Tf32PipelineStage.tmf_mixed_stage_sound"
  | "Kcert.Numerics.output.Tf32PipelineStage.tmef_mixed_stage_sound"
  | "Kcert.Numerics.output.Tf32PipelineStage.t3_mixed_stage_sound"
  | "Kcert.Numerics.output.Tf32PipelineStage.tp_mixed_stage_sound" -> name ^ "_at" ^ at
  | _ -> not_stated_prefix ^ " (A100 theorem: " ^ name ^ ")"
let h100_v0_profile = {profile_id="h100@v0";
  integer_target=K.h100_default_target;floating_target=K.h100_floating_default_target;
  f16_mma_envelope="h100-mma-f16-m16n8k16-envelope/v1";tf32_mma_envelope="h100-mma-f32-tf32-m16n8k8-envelope/v1";
  tf32_device_premise="h100_mma_tf32_numerical_conformance";tf32_progress_premise="h100_mma_tf32_native_responds";
  mma_budget_definition="h100-sequential-mma-output-budget/v1";
  fp32_approx_premise=Some "h100-fp32-approx-instructions/v1";tf32_allowances=11;tf32_theorem=h100_tf32_theorem;
  tf32_wgmma=Json.["kind",String "tf32-wgmma-gemm-native/v0";
    "request",String "contraction.tf32_wgmma";
    "sources",String "ordered GEMM with the single-TF32 body (fma(rna a, rna b, acc), k ascending from +0), row-major A, row-major or transposed B, no batch or mask, kact <= 16384";
    "instruction",String "wgmma.mma_async.sync.aligned.m64n128k8.f32.tf32.tf32";
    "target_envelope",String "h100-wgmma-f32-tf32-m64nNk8-documented-envelope/v0";
    "envelope_status",String "documented-derived from the PTX ISA wording; not validated on a device";
    "device_premise",String "h100_wgmma_tf32_documented_conformance";
    "progress_premise",String "none: the theorem constrains every machine run and states no finished run";
    "refinement_theorem",String "Kcert.Numerics.output.WgmmaTf32NativeRefinement.source_api_tf32_wgmma_refinement_documented";
    "terms_per_instruction",Integer 8L;"rounding_allowances_per_instruction",Integer 20L;
    "instruction_denominator",String "8388608";"instruction_noise",String "2^172";
    "source_denominator",String "16777216";"source_noise",String "2^148";
    "k_padding",String "K is padded in front to D = 32*max(1, ceil(kact/32)) positions with +0 words; the declared chain over D is the source chain over kact";
    "guard",String "every raw A and B word of the tile has magnitude bits below 0x5b800000 and rounds to a zero or normal TF32 word; otherwise the tile publishes the exact source word";
    "output_budget",String "ceil((accumulation_error_budget(D,2^24,2^148,T)+accumulation_error_budget(20*D/8,2^23,2^172,T))/2^149) units of 2^-149, T = sum |units(rna a)*units(rna b)| in units of 2^-298";
    "split",Object Json.["request",String "contraction.tf32_wgmma [grid] [\"split\"] (annotation kcert.wgmma_split)";
      "sources",String "ordered GEMM with the split body (fma(hi a, hi b, fma(hi a, lo b, fma(lo a, hi b, acc))), k ascending from +0), row-major A, row-major or transposed B, no batch or mask, kact <= 10240";
      "machine",String "spec/machine/WgmmaSplitTf32Contraction.v: the TF32 wgmma machine on an expanded instance of depth 3*D (hi parts stage the raw word, lo parts w - rna(w)); 3*D/8 instructions in groups of 48, each from +0, promoted into an FP32 accumulator by fma(1.0, partial, acc) from +0 in group order";
      "refinement_theorem",String "Kcert.Numerics.output.WgmmaSplitNativeRefinement.source_api_split_tf32_wgmma_refinement_documented";
      "guard",String "every raw A and B word of the tile and its FP32 difference w - rna(w) has magnitude bits below 0x5b800000 and rounds to a zero or normal TF32 word; otherwise the tile publishes the exact split source word";
      "output_budget",String "ceil((accumulation_error_budget(3*kact,2^24,2^148,T)+accumulation_error_budget(G,2^24,2^148,T+G*E)+G*E)/2^149) units of 2^-149, G = ceil(3*D/8/48) groups, E = accumulation_error_budget(48*20,2^23,2^172,T), T = sum of |units| of the 3*kact split terms in units of 2^-298"];
    "wide",Object Json.["requests",String "contraction.tf32_wgmma [grid] [\"wide\"] (single body, annotation kcert.wgmma_tma) and [\"wide-split\"] (split body, annotation kcert.wgmma_split), mapped with 384 threads";
      "kernel",String "emit/WgmmaWideGemmPrinter.v: a TMA producer warpgroup and two consumer warpgroups per 128 x NT block tile (NT = 256 single, 192 split); wgmma.mma_async.sync.aligned.m64n256k8 / m64n192k8.f32.tf32.tf32; dynamic shared memory";
      "machine",String "spec/machine/WgmmaWideContraction.v: the TF32 (or split) wgmma machine with the paired-warpgroup tile order";
      "refinement_theorem",String "Kcert.Numerics.output.WgmmaWideNativeRefinement.source_api_tf32_wgmma_wide_refinement_documented";
      "split_refinement_theorem",String "Kcert.Numerics.output.WgmmaWideNativeRefinement.source_api_split_tf32_wgmma_wide_refinement_documented";
      "guard",String "per consumer warpgroup: the guard of its 64 x NT machine tile (its A rows and the B tile), as for the 128-thread kernels";
      "output_budget",String "the budget of the 128-thread kernel of the same body over the same K"];
    "presplit",Object Json.["request",String "contraction.tf32_wgmma [grid] [\"presplit\"] (annotation kcert.wgmma_split; the body tells it from a split stage), mapped with 384 threads; needs cp.async.bulk.tensor and mbarrier";
      "sources",String "the pre-split GEMM over the two-plane workspaces of the pre-split stage (hi plane r*Kp+k, lo plane LO+r*Kp+k; A per row, B K-major per column; Kp a multiple of 16, at most 10240; LOA = M*Kp, LOB = N*Kp; kact <= Kp): fma(rna ah, rna bh, fma(rna ah, rna bl, fma(rna al, rna bh, acc))), k ascending from +0";
      "source_chain",String "spec/machine/PresplitTf32Gemm.v: gps_chain; analyses/ordered_gemm/GemmPresplitKernel.v: gps_source_kernel_bytes";
      "expanded_words",String "Kcert.Analyses.wgmma.WgmmaPresplitWords.wps_source_value_chain: gps_chain is wx_source_value at wps_xa/wps_xb (spec/machine/WgmmaExpandedTf32Contraction.v)";
      "kernel",String "emit/WgmmaPresplitGemmPrinter.v: a TMA producer warpgroup and two consumer warpgroups per 128 x 160 block tile; per 32-term chunk one rank-3 SWIZZLE_128B box of each workspace (both planes) straight into one of 3 operand stages of 72 KB (no rounding), 12 wgmma.mma_async.sync.aligned.m64n160k8.f32.tf32.tf32 per chunk (per K slice: lo A x hi B, hi A x lo B, hi A x hi B), one group in flight, the staged-word guard reads after the issue; promotion every 48 (groups of 4 chunks as inner loops); dynamic shared memory";
      "machine",String "spec/machine/WgmmaPresplitContraction.v: the expanded TF32 wgmma machine at wps_xa/wps_xb with the paired-warpgroup tile order and the fast-path guard wpm_guardb";
      "staging",String "Kcert.Analyses.wgmma.WgmmaPresplitPlan.wpl_staged: under the guard the TMA box placement is a staged image of the expanded instance";
      "refinement_theorem",String "Kcert.Numerics.output.WgmmaPresplitNativeRefinement.source_api_presplit_tf32_wgmma_refinement_documented";
      "guard",String "per consumer warpgroup: kact mod 4 = 0 (every box starts on 16 bytes), the TF32 machine guard of its 64 x 160 machine tile, and every staged word a TF32 fixed point (13 low bits zero), checked at run time; otherwise the tile is recomputed by the scalar pre-split chain";
      "status",String "printed"];
    "presplit_inkernel",Object Json.["request",String "contraction.tf32_wgmma [grid] [\"presplit-inkernel\"] (annotation kcert.wgmma_tma on the split body, which no other kernel of that annotation takes), mapped with 384 threads, or [\"presplit-inkernel-2c\"] with 512 (two converter warpgroups, #990), or [\"presplit-inkernel-2c-r0\"] with 512 and R0's early release and issue on every layout (#990); needs cp.async.bulk.tensor and mbarrier";
      "sources",String "the ordered GEMM with the split body over the caller's A and B (row-major A flattened over batches, split-K A, or transposed A without batches; TN or NN B, batched or not; no mask; kact <= 10240; 16-byte TMA strides)";
      "kernel",String "emit/WgmmaPresplitGemmPrinter.v (wpi_native_body): the pre-split kernel without the pre-pass; its producer warpgroup (32 registers) loads the raw FP32 tiles by TMA (one plane, 36 KB per chunk: K-major operands into their hi tile, N-major operands as 32 x 32 blocks into their lo tile), copies N-major blocks transposed into the hi tile, splits every hi-tile word in place into rna(x) and rna(x - rna(x)) (the lo tile), fences to the async proxy and arrives on the stage's full mbarrier; the consumers are the pre-split kernel's; for a slice-batched TN B (the Level 2 split-K partial GEMM) whose rows are at most 64 KiB apart, its lead thread also prefetches the raw B box of chunk g + 2 + d into L2 (cp.async.bulk.prefetch.tensor.2d.L2.global.tile: no destination, no mbarrier; h100_tma_prefetch_conformance, a cache hint); under [\"presplit-inkernel-2c\"] warpgroups 0 and 3 both convert (32 registers each, the consumers 224): each splits half of every stage's vectors and copies half of its N-major blocks, and the full mbarrier takes 256 arrivals; under [\"presplit-inkernel-2c-r0\"] the consumers release each chunk's own stage after wgmma.wait_group 0 and the lead converter thread issues the raw boxes of chunk g + 2 between the A and B splits of chunk g, for every layout (the slice-batched TN B always has it)";
      "staging",String "Kcert.Analyses.wgmma.WgmmaPresplitInkernel.wpi_staged: the split images of the raw boxes are the pre-split images over presplit_words of the caller's operands, word for word";
      "relation",String "presplit-tf32-wgmma-output-budget/v1 over the caller's A and B: the pre-split machine at presplit_words";
      "guard",String "the pre-split kernel's guard on the staged words; for a split-K A also kact mod 32 = 0 and every row active";
      "status",String "printed"];
    "conv",Object Json.["request",String "contraction.tf32_wgmma [grid] [\"conv\"] (annotation kcert.wgmma_split; the convolution body tells it apart), mapped with 288 threads, or [\"conv-gw\"] with 384 (the im2col form with three guard warps), or [\"conv-premised\"] with 320 (the guard-free im2col form, spec/machine/WgmmaConvUnguarded.v, correct for inputs in range), or [\"conv-pingpong\"] with the same 320 threads and input precondition, staggering the consumer warpgroups (annotation kcert.wgmma_tma); needs cp.async.bulk.tensor and mbarrier";
      "sources",String "the generalized TF32 convolution template in its NHWC form (one input channel of width W*IC, windows of width KW*IC at the column stride IC; bench/problems/kernelbench_conv_standard/nhwc.py) over the rounded NHWC input and KRSC weight workspaces; no bias, unit row stride, IC a multiple of 16, OC = 128";
      "kernel",String "emit/WgmmaConvPrinter.v: a TMA producer warpgroup and two consumer warpgroups per 128-pixel x OC block tile; per chunk of CH = 32 (or 16) channels of one tap a rank-4 box of the input (zero fill gives the padding) and a rank-3 box of the weight into a ring of 32-word stages (3 for CH = 32; 6 for CH = 16, two chunks per stage), CH/8 wgmma.mma_async.sync.aligned.m64n128k8.f32.tf32.tf32 per chunk onto one chain, one group in flight; dynamic shared memory";
      "machine",String "spec/machine/WgmmaConvContraction.v";
      "output_relation",String "Kcert.Analyses.numerics.WgmmaConvNumerics.wc_initial_run_outputs_related_at";
      "refinement_theorem",String "Kcert.Numerics.output.Tf32PipelineStage.source_api_tf32_wgmma_conv_refinement_views_at";
      "guard",String "per consumer warpgroup: every staged word of its 64-slot half and of the weight tile a TF32 fixed point, magnitude below tc_limit, zero or normal; otherwise the half is recomputed by tg_source_chain";
      "status",String "printed"]]}
let trn1_v0_profile = {profile_id="trn1@v0";
  integer_target=K.trn1_default_target;floating_target=K.trn1_floating_default_target;
  f16_mma_envelope="trn1-bf16-systolic-envelope/v0";tf32_mma_envelope="unsupported-on-trn1@v0";
  tf32_device_premise="trn_nc_matmul_bf16_conformance";tf32_progress_premise="none";
  mma_budget_definition="trn1-bf16-systolic-output-budget/v0";fp32_approx_premise=None;tf32_allowances=0;
  tf32_theorem=(fun name -> "not-stated-for-trn1@v0 (" ^ name ^ ")");tf32_wgmma=[]}
let trn2_v0_profile = {profile_id="trn2@v0";
  integer_target=K.trn2_default_target;floating_target=K.trn2_floating_default_target;
  f16_mma_envelope="trn2-fp8-double-row-envelope/v0";tf32_mma_envelope="unsupported-on-trn2@v0";
  tf32_device_premise="trn2_nc_matmul_fp8_conformance";tf32_progress_premise="none";
  mma_budget_definition="trn2-fp8-double-row-output-budget/v0";fp32_approx_premise=None;tf32_allowances=0;
  tf32_theorem=(fun name -> "not-stated-for-trn2@v0 (" ^ name ^ ")");tf32_wgmma=[]}
let tpu_v5e_v0_profile = {profile_id="tpu_v5e@v0";
  integer_target=K.tpu_v5e_default_target;floating_target=K.tpu_v5e_floating_default_target;
  f16_mma_envelope="tpu_v5e-bf16-mxu-envelope/v0";tf32_mma_envelope="unsupported-on-tpu_v5e@v0";
  tf32_device_premise="tpu_mxu_bf16_conformance";tf32_progress_premise="none";
  mma_budget_definition="tpu_v5e-bf16-mxu-output-budget/v0";fp32_approx_premise=None;tf32_allowances=0;
  tf32_theorem=(fun name -> "not-stated-for-tpu_v5e@v0 (" ^ name ^ ")");tf32_wgmma=[]}
let tpu_v6e_v0_profile = {profile_id="tpu_v6e@v0";
  integer_target=K.tpu_v6e_default_target;floating_target=K.tpu_v6e_floating_default_target;
  f16_mma_envelope="tpu_v6e-bf16-mxu-envelope/v0";tf32_mma_envelope="unsupported-on-tpu_v6e@v0";
  tf32_device_premise="tpu_mxu_bf16_conformance";tf32_progress_premise="none";
  mma_budget_definition="tpu_v6e-bf16-mxu-output-budget/v0";fp32_approx_premise=None;tf32_allowances=0;
  tf32_theorem=(fun name -> "not-stated-for-tpu_v6e@v0 (" ^ name ^ ")");tf32_wgmma=[]}
let target_profiles = [a100_v0_profile;h100_v0_profile;trn1_v0_profile;trn2_v0_profile;tpu_v5e_v0_profile;tpu_v6e_v0_profile]
let default_profile = a100_v0_profile
let known_profile id = List.exists (fun p -> p.profile_id=id) target_profiles
let select_profile = function
  | None -> default_profile
  | Some id -> (match List.find_opt (fun p -> p.profile_id=id) target_profiles with
    | Some p -> p | None -> failwith "unknown target profile")
let profile_target p floating device = (if floating then p.floating_target else p.integer_target) (coq_string device)
type numerical_binding = {bound:int;initialized:K.compiled_nested_initialization option;
  context:K.source_numerical_context;relations:K.source_numerical_context_relations}
type active_core = Exact_core of K.source_handle | Numerical_core of K.tracked_execution_handle
(* The one pass catalog a session uses: its identity, descriptions, application and replay. *)
type catalog = {catalog_identity:string;catalog_foundations:string list;catalog_registry:(string*int) list;
  catalog_apply:active_core -> K.source_pass_proposal -> active_core K.extension_result;
  catalog_replay:K.source_pass_proposal list -> active_core K.extension_result}
type session = {owner:unit ref;profile:target_profile;target:K.baseline_target;checked:K.source_session;initial:K.source_handle;numerical:numerical_binding option;
  signature:K.normalized_function;source_identity:string;catalog:catalog;policy:K.bound_source_numerical_policy;policy_name:string;policy_scope:K.arithmetic_observation_plan option;tf32:bool;
  premises:K.value_premise list;flag_premises:K.flag_premise list;
  (* the declared value premises; [premises] keeps those that discharge an mma.sync operand guard: their argument
     also carries a no-subnormal (or split-normal) premise (#1026); [split_premises] those with a split-normal one *)
  declared_premises:K.value_premise list;half_premises:K.value_premise list;normal_premises:K.normal_premise list;
  split_normal_premises:K.split_normal_premise list;split_premises:K.value_premise list}
type terminal_grid = {candidate:K.grid_stage_candidate; plan:K.source_launch_plan}
type handle = {owner:unit ref;core:active_core;identity:string;emitted:string;grid:terminal_grid option;
  mutable native_emissions:(string * string option) list;
  (* The assurance of a [contraction.ordered_fp32_tiles] emission through the tiles printer, by kind (#1649):
     "ots-proved" when core/OrderedTileSyncEmission.v printed its proved candidate, "legacy-unverified" for the
     legacy text. extract/public/worker.ml labels the kinds that never reach that printer. *)
  mutable native_assurance:(string * string) list;
  (* The theorem of a proved emission, by kind, for the warp programs of core/WarpSubgroupEmission.v and core/WarpSymbolicEmission.v (#1701). *)
  mutable proved_emissions:(string * string) list;
  bfloat_dot:K.bfloat_dot_schedule option;
  (* Whether this handle is the result of [contraction.fp8_block_mma_gemm] (#1549). *)
  fp8_block:bool;
  (* The tile requested by [contraction.ordered_fp32_tiles] when this handle is its result. *)
  tiles:int64 list option;
  (* Whether [tiles] was requested by [contraction.ordered_fp32_conv] (#434) rather than the GEMM pass. *)
  conv_tiles:bool;conv_epilogue:bool;conv_tail:bool;
  (* Whether [tiles] was requested by [contraction.ordered_fp32_tiles_epilogue]. *)
  gemm_epilogue:bool;
  (* Whether [tiles] was requested by [contraction.ordered_fp32_tiles_balanced]. *)
  balanced:bool;
  (* Whether this handle is the result of [contraction.tf32_phase_epilogue]. *)
  phase_epilogue:bool;
  (* Whether this handle is the result of [contraction.tf32_mma_gemm_epilogue]. *)
  mma_epilogue:bool;
  gemm_schedule:K.tm_schedule option;
  (* Whether this handle is the result of [contraction.tf32_row_conv_epilogue]. *)
  row_epilogue:bool;
  (* The persistent grid this handle requested when it is the result of [contraction.tf32_row_conv_interleave]
     (0 otherwise). That pass keeps the serial source, so its native launch is this grid of row-run blocks. *)
  interleave_grid:int64;phase_dimensions:(K.z*K.z) option;
  (* The persistent grid and the partials width when this handle is the result of
     [contraction.tf32_mma_gemm_epilogue [grid, W]] (#1343). That request keeps the serial two-nest source; where
     native emission selects the partials kernel (selected_partials: a TF32 session), its launch is this grid of
     [K.tmp_block_threads] blocks, and elsewhere the serial source's own launch. *)
  (* Whether this handle is the result of [loop.reduce_i32_subgroup] with [strings=["redux"]]. *)
  subgroup_redux:bool;
  (* Validated L2 cache/eviction hint config from [memory.cache_hint] (Wave 1D). *)
  cache_hint:K.cache_hint_config option;
  partials:(int64*int64) option}
type proposal = {candidate:string;name:string;version:int;stage:string;generation:int;sites:int list;integers:int64 list;strings:string list}
type description = {identity:string;generation:int;source_identity:string;entry_point:string;argument_abi:string list;
  launch_grid:int list;launch_block:int list;dynamic_smem:int64;cooperative:bool;registry:(string*int) list;numerical_policy:string}
type failure = Unknown_pass | Wrong_version | Wrong_stage | Stale_candidate | Unproved_premise | Rewrite_rejected
  | Retired_schedule of string
let hex text =
  let digits = "0123456789abcdef" in
  let out = Bytes.create (String.length text * 2) in
  String.iteri (fun index c -> let byte = Char.code c in
    Bytes.set out (index * 2) digits.[byte lsr 4];
    Bytes.set out (index * 2 + 1) digits.[byte land 15]) text;
  Bytes.to_string out
(* Canonical serialization ignores physical sharing, which can differ between
   native and bytecode builds. Lossless byte runs compact repeated unary
   prefixes without replacing any source or receipt field by a digest.
   A 255 marker is followed by a base-128 run length and the repeated byte;
   every literal 255 is escaped, so the encoding is uniquely decodable. *)
let compact_runs text =
  let out = Buffer.create (min 65536 (String.length text)) in
  let rec length n =
    Buffer.add_char out (Char.chr ((n land 127) lor (if n > 127 then 128 else 0)));
    if n > 127 then length (n lsr 7) in
  let position = ref 0 in
  while !position < String.length text do
    let byte = text.[!position] in
    let limit = ref (!position + 1) in
    while !limit < String.length text && text.[!limit] = byte do incr limit done;
    let count = !limit - !position in
    if count >= 4 || Char.code byte = 255 then (
      Buffer.add_char out (Char.chr 255); length count; Buffer.add_char out byte)
    else for _ = 1 to count do Buffer.add_char out byte done;
    position := !limit
  done;
  Buffer.contents out
let token payload = build ^ ":rle1:" ^ hex (compact_runs (Marshal.to_string payload [Marshal.No_sharing]))
(* The default profile keeps the identity payload of earlier releases. *)
let profile_token p payload = if p.profile_id=default_profile.profile_id then token payload else token (p.profile_id,payload)
let owned (s:session) (h:handle) = s.owner == h.owner
let numerical_binding (s:session) = match s.numerical with Some value -> value | None -> failwith "missing checked numerical context"
let numerical_call (s:session) f = let b=numerical_binding s in
  let policy=match b.initialized with
    | Some initialized -> initialized.K.initialized_nested_policy | None -> s.policy in
  f s.target s.checked policy b.relations b.context
let active_source s = function Exact_core core -> core.K.stage_source
  | Numerical_core core -> numerical_call s K.tracked_execution_source core
let active_checked s = function Exact_core core -> K.ExistingExecutionStage core.K.stage_checked
  | Numerical_core core -> numerical_call s K.tracked_execution_checked core
let active_generation s = function Exact_core core -> core.K.stage_generation
  | Numerical_core core -> numerical_call s K.tracked_execution_generation core
let active_emission s = function Exact_core core -> K.source_api_emit s.target s.checked core
  | Numerical_core core -> numerical_call s K.tracked_execution_api_emit core
let active_native_emission s = function
  | Exact_core core -> K.source_api_emit_native s.target s.checked core
  | Numerical_core core -> numerical_call s K.tracked_emit_native core
(* A TF32 session with value premises (#462) selects the guard-free convolution kernel when they
   discharge its guard, and (tf32-input-precondition) the guard-free single-pass GEMM and phase-convolution
   kernels when they cover both operands; a session without premises keeps the existing selection unchanged. *)
let active_bound_emission s include_noalias = function
  | Exact_core core when s.tf32 && s.premises<>[] ->
      K.source_api_emit_native_bounds_tf32_input_range s.target s.checked core include_noalias s.premises
  | Numerical_core core when s.tf32 && s.premises<>[] ->
      numerical_call s K.tracked_emit_native_bounds_tf32_input_range core include_noalias s.premises
  | Exact_core core when s.tf32 -> K.source_api_emit_native_bounds_tf32 s.target s.checked core include_noalias
  | Numerical_core core when s.tf32 -> numerical_call s K.tracked_emit_native_bounds_tf32 core include_noalias
  | Exact_core core -> K.source_api_emit_native_bounds s.target s.checked core include_noalias
  | Numerical_core core -> numerical_call s K.tracked_emit_native_bounds core include_noalias
let active_plan s = function Exact_core core -> K.ExistingLaunchDescription (K.source_api_plan s.target s.checked core)
  | Numerical_core core -> numerical_call s K.tracked_execution_api_plan core
let active_shape s core = match active_plan s core with
  | K.ExistingLaunchDescription plan -> plan.K.source_plan_shape
  | K.OwnedLaunchDescription shape -> shape
let active_dynamic s core = match active_plan s core with
  | K.ExistingLaunchDescription plan -> plan.K.source_plan_dynamic
  | K.OwnedLaunchDescription _ -> zi 0
let active_participants s core = match active_plan s core with
  | K.ExistingLaunchDescription plan -> plan.K.source_plan_participants
  | K.OwnedLaunchDescription _ -> K.CompleteLaunchParticipants
let active_is_exact s = function Exact_core _ -> true | Numerical_core core ->
  numerical_call s K.tracked_execution_is_exact core
let active_receipt s = function Exact_core _ -> None | Numerical_core core ->
  let b=numerical_binding s in Some (match b.initialized with
    | Some initialized -> K.registered_nested_execution_receipt s.target s.checked b.bound initialized core
    | None -> K.registered_exact_execution_receipt s.target s.checked s.policy b.context core)
let initial_active (s:session) = match s.numerical with None -> Exact_core s.initial
  | Some b -> Numerical_core (match b.initialized with
    | Some initialized -> K.initialized_tracked_execution_handle s.target s.checked b.bound initialized s.initial
    | None -> K.initial_tracked_execution_handle s.target s.checked s.policy b.relations b.context)
let bfloat_native_policy = native_string K.bfloat_native_policy
let fp8_native_policy = native_string K.fp8_native_policy
let persistent_rnn = "loop.persistent_rnn"
let grid_enabled (s:session) =
  (s.profile.profile_id="a100@v0" || s.profile.profile_id="h100@v0") && not s.tf32 && s.policy_name<>bfloat_native_policy && s.policy_name<>fp8_native_policy && K.exact_source_policyb s.policy
let generation s h =
  native_nat (active_generation s h.core) + (match h.grid with Some _ -> 1 | None -> 0)
let launch_shape s h = match h.grid with
  | Some grid -> grid.plan.K.source_plan_shape | None -> active_shape s h.core
let launch_dynamic s h = match h.grid with
  | Some grid -> grid.plan.K.source_plan_dynamic
  | None ->
      if h.bfloat_dot = Some K.BFloatMma && s.profile.profile_id = h100_v0_profile.profile_id
      then z 17440L
      else active_dynamic s h.core
let launch_participants s h = match h.grid with
  | Some grid -> grid.plan.K.source_plan_participants | None -> active_participants s h.core
(* The [grid, W] of a [contraction.tf32_mma_gemm_epilogue [grid, W]] handle (#1343) exactly when native emission selects
   the partials kernel: in a TF32 session, with no schedule (the request carries no strings; the schedule branch of
   emit_native_kind is tried first). Every other session keeps the serial two-nest source, which emission prints with
   its own launch, so the reported launch (describe), the native emission and the pipeline policy grid all take the
   partials grid from here and never from the request alone. *)
let selected_partials (s:session) h = match h.partials with
  | Some partials when s.tf32 && h.gemm_schedule=None && h.phase_dimensions=None && h.grid=None -> Some partials
  | _ -> None
let make_handle ?(bfloat_dot=None) ?(fp8_block=false) ?(phase_dimensions=None) ?(gemm_schedule=None) ?(tiles=None) ?(conv=false) ?(epilogue=false) ?(conv_tail=false) ?(gemm_epilogue=false) ?(balanced=false) ?(phase_epilogue=false) ?(mma_epilogue=false) ?(row_epilogue=false) ?(interleave_grid=0L) ?(subgroup_redux=false) ?(cache_hint=None) ?(partials=None) (s:session) core = match active_emission s core with None -> None
  | Some text -> let emitted=native_string text in
      let payload=(s.source_identity,native_nat (active_generation s core),active_source s core,active_plan s core,
        active_receipt s core,emitted) in
      let base_identity = match tiles with None -> if phase_dimensions<>None then token (payload,"wgmma-phase-store",phase_dimensions)
          else if gemm_schedule<>None then token (payload,"tf32-gemm-schedule",mma_epilogue,gemm_schedule)
          else if bfloat_dot<>None then token (payload,bfloat_dot)
          else if fp8_block then token (payload,native_string K.fp8_block_pass_name)
          else if phase_epilogue then token (payload,"contraction.tf32_phase_epilogue")
          else if partials<>None then token (payload,"contraction.tf32_mma_gemm_epilogue",partials)
          else if mma_epilogue then token (payload,"contraction.tf32_mma_gemm_epilogue")
          else if row_epilogue then token (payload,"contraction.tf32_row_conv_epilogue")
          else if interleave_grid<>0L then token (payload,"contraction.tf32_row_conv_interleave",interleave_grid)
          else if subgroup_redux then token (payload,"loop.reduce_i32_subgroup","redux")
          else token payload
        | Some integers ->
            if gemm_epilogue then token (payload,"contraction.ordered_fp32_tiles_epilogue",integers)
            else if balanced then token (payload,"contraction.ordered_fp32_tiles_balanced",integers)
            else if conv_tail then token (payload,"contraction.ordered_fp32_conv_tail",integers)
            else if epilogue then token (payload,"contraction.ordered_fp32_conv_epilogue",integers)
            else if conv then token (payload,"contraction.ordered_fp32_conv",integers)
            else token (payload,integers) in
      let identity = match cache_hint with
        | None -> base_identity
        | Some cfg -> token (base_identity,"memory.cache_hint",cfg) in
      (* Handles without a requested tile keep their existing identities. *)
      Some {owner=s.owner;core;emitted;grid=None;native_emissions=[];native_assurance=[];proved_emissions=[];bfloat_dot;fp8_block;tiles;conv_tiles=conv;conv_epilogue=epilogue;conv_tail;gemm_epilogue;balanced;phase_epilogue;mma_epilogue;gemm_schedule;row_epilogue;interleave_grid;phase_dimensions;subgroup_redux;cache_hint;partials;identity}
let ordered_tile_pass = lazy (native_string K.source_ordered_tile_pass_name)
let ordered_conv_pass = lazy (native_string K.source_ordered_conv_pass_name)
let ordered_conv_epilogue_pass = lazy (native_string K.source_ordered_conv_epilogue_pass_name)
let ordered_conv_tail_pass = lazy (native_string K.source_ordered_conv_tail_pass_name)
let requested_conv p = p.name=Lazy.force ordered_conv_pass
let requested_conv_epilogue p = p.name=Lazy.force ordered_conv_epilogue_pass
let requested_conv_tail p = p.name=Lazy.force ordered_conv_tail_pass
let ordered_gemm_epilogue_pass = lazy (native_string K.source_ordered_gemm_epilogue_pass_name)
let requested_gemm_epilogue p = p.name=Lazy.force ordered_gemm_epilogue_pass
let ordered_balanced_pass = lazy (native_string K.source_ordered_tile_balanced_pass_name)
let requested_balanced p = p.name=Lazy.force ordered_balanced_pass
let tf32_phase_epilogue_pass = lazy (native_string K.source_tf32_phase_epilogue_pass_name)
let requested_phase_epilogue p = p.name=Lazy.force tf32_phase_epilogue_pass
let tf32_mma_gemm_epilogue_pass = lazy (native_string K.source_tf32_mma_gemm_epilogue_pass_name)
let requested_mma_epilogue p = p.name=Lazy.force tf32_mma_gemm_epilogue_pass
let requested_gemm_schedule p =
  if p.name="contraction.tf32_mma_gemm" || requested_mma_epilogue p then
    match K.tm_parse_schedule (List.map coq_string p.strings) with
    | Some ((K.TmTail128 | K.TmSteadyPeel | K.TmTileSetup | K.TmWide256 | K.TmStagedCs | K.TmSmall64) as schedule) -> Some schedule
    | _ -> None
  else None
let tf32_row_conv_epilogue_pass = lazy (native_string K.source_tf32_row_conv_epilogue_pass_name)
let requested_row_epilogue p = p.name=Lazy.force tf32_row_conv_epilogue_pass
let tf32_row_conv_interleave_pass = lazy (native_string K.source_tf32_row_conv_interleave_pass_name)
let requested_row_interleave p = p.name=Lazy.force tf32_row_conv_interleave_pass
let requested_interleave_grid p = match p.integers with [grid] when requested_row_interleave p -> grid | _ -> 0L
let requested_partials p = match p.integers with [grid;width] when requested_mma_epilogue p -> Some (grid,width) | _ -> None
(* Native selectors 1, 4 and 5 retain register staging with vector output stores,
   group-M raster and the K8 stagger, respectively. Selectors 2 and 3 selected
   the cp.async ring, which was retired (#1697); [retired_ring] refuses its strings. *)
let requested_stages p =
  if p.name=Lazy.force ordered_tile_pass || requested_gemm_epilogue p then
    if p.strings=["register-vector-store"] then [1L]
    else if p.name=Lazy.force ordered_tile_pass && p.strings=["group-m"] then [4L]
    else if p.name=Lazy.force ordered_tile_pass && p.strings=["stagger-k8"] then [5L]
    else []
  else []
(* The strings of the retired cp.async ring (#1697): refused with a reason that
   names the proved default, never aliased to it. *)
let retired_ring p =
  if (p.name=Lazy.force ordered_tile_pass || requested_gemm_epilogue p) &&
     List.mem p.strings [["cp-async"];["cp-async";"2"];["cp-async";"3"]] then
    Some (Printf.sprintf "retired-schedule: the cp.async ring of %s (strings %s) was retired (#1697); \
      omit the strings to select the stage-0 default, the register-staged double buffer proved by \
      core/OrderedTileSyncEmission.v (assurance ots-proved where its gate admits the tile)"
      p.name (String.concat " " (List.map (Printf.sprintf "%S") p.strings)))
  else None
let requested_subgroup_redux p = p.name="loop.reduce_i32_subgroup" && p.strings=["redux"]
let requested_cache_hint p =
  if p.name="memory.cache_hint" then K.parse_cache_hint_strings (List.map coq_string p.strings) else None
let requested_tiles p =
  if p.name=Lazy.force ordered_tile_pass || requested_conv p || requested_conv_epilogue p || requested_conv_tail p || requested_gemm_epilogue p || requested_balanced p
  then Some (p.integers @ requested_stages p) else None
let floating_type = function K.NormalizedFloating _ | K.NormalizedFloatingMemref _ -> true | _ -> false
let hopper_unary_site site = K.hardware_site_is_tanh site || K.hardware_site_is_rsqrt site
let native_observation_policy (s:session) =
  if not (K.source_api_has_arithmetic s.target s.checked) then
    Object ["schema",String "exact-initialized-bytes/v1"]
  else match K.source_api_arithmetic_observation s.target s.checked with
  | None -> Object ["schema",String "unsupported-arithmetic-observation/v1"]
  (* Host execution uses reference words. A caller oracle checks the device
     results for all active outputs affected by a hardware site. *)
  | Some plan when K.source_api_has_hardware_arithmetic s.target s.checked ->
      (match plan.K.arithmetic_format with
      | K.Binary32 -> Object ["schema",String "hardware-arithmetic-outputs/v1";"format",String "f32";
          "count_argument",Integer (Int64.of_int (native_nat plan.K.arithmetic_count_argument));
          "elements_per_count",Integer (native_z plan.K.arithmetic_elements_per_count);
          "output_arguments",Array (List.map (fun position -> Integer (Int64.of_int (native_nat position))) plan.K.arithmetic_output_arguments);
          "model",String (if List.exists hopper_unary_site (K.source_api_hardware_arithmetic_sites s.target s.checked)
            then "hopper-unary-reference/v1" else "consistency-witnesses/v1");
          "value_check",String "declared-bound-oracle-required"]
      | K.Binary16 | K.BFloat16 | K.Float8E5M2 | K.Float8E4M3FN -> Object ["schema",String "unsupported-arithmetic-observation/v1"])
  | Some plan ->
      let scale = native_z plan.K.arithmetic_elements_per_count in
      let outputs=Array (List.map (fun position -> Integer (Int64.of_int (native_nat position))) plan.K.arithmetic_output_arguments) in
      let count=Integer (Int64.of_int (native_nat plan.K.arithmetic_count_argument)) in
      (match plan.K.arithmetic_format with
      | (K.Binary16 | K.BFloat16 | K.Float8E5M2 | K.Float8E4M3FN) as format -> Object ["schema",String "arithmetic-nan-outputs/v3";
          "format",String (native_string (K.normalized_format format));
          "count_argument",count;"elements_per_count",Integer scale;"output_arguments",outputs]
      | K.Binary32 -> Object (["schema",String (if scale = 1L then "arithmetic-nan-outputs/v1" else "arithmetic-nan-outputs/v2");
          "count_argument",count;"output_arguments",outputs]
          @ if scale = 1L then [] else ["elements_per_count",Integer scale]))
let floating_primitive operation = List.exists (fun (_,ty) -> floating_type ty) (operation.K.primitive_operands @ operation.K.primitive_results)
let rec floating_region (K.NormalizedRegion (_,body)) = floating_body body
and floating_body = function K.NormalizedEnd operation -> floating_primitive operation
  | K.NormalizedDo (instruction,tail) -> floating_instruction instruction || floating_body tail
  | K.NormalizedVectorDo (transport,tail) ->
      (match transport.K.normalized_vector_kind with K.FloatingStorage _ -> true | _ -> false) || floating_body tail
  | K.NormalizedPacketDo _ -> true
  | K.NormalizedMacroDo (macro,tail) -> List.exists floating_primitive (K.normalized_macro_expansion macro) || floating_body tail
and floating_instruction = function K.NormalizedPrimitiveInstruction operation -> floating_primitive operation
  | K.NormalizedForInstruction (operation,body) -> floating_primitive operation || floating_region body
  | K.NormalizedIfInstruction (operation,yes,no) -> floating_primitive operation || floating_region yes || floating_region no
  | _ -> false
(* Integer sessions use the strict catalog, floating sessions the numerical source catalog, and
   sessions with a compiled nested dot context the tracked numerical catalog. *)
let select_catalog target checked policy uses_floating numerical bfloat_native fp8_native =
  let foundations=if uses_floating then List.map native_string K.numerical_source_catalog_foundations else [] in
  let entries=List.map (fun item -> native_string item.K.catalog_entry_name,native_nat item.K.catalog_entry_version) in
  let lift wrap=function K.ExtensionRejected reason -> K.ExtensionRejected reason | K.ExtensionAccepted next -> K.ExtensionAccepted (wrap next) in
  if fp8_native then
    {catalog_identity=fp8_native_policy;catalog_foundations=foundations;
     catalog_registry=entries (K.fp8_native_descriptions target checked);
     catalog_apply=(fun core proposal -> match core with
       | Exact_core layout -> lift (fun next -> Exact_core next) (K.fp8_native_apply_layout target checked layout proposal)
       | Numerical_core _ -> K.ExtensionRejected K.UnknownPass);
     catalog_replay=(function [] -> lift (fun core -> Exact_core core) (K.source_api_replay target checked [])
       | _ -> K.ExtensionRejected K.RewriteRejected)}
  else if bfloat_native then
    {catalog_identity=bfloat_native_policy;catalog_foundations=foundations;
     catalog_registry=entries (K.bfloat_native_descriptions target checked);
     catalog_apply=(fun core proposal -> match core with
       | Exact_core layout -> lift (fun next -> Exact_core next) (K.bfloat_native_apply_layout target checked layout proposal)
       | Numerical_core _ -> K.ExtensionRejected K.UnknownPass);
     catalog_replay=(function [] -> lift (fun core -> Exact_core core) (K.source_api_replay target checked [])
       | _ -> K.ExtensionRejected K.RewriteRejected)}
  else match numerical with
  | Some ({initialized=Some initialized;_} as b) ->
      {catalog_identity=native_string K.registered_nested_catalog_identity;catalog_foundations=foundations;
       catalog_registry=entries (K.registered_nested_execution_descriptions target checked b.bound initialized);
       catalog_apply=(fun core p -> match core with
         | Numerical_core core -> lift (fun next -> Numerical_core next) (K.registered_nested_execution_apply target checked b.bound initialized core p)
         | Exact_core _ -> K.ExtensionRejected K.UnknownPass);
       catalog_replay=(fun ps -> lift (fun core -> Numerical_core core) (K.registered_nested_execution_replay target checked b.bound initialized ps))}
  | Some ({initialized=None;_} as b) ->
      {catalog_identity=native_string K.registered_exact_catalog_identity;catalog_foundations=foundations;
       catalog_registry=entries (K.registered_exact_execution_descriptions target checked policy b.context);
       catalog_apply=(fun core p -> match core with
         | Numerical_core core -> lift (fun next -> Numerical_core next) (K.registered_exact_execution_apply target checked policy b.context core p)
         | Exact_core _ -> K.ExtensionRejected K.UnknownPass);
       catalog_replay=(fun ps -> lift (fun core -> Numerical_core core) (K.registered_exact_execution_replay target checked policy b.context ps))}
  | None ->
      let identity,descriptions,apply,replay=if uses_floating then
          K.numerical_source_catalog_identity,K.numerical_source_catalog_api_descriptions,K.numerical_source_catalog_api_apply,K.numerical_source_catalog_api_replay
        else K.strict_source_catalog_identity,K.source_api_descriptions,K.source_api_apply,K.source_api_replay in
      {catalog_identity=native_string identity;catalog_foundations=foundations;catalog_registry=entries (descriptions target checked);
       catalog_apply=(fun core p -> match core with
         | Exact_core core -> lift (fun next -> Exact_core next) (apply target checked core p)
         | Numerical_core _ -> K.ExtensionRejected K.UnknownPass);
       catalog_replay=(fun ps -> lift (fun core -> Exact_core core) (replay target checked ps))}
let intake_profiled profile ~device ~normalized_source ~contract ~witness ~numerical_policy = try
  let selected=select_profile profile in
  if String.length normalized_source>4194304 || String.length contract>1048576 || String.length witness>8388608 || device="" then None else
  let source,selector,signature=source_of_json (parse normalized_source) in
  let schema=contract_of_json (parse contract) in let values,entries,evidence=caller_of_json signature (parse witness) in
  let premises=contract_premises_of_json (parse contract) in
  (* A premise names a binary32 memref parameter. *)
  List.iter (fun premise -> match List.nth_opt signature.K.function_parameters (native_nat premise.K.premise_argument) with
    | Some (_,K.NormalizedFloatingMemref (K.Binary32,_,_,_)) -> ()
    | _ -> failwith "value premise on a non-f32 memref argument") premises;
  let half_premises=contract_half_premises_of_json (parse contract) in
  List.iter (fun premise -> match List.nth_opt signature.K.function_parameters (native_nat premise.K.premise_argument) with
    | Some (_,K.NormalizedFloatingMemref (K.Binary16,_,_,_)) -> ()
    | _ -> failwith "half value premise on a non-f16 memref argument") half_premises;
  let flag_premises=contract_flag_premises_of_json (parse contract) in
  List.iter (fun premise -> match List.nth_opt signature.K.function_parameters (native_nat premise.K.flag_argument) with
    | Some (_,K.NormalizedFloatingMemref (K.Binary32,_,_,_)) -> ()
    | _ -> failwith "flagged premise on a non-f32 memref argument") flag_premises;
  if premises<>[] && flag_premises<>[] then failwith "a contract carries value premises or flagged premises, not both";
  contract_clause_kinds_checked (parse contract);
  let normal_premises=contract_normal_premises_of_json (parse contract) in
  let split_normal_premises=contract_split_normal_premises_of_json (parse contract) in
  let binary32_argument what position = match List.nth_opt signature.K.function_parameters position with
    | Some (_,K.NormalizedFloatingMemref (K.Binary32,_,_,_)) -> ()
    | _ -> failwith (what^" premise on a non-f32 memref argument") in
  List.iter (fun p -> binary32_argument "no-subnormal" (native_nat p)) normal_premises;
  List.iter (fun p -> binary32_argument "split-normal" (native_nat p)) split_normal_premises;
  if (normal_premises<>[] || split_normal_premises<>[]) && flag_premises<>[] then
    failwith "a contract carries operand-class premises beside value premises, not beside flagged premises";
  let split_at position=List.exists (fun p -> native_nat p=position) split_normal_premises in
  let normal_at position=split_at position ||
    List.exists (fun p -> native_nat p=position) normal_premises in
  let declared_premises=premises in
  let split_premises=List.filter (fun p -> split_at (native_nat p.K.premise_argument)) declared_premises in
  let premises=List.filter (fun p -> normal_at (native_nat p.K.premise_argument)) declared_premises in
  let uses_floating=List.exists (fun (_,ty) -> floating_type ty) signature.K.function_parameters || floating_region signature.K.function_body in
  let target=profile_target selected uses_floating device in
  match K.source_api_intake_evidence target source selector schema values entries evidence with
  | None -> None | Some (K.ExistT (checked,initial)) ->
      (* The TF32 policy keeps exact stages; only native emission may select the TF32 recipe. *)
      let tf32=numerical_policy=native_string K.source_tf32_mma_policy_name in
      let bfloat_native=numerical_policy=bfloat_native_policy in
      let fp8_native=numerical_policy=fp8_native_policy in
      if (tf32 && not (K.source_tf32_mma_policy_targetb target)) ||
         (bfloat_native && (not uses_floating || K.bfloat_dot_target target=None)) ||
         (fp8_native && (not uses_floating || K.fp8_block_target target=None)) then None else
      let bfloat_native=bfloat_native || fp8_native in
      match K.bind_source_numerical_policy target source selector schema checked.K.session_admission
        (coq_string (if tf32 || bfloat_native then "exact" else numerical_policy)) with
      | None -> None
      | Some policy ->
        let policy_name=if tf32 || bfloat_native then numerical_policy
          else native_string (K.source_numerical_policy_name target policy) in
        let policy_scope=match policy with
          | K.SourceExactPolicy -> None
          | K.SourceDotPolicy _ | K.SourceMmaDotPolicy | K.SourceH100MmaDotPolicy ->
              K.source_policy_output_plan target source selector schema checked.K.session_admission in
        let numerical=if bfloat_native then None else match policy with K.SourceDotPolicy _ ->
          let bound=K.normalized_rewrite_fresh_base signature in
          let init_premises=if policy_name="fp16-reassociated-fma/v1" then half_premises else declared_premises in
          (match K.certify_nested_context_initialization target checked bound init_premises (coq_string policy_name) with
           | None -> None | Some initialized -> Some {bound;initialized=Some initialized;
              context=K.initialized_nested_context target checked bound initialized;
              relations=K.initialized_nested_relations target checked bound initialized})
          | K.SourceExactPolicy when uses_floating ->
            (match K.certify_exact_source_context target checked policy with
             | None -> None | Some context -> Some {bound=0;initialized=None;
                 context;relations=K.exact_source_relations})
          | _ -> None in
        let catalog=select_catalog target checked policy uses_floating numerical bfloat_native fp8_native in
        let numerical_descriptor=Option.map (fun b -> b.context.K.source_context_descriptor) numerical in
        let s={owner=ref ();profile=selected;target;checked;initial;signature;policy;policy_name;policy_scope;numerical;tf32;premises;flag_premises;
          declared_premises;half_premises;normal_premises;split_normal_premises;split_premises;
          catalog;source_identity=profile_token selected (device,normalized_source,contract,policy_name,policy_scope,
            catalog.catalog_identity,catalog.catalog_foundations,numerical_descriptor)} in
        Option.map (fun h -> s,h) (make_handle s (initial_active s))
  with error -> refusal_or_internal None error
let intake_with_policy ~device ~normalized_source ~contract ~witness ~numerical_policy =
  intake_profiled None ~device ~normalized_source ~contract ~witness ~numerical_policy
let intake_with_profile ~profile ~device ~normalized_source ~contract ~witness ~numerical_policy =
  intake_profiled (Some profile) ~device ~normalized_source ~contract ~witness ~numerical_policy
let intake ~device ~normalized_source ~contract ~witness =
  intake_with_policy ~device ~normalized_source ~contract ~witness ~numerical_policy:"exact"
let requested_bfloat_dot p =
  List.find_opt (fun schedule -> p.name=native_string (K.bfloat_dot_pass_name schedule))
    [K.BFloatMma; K.BFloatLinear; K.BFloatTree]
let requested_fp8_block p = p.name=native_string K.fp8_block_pass_name
let fp8_block_native s h kind include_noalias =
  let label,text=match h.core with
    | Exact_core core -> K.source_api_emit_fp8_block_composite s.target s.checked core include_noalias
    | Numerical_core core -> numerical_call s K.tracked_emit_fp8_block_composite core include_noalias in
  (match label with
   | K.FbAsyncSyncProved -> h.native_assurance <- (kind,"async-sync-proved-fp8-block")::h.native_assurance
   | K.FbLegacy -> ());
  text
let native_dot h = h.bfloat_dot<>None || h.fp8_block
let bfloat_dot_native s h kind schedule include_noalias =
  let flags=match h.core with
    | Exact_core core -> K.source_api_native_noalias_mask s.target s.checked core
    | Numerical_core core -> numerical_call s K.tracked_native_noalias_mask core in
  let flags=if include_noalias then flags else List.map (fun _ -> false) flags in
  let res=K.bfloat_dot_verified_print_module s.target (K.source_api_native_origin s.target s.checked)
    flags schedule (active_source s h.core) in
  (match res, schedule with
   | Some _, K.BFloatMma -> h.native_assurance <- (kind,"async-sync-proved-bfloat-mma")::h.native_assurance
   | Some _, (K.BFloatLinear | K.BFloatTree) -> h.native_assurance <- (kind,"proved-bfloat-nwp")::h.native_assurance
   | None, _ -> ());
  res
(* Record the assurance label of a Wave 4 sync-SMEM OTG/OTC/Transpose composite (#1706). *)
let otsc_record h kind = function
  | K.OtscGemmProved -> h.native_assurance <- (kind,"async-sync-proved-otg")::h.native_assurance
  | K.OtscGemmEpilogueProved -> h.native_assurance <- (kind,"async-sync-proved-otg-epilogue")::h.native_assurance
  | K.OtscBalancedProved -> h.native_assurance <- (kind,"async-sync-proved-otg-balanced")::h.native_assurance
  | K.OtscConvProved -> h.native_assurance <- (kind,"async-sync-proved-otc")::h.native_assurance
  | K.OtscConvTailProved -> h.native_assurance <- (kind,"async-sync-proved-otc-tail")::h.native_assurance
  | K.OtscPhaseConvProved -> h.native_assurance <- (kind,"async-sync-proved-phase-conv")::h.native_assurance
  | K.OtscTransposeProved -> h.native_assurance <- (kind,"async-sync-proved-transpose")::h.native_assurance
  | K.OtscActivatedTransposeProved -> h.native_assurance <- (kind,"async-sync-proved-activated-transpose")::h.native_assurance
  | K.OtscLegacy -> ()
let otsc_labelled h kind (label,text) = otsc_record h kind label; text
(* Record the assurance label of a stage-0 ordered-tile emission (#1649) and return its text.
   When OTS declines (OtsHintedLegacy), try the Wave 4 sync-SMEM OTG composite (#1706). *)
let stage0_labelled h kind integers result fallback_smem =
  (* #1698: a proved text gets the request's own occupancy hint (emit/OccupancyHint.v), which the theorem does not cover. *)
  let label,text=K.ots_hinted_emission integers result in
  match label with
  | K.OtsHintedProved -> h.native_assurance <- (kind,"ots-proved")::h.native_assurance; text
  | K.OtsHintedProvedHinted -> h.native_assurance <- (kind,"ots-proved+occupancy-hint")::h.native_assurance; text
  | K.OtsHintedLegacy ->
      match fallback_smem () with
      | (K.OtscLegacy,_) | (_,None) ->
          h.native_assurance <- (kind,"generic-serial")::h.native_assurance; text
      | (slabel,Some stext) -> otsc_record h kind slabel; Some stext
(* The same for contraction.ordered_fp32_conv (#1700), plus the async-sync-proved Winograd F(2x2, 3x3) composite
   (#1697 / #1706 Wave 2 Slice 5) on 3-integer Winograd launches and Wave 4 sync-SMEM conv/phase/transpose composites
   (#1706). A legacy text gets no entry. *)
let conv_labelled s h kind integers (label,text) fallback_smem =
  match label with
  | K.OcsProved -> h.native_assurance <- (kind,"conv-proved")::h.native_assurance; text
  | K.OcsProvedHinted -> h.native_assurance <- (kind,"conv-proved+occupancy-hint")::h.native_assurance; text
  | K.OcsLegacy ->
      let wlabel,wtext=match h.core with
        | Exact_core core -> K.source_api_emit_native_bounds_winograd_composite s.target s.checked core (kind="emit-native-facts") integers
        | Numerical_core core -> numerical_call s K.tracked_emit_native_bounds_winograd_composite core (kind="emit-native-facts") integers in
      (match wlabel with
       | K.WgConvAsyncSyncProved -> h.native_assurance <- (kind,"async-sync-proved-winograd")::h.native_assurance; wtext
       | K.WgConvLegacy ->
           match fallback_smem () with
           | (K.OtscLegacy,_) | (_,None) -> text
           | (slabel,Some stext) -> otsc_record h kind slabel; Some stext)
(* The same for contraction.ordered_fp32_conv_epilogue (#1700). A refused emission (#1701) has no text and no entry. *)
let conv_epilogue_labelled h kind (label,text) =
  (match label with
   | K.CesProved -> h.native_assurance <- (kind,"conv-epilogue-proved")::h.native_assurance
   | K.CesProvedHinted -> h.native_assurance <- (kind,"conv-epilogue-proved+occupancy-hint")::h.native_assurance
   | K.CesRefused -> ());
  text
(* The proved warp program of a warp fold, a warp row or an i32 subgroup stage (#1701). [None] for every other stage,
   and for a program that fails its check. No such stage has a legacy text (wf_print_function_refuses_warp_rows,
   wf_print_function_refuses_proved_stages and the other refusals of emit/TargetMacroPrinter.v), so its emission is
   then refused. The plans need the noalias facts of "emit-native-facts". *)
let warp_emission s h kind =
  if kind<>"emit-native-facts" then None else
  let record file theorem text =
    if text<>None then h.proved_emissions <- (kind,"Kcert.Core." ^ file ^ "." ^ theorem)::h.proved_emissions;
    text in
  match h.core with
  | Exact_core core -> (match K.source_api_emit_native_warp s.target s.checked core with
    | None -> if h.subgroup_redux then
        record "WarpSubgroupEmission" "subgroup_redux_emit_proved_sound" (K.source_api_emit_native_subgroup_redux s.target s.checked core)
      else
        record "WarpSubgroupEmission" "subgroup_emit_proved_sound" (K.source_api_emit_native_subgroup s.target s.checked core)
    | text -> record "WarpSymbolicEmission" "warp_emit_proved_sound" text)
  | Numerical_core core -> (match numerical_call s K.tracked_emit_native_warp core with
    | None -> if h.subgroup_redux then
        record "WarpSubgroupEmission" "tracked_subgroup_redux_emit_proved_sound" (numerical_call s K.tracked_emit_native_subgroup_redux core)
      else
        record "WarpSubgroupEmission" "tracked_subgroup_emit_proved_sound" (numerical_call s K.tracked_emit_native_subgroup core)
    | text -> record "WarpSymbolicEmission" "tracked_warp_emit_proved_sound" text)
(* The labels of the scheduled GEMM emission and of the guard-free GEMM epilogue emission with the composite (#1697,
   core/Tf32MmaScheduleCompositeEmission.v, core/Tf32MmaEpilogueCompositeEmission.v): "async-sync-proved" where
   the gate accepts it. *)
let tmc_schedule_labelled h kind (label,text) =
  (match label with
   | K.TmcAsyncSyncProved -> h.native_assurance <- (kind,"async-sync-proved-schedule")::h.native_assurance
   | K.TmcSplitTrailProved | K.TmcLegacy -> ());
  text
let tmc_partials_labelled h kind (label,text) =
  (match label with
   | K.TmcAsyncSyncProved -> h.native_assurance <- (kind,"async-sync-proved-partials")::h.native_assurance
   | K.TmcSplitTrailProved | K.TmcLegacy -> ());
  text
let tmc_epilogue_labelled h kind (label,text) =
  (match label with
   | K.TmcAsyncSyncProved -> h.native_assurance <- (kind,"async-sync-proved-epilogue")::h.native_assurance
   | K.TmcSplitTrailProved | K.TmcLegacy -> ());
  text
(* A TF32 session with value premises prints the async-sync-proved composite of the guard-free single-pass GEMM
   (#1697, core/Tf32MmaCompositeEmission.v) where its gate accepts it, labelled "async-sync-proved", and the split-TF32
   composite in place of the split-TF32 GEMM text where its gate accepts it (#1706, tcs_emit_split_proved), labelled
   "async-sync-proved" too; every other text is the input-range emission's (tcs_emit_legacy). [None] outside such
   sessions. *)
let trc_row_epilogue_labelled s h kind (label,text) =
  match label with
  | K.TrcAsyncSyncProved -> h.native_assurance <- (kind,"async-sync-proved-row-epilogue")::h.native_assurance; text
  | K.TrcLegacy ->
      let dlabel,dtext=match h.core with
        | Exact_core core -> K.source_api_emit_native_bounds_tf32_direct_epilogue_composite s.target s.checked core (kind="emit-native-facts") s.premises
        | Numerical_core core -> numerical_call s K.tracked_emit_native_bounds_tf32_direct_epilogue_composite core (kind="emit-native-facts") s.premises in
      (match dlabel with
       | K.TgcAsyncSyncProved -> h.native_assurance <- (kind,"async-sync-proved-direct-epilogue")::h.native_assurance; dtext
       | K.TgcConv1dProved | K.TgcLegacy -> text)
let trc_row_interleave_labelled h kind (label,text) =
  (match label with
   | K.TrcAsyncSyncProved -> h.native_assurance <- (kind,"async-sync-proved-row-interleave")::h.native_assurance
   | K.TrcLegacy -> ());
  text
let tqc_phase_epilogue_labelled h kind (label,text) =
  (match label with
   | K.TqcAsyncSyncProved -> h.native_assurance <- (kind,"async-sync-proved-phase-epilogue")::h.native_assurance
   | K.TqcLegacy -> ());
  text
let tf32_composite_emission s h kind =
  if not (s.tf32 && s.premises<>[]) then None else
  let btlabel,bttext=match h.core with
    | Exact_core core -> K.source_api_emit_native_bounds_tf32_blocktap_composite s.target s.checked core (kind="emit-native-facts") s.premises
    | Numerical_core core -> numerical_call s K.tracked_emit_native_bounds_tf32_blocktap_composite core (kind="emit-native-facts") s.premises in
  match btlabel with
  | K.TbtAsyncSyncProved -> h.native_assurance <- (kind,"async-sync-proved-blocktap")::h.native_assurance; Some bttext
  | K.TbtLegacy ->
  let label,text=match h.core with
    | Exact_core core -> K.source_api_emit_native_bounds_tf32_composite s.target s.checked core (kind="emit-native-facts") s.premises
    | Numerical_core core -> numerical_call s K.tracked_emit_native_bounds_tf32_composite core (kind="emit-native-facts") s.premises in
  match label with
  | K.TmcAsyncSyncProved -> h.native_assurance <- (kind,"async-sync-proved")::h.native_assurance; Some text
  | K.TmcSplitTrailProved -> h.native_assurance <- (kind,"async-sync-proved-split")::h.native_assurance; Some text
  | K.TmcLegacy ->
      let qlabel,qtext=match h.core with
        | Exact_core core -> K.source_api_emit_native_bounds_tf32_phase_input_range s.target s.checked core (kind="emit-native-facts") s.premises
        | Numerical_core core -> numerical_call s K.tracked_emit_native_bounds_tf32_phase_input_range core (kind="emit-native-facts") s.premises in
      (match qlabel with
       | K.TqcAsyncSyncProved -> h.native_assurance <- (kind,"async-sync-proved-phase-ir")::h.native_assurance; Some qtext
       | K.TqcLegacy ->
           let rlabel,rtext=match h.core with
             | Exact_core core -> K.source_api_emit_native_bounds_tf32_row_composite s.target s.checked core (kind="emit-native-facts") s.premises
             | Numerical_core core -> numerical_call s K.tracked_emit_native_bounds_tf32_row_composite core (kind="emit-native-facts") s.premises in
           (match rlabel with
            | K.TrcAsyncSyncProved -> h.native_assurance <- (kind,"async-sync-proved-row-conv")::h.native_assurance; Some rtext
            | K.TrcLegacy ->
                let clabel,ctext=match h.core with
                  | Exact_core core -> K.source_api_emit_native_bounds_tf32_conv_input_range s.target s.checked core (kind="emit-native-facts") s.premises
                  | Numerical_core core -> numerical_call s K.tracked_emit_native_bounds_tf32_conv_input_range core (kind="emit-native-facts") s.premises in
                (match clabel with
                 | K.TgcAsyncSyncProved -> h.native_assurance <- (kind,"async-sync-proved-conv-ir")::h.native_assurance; Some ctext
                 | K.TgcConv1dProved -> h.native_assurance <- (kind,"async-sync-proved-conv1d-ir")::h.native_assurance; Some ctext
                 | K.TgcLegacy -> Some text)))
(* A TF32 session without value premises prints the async-sync-proved composite of the plain-load [wgmma] GEMM
   (#1697, core/WgmmaTf32CompositeEmission.v) where its gate accepts it, labelled "async-sync-proved", and the split-TF32
   composite in place of the split-TF32 GEMM text where its gate accepts it (#1706, wgcs_emit_split_proved), labelled
   "async-sync-proved" too, and the guarded single-pass composite where the selection prints it (#1706 Wave 1 PR F,
   wgcs_emit_guarded_proved), labelled "async-sync-proved" too, and the phase-decomposed & generalized TF32 conv /
   Conv1d composites (#1706 Wave 2 Slices 2-3, core/Tf32PhaseConvCompositeEmission.v, core/Tf32ConvCompositeEmission.v);
   every other text is the TF32 emission's (wgcs_emit_legacy). [None] outside such sessions. *)
let wgmma_composite_emission s h kind =
  if not (s.tf32 && s.premises=[]) then None else
  let label,text=match h.core with
    | Exact_core core -> K.source_api_emit_native_bounds_tf32_wgmma_composite s.target s.checked core (kind="emit-native-facts")
    | Numerical_core core -> numerical_call s K.tracked_emit_native_bounds_tf32_wgmma_composite core (kind="emit-native-facts") in
  match label with
  | K.WgcAsyncSyncProved -> h.native_assurance <- (kind,"async-sync-proved-wgmma")::h.native_assurance; Some text
  | K.WgcTmaAsyncSyncProved -> h.native_assurance <- (kind,"async-sync-proved-wgmma-tma")::h.native_assurance; Some text
  | K.WgcSplitWgmmaAsyncSyncProved -> h.native_assurance <- (kind,"async-sync-proved-wgmma-split")::h.native_assurance; Some text
  | K.WgcConvAsyncSyncProved -> h.native_assurance <- (kind,"async-sync-proved-wgmma-conv")::h.native_assurance; Some text
  | K.WgcConvGuardedAsyncSyncProved -> h.native_assurance <- (kind,"async-sync-proved-wgmma-conv-guarded")::h.native_assurance; Some text
  | K.WgcPresplitAsyncSyncProved -> h.native_assurance <- (kind,"async-sync-proved-wgmma-presplit")::h.native_assurance; Some text
  | K.WgcPresplitInkernelAsyncSyncProved -> h.native_assurance <- (kind,"async-sync-proved-wgmma-presplit-inkernel")::h.native_assurance; Some text
  | K.WgcWideAsyncSyncProved -> h.native_assurance <- (kind,"async-sync-proved-wgmma-wide")::h.native_assurance; Some text
  | K.WgcWideClusterAsyncSyncProved -> h.native_assurance <- (kind,"async-sync-proved-wgmma-wide-cluster")::h.native_assurance; Some text
  | K.WgcSplitTrailProved -> h.native_assurance <- (kind,"async-sync-proved-split-wgmma-route")::h.native_assurance; Some text
  | K.WgcGuardedProved -> h.native_assurance <- (kind,"async-sync-proved-guarded-wgmma-route")::h.native_assurance; Some text
  | K.WgcLegacy ->
      let qlabel,qtext=match h.core with
        | Exact_core core -> K.source_api_emit_native_bounds_tf32_phase_composite s.target s.checked core (kind="emit-native-facts")
        | Numerical_core core -> numerical_call s K.tracked_emit_native_bounds_tf32_phase_composite core (kind="emit-native-facts") in
      (match qlabel with
       | K.TqcAsyncSyncProved -> h.native_assurance <- (kind,"async-sync-proved-phase")::h.native_assurance; Some qtext
       | K.TqcLegacy ->
           let clabel,ctext=match h.core with
             | Exact_core core -> K.source_api_emit_native_bounds_tf32_conv_composite s.target s.checked core (kind="emit-native-facts")
             | Numerical_core core -> numerical_call s K.tracked_emit_native_bounds_tf32_conv_composite core (kind="emit-native-facts") in
           (match clabel with
            | K.TgcAsyncSyncProved -> h.native_assurance <- (kind,"async-sync-proved-conv")::h.native_assurance; Some ctext
            | K.TgcConv1dProved -> h.native_assurance <- (kind,"async-sync-proved-conv1d")::h.native_assurance; Some ctext
            | K.TgcLegacy -> Some text))
let wci_conv_labelled h kind (label, text) =
  (match label with
   | K.WciConvProved -> h.native_assurance <- (kind,"async-sync-proved-wgmma-conv-phase")::h.native_assurance
   | K.WciFoldedTmaProved -> h.native_assurance <- (kind,"async-sync-proved-wgmma-folded-tma")::h.native_assurance
   | K.WciVolSliceProved -> h.native_assurance <- (kind,"async-sync-proved-wgmma-vol-slice")::h.native_assurance
   | K.WciMomentsProved -> h.native_assurance <- (kind,"async-sync-proved-wgmma-conv-moments")::h.native_assurance
   | K.WciLegacy -> ());
  text
let emit_native_kind s h kind =
  if not (owned s h) then None else match h.grid with
  (* The checked grid emitter owns the hidden counter parameter. Its bare-pointer
     ABI has no optional contract-derived argument attributes. *)
  | Some _ -> Some h.emitted
  | None -> match List.assoc_opt kind h.native_emissions with
  | Some cached -> cached
  | None ->
      let result=Option.map native_string (if h.fp8_block then fp8_block_native s h kind (List.mem kind ["emit-native";"emit-native-facts"]) else match h.bfloat_dot,h.phase_dimensions with
        | Some schedule,_ -> bfloat_dot_native s h kind schedule (List.mem kind ["emit-native";"emit-native-facts"])
        | None,Some dims -> wci_conv_labelled h kind (K.wci_source_emission_labelled s.target s.checked (active_source s h.core) dims (kind="emit-native-facts"))
        | None,None -> if kind="emit-native" then active_native_emission s h.core
        else match h.gemm_schedule,h.tiles,h.core with
          (* the single-pass TF32 GEMM with its epilogue prints its tensor-core kernel only in a TF32 session; value premises
             covering both operands select the guard-free kernel (no premises: the guarded one) *)
          (* the guard-free scheduled GEMM prints the async-sync-proved composite where its gate accepts it (#1697,
             core/Tf32MmaScheduleCompositeEmission.v); every other text is the schedule emission's (tscs_emit_legacy) *)
          | Some schedule,_,Exact_core core when s.tf32 ->
              tmc_schedule_labelled h kind (K.source_api_emit_tf32_schedule_composite s.target s.checked core (kind="emit-native-facts") s.premises
                schedule h.mma_epilogue)
          | Some schedule,_,Numerical_core core when s.tf32 ->
              tmc_schedule_labelled h kind (numerical_call s K.tracked_emit_tf32_schedule_composite core (kind="emit-native-facts") s.premises
                schedule h.mma_epilogue)
          (* the epilogue GEMM with GroupNorm moment partials ([grid, W], #1343) keeps its serial two-nest source and
             prints its guard-free kernel only in a TF32 session whose premises cover A and B (the plan checks them) *)
          | _,_,Exact_core core when selected_partials s h<>None ->
              let grid,width=Option.get (selected_partials s h) in
              tmc_partials_labelled h kind (K.source_api_emit_native_bounds_tf32_mma_gemm_partials s.target s.checked core (kind="emit-native-facts") s.premises
                (z grid) (z width))
          | _,_,Numerical_core core when selected_partials s h<>None ->
              let grid,width=Option.get (selected_partials s h) in
              tmc_partials_labelled h kind (numerical_call s K.tracked_emit_native_bounds_tf32_mma_gemm_partials core (kind="emit-native-facts") s.premises
                (z grid) (z width))
          (* the guard-free epilogue kernel prints the async-sync-proved composite where its gate accepts it (#1697,
             core/Tf32MmaEpilogueCompositeEmission.v); every other text is the epilogue emission's (tecs_emit_legacy) *)
          | _,_,Exact_core core when h.mma_epilogue && s.tf32 ->
              tmc_epilogue_labelled h kind (K.source_api_emit_native_bounds_tf32_epilogue_composite s.target s.checked core (kind="emit-native-facts") s.premises)
          | _,_,Numerical_core core when h.mma_epilogue && s.tf32 ->
              tmc_epilogue_labelled h kind (numerical_call s K.tracked_emit_native_bounds_tf32_epilogue_composite core (kind="emit-native-facts") s.premises)
          (* the row-run convolution with its epilogue prints its tensor-core kernel only in a TF32 session whose
             value premises discharge the operand guard (the plan checks the premises) *)
          | _,_,Exact_core core when h.row_epilogue && s.tf32 ->
              trc_row_epilogue_labelled s h kind (K.source_api_emit_native_bounds_tf32_row_epilogue_composite s.target s.checked core (kind="emit-native-facts") s.premises)
          | _,_,Numerical_core core when h.row_epilogue && s.tf32 ->
              trc_row_epilogue_labelled s h kind (numerical_call s K.tracked_emit_native_bounds_tf32_row_epilogue_composite core (kind="emit-native-facts") s.premises)
          (* the phase-interleaved row-run convolution prints its async-sync-proved composite where its gate accepts it *)
          | _,_,Exact_core core when h.interleave_grid<>0L && s.tf32 ->
              trc_row_interleave_labelled h kind (K.source_api_emit_native_bounds_tf32_row_interleave_composite s.target s.checked core (kind="emit-native-facts") s.premises
                (z h.interleave_grid))
          | _,_,Numerical_core core when h.interleave_grid<>0L && s.tf32 ->
              trc_row_interleave_labelled h kind (numerical_call s K.tracked_emit_native_bounds_tf32_row_interleave_composite core (kind="emit-native-facts") s.premises
                (z h.interleave_grid))
          | _,_,Exact_core core when h.phase_epilogue ->
              tqc_phase_epilogue_labelled h kind (K.source_api_emit_native_bounds_tf32_phase_epilogue_composite s.target s.checked core (kind="emit-native-facts") s.premises)
          | _,_,Numerical_core core when h.phase_epilogue ->
              tqc_phase_epilogue_labelled h kind (numerical_call s K.tracked_emit_native_bounds_tf32_phase_epilogue_composite core (kind="emit-native-facts") s.premises)
          | _,Some integers,Exact_core core when h.balanced ->
              otsc_labelled h kind (K.source_api_emit_native_bounds_balanced_smem s.target s.checked core (kind="emit-native-facts") (List.map z integers))
          | _,Some integers,Numerical_core core when h.balanced ->
              otsc_labelled h kind (numerical_call s K.tracked_emit_native_bounds_balanced_smem core (kind="emit-native-facts") (List.map z integers))
          | _,Some integers,Exact_core core when h.gemm_epilogue ->
              otsc_labelled h kind (K.source_api_emit_native_bounds_gemm_epilogue_smem s.target s.checked core (kind="emit-native-facts") (List.map z integers))
          | _,Some integers,Numerical_core core when h.gemm_epilogue ->
              otsc_labelled h kind (numerical_call s K.tracked_emit_native_bounds_gemm_epilogue_smem core (kind="emit-native-facts") (List.map z integers))
          | _,Some integers,Exact_core core when h.conv_tail ->
              otsc_labelled h kind (K.source_api_emit_native_bounds_conv_tail_smem s.target s.checked core (kind="emit-native-facts") (List.map z integers))
          | _,Some integers,Numerical_core core when h.conv_tail ->
              otsc_labelled h kind (numerical_call s K.tracked_emit_native_bounds_conv_tail_smem core (kind="emit-native-facts") (List.map z integers))
          | _,Some integers,Exact_core core when h.conv_epilogue ->
              conv_epilogue_labelled h kind (K.source_api_emit_native_bounds_conv_epilogue_ots s.target s.checked core (kind="emit-native-facts") (List.map z integers))
          | _,Some integers,Numerical_core core when h.conv_epilogue ->
              conv_epilogue_labelled h kind (numerical_call s K.tracked_emit_native_bounds_conv_epilogue_ots core (kind="emit-native-facts") (List.map z integers))
          | _,Some integers,Exact_core core when h.conv_tiles ->
              let zints=List.map z integers in
              conv_labelled s h kind zints (K.source_api_emit_native_bounds_conv_tiles_ots s.target s.checked core (kind="emit-native-facts") zints)
                (fun () -> K.source_api_emit_native_bounds_conv_smem s.target s.checked core (kind="emit-native-facts") zints)
          | _,Some integers,Numerical_core core when h.conv_tiles ->
              let zints=List.map z integers in
              conv_labelled s h kind zints (numerical_call s K.tracked_emit_native_bounds_conv_tiles_ots core (kind="emit-native-facts") zints)
                (fun () -> numerical_call s K.tracked_emit_native_bounds_conv_smem core (kind="emit-native-facts") zints)
          | _,Some integers,Exact_core core ->
              let zints=List.map z integers in
              stage0_labelled h kind zints (K.source_api_emit_native_bounds_tiles_ots s.target s.checked core (kind="emit-native-facts") zints)
                (fun () -> K.source_api_emit_native_bounds_tiles_smem s.target s.checked core (kind="emit-native-facts") zints)
          | _,Some integers,Numerical_core core ->
              let zints=List.map z integers in
              stage0_labelled h kind zints (numerical_call s K.tracked_emit_native_bounds_tiles_ots core (kind="emit-native-facts") zints)
                (fun () -> numerical_call s K.tracked_emit_native_bounds_tiles_smem core (kind="emit-native-facts") zints)
          | _ -> match warp_emission s h kind with
            | Some text -> Some text
            | None -> match tf32_composite_emission s h kind with
              | Some text -> text
              | None -> match wgmma_composite_emission s h kind with
                | Some text -> text
                | None -> active_bound_emission s (kind="emit-native-facts") h.core) in
      let result = match h.cache_hint, result with
        | Some cfg, Some text ->
            let arch = s.target.K.selected_contract.K.baseline_capabilities.K.capability_architecture in
            (match K.cache_hint_annotate_mlir arch cfg (coq_string text) with
             | Some hinted ->
                 h.proved_emissions <- (kind, "Kcert.Core.CacheHintEmission.cache_hint_emit_proved_sound")::h.proved_emissions;
                 Some (native_string hinted)
             | None -> None)
        | _ -> result in
      h.native_emissions <- (kind,result)::h.native_emissions; result
let emit (s:session) (h:handle) =
  if not (owned s h) then None else
  if native_dot h then emit_native_kind s h "emit" else
  match h.cache_hint with
  | None -> Some h.emitted
  | Some cfg ->
      let arch = s.target.K.selected_contract.K.baseline_capabilities.K.capability_architecture in
      (match K.cache_hint_annotate_mlir arch cfg (coq_string h.emitted) with
       | Some hinted ->
           h.proved_emissions <- ("emit", "Kcert.Core.CacheHintEmission.cache_hint_emit_proved_sound")::h.proved_emissions;
           Some (native_string hinted)
       | None -> None)
(* The assurance of an emission (#1704), one label for every answer that carries kernel text:
   - "proved": the proved candidate of the named theorem, as reported by the extracted emitter that printed it;
     for [loop.persistent_rnn], the text of emit/GridBarrierPrinter.v (grid_print_function), whose barrier is the
     instruction list grid_barrier_term (#1705);
   - "async-sync-proved": the TF32 GEMM composites (#1697), the cp.async ring of the [mma.sync] kernel and the operand
     rings, [wgmma] groups and vote of the [wgmma] kernel, which the named theorems prove synchronised (one-role trace
     bridge-safe and settled); their arithmetic is not covered;
   - "general": byte for byte what the normalized printer prints for the stage source;
   - "unverified": unclassified emission (unconditionally refused by Session). *)
let assurance_json ?theorem label =
  Object (("label",String label)::(match theorem with None -> [] | Some name -> ["theorem",String name]))
let unverified_assurance = assurance_json "unverified"
(* The normalized printer's text of the stage source with the argument metadata of [kind]. Native recipes need an
   immutable origin (the [origin=Some _] premise of their plans); this print passes none, so no hand printer runs. *)
let general_emission s h kind = match kind with
  | "emit" -> active_emission s h.core
  | "emit-native" -> active_native_emission s h.core
  | _ ->
      let session=s.checked in
      let parameters=match h.core with
        | Exact_core core -> K.checked_parameters s.target session.K.session_original session.K.session_selector
            session.K.session_schema core.K.stage_checked
        | Numerical_core core -> numerical_call s K.tracked_native_parameters core in
      let contract=s.target.K.selected_contract in
      let bits=match (K.source_contract_memory s.target).K.config_address_width K.GlobalDomain with
        | K.Index32 -> zi 32 | K.Index64 -> zi 64 in
      K.print_contract_bounds_module_checked_with_macros bits contract.K.baseline_vector_transport contract.K.baseline_floating
        (K.source_contract_index s.target) (kind="emit-native-facts") parameters session.K.session_schema (active_source s h.core)
(* [apply_grid] stores the text of grid_print_function as [h.emitted]: the normalized printer around the term
   grid_barrier_term, printed one instruction at a time. The protocol theorem and the two lemmas that connect it
   to the device premise and to [bar.sync 0] are cited; they cover the barrier, not the meaning of the text. *)
let grid_barrier_assurance =
  Object ["label",String "proved";"theorem",String "Kcert.Analyses.grid.GridBarrierProtocol.grid_barrier_term_launch";
    "supporting",String "Kcert.Analyses.grid.GridBarrierProtocol.grid_barrier_term_premise, Kcert.Spec.target.GridBarrierTerm.bar_sync_releases_block"]
let emission_assurance s h kind text =
  if h.grid<>None then (if text=h.emitted then grid_barrier_assurance else unverified_assurance) else
  if h.cache_hint<>None then
    (match List.assoc_opt kind h.proved_emissions with
     | Some theorem -> assurance_json "proved" ~theorem
     | None -> unverified_assurance) else
  let by_core exact tracked=match h.core with Exact_core _ -> exact | Numerical_core _ -> tracked in
  let conv_theorem="Kcert.Core.OrderedTileConvSyncEmission." ^ by_core "ocs_emit_proved_sound" "tracked_ocs_emit_sound" in
  let conv_epilogue_theorem="Kcert.Core.OrderedTileConvEpilogueSyncEmission." ^ by_core "ces_emit_proved_sound" "tracked_ces_emit_sound" in
  match List.assoc_opt kind h.native_assurance with
  | Some "ots-proved" ->
      assurance_json "proved" ~theorem:("Kcert.Core.OrderedTileSyncEmission." ^ by_core "ots_emit_proved_sound" "tracked_ots_emit_proved_sound")
  (* The occupancy hint (#1698) added an nvvm.minctasm attribute, which the theorem does not cover. *)
  | Some "ots-proved+occupancy-hint" ->
      assurance_json "proved+occupancy-hint" ~theorem:("Kcert.Core.OrderedTileSyncEmission." ^ by_core "ots_emit_proved_sound" "tracked_ots_emit_proved_sound")
  | Some "conv-proved" -> assurance_json "proved" ~theorem:conv_theorem
  (* #1697: the synchronisation of the cp.async ring is proved; the arithmetic is the legacy kernel's. *)
  | Some "async-sync-proved" ->
      assurance_json "async-sync-proved" ~theorem:("Kcert.Core.Tf32MmaCompositeEmission." ^ by_core "tcs_emit_proved" "tracked_tcs_emit_proved")
  (* #1706: the same, for the split-TF32 composite (two operand rings and the block vote); the arithmetic, the split
     words and the exact fallback are the legacy kernel's. *)
  | Some "async-sync-proved-split" ->
      assurance_json "async-sync-proved" ~theorem:("Kcert.Core.Tf32MmaCompositeEmission." ^ by_core "tcs_emit_split_proved" "tracked_tcs_emit_split_proved")
  (* #1706: the same split-TF32 composite, in a TF32 session without value premises. *)
  | Some "async-sync-proved-split-wgmma-route" ->
      assurance_json "async-sync-proved" ~theorem:("Kcert.Core.WgmmaTf32CompositeEmission." ^ by_core "wgcs_emit_split_proved" "tracked_wgcs_emit_split_proved")
  (* #1706: the guarded single-pass composite, in a TF32 session without value premises (the vote and the exact
     fallback are in the term; the arithmetic is the legacy kernel's). *)
  | Some "async-sync-proved-guarded-wgmma-route" ->
      assurance_json "async-sync-proved" ~theorem:("Kcert.Core.WgmmaTf32CompositeEmission." ^ by_core "wgcs_emit_guarded_proved" "tracked_wgcs_emit_guarded_proved")
  (* #1697: the same, for the composite on the opt-in schedule route (small-64x64w2). *)
  | Some "async-sync-proved-schedule" ->
      assurance_json "async-sync-proved" ~theorem:("Kcert.Core.Tf32MmaScheduleCompositeEmission." ^ by_core "tscs_emit_proved" "tracked_tscs_emit_proved")
  (* #1697 / #1701 Wave 5: BF16 dot-product tiles & TF32 MMA GroupNorm partials. *)
  | Some "proved-bfloat-nwp" ->
      assurance_json "proved" ~theorem:"Kcert.Core.BFloatDotVerifiedEmission.bfloat_dot_verified_parallel_sound"
  | Some "async-sync-proved-bfloat-mma" ->
      assurance_json "async-sync-proved" ~theorem:"Kcert.Core.BFloatDotVerifiedEmission.bfloat_dot_verified_mma_sound"
  | Some "async-sync-proved-partials" ->
      assurance_json "async-sync-proved" ~theorem:("Kcert.Core.Tf32MmaGemmPartialsEmission." ^ by_core "tpc_emit_proved" "tracked_tpc_emit_proved")
  (* #1697: the same, for the composite with the guard-free kernel's scalar epilogue at its stores. *)
  | Some "async-sync-proved-epilogue" ->
      assurance_json "async-sync-proved" ~theorem:("Kcert.Core.Tf32MmaEpilogueCompositeEmission." ^ by_core "tecs_emit_proved" "tracked_tecs_emit_proved")
  (* #1697 / #1706 Wave 2: row-run TF32 convolution composite (3-stage cp.async ring). *)
  | Some "async-sync-proved-row-conv" ->
      assurance_json "async-sync-proved" ~theorem:("Kcert.Core.Tf32RowConvCompositeEmission." ^ by_core "trcs_emit_proved" "tracked_trcs_emit_proved")
  | Some "async-sync-proved-row-epilogue" ->
      assurance_json "async-sync-proved" ~theorem:("Kcert.Core.Tf32RowConvCompositeEmission." ^ by_core "trecs_emit_proved" "tracked_trecs_emit_proved")
  | Some "async-sync-proved-row-interleave" ->
      assurance_json "async-sync-proved" ~theorem:("Kcert.Core.Tf32RowConvCompositeEmission." ^ by_core "trics_emit_proved" "tracked_trics_emit_proved")
  (* #1697 / #1706 Wave 2 Slice 2: generalized TF32 convolution, Conv1d, split-TF32 conv, and direct-class epilogue composites. *)
  | Some "async-sync-proved-conv-ir" ->
      assurance_json "async-sync-proved" ~theorem:("Kcert.Core.Tf32ConvCompositeEmission." ^ by_core "tgcs_ir_emit_proved" "tracked_tgcs_ir_emit_proved")
  | Some "async-sync-proved-conv1d-ir" ->
      assurance_json "async-sync-proved" ~theorem:("Kcert.Core.Tf32ConvCompositeEmission." ^ by_core "tgcs_ir_emit_conv1d" "tracked_tgcs_ir_emit_conv1d")
  | Some "async-sync-proved-conv" ->
      assurance_json "async-sync-proved" ~theorem:("Kcert.Core.Tf32ConvCompositeEmission." ^ by_core "tgcs_emit_proved" "tracked_tgcs_emit_proved")
  | Some "async-sync-proved-conv1d" ->
      assurance_json "async-sync-proved" ~theorem:("Kcert.Core.Tf32ConvCompositeEmission." ^ by_core "tgcs_emit_conv1d" "tracked_tgcs_emit_conv1d")
  | Some "async-sync-proved-direct-epilogue" ->
      assurance_json "async-sync-proved" ~theorem:("Kcert.Core.Tf32ConvCompositeEmission." ^ by_core "tgces_emit_proved" "tracked_tgces_emit_proved")
  (* #1697 / #1706 Wave 2 Slice 3: phase-decomposed TF32 convolution & epilogue composites. *)
  | Some "async-sync-proved-phase-ir" ->
      assurance_json "async-sync-proved" ~theorem:("Kcert.Core.Tf32PhaseConvCompositeEmission." ^ by_core "tqcs_ir_emit_proved" "tracked_tqcs_ir_emit_proved")
  | Some "async-sync-proved-phase" ->
      assurance_json "async-sync-proved" ~theorem:("Kcert.Core.Tf32PhaseConvCompositeEmission." ^ by_core "tqcs_emit_proved" "tracked_tqcs_emit_proved")
  | Some "async-sync-proved-phase-epilogue" ->
      assurance_json "async-sync-proved" ~theorem:("Kcert.Core.Tf32PhaseConvCompositeEmission." ^ by_core "tqces_emit_proved" "tracked_tqces_emit_proved")
  (* #1697 / #1706 Wave 2 Slice 4: block-tap TF32 phase-convolution composite. *)
  | Some "async-sync-proved-blocktap" ->
      assurance_json "async-sync-proved" ~theorem:("Kcert.Core.Tf32PhaseBlockTapCompositeEmission." ^ by_core "tbts_emit_proved" "tracked_tbts_emit_proved")
  (* #1697 / #1706 Wave 2 Slice 5: fused FP32 Winograd F(2x2, 3x3) composite. *)
  | Some "async-sync-proved-winograd" ->
      assurance_json "async-sync-proved" ~theorem:("Kcert.Core.WinogradConvCompositeEmission." ^ by_core "wgcs_conv_emit_proved" "tracked_wgcs_conv_emit_proved")
  (* #1697 S1: the synchronisation of the operand rings, the wgmma groups and the vote is proved; the arithmetic is the
     legacy kernel's. *)
  | Some "async-sync-proved-wgmma" ->
      assurance_json "async-sync-proved" ~theorem:("Kcert.Core.WgmmaTf32CompositeEmission." ^ by_core "wgcs_emit_proved" "tracked_wgcs_emit_proved")
  (* #1706 Wave 3: Hopper TMA-staged TF32 wgmma Option S composite (NN and TN). *)
  | Some "async-sync-proved-wgmma-tma" ->
      assurance_json "async-sync-proved" ~theorem:("Kcert.Core.WgmmaTf32CompositeEmission." ^ by_core "wgcs_emit_tma_proved" "tracked_wgcs_emit_tma_proved")
  (* #1706 Wave 3: Hopper split-TF32 wgmma composite (NN and TN). *)
  | Some "async-sync-proved-wgmma-split" ->
      assurance_json "async-sync-proved" ~theorem:("Kcert.Core.WgmmaTf32CompositeEmission." ^ by_core "wgcs_emit_split_wgmma_proved" "tracked_wgcs_emit_split_wgmma_proved")
  (* #1706 Wave 3 Slice 3a: Hopper S3 phased im2col WgmmaConv composite (2D, 3D volume, epilogue, fold). *)
  | Some "async-sync-proved-wgmma-conv" ->
      assurance_json "async-sync-proved" ~theorem:("Kcert.Core.WgmmaTf32CompositeEmission." ^ by_core "wgcs_emit_conv_proved" "tracked_wgcs_emit_conv_proved")
  (* #1706 Wave 3 Slice 3a: Hopper S3 guarded 288-thread WgmmaConv composite (2D conv + fallback). *)
  | Some "async-sync-proved-wgmma-conv-guarded" ->
      assurance_json "async-sync-proved" ~theorem:("Kcert.Core.WgmmaTf32CompositeEmission." ^ by_core "wgcs_emit_conv_guarded_proved" "tracked_wgcs_emit_conv_guarded_proved")
  (* #1706 Wave 3 Slice 3a: Hopper S3 phased im2col WgmmaPhaseStore composite (NHWC / 2D phase store). *)
  | Some "async-sync-proved-wgmma-conv-phase" ->
      assurance_json "async-sync-proved" ~theorem:"Kcert.Core.WgmmaConvCompositeEmission.wci_source_emission_labelled_proved"
  (* #1706 Wave 3 Slice 3a: Hopper S3 folded TMA bulk-store epilogue composite. *)
  | Some "async-sync-proved-wgmma-folded-tma" ->
      assurance_json "async-sync-proved" ~theorem:"Kcert.Core.WgmmaConvCompositeEmission.wci_source_emission_labelled_folded_tma_proved"
  (* #1706 Wave 3 Slice 3a: Hopper S3 phased im2col volumetric owned phase-slice composite. *)
  | Some "async-sync-proved-wgmma-vol-slice" ->
      assurance_json "async-sync-proved" ~theorem:"Kcert.Core.WgmmaConvCompositeEmission.wci_source_emission_labelled_vol_slice_proved"
  (* #1706 Wave 3 Slice 3b: Hopper S3 phased im2col conv with half-tile fragment moments composite. *)
  | Some "async-sync-proved-wgmma-conv-moments" ->
      assurance_json "async-sync-proved" ~theorem:"Kcert.Core.WgmmaConvCompositeEmission.wci_source_emission_labelled_moments_proved"
  (* #1706 Wave 3 Slice 3b: Hopper S3 pre-split TF32 wgmma composite (plain & fused epilogue). *)
  | Some "async-sync-proved-wgmma-presplit" ->
      assurance_json "async-sync-proved" ~theorem:("Kcert.Core.WgmmaTf32CompositeEmission." ^ by_core "wgcs_emit_presplit_proved" "tracked_wgcs_emit_presplit_proved")
  (* #1706 Wave 3 Slice 3b: Hopper S3 in-kernel pre-split TF32 wgmma composite (1c & 2c). *)
  | Some "async-sync-proved-wgmma-presplit-inkernel" ->
      assurance_json "async-sync-proved" ~theorem:("Kcert.Core.WgmmaTf32CompositeEmission." ^ by_core "wgcs_emit_presplit_inkernel_proved" "tracked_wgcs_emit_presplit_inkernel_proved")
  (* #1706 Wave 3 Slice 4: Hopper two-ring Wide TF32 wgmma composite (1-CTA modes 0/1/2/4/6). *)
  | Some "async-sync-proved-wgmma-wide" ->
      assurance_json "async-sync-proved" ~theorem:("Kcert.Core.WgmmaTf32CompositeEmission." ^ by_core "wgcs_emit_wide_proved" "tracked_wgcs_emit_wide_proved")
  (* #1702 / #1706 Wave 3 Slice 4: Hopper 2-CTA cluster Wide TF32 wgmma composite (modes 3 & 5). *)
  | Some "async-sync-proved-wgmma-wide-cluster" ->
      assurance_json "async-sync-proved" ~theorem:("Kcert.Core.WgmmaTf32CompositeEmission." ^ by_core "wgcs_emit_wide_cluster_proved" "tracked_wgcs_emit_wide_cluster_proved")
  (* #1706 Wave 3: Hopper blockwise-scaled FP8 E4M3 wgmma composite. *)
  | Some "async-sync-proved-fp8-block" ->
      assurance_json "async-sync-proved" ~theorem:("Kcert.Core.Fp8BlockCompositeEmission." ^ by_core "fp8_emit_proved" "tracked_fp8_emit_proved")
  (* The recipe added an nvvm.minctasm attribute, which the theorem does not cover. *)
  | Some "conv-proved+occupancy-hint" -> assurance_json "proved+occupancy-hint" ~theorem:conv_theorem
  | Some "conv-epilogue-proved" -> assurance_json "proved" ~theorem:conv_epilogue_theorem
  (* The recipe added an nvvm.minctasm attribute, which the theorem does not cover. *)
  | Some "conv-epilogue-proved+occupancy-hint" -> assurance_json "proved+occupancy-hint" ~theorem:conv_epilogue_theorem
  (* #1706 Wave 4 Slice 3: sync-SMEM composites for OTG, OTC, Transpose, ActivatedTranspose, PhaseConv, ConvTail, GemmEpilogue, GemmBalanced *)
  | Some "async-sync-proved-otg" ->
      let m = if h.conv_tiles then by_core "otsc_conv_gemm_emit_proved" "tracked_otsc_conv_gemm_emit_proved"
              else by_core "otsc_gemm_emit_proved" "tracked_otsc_gemm_emit_proved" in
      assurance_json "async-sync-proved" ~theorem:("Kcert.Core.OrderedTileSmemCompositeEmission." ^ m)
  | Some "async-sync-proved-otg-epilogue" ->
      assurance_json "async-sync-proved" ~theorem:("Kcert.Core.OrderedTileSmemCompositeEmission." ^ by_core "otsc_gemm_epilogue_emit_proved" "tracked_otsc_gemm_epilogue_emit_proved")
  | Some "async-sync-proved-otg-balanced" ->
      assurance_json "async-sync-proved" ~theorem:("Kcert.Core.OrderedTileSmemCompositeEmission." ^ by_core "otsc_balanced_emit_proved" "tracked_otsc_balanced_emit_proved")
  | Some "async-sync-proved-otc" ->
      assurance_json "async-sync-proved" ~theorem:("Kcert.Core.OrderedTileSmemCompositeEmission." ^ by_core "otsc_conv_emit_proved" "tracked_otsc_conv_emit_proved")
  | Some "async-sync-proved-otc-tail" ->
      assurance_json "async-sync-proved" ~theorem:("Kcert.Core.OrderedTileSmemCompositeEmission." ^ by_core "otsc_conv_tail_emit_proved" "tracked_otsc_conv_tail_emit_proved")
  | Some "async-sync-proved-phase-conv" ->
      assurance_json "async-sync-proved" ~theorem:("Kcert.Core.OrderedTileSmemCompositeEmission." ^ by_core "otsc_phase_conv_emit_proved" "tracked_otsc_phase_conv_emit_proved")
  | Some "async-sync-proved-transpose" ->
      assurance_json "async-sync-proved" ~theorem:("Kcert.Core.OrderedTileSmemCompositeEmission." ^ by_core "otsc_transpose_emit_proved" "tracked_otsc_transpose_emit_proved")
  | Some "async-sync-proved-activated-transpose" ->
      assurance_json "async-sync-proved" ~theorem:("Kcert.Core.OrderedTileSmemCompositeEmission." ^ by_core "otsc_activated_transpose_emit_proved" "tracked_otsc_activated_transpose_emit_proved")
  | _ -> match List.assoc_opt kind h.proved_emissions with
    | Some theorem -> assurance_json "proved" ~theorem
    | None -> if Option.map native_string (general_emission s h kind)=Some text then assurance_json "general"
      else unverified_assurance
(* The occupancy hint edits the printed text, which neither the theorem nor the normalized printer covers. *)
let hinted_assurance = function
  | Object fields -> Object (List.map (function
      | "label",String ("proved" | "general" | "async-sync-proved" as label) -> "label",String (label ^ "+occupancy-hint") | field -> field) fields)
  | other -> other
(* The tensor maps of a TF32 wgmma kernel with TMA staging (#585), empty for every other stage. They are
   kernel parameters after the source's (argument ABI "tensormap": the global address of a 128-byte CUtensorMap
   the host encodes, runtime/launch/tensor_map.py). *)
let tensor_maps (s:session) (h:handle) = if not s.tf32 then [] else match h.core with
  | Exact_core core -> K.source_api_tf32_wgmma_tma_maps s.target s.checked core
  | Numerical_core core -> numerical_call s K.tracked_tf32_wgmma_tma_maps core
(* The tensor maps of the direct wgmma convolution kernel (emit/WgmmaConvPrinter.v wc_tma_maps): general tiled
   maps, empty for every other stage. A stage has the maps of at most one kernel. *)
let conv_tensor_maps (s:session) (h:handle) = if not s.tf32 then [] else match h.phase_dimensions with
  | Some dims -> K.wci_source_maps s.target s.checked (active_source s h.core) dims
  | None -> match h.core with
  | Exact_core core -> K.source_api_tf32_wgmma_conv_tma_maps s.target s.checked core
  | Numerical_core core -> numerical_call s K.tracked_tf32_wgmma_conv_tma_maps core
let winograd_pass = "contraction.winograd_f2x2_3x3"
let describe (s:session) (h:handle) = if not (owned s h) then None else
  let abi (_,ty)=match ty with K.NormalizedIndex -> "index64" | K.NormalizedInteger (width,K.Signless) -> "i"^string_of_int (native_nat width)
    | K.NormalizedFloating K.Binary32 -> "f32" | K.NormalizedFloating K.Binary16 -> "f16"
    | K.NormalizedFloating K.BFloat16 -> "bf16" | K.NormalizedFloating K.Float8E5M2 -> "f8E5M2"
    | K.NormalizedFloating K.Float8E4M3FN -> "f8E4M3FN"
    | K.NormalizedMemref _ | K.NormalizedFloatingMemref _ -> "pointer" | _ -> failwith "unsupported ABI" in
  let registry=s.catalog.catalog_registry @
    (if grid_enabled s then [persistent_rnn,1] else []) @
    (if s.declared_premises<>[] && generation s h=0 then [winograd_pass,1] else []) in
  let shape=launch_shape s h in
  let dimensions d=List.map (fun v -> Int64.to_int (native_z v)) [d.K.dim_x;d.K.dim_y;d.K.dim_z] in
  Some {identity=h.identity;generation=generation s h;source_identity=s.source_identity;
    entry_point=native_string s.signature.K.function_symbol;argument_abi=List.map abi s.signature.K.function_parameters @ List.map (fun _ -> "tensormap") (tensor_maps s h) @ List.map (fun _ -> "tensormap") (conv_tensor_maps s h);
    (* the phase-interleaved row-run stage keeps its serial source: its kernel runs at the requested grid of
       row-run blocks (emit/Tf32RowConvInterleavePrinter.v tri_block_threads) *)
    launch_grid=(match h.phase_dimensions with Some (grid,_) -> [Int64.to_int (native_z grid);1;1] | None -> if h.interleave_grid<>0L then [Int64.to_int h.interleave_grid;1;1]
      else match selected_partials s h with Some (grid,_) -> [Int64.to_int grid;1;1] | None -> dimensions shape.K.launch_grid);
    launch_block=(match h.phase_dimensions with Some (_,block) -> [Int64.to_int (native_z block);1;1] | None -> if h.interleave_grid<>0L then [Int64.to_int (native_z K.tri_block_threads);1;1]
                  else if selected_partials s h<>None then [Int64.to_int (native_z K.tmp_block_threads);1;1]
                  else dimensions shape.K.launch_block);
    dynamic_smem=native_z (launch_dynamic s h);cooperative=h.grid<>None;registry;numerical_policy=s.policy_name}
let request p =
  let stage=match p.stage with "normalized-gpu" -> K.NormalizedGpuStage | "lowered-gpu" -> K.LoweredGpuStage | _ -> failwith "unknown compiler stage" in
  {K.source_proposal_generation=nat p.generation;source_proposal_request={K.requested_pass=coq_string p.name;requested_version=nat p.version;
    requested_stage=stage;requested_parameters={K.parameter_sites=List.map nat p.sites;parameter_integers=List.map z p.integers;parameter_strings=List.map coq_string p.strings}}}
let failure = function K.UnknownPass -> Unknown_pass | K.WrongPassVersion -> Wrong_version | K.WrongCompilerStage -> Wrong_stage
  | K.UnprovedPassPremise -> Unproved_premise | K.RewriteRejected -> Rewrite_rejected | K.StalePassCandidate -> Stale_candidate
let apply_grid (s:session) (h:handle) p parameters =
  if not (grid_enabled s) then Error Unknown_pass
  else if p.version<>1 then Error Wrong_version
  else if p.stage<>"normalized-gpu" then Error Wrong_stage
  else if generation s h<>0 then Error Wrong_stage
  else
      (* The only admitted prefix is the original serial source. Floating exact
         sessions also retain this handle under their tracked execution context. *)
      match K.source_api_rnn_grid_apply s.target s.checked s.initial parameters with
      | None -> Error Rewrite_rejected
      | Some candidate ->
        let source=K.source_api_grid_module s.target s.checked candidate in
        let plan=K.source_api_grid_plan s.target s.checked candidate in
        match K.normalized_single_function source,
              K.print_normalized_module_checked_using_function K.grid_print_function source with
        | Some entry,Some text when entry.K.function_symbol=s.signature.K.function_symbol ->
          let emitted=native_string text in
          let identity=profile_token s.profile (h.identity,persistent_rnn,p.version,parameters,plan,emitted) in
          Ok {h with identity;emitted;grid=Some {candidate;plan};native_emissions=[];native_assurance=[];proved_emissions=[]}
        | _ -> Error Rewrite_rejected
let apply (s:session) (h:handle) p =
  if not (owned s h) || p.candidate<>h.identity || p.generation<>generation s h then Error Stale_candidate else
  if h.grid<>None || native_dot h || not (List.mem p.stage ["normalized-gpu";"lowered-gpu"]) then Error Wrong_stage else try
    let proposal=request p in
    if p.name=persistent_rnn then apply_grid s h p proposal.K.source_proposal_request.K.requested_parameters
    else match retired_ring p with Some reason -> Error (Retired_schedule reason) | None ->
    if requested_gemm_schedule p<>None && not s.tf32 then Error Rewrite_rejected
    else match s.catalog.catalog_apply h.core proposal with
    | K.ExtensionRejected reason -> Error (failure reason)
    | K.ExtensionAccepted next ->
        let phase_dimensions=if s.tf32 && p.name="contraction.tf32_wgmma" then
          K.wci_source_dimensions s.target s.checked (active_source s next) proposal.K.source_proposal_request.K.requested_parameters
          else None in
        let next_cache_hint = match requested_cache_hint p with Some cfg -> Some cfg | None -> h.cache_hint in
        let is_cache_hint = p.name="memory.cache_hint" in
        let bfloat_dot = if is_cache_hint then h.bfloat_dot else requested_bfloat_dot p in
        let fp8_block = if is_cache_hint then h.fp8_block else requested_fp8_block p in
        let phase_dimensions = if is_cache_hint then h.phase_dimensions else phase_dimensions in
        let gemm_schedule = if is_cache_hint then h.gemm_schedule else requested_gemm_schedule p in
        let tiles = if is_cache_hint then h.tiles else requested_tiles p in
        let conv = if is_cache_hint then h.conv_tiles else requested_conv p in
        let epilogue = if is_cache_hint then h.conv_epilogue else requested_conv_epilogue p in
        let conv_tail = if is_cache_hint then h.conv_tail else requested_conv_tail p in
        let gemm_epilogue = if is_cache_hint then h.gemm_epilogue else requested_gemm_epilogue p in
        let balanced = if is_cache_hint then h.balanced else requested_balanced p in
        let phase_epilogue = if is_cache_hint then h.phase_epilogue else requested_phase_epilogue p in
        let mma_epilogue = if is_cache_hint then h.mma_epilogue else requested_mma_epilogue p in
        let row_epilogue = if is_cache_hint then h.row_epilogue else requested_row_epilogue p in
        let interleave_grid = if is_cache_hint then h.interleave_grid else requested_interleave_grid p in
        let partials = if is_cache_hint then h.partials else requested_partials p in
        (match make_handle ~bfloat_dot ~fp8_block ~phase_dimensions ~gemm_schedule ~tiles ~conv ~epilogue ~conv_tail
                ~gemm_epilogue ~balanced ~phase_epilogue
                ~mma_epilogue ~row_epilogue ~interleave_grid ~subgroup_redux:(h.subgroup_redux || requested_subgroup_redux p) ~cache_hint:next_cache_hint ~partials s next with
         | Some h when native_dot h && emit_native_kind s h "emit-native-facts"=None -> Error Rewrite_rejected
         | Some h when h.gemm_schedule<>None && emit_native_kind s h "emit-native-facts"=None -> Error Rewrite_rejected
         (* the partials request ([grid, W], #1343) has no other native kernel: without its plan it is refused *)
         | Some h when selected_partials s h<>None && emit_native_kind s h "emit-native-facts"=None -> Error Rewrite_rejected
         (* memory.cache_hint must rewrite at least one 1D static global load in both emit and emit-native-facts *)
         | Some h when is_cache_hint && (emit_native_kind s h "emit-native-facts"=None || emit s h=None) -> Error Rewrite_rejected
         | Some h -> Ok h | None -> Error Rewrite_rejected)
  with error -> refusal_or_internal (Error Rewrite_rejected) error
let replay (s:session) proposals =
  let rec go (h:handle) acc = function
    | [] when h.grid<>None || native_dot h -> Ok h
    | [] -> (match s.catalog.catalog_replay (List.rev acc) with
       | K.ExtensionRejected reason -> Error (failure reason)
       | K.ExtensionAccepted core ->
           (match make_handle ~bfloat_dot:h.bfloat_dot ~fp8_block:h.fp8_block ~phase_dimensions:h.phase_dimensions ~gemm_schedule:h.gemm_schedule ~tiles:h.tiles ~conv:h.conv_tiles ~epilogue:h.conv_epilogue ~conv_tail:h.conv_tail ~gemm_epilogue:h.gemm_epilogue ~balanced:h.balanced ~phase_epilogue:h.phase_epilogue ~mma_epilogue:h.mma_epilogue ~row_epilogue:h.row_epilogue ~interleave_grid:h.interleave_grid ~subgroup_redux:h.subgroup_redux ~cache_hint:h.cache_hint ~partials:h.partials s core with
            | Some replayed when replayed.identity=h.identity -> Ok replayed | _ -> Error Rewrite_rejected))
    | p::rest -> match apply s h p with Error reason -> Error reason | Ok next -> go next (request p::acc) rest in
  match make_handle s (initial_active s) with None -> Error Rewrite_rejected | Some initial -> go initial [] proposals
let quote s =
  let out=Buffer.create(String.length s+2)in
  Buffer.add_char out '"';
  String.iter(fun c->match c with
    |'"'->Buffer.add_string out "\\\""|'\\'->Buffer.add_string out "\\\\"
    |'\b'->Buffer.add_string out "\\b"|'\012'->Buffer.add_string out "\\f"
    |'\n'->Buffer.add_string out "\\n"|'\r'->Buffer.add_string out "\\r"|'\t'->Buffer.add_string out "\\t"
    |c when Char.code c<0x20->Buffer.add_string out (Printf.sprintf "\\u%04x" (Char.code c))
    |c->Buffer.add_char out c)s;
  Buffer.add_char out '"';Buffer.contents out
let rec json_text = function Object fields -> "{"^String.concat "," (List.map (fun (k,v) -> quote k^":"^json_text v) fields)^"}"
  | Array values -> "["^String.concat "," (List.map json_text values)^"]" | String value -> quote value
  | Integer value -> Int64.to_string value | Bool value -> string_of_bool value | Null -> "null"
let caller_windows entries obj = match optional "windows" obj with
  | None -> if List.exists (fun entry -> native_z entry.K.entry_allocation.K.allocation_size>1048576L) entries
      then failwith "large allocations require observation windows" else None
  | Some json -> let budget=ref 1048576 in Some (List.map (fun window ->
      fields ["identity";"start";"count"] window;
      let identity=field_n "identity" window in let start=integer (get "start" window) in let count=int (get "count" window) in
      let allocation=match List.find_opt (fun entry -> entry.K.entry_identity=identity) entries with
        | Some entry -> entry.K.entry_allocation | None -> failwith "unknown window allocation" in
      let size=native_z allocation.K.allocation_size in
      if count<0 || count>65536 || count> !budget || start<0L || start>size || Int64.of_int count>Int64.sub size start
        then failwith "invalid observation window";
      budget:= !budget-count;{K.window_identity=identity;window_start=z start;window_count=nat count}) (array json))
(* A v2 session also checks the contract's value premises (#462), host side and before any launch, with the
   extracted checker (Kcert.Spec.problem.ValuePremise.check_value_premise, sound). The scan reads every element
   of every premised view; a caller whose premised views hold more than [premise_host_budget] words (a
   device-resident caller, whose host bytes are not its data) is not scanned: the answer is accepted with
   value_premises "unchecked-precondition", and no result for that caller is verified unless the premises
   are established by verified means. *)
let premise_host_budget = 524288
(* The flagged check scans the views through the extracted (unary) element list; it is bounded by a smaller budget. *)
let flag_host_budget = 32768
let premised_words s values = List.fold_left (fun total position ->
  match List.nth_opt values position with
  | Some (K.FloatingMemrefBinding (_,view)) | Some (K.MemrefBinding view) ->
      List.fold_left (fun acc extent -> Int64.add acc (native_z extent)) total view.K.view_extents
  | _ -> total) 0L
  (List.map (fun p -> native_nat p.K.premise_argument) s.declared_premises @
   List.map (fun p -> native_nat p.K.premise_argument) s.half_premises @
   List.map (fun p -> native_nat p) s.normal_premises @
   List.map (fun p -> native_nat p) s.split_normal_premises)
let flagged_words s values = List.fold_left (fun total premise ->
  match List.nth_opt values (native_nat premise.K.flag_argument) with
  | Some (K.FloatingMemrefBinding (_,view)) | Some (K.MemrefBinding view) ->
      List.fold_left (fun acc extent -> Int64.add acc (native_z extent)) total view.K.view_extents
  | _ -> total) 0L s.flag_premises
let bfloat_dot_budgets s h values entries evidence =
  if h.fp8_block then (match h.core with
    | Exact_core layout -> K.fp8_native_output_budgets s.target s.checked layout values entries evidence
    | Numerical_core _ -> None) else
  match h.bfloat_dot,h.core with
  | Some schedule,Exact_core layout ->
      K.bfloat_native_output_budgets s.target s.checked layout schedule values entries evidence
  | _ -> None
let validate_caller_status (s:session) (h:handle) caller = if not (owned s h) then false,None else try
  let values,entries,evidence=caller_of_json s.signature (parse caller) in
  let contract=(match h.core with Exact_core core -> K.source_api_input_check_evidence s.target s.checked core values entries evidence
   | Numerical_core core -> numerical_call s K.tracked_execution_api_input_check_evidence core values entries evidence) in
  if native_dot h && bfloat_dot_budgets s h values entries evidence=None then
    false,Some (if h.fp8_block then "refused: FP8 operands or FP32 scales are outside the checked native block domain"
      else "refused: BF16 operand products are outside the checked native dot domain")
  else
  if s.declared_premises=[] && s.half_premises=[] && s.normal_premises=[] && s.split_normal_premises=[] && s.flag_premises=[] then contract,None
  else if not contract then false,Some "not-checked: the caller contract is not satisfied"
  else if s.flag_premises<>[] then
    let words=flagged_words s values in
    if Int64.compare words (Int64.of_int flag_host_budget)>0 then
      true,Some (Printf.sprintf "unchecked-precondition: %Ld flagged words exceed the host budget of %d; the extracted checker did not scan them, and no result is verified unless the stage that writes the views establishes the flagged premises" words flag_host_budget)
    else if K.source_api_flag_premises_check s.target values entries s.flag_premises then true,Some "checked"
    else false,Some "refused: a flag is set and a flagged word is not a tf32-rna/v1 fixed point below 2^56"
  else let words=premised_words s values in
  if Int64.compare words (Int64.of_int premise_host_budget)>0 then
    true,Some (Printf.sprintf "unchecked-precondition: %Ld premised words exceed the host budget of %d; the extracted checker did not scan them, and no result is verified unless the caller establishes the premises" words premise_host_budget)
  else if K.source_api_value_premises_check s.target values entries s.declared_premises &&
    K.source_api_half_value_premises_check s.target values entries s.half_premises &&
    K.source_api_normal_premises_check s.target values entries s.normal_premises &&
    K.source_api_split_normal_premises_check s.target values entries s.split_normal_premises then true,Some "checked"
  else false,Some "refused: a premised word is NaN, infinite, outside the stated magnitude, subnormal, or (split-normal) a nonzero word below 2^-103"
  with error -> refusal_or_internal (false,None) error
let reference_nat n =
  if n<0 || n>1000000 then invalid_arg "reference fuel outside interface budget" else n
let reference_budget s (h:handle) = match active_checked s h.core with
  | K.OwnedExecutionStage _ | K.ExistingExecutionStage (K.LaunchedSourceStage _) -> nat 1
  | K.ExistingExecutionStage (K.SerialSourceStage checked) ->
      let rec fits bits = function K.XH -> bits>0 | K.XO rest | K.XI rest -> bits>1 && fits (bits-1) rest in
      match checked.K.plan_execution.K.source_execution_budget with
      | K.N0 -> reference_nat 0 | K.Npos value -> reference_nat (if fits 20 value && positive_value value<=1000000L then Int64.to_int (positive_value value) else 1000000)
let execute (s:session) (h:handle) caller = if not (owned s h) || native_dot h then None else try
  let obj=parse caller in let values,entries,evidence=caller_of_json s.signature obj in
  let windows=caller_windows entries obj in
  let result=match h.core with
    | Exact_core core -> K.source_api_execute_bounded s.target s.checked core values entries evidence (reference_budget s h)
    | Numerical_core core -> numerical_call s K.tracked_execution_api_execute_bounded core values entries evidence (reference_budget s h) in
  match result with
  | K.Returned ([],final) ->
      let bytes_json bytes=Array (List.map (function None -> Null | Some v -> Integer (native_z v)) bytes) in
      let fields=match windows with
      | None -> ["allocations",Array (List.map (fun (id,bytes) -> Object ["identity",Integer (Int64.of_int (native_nat id));
          "bytes",bytes_json bytes]) (K.source_api_observe entries final))]
      | Some windows -> ["windows",Array (List.map (fun (id,(start,bytes)) -> Object ["identity",Integer (Int64.of_int (native_nat id));
          "start",Integer (native_z start);"bytes",bytes_json bytes]) (K.source_api_observe_windows windows final))] in
      Some (json_text (Object fields))
  | _ -> None with error -> refusal_or_internal None error
let output_budgets (s:session) (h:handle) caller = if not (owned s h) then None else try
  let values,entries,evidence=caller_of_json s.signature (parse caller) in
  let slot_json fmt id offset contribution limit =
    let exponent=match fmt with K.Binary16 -> -24L | K.Binary32 -> -149L | K.BFloat16 -> -133L
      | K.Float8E5M2 -> -16L | K.Float8E4M3FN -> -9L in
    Object ["format",String (native_string (K.normalized_format fmt));
      "allocation",Integer (Int64.of_int (native_nat id));
      "offset",String (decimal_z offset);"unit_exponent",Integer exponent;
      "contribution_units",String (decimal_z contribution);"selected_limit_units",String (decimal_z limit)] in
  let slots=match h.bfloat_dot,h.core with
  | _,_ when h.fp8_block -> Option.map (List.map (fun ((id,offset),limit) ->
      slot_json K.Binary32 id offset limit limit)) (bfloat_dot_budgets s h values entries evidence)
  | Some _,_ -> Option.map (List.map (fun ((id,offset),limit) ->
      slot_json K.Binary32 id offset limit limit)) (bfloat_dot_budgets s h values entries evidence)
  | None,Exact_core _ -> None
  | None,Numerical_core core -> let b=numerical_binding s in
      Option.bind b.initialized (fun initialized ->
        Option.map (List.map (fun budget ->
          let slot=budget.K.output_budget_slot in
          slot_json slot.K.output_format slot.K.output_allocation slot.K.output_offset
            budget.K.output_budget_contribution budget.K.output_budget_limit))
          (K.tracked_cached_nested_execution_output_budgets s.target s.checked b.bound initialized core values entries evidence)) in
  Option.map (fun slots -> json_text (Object ["schema",String "kcert.checked-output-budgets/v1";
    "source_binding",String s.source_identity;"candidate_binding",String h.identity;
    "policy",String s.policy_name;"slots",Array slots])) slots
  with error -> refusal_or_internal None error
let verdict = function K.WitnessProved -> "proved" | K.WitnessViolated -> "violated" | K.WitnessUnproved -> "unproved"
let query (s:session) (h:handle) ~candidate ~name ~version ~sites ~witness =
  let result status = json_text (Object ["analysis",String name;"version",Integer (Int64.of_int version);"candidate",String candidate;"sites",Array (List.map (fun n -> Integer (Int64.of_int n)) sites);"witness",String witness;"status",String status]) in
  if not (owned s h) || candidate<>h.identity then result "stale" else if h.grid<>None then result "unproved" else if version<>1 && not (name="memory.iteration-independence" && version=2) then result "unproved" else try
  let current_body=match active_checked s h.core with
    | K.ExistingExecutionStage checked -> K.checked_body s.target (active_source s h.core) s.checked.K.session_selector s.checked.K.session_schema checked
    | K.OwnedExecutionStage (_,_,_,shape,owned) -> (K.owned_preparation_kernel s.target (active_source s h.core) s.checked.K.session_selector shape owned).K.decoded_function_region.K.decoded_body in
  let instruction=K.instruction_at_path (List.map nat sites) current_body in
  let facts=s.checked.K.session_admission.K.plan_execution.K.source_initial_facts in
  let w=parse witness in
  let decision=match name,instruction with
    | "floating.half-dot-step",Some instruction when w=Null ->
        K.half_dot_step_check instruction K.Tt K.Tt
    | "memory.iteration-independence",Some instruction when w=Null ->
        K.iteration_independence_check
          {K.iteration_parameters=K.execution_stage_parameters s.target (active_source s h.core) s.checked.K.session_selector s.checked.K.session_schema (active_checked s h.core);
           iteration_schema=s.checked.K.session_schema;iteration_instruction=instruction} K.Tt K.Tt
    | "memory.primitive-effect",Some instruction -> let effect=match string w with "scalar" -> K.ScalarEffect | "read" -> K.ReadEffect | "write" -> K.WriteEffect | _ -> failwith "unknown effect" in K.check_effect_query instruction K.Tt effect
    | "ssa.operand-dependency",Some instruction -> fields ["position";"operand"] w;
        K.dependency_query_check instruction {K.dependency_position=field_n "position" w;dependency_operand=field_n "operand" w} K.Tt
    | "scalar.index-range",_ when sites=[] -> fields ["index";"extent";"lower";"upper"] w;
        K.check_index_query facts {K.queried_index=field_n "index" w;queried_extent=field_z "extent" w}
          {K.proposed_lower=field_z "lower" w;proposed_upper=field_z "upper" w}
    | "memory.initialized-read",_ when sites=[] -> fields ["view";"index"] w;
        K.initialized_read_check facts {K.read_query_view=field_n "view" w;read_query_index=field_n "index" w} K.Tt
    | _ -> K.WitnessUnproved in result (verdict decision)
  with error -> refusal_or_internal (result "unproved") error
let check_resources (s:session) (h:handle) text = if not (owned s h) then false else try
  let r=parse text in fields ["candidate";"binary_digest";"entry_point";"target";"resources";"dynamic_smem_bytes"] r;
  if field_s "candidate" r<>h.identity then false else
  let target=get "target" r in fields ["fragment";"profile";"architecture";"device";"backend";"abi";"recipe"] target;
  let usage=get "resources" r in fields ["registers_per_thread";"allocated_registers_per_block";"static_workgroup_bytes";"local_bytes_per_thread";"stack_bytes_per_thread";"maximum_block_threads"] usage;
  let receipt={K.receipt_selection={K.selection_fragment=coq_string (field_s "fragment" target);selection_profile=coq_string (field_s "profile" target);
    selection_architecture=coq_string (field_s "architecture" target);selection_device=coq_string (field_s "device" target);
    selection_backend=coq_string (field_s "backend" target);selection_abi=coq_string (field_s "abi" target);selection_recipe=coq_string (field_s "recipe" target)};
    receipt_function=coq_string (field_s "entry_point" r);receipt_binary_digest=coq_string (field_s "binary_digest" r);
    receipt_usage={K.binary_registers_thread=field_z "registers_per_thread" usage;binary_allocated_registers_block=field_z "allocated_registers_per_block" usage;
      binary_static_workgroup_bytes=field_z "static_workgroup_bytes" usage;binary_local_bytes_thread=field_z "local_bytes_per_thread" usage;
      binary_stack_bytes_thread=field_z "stack_bytes_per_thread" usage;binary_maximum_block_threads=field_z "maximum_block_threads" usage}} in
  let optin=match optional "dynamic_smem_bytes" r with
    | None -> true
    | Some requested ->
      let bytes=integer requested in
      let marker="// kcert.dynamic_smem_bytes = "^Int64.to_string bytes in
      let attr_marker="kcert.dynamic_smem_bytes = "^Int64.to_string bytes^" : i64" in
      let contains sub s =
        let sl=String.length sub and l=String.length s in
        let rec loop i = i + sl <= l && (String.sub s i sl = sub || loop (i + 1)) in
        loop 0 in
      K.check_native_optin_workgroup s.target.K.selected_device_resources (K.target_optin_workgroup_bytes s.target)
        receipt.K.receipt_usage.K.binary_static_workgroup_bytes (z bytes) &&
      (match emit_native_kind s h "emit-native-facts" with
      | None -> false
      | Some text -> List.exists (fun line -> String.trim line=marker || contains attr_marker line) (String.split_on_char '\n' text)) in
  let digest=coq_string (field_s "binary_digest" r) in
  optin && (match h.grid,h.core with
   | Some grid,_ -> K.source_api_grid_resource_check s.target s.checked grid.candidate digest receipt
   | None,Exact_core core -> K.source_api_resource_check s.target s.checked core digest receipt
   | None,Numerical_core core -> numerical_call s K.tracked_execution_api_resource_check core digest receipt)
  with error -> refusal_or_internal false error
let proposal_of_json p = fields ["candidate";"name";"version";"stage";"generation";"sites";"integers";"strings"] p;
  {candidate=field_s "candidate" p;name=field_s "name" p;version=int (get "version" p);stage=field_s "stage" p;
   generation=int (get "generation" p);sites=List.map int (array (get "sites" p));integers=List.map integer (array (get "integers" p));strings=List.map string (array (get "strings" p))}
let failure_text = function Unknown_pass -> "unknown-pass" | Wrong_version -> "wrong-version" | Wrong_stage -> "wrong-stage"
  | Stale_candidate -> "stale-candidate" | Unproved_premise -> "unproved-premise" | Rewrite_rejected -> "rewrite-rejected"
  | Retired_schedule reason -> reason
let target_json identity = Object ["fragment",String (native_string identity.K.selection_fragment);"profile",String (native_string identity.K.selection_profile);
  "architecture",String (native_string identity.K.selection_architecture);"device",String (native_string identity.K.selection_device);
  "backend",String (native_string identity.K.selection_backend);"abi",String (native_string identity.K.selection_abi);"recipe",String (native_string identity.K.selection_recipe)]
let admission_json () = Object ["guarantee",String (native_string K.source_api_admission_guarantee);
  "build_identity",String build;"rules",Array (List.map (fun ((name,version),capability) ->
    Object ["name",String (native_string name);"version",Integer (Int64.of_int (native_nat version));
      "capability",String (native_string capability)]) K.admission_rule_descriptions)]
let admission_diagnostic r = try
  let source,selector,signature=source_of_json (get "normalized_source" r) in
  let schema=contract_of_json (get "contract" r) in
  let values,entries,evidence=caller_of_json signature (get "witness" r) in
  let floating=List.exists (fun (_,ty) -> floating_type ty) signature.K.function_parameters || floating_region signature.K.function_body in
  let target=profile_target (select_profile (Option.map string (optional "profile" r))) floating (field_s "device" r) in
  match K.source_api_admission_diagnostic target source selector schema values entries evidence with
  | None -> Object ["path",Array [];"reason",String "source-emission-or-caller-rejected"]
  | Some failure -> Object ["path",Array (List.map (fun site -> Integer (Int64.of_int (native_nat site))) failure.K.admission_rejection_path);
      "reason",String (native_string failure.K.admission_rejection_reason)]
  with error -> refusal_or_internal (Object ["path",Array [];"reason",String "malformed-source-contract-or-witness"]) error
(* Per-operation declarations are derived from the immutable admitted source.
   This is scalar arithmetic information, never a whole-program tolerance. *)
let software_arithmetic_profiles_json (s:session) =
  let sites=K.source_api_software_arithmetic_sites s.target s.checked in
  Array (List.map (fun site ->
    let contract=K.software_site_contract site in
    let integer n=Integer (Int64.of_int (native_nat n)) in
    let word z=String (decimal_z z) in
    Object [
      "profile",String (native_string (K.software_site_profile site));
      "version",integer contract.K.software_contract_version;
      "scope",String "scalar-operation";
      "semantics",String "declared-strict-software-trace";
      "source_path",Array (List.map integer (K.software_site_path site));
      "source_result",integer site.K.software_site_result;
      "source_operands",Array (List.map integer site.K.software_site_operands);
      "finite_input_outcomes",(match contract.K.software_contract_reference with
       | K.SoftwareReferenceExp -> Object [
        "finite_absolute_error",Object [
          "relative_numerator",word contract.K.software_contract_relative_numerator;
          "relative_denominator",word contract.K.software_contract_relative_denominator;
          "additive_power_of_two",word contract.K.software_contract_absolute_power];
        "positive_infinity",Object [
          "condition",String "exp(input) >= 2^overflow_power * product(factors)";
          "overflow_power",word contract.K.software_contract_overflow_power;
          "factors",Array (List.map (fun factor -> Object [
            "numerator",word factor.K.software_factor_numerator;
            "denominator",word factor.K.software_factor_denominator;
            "power",integer factor.K.software_factor_power]) contract.K.software_contract_overflow_factors)]]
       | K.SoftwareReferenceLog | K.SoftwareReferenceLog1p ->
        let exact,domain=(match contract.K.software_contract_reference with
          | K.SoftwareReferenceLog -> "ln(input)","finite input > 0"
          | _ -> "ln(1+input)","finite input > -1") in
        Object [
        "domain",Object ["condition",String domain];
        "finite_relative_error",Object [
          "condition",String ("result is finite and |result - "^exact^"| <= relative_numerator/relative_denominator * |"^exact^"|");
          "relative_numerator",word contract.K.software_contract_relative_numerator;
          "relative_denominator",word contract.K.software_contract_relative_denominator;
          "additive_term",String "none"]]
       | K.SoftwareReferenceErf -> Object [
        "domain",Object ["condition",String "every finite input"];
        "reference",String "erf(x) = 2/sqrt(pi) * integral from 0 to x of exp(-t^2) dt";
        "finite_relative_error",Object [
          "condition",String "result is finite and |result - erf(input)| <= relative_numerator/relative_denominator * |erf(input)| + 2^additive_power_of_two";
          "relative_numerator",word contract.K.software_contract_relative_numerator;
          "relative_denominator",word contract.K.software_contract_relative_denominator;
          "additive_power_of_two",word contract.K.software_contract_absolute_power]]);
      "special_values",String (native_string (K.software_site_special_values site));
      "source_binding",String s.source_identity]) sites @
  List.map (fun site ->
    let contract=K.software_binary_site_contract site in
    let integer n=Integer (Int64.of_int (native_nat n)) in
    let word z=String (decimal_z z) in
    Object [
      "profile",String (native_string (K.software_binary_site_profile site));
      "version",integer contract.K.software_binary_version;
      "scope",String "scalar-operation";
      "semantics",String "declared-strict-software-trace";
      "source_path",Array (List.map integer (K.software_binary_site_path site));
      "source_result",integer site.K.software_binary_site_result;
      "source_operands",Array (List.map integer site.K.software_binary_site_operands);
      "finite_input_outcomes",Object [
        "domain",Object [
          "condition",String "finite numerator; finite divisor with 2^divisor_lower_power <= |divisor| < 2^divisor_upper_power";
          "divisor_lower_power",word contract.K.software_binary_divisor_lower_power;
          "divisor_upper_power",word contract.K.software_binary_divisor_upper_power];
        "finite_absolute_error",Object [
          "condition",String "|result - numerator/divisor| <= relative_numerator/relative_denominator * |numerator/divisor| + 2^additive_power_of_two";
          "relative_numerator",word contract.K.software_binary_relative_numerator;
          "relative_denominator",word contract.K.software_binary_relative_denominator;
          "additive_power_of_two",word contract.K.software_binary_absolute_power];
        "infinity",Object [
          "condition",String "|numerator/divisor| >= 2^overflow_power * product(factors)";
          "overflow_power",word contract.K.software_binary_overflow_power;
          "factors",Array (List.map (fun factor -> Object [
            "numerator",word factor.K.software_factor_numerator;
            "denominator",word factor.K.software_factor_denominator;
            "power",integer factor.K.software_factor_power]) contract.K.software_binary_overflow_factors)]];
      "special_values",String (native_string (K.software_binary_site_special_values site));
      "source_binding",String s.source_identity]) (K.source_api_software_binary_arithmetic_sites s.target s.checked) @
  List.map (fun site ->
    let integer n=Integer (Int64.of_int (native_nat n)) in
    let word z=String (decimal_z z) in
    let outcomes=if K.hardware_site_is_binary site then
      let contract=K.hardware_site_binary_contract site in Object [
        "domain",Object [
          "condition",String "finite numerator; finite divisor with 2^divisor_lower_power <= |divisor| < 2^divisor_upper_power";
          "divisor_lower_power",word contract.K.software_binary_divisor_lower_power;
          "divisor_upper_power",word contract.K.software_binary_divisor_upper_power];
        "finite_absolute_error",Object [
          "condition",String "|result - numerator/divisor| <= relative_numerator/relative_denominator * |numerator/divisor| + 2^additive_power_of_two";
          "relative_numerator",word contract.K.software_binary_relative_numerator;
          "relative_denominator",word contract.K.software_binary_relative_denominator;
          "additive_power_of_two",word contract.K.software_binary_absolute_power];
        "infinity",Object [
          "condition",String "|numerator/divisor| >= 2^overflow_power * product(factors)";
          "overflow_power",word contract.K.software_binary_overflow_power;
          "factors",Array (List.map (fun factor -> Object [
            "numerator",word factor.K.software_factor_numerator;
            "denominator",word factor.K.software_factor_denominator;
            "power",integer factor.K.software_factor_power]) contract.K.software_binary_overflow_factors)]]
    else if K.hardware_site_is_tanh site then Object [
      "domain",Object ["condition",String "finite nonzero input"];
      "finite_relative_error",Object [
        "condition",String "|result - tanh(input)| <= |tanh(input)| / relative_denominator";
        "relative_numerator",String "1";
        "relative_denominator",word K.h100_tanh_fp32_relative_denominator]]
    else if K.hardware_site_is_rsqrt site then Object [
      "domain",Object ["condition",String "positive normal input"];
      "finite_relative_error",Object [
        "condition",String "|result * sqrt(input) - 1| <= relative_numerator / relative_denominator";
        "relative_numerator",word K.h100_rsqrt_fp32_allowance_numerator;
        "relative_denominator",word K.h100_rsqrt_fp32_allowance_denominator]]
    else if K.hardware_site_is_erf site then Object [
      "domain",Object ["condition",String "every finite input"];
      "finite_relative_error",Object [
        "condition",String "|result - erf(input)| <= |erf(input)| / relative_denominator + 2^additive_power_of_two";
        "relative_numerator",String "1";
        "relative_denominator",word K.hardware_erf_relative_denominator;
        "additive_power_of_two",word K.hardware_erf_additive_power]]
    else if K.hardware_site_is_log site then
      let contract=K.hardware_site_log_contract site in Object [
        "domain",Object [
          "condition",String "positive finite input in binade 2^E <= input < 2^(E+1)"];
        "finite_absolute_error",Object [
          "condition",String "|result - ln(input)| <= absolute_numerator/absolute_denominator + binade_numerator/binade_denominator * |E| + magnitude_numerator/magnitude_denominator * |ln(input)| + 2^additive_power_of_two";
          "absolute_numerator",word contract.K.hardware_log_absolute_numerator;
          "absolute_denominator",word contract.K.hardware_log_absolute_denominator;
          "binade_numerator",word contract.K.hardware_log_binade_numerator;
          "binade_denominator",word contract.K.hardware_log_binade_denominator;
          "magnitude_numerator",word contract.K.hardware_log_magnitude_numerator;
          "magnitude_denominator",word contract.K.hardware_log_magnitude_denominator;
          "additive_power_of_two",word contract.K.hardware_log_additive_power];
        "negative_infinity",Object [
          "condition",String "the input is a positive subnormal"]]
    else
      let contract=K.hardware_site_scalar_contract site in Object [
        "finite_absolute_error",Object [
          "condition",String "|result - exp(input)| <= (relative_numerator/relative_denominator + magnitude_numerator/magnitude_denominator * |input|) * exp(input) + 2^additive_power_of_two";
          "relative_numerator",word contract.K.hardware_scalar_relative_numerator;
          "relative_denominator",word contract.K.hardware_scalar_relative_denominator;
          "magnitude_numerator",word contract.K.hardware_scalar_magnitude_numerator;
          "magnitude_denominator",word contract.K.hardware_scalar_magnitude_denominator;
          "additive_power_of_two",word contract.K.hardware_scalar_absolute_power];
        "positive_infinity",Object [
          "condition",String "exp(input) * (1 + relative_numerator/relative_denominator + magnitude_numerator/magnitude_denominator * |input|) >= 2^overflow_power";
          "overflow_power",word contract.K.hardware_scalar_overflow_power]] in
    let version=if K.hardware_site_is_binary site then (K.hardware_site_binary_contract site).K.software_binary_version
      else if K.hardware_site_is_log site then (K.hardware_site_log_contract site).K.hardware_log_version
      else (K.hardware_site_scalar_contract site).K.hardware_scalar_version in
    Object [
      "profile",String (native_string (K.hardware_site_profile site));
      "version",integer version;
      "scope",String "scalar-operation";
      "semantics",String "declared-hardware-permitted-set";
      "device_premise",String (if hopper_unary_site site then
        native_string (K.hardware_site_premise site)
        else match s.profile.fp32_approx_premise with
        | None -> native_string (K.hardware_site_premise site) | Some premise -> premise);
      "instructions",Array (List.map (fun text -> String (native_string text)) (K.hardware_site_instructions site));
      "source_path",Array (List.map integer (K.hardware_site_path site));
      "source_result",integer site.K.hardware_site_result;
      "source_operands",Array (List.map integer site.K.hardware_site_operands);
      "finite_input_outcomes",outcomes;
      "special_values",String (native_string (K.hardware_site_special_values site));
      "source_binding",String s.source_identity]) (K.source_api_hardware_arithmetic_sites s.target s.checked))
let numerical_contract_json (s:session) =
  let scope=match s.policy_scope with
    | None -> Null
    | Some plan -> Object ["format",String (native_string (K.normalized_format plan.K.arithmetic_format));
        "count_argument",Integer (Int64.of_int (native_nat plan.K.arithmetic_count_argument));
        "elements_per_count",Integer (native_z plan.K.arithmetic_elements_per_count);
        "output_arguments",Array (List.map (fun p -> Integer (Int64.of_int (native_nat p))) plan.K.arithmetic_output_arguments)] in
  let mma=match s.policy with
    | K.SourceMmaDotPolicy -> ["mma_schedule",Object [
        "kind",String "sequential-k16-tiles/v1";
        "target_envelope",String s.profile.f16_mma_envelope;
        "product_unit_exponent",Integer (-48L);"output_unit_exponent",Integer (-24L);
        "terms_per_tile",Integer 16L;"rounding_steps_per_tile",Integer 18L;
        "relative_denominator",String "1024";"absolute_noise_product_units",String "17179869184";
        "candidate_output_rounding",String "included-in-instruction-envelope"]]
    | K.SourceH100MmaDotPolicy -> ["mma_schedule",Object [
        "kind",String "sequential-k16-tiles/v1";
        "target_envelope",String "h100-mma-f16-m16n8k16-envelope/v1";
        "product_unit_exponent",Integer (-48L);"output_unit_exponent",Integer (-24L);
        "terms_per_tile",Integer 16L;"rounding_steps_per_tile",Integer 19L;
        "relative_denominator",String "1024";"absolute_noise_product_units",String "17179869184";
        "candidate_output_rounding",String "included-in-instruction-envelope"]]
    | _ -> [] in
  let tf32=if not s.tf32 then [] else ["tf32_mma",Object ([
      "kind",String "tf32-mma-native/v1";
      "stage_budget",String "0 (every stage refines the source exactly)";
      "source_rounding",String "tf32-rna/v1";
      "instruction",String "mma.sync.aligned.m16n8k8.row.col.f32.tf32.tf32.f32";
      "target_envelope",String s.profile.tf32_mma_envelope;
      "device_premise",String s.profile.tf32_device_premise;
      "progress_premise",String s.profile.tf32_progress_premise;
      "refinement_theorem",String (s.profile.tf32_theorem "Kcert.Numerics.output.Tf32MmaNativeRefinement.source_api_tf32_mma_refinement");
      "product_unit_exponent",Integer (-298L);"output_unit_exponent",Integer (-149L);
      "terms_per_instruction",Integer 8L;"rounding_allowances_per_instruction",Integer (Int64.of_int s.profile.tf32_allowances);
      "instruction_denominator",String "8388608";"instruction_noise",String "2^172";
      "source_denominator",String "16777216";"source_noise",String "2^148";
      "guard",String "every raw weight and staged input word has magnitude bits below 0x5b800000 and is zero or not subnormal (Kcert.Spec.machine.Tf32MmaContraction.tc_okb, #1116); otherwise the output is the exact source chain";
      "input_condition",String "none: the guard checks the operand class in the kernel, so a tile with a subnormal word publishes the exact source chain";
      "output_budget",String ("ceil((accumulation_error_budget(TERMS,2^24,2^148,T)+accumulation_error_budget("^string_of_int s.profile.tf32_allowances^"*TERMS/8,2^23,2^172,T))/2^149) units of 2^-149, T = sum |units(rna w)*units(rna x)| in units of 2^-298");
      "three_component_convolution",Object [
        "kind",String "split-tf32-conv-native/v1";
        "request",String ("contraction.split_tf32_conv [grid, slots], "^
          (if s.profile.profile_id=a100_v0_profile.profile_id then "A100 sm_80" else "H100 sm_90a")^", slots 128 or 256");
        "condition",String "every input and weight word finite with magnitude below 2^56, and zero or at least 2^-103";
        "refinement_theorem",String (s.profile.tf32_theorem "Kcert.Numerics.output.Tf32PipelineStage.t3_mixed_stage_sound");
        "source_rounding",String "the unchanged single-component tf32-rna source chain";
        "native_products",String "lo(w)*hi(x), hi(w)*lo(x), hi(w)*hi(x), hi=rna(raw), lo=rna(raw-hi)";
        "output_budget",String "ceil((source_accumulation_budget + abs(ideal_hi_hi - ideal_three_products) + native_three_product_budget)/2^149), units of 2^-149";
        "native_budget",String ("accumulation_error_budget("^string_of_int s.profile.tf32_allowances^"*3*ceil(TERMS/8),2^23,2^172,sum_abs_three_products)");
        "exact_real_bound",String "stp_alpha(TERMS)*sum_abs_raw_products + stp_beta(TERMS)";
        "exact_real_theorem",String (s.profile.tf32_theorem "Kcert.Policies.kernelbench_l2_common.SplitConvPolicy.l2t3_published_exact")];
      "generalized_convolution",Object [
        "kind",String "tf32-mma-conv-native/v1";
        "sources",String "2D and 3D windows, and 1D windows with a stride, dilation, padding or bias; per-axis stride, dilation and padding (skip form with a remui-wrapped address); an optional bias; any input-channel count";
        "refinement_theorem",String (s.profile.tf32_theorem "Kcert.Numerics.output.Tf32ConvNativeRefinement.source_api_tf32_conv_refinement");
        "contraction_order",String "source term order k = ((ic*KD+kd)*KH+kh)*KW+kw; ceil(TERMS/8) instructions, indices from TERMS on zero on both operands";
        "inside_terms",String "a term is inside when every padded coordinate o*stride + k*dilation lies in [pad, pad + extent); the source chain skips outside terms and the instruction reads a zero input operand for them";
        "guard",String "every raw weight word and every inside input word of the tile's staged window has magnitude bits below 0x5b800000 and is zero or not subnormal (tc_okb, #1116); otherwise the tile publishes the exact source word";
        "input_condition",String "none for the guarded kernel: the guard checks the operand class in the kernel; the guard-free and flag-gated forms keep their no-subnormal value premises";
        "epilogue",String "with a bias, both branches publish one binary32 addition (nearest even) of the chain and the bias word of the output channel";
        "output_budget",String ("ceil((accumulation_error_budget(TERMS,2^24,2^148,T)+accumulation_error_budget("^string_of_int s.profile.tf32_allowances^"*ceil(TERMS/8),2^23,2^172,T))/2^149) units of 2^-149")];
      "single_pass_gemm",Object [
        "kind",String "tf32-mma-gemm-native/v1";
        "request",String "contraction.tf32_mma_gemm [grid]: single-TF32 GEMM source, row-major A, row-major or transposed B, no mask; default 128 threads. On sm_80 use tail-128x128 for 256-thread long-pitch TN split partials or steady-peel for the long BK16 pipeline; staged-cs stores fully owned 128 x 128 tiles through shared memory with st.global.cs.v4";
        "kernel",String "128x128 or 128x64 tiles, K windows of 16 or 32 through a four-stage cp.async pipeline, ldmatrix fragments rounded in registers, one mma.sync m16n8k8 per K step";
        "refinement_theorem",String (s.profile.tf32_theorem "Kcert.Numerics.output.Tf32MmaGemmNativeRefinement.source_api_tf32_mma_gemm_refinement");
        "contraction_order",String "k ascending; ceil(kact/8) chained instructions, positions from kact on zero on both operands";
        "guard",String "every staged A and B word of the tile rounds (tf32-rna/v1) to a word with magnitude bits below 0x5b800000 that is zero or not subnormal (tc_okb, #1116); otherwise the tile publishes the exact source chain";
        "input_condition",String "none for the guarded kernel: the guard checks the operand class in the kernel; the guard-free kernel keeps its no-subnormal value premise";
        "output_budget",String ("ceil((accumulation_error_budget(kact,2^24,2^148,T)+accumulation_error_budget("^string_of_int s.profile.tf32_allowances^"*ceil(kact/8),2^23,2^172,T))/2^149) units of 2^-149")];
      "single_pass_gemm_epilogue",Object [
        "kind",String "tf32-mma-gemm-epilogue-native/v1";
        "request",String "contraction.tf32_mma_gemm_epilogue [grid]: the single_pass_gemm source with a straight-line strict-FP32 epilogue (addf, subf, mulf, divf, fma, cmpf, select, loads of FP32 views at the column, row or output index) before its store; 128 threads. On sm_80 steady-peel selects a full-prefetch prefix and guarded drain";
        "refinement_theorem",String (s.profile.tf32_theorem "Kcert.Numerics.output.Tf32MmaGemmEpilogueNativeRefinement.source_api_tf32_mma_gemm_epilogue_refinement");
        "epilogue",String "both branches publish the source's epilogue, evaluated in IEEE binary32, of the word the single_pass_gemm machine logs for the output (the source chain on a refused tile)";
        "output_budget",String "the logged word carries the single_pass_gemm budget; the epilogue is exact on it"]] @
      (if s.profile.tf32_wgmma=[] then [] else ["wgmma_gemm",Object s.profile.tf32_wgmma]))] in
  Object (["schema",String "kcert.source-numerical-policy/v1";"profile",String s.policy_name;
    "output_scope",scope;"budget_definition",(if s.policy_name=bfloat_native_policy then String "caller-bound-bf16-dot/v1"
      else if s.policy_name=fp8_native_policy then String "caller-bound-fp8-block-gemm/v1" else match s.policy with
      | K.SourceExactPolicy -> Null
      | K.SourceDotPolicy K.DotFP32Reassociated -> String "reassociated-fma-output-budget/v1"
      | K.SourceDotPolicy K.DotFP16Reassociated -> String "reassociated-fma-fp16-output-budget/v1"
      | K.SourceDotPolicy _ -> String "finite-dot-result-budget/v1"
      | K.SourceMmaDotPolicy -> String s.profile.mma_budget_definition
      | K.SourceH100MmaDotPolicy -> String "h100-sequential-mma-output-budget/v1");
    "exceptional_values",String (if s.policy_name=bfloat_native_policy || s.policy_name=fp8_native_policy then "finite proof-domain operands required"
      else "source-nan-class; signed-infinity-exact; finite-class-preserved");
    "source_binding",String s.source_identity;
    "arithmetic_profiles",software_arithmetic_profiles_json s] @ mma @ tf32)
let rec recipe_json = function
  | K.RecipeZero -> Object ["kind",String "zero"]
  | K.RecipeAdd (left,right) -> Object ["kind",String "add";"left",recipe_json left;"right",recipe_json right]
  | K.RecipeRoundedDot (profile,path) -> Object ["kind",String "rounded-dot";
      "profile",String (match profile with K.DotFP16 -> "fp16" | K.DotFP32 -> "fp32" | K.DotFP32Reassociated -> "fp32-reassociated" | K.DotFP16Reassociated -> "fp16-reassociated");
      "path",Array (List.map (fun n -> Integer (Int64.of_int (native_nat n))) path)]
  | K.RecipeGuarded (path,yes,no) -> Object ["kind",String "guarded";
      "path",Array (List.map (fun n -> Integer (Int64.of_int (native_nat n))) path);
      "yes",recipe_json yes;"no",recipe_json no]
let numerical_evidence_json (s:session) h =
  let extra=match h.bfloat_dot,h.grid,active_receipt s h.core with
  | _ when h.fp8_block -> ["execution",Object [
      "schema",String "kcert.fp8-block-native-execution-receipt/v1";
      "pass",String (native_string K.fp8_block_pass_name);
      "policy",String s.policy_name;"source_binding",String s.source_identity;
      "candidate_binding",String h.identity;
      "operand_domain",String "finite FP8 operands passing the zero-seeded wgmma envelope guard per K-block, finite FP32 scales, and FP32 headroom for every scaled block update"]]
  | Some schedule,_,_ -> ["execution",Object [
      "schema",String "kcert.bf16-native-execution-receipt/v1";
      "pass",String (native_string (K.bfloat_dot_pass_name schedule));
      "policy",String s.policy_name;"source_binding",String s.source_identity;
      "candidate_binding",String h.identity;
      "operand_domain",String "finite BF16 inputs with FP32-exact products and envelope headroom"]]
  | None,Some _,_ -> ["native_premises",Array [String "a100-grid-barrier/v1"]]
  | None,None,None -> []
  | None,None,Some r ->
    let d=r.K.execution_receipt_context in
    ["execution",Object ["schema",String "kcert.numerical-execution-receipt/v1";
      "catalog",String (native_string r.K.execution_receipt_catalog);
      "policy",String (native_string r.K.execution_receipt_policy);
      "generation",Integer (Int64.of_int (native_nat r.K.execution_receipt_generation));
      "recipe",recipe_json r.K.execution_receipt_recipe;"selected_limit",recipe_json r.K.execution_receipt_limit;
      "context",Object ["name",String (native_string d.K.context_descriptor_name);
        "version",Integer (Int64.of_int (native_nat d.K.context_descriptor_version));
        "dot_path",Array (List.map (fun n -> Integer (Int64.of_int (native_nat n))) d.K.context_descriptor_dot_path);
        "finite_path",Array (List.map (fun n -> Integer (Int64.of_int (native_nat n))) d.K.context_descriptor_finite_path)];
      "source_binding",String s.source_identity]] in
  Object (["schema",String "kcert.numerical-stage-evidence/v1";
    "refinement",String (if not (native_dot h) && active_is_exact s h.core then "exact-source-stage" else "numerical-source-stage");
    "added_output_error_units",(if not (native_dot h) && active_is_exact s h.core then String "0" else Null);
    "approximate_steps",Array [];"catalog",Object ["identity",String s.catalog.catalog_identity;
      "mathematical_foundations",Array (List.map (fun name -> String name) s.catalog.catalog_foundations)]] @
    (if s.tf32 then ["native_refinement",String "tf32-mma-numerical/v1"] else []) @ extra)
let argument_metadata_json s h = match h.grid,h.core with
  | Some _,_ -> Object ["recipes",Array [String "none"];
      "noalias_mask",Array []; "index_upper_bounds",Array []]

  | None,Exact_core core -> Object ["recipes",Array [String "none";String "contract-noalias";String "contract-bounds";String "contract-facts"];
      "noalias_mask",Array (List.map (fun value -> Bool value) (K.source_api_native_noalias_mask s.target s.checked core));
      "index_upper_bounds",Array (List.map (function None -> Null | Some upper -> Integer (native_z upper))
        (K.source_api_native_index_bounds s.target s.checked core))]
  | None,Numerical_core core -> Object ["recipes",Array [String "none";String "contract-noalias";String "contract-bounds";String "contract-facts"];
      "noalias_mask",Array (List.map (fun value -> Bool value) (numerical_call s K.tracked_native_noalias_mask core));
      "index_upper_bounds",Array (List.map (function None -> Null | Some upper -> Integer (native_z upper))
        (numerical_call s K.tracked_native_index_bounds core))]
(* Only a v2 session reports value premises, so v1 descriptions are unchanged. *)
let value_premises_json s = if s.declared_premises=[] && s.half_premises=[] then [] else ["value_premises",Object [
  "schema",String "kcert.value-premises/v1";
  "premises",Array (List.map (fun premise -> Object ["argument",Integer (Int64.of_int (native_nat premise.K.premise_argument));
    "kind",String "finite-magnitude";"format",String "f32";
    "magnitude_below_power",Integer (native_z premise.K.premise_magnitude_power)]) s.declared_premises @
    List.map (fun premise -> Object ["argument",Integer (Int64.of_int (native_nat premise.K.premise_argument));
    "kind",String "finite-magnitude";"format",String "f16";
    "magnitude_below_power",Integer (native_z premise.K.premise_magnitude_power)]) s.half_premises);
  "domain",String "results are guaranteed only for callers whose premised arguments hold finite binary32 words with |x| < 2^magnitude_below_power in every element, and, where declared, no subnormal word (no-subnormal) or no nonzero word below 2^-103 (split-normal); NaN and infinity are outside the domain";
  "no_subnormal",Array (List.map (fun p -> Integer (Int64.of_int (native_nat p))) s.normal_premises);
  "split_normal",Array (List.map (fun p -> Integer (Int64.of_int (native_nat p))) s.split_normal_premises);
  "validation",String "validate-caller refuses a caller outside the premises (host side, before launch) when its premised views hold at most 524288 words, and reports value_premises: checked (about the caller's host bytes); a larger (device-resident) caller is not scanned (value_premises: unchecked-precondition): its results are guaranteed only if the premises hold, which no extracted check has checked; mixed-pipeline-check never scans premises; execute and source-execute run the source and do not depend on premises";
  "tf32_guard",String "the TF32 operand guard (finite, |x| < 2^56 on every weight and staged input word) is discharged when the input and weight arguments carry premises with magnitude_below_power <= 56 and a no-subnormal premise (a split-normal premise for the three-component convolution) (Kcert.Analyses.tf32conv.Tf32ConvDischarge.tg_premises_dischargeb)";
  "premised_refinement_theorem",String (s.profile.tf32_theorem "Kcert.Numerics.output.Tf32ConvPremisedRefinement.source_api_tf32_conv_premised_refinement");
  (* tf32-input-precondition: the guard-free single-pass GEMM (with or without its epilogue) and phase convolution *)
  "input_range",String "the single-pass TF32 GEMM and its epilogue print the guard-free kernel (no block vote, no exact fallback) when the A and B arguments carry premises with magnitude_below_power <= 54 and a no-subnormal premise, for chains of up to 65536 K positions (Kcert.Emit.Tf32MmaPlan.tm_premises_dischargeb); the phase-decomposed convolution and its epilogue when the input and weight arguments carry premises with magnitude_below_power <= 56 and a no-subnormal premise (Kcert.Analyses.tf32phase.Tf32PhaseDischarge.tq_premises_dischargeb). Outside the premises no result is guaranteed";
  "premised_gemm_refinement_theorem",String "Kcert.Numerics.output.Tf32MmaGemmPremisedRefinement.source_api_tf32_mma_gemm_premised_refinement_views";
  "premised_gemm_epilogue_refinement_theorem",String "Kcert.Numerics.output.Tf32MmaGemmEpiloguePremisedRefinement.source_api_tf32_mma_gemm_epilogue_premised_refinement";
  "premised_phase_refinement_theorem",String "Kcert.Numerics.output.Tf32PhaseConvPremisedRefinement.source_api_tf32_phase_conv_premised_refinement";
  "premised_phase_epilogue_refinement_theorem",String "Kcert.Numerics.output.Tf32PhaseEpiloguePremisedRefinement.source_api_tf32_phase_epilogue_premised_refinement_views"]]
let conv_tensor_maps_fields first = function [] -> [] | maps ->
  let int n=Integer (Int64.of_int n) in
  let ints l=Array (List.map (fun v -> int (native_nat v)) l) in
  let swizzle m=match m.K.wcm_swizzle with K.WgSwizzleNone -> "none" | K.WgSwizzle32 -> "32B"
    | K.WgSwizzle64 -> "64B" | K.WgSwizzle128 -> "128B" in
  ["tensor_maps",Object ["schema",String "kcert.tensor-maps/v1";
    "encoding",String "cuTensorMapEncodeTiled: general tiled maps of the direct wgmma convolution, FP32, constant extents (innermost first) and strides_bytes (of the dimensions after the first), element strides 1, no interleave, the described swizzle, L2 promotion 128B, out-of-bounds elements +0 (fill none)";
    "maps",Array (List.mapi (fun j m -> let rank=List.length m.K.wcm_dims in Object ([
      "operand",String (native_string m.K.wcm_operand);"argument",int (first+j);
      "view",int (native_nat m.K.wcm_view);"element",String "f32";"rank",int rank;"layout",String "general";
      "extents",Array (List.map (fun v -> Object ["constant",int (native_nat v)]) m.K.wcm_dims);
      "strides_bytes",Array (List.map (fun v -> int (4*native_nat v)) m.K.wcm_strides);
      "box",ints m.K.wcm_box;"element_strides",Array (List.map (fun _ -> int 1) m.K.wcm_dims);
      "interleave",String "none";"swizzle",String (swizzle m);
      "l2_promotion",String "128B";"oob_fill",String "zero";
      "shared_offset_bytes",int (4*native_nat m.K.wcm_stage_word)] @
      (* an im2col map (cuTensorMapEncodeIm2col): box = [channels per pixel; pixels per column], corners (W, H) *)
      (if m.K.wcm_im2col then ["mode",String "im2col";
        "lower_corner",Array (List.map (fun v -> Integer (native_z v)) m.K.wcm_lower);
        "upper_corner",Array (List.map (fun v -> Integer (native_z v)) m.K.wcm_upper)] else []))) maps)]]
let conv_tensor_maps_json s h =
  conv_tensor_maps_fields (List.length s.signature.K.function_parameters) (conv_tensor_maps s h)
let wg_tensor_maps_json ?(element="f32") first maps =
  let extent = function K.WgTmaArgument p -> Object ["argument",Integer (Int64.of_int (native_nat p))]
    | K.WgTmaConstant n -> Object ["constant",Integer (Int64.of_int (native_nat n))] in
  let int n=Integer (Int64.of_int n) in
  (* #798: a map with a plane stride is rank 3 (two planes at that stride, the box spanning both); its
     swizzle is the record's. Rank-2 unswizzled maps print exactly as before. *)
  let planes m=native_nat m.K.wgm_plane_stride in
  (* L1 #3: a map with batches is rank 4, [inner, outer, batches, 2], the batches at batch_stride_bytes (box extent 1).
     Maps without batches print exactly as before. *)
  let batches m=native_nat m.K.wgm_batches in
  let swizzle m=match m.K.wgm_swizzle with K.WgSwizzleNone -> "none" | K.WgSwizzle32 -> "32B"
    | K.WgSwizzle64 -> "64B" | K.WgSwizzle128 -> "128B" in
  let general m=native_nat m.K.wgm_box_depth<>0 in
  (* The register-A operand map "X" (#1384) is FP32 beside RNE maps; no other map is named "X" on an RNE path. *)
  let map_element m=let operand=native_string m.K.wgm_operand in
    if operand="O" || (operand="X" && element="tf32-rne") then "f32" else element in
  let plain=List.for_all (fun m -> planes m=0 && swizzle m="none" && not (general m)) maps in
  (* the in-kernel pre-split form: a map without planes and with batches is rank 3, [inner, outer, batches] *)
  let raw_batched m=planes m=0 && batches m<>0 && not (general m) in
  ["tensor_maps",Object ["schema",String "kcert.tensor-maps/v1";
    "encoding",String (if element="tf32-rne" then
      "cuTensorMapEncodeTiled: non-FTZ TFLOAT32 operands with SW128, unswizzled FP32 output when present, packed rank 3, element strides 1, no interleave, L2 promotion 128B, OOB +0"
      else if List.exists general maps then
      "cuTensorMapEncodeTiled: FP32, element strides 1, no interleave; rank-3 packed tiles for cluster multicast or bulk stores"
      else if List.exists raw_batched maps then "cuTensorMapEncodeTiled: rank 2, or rank 3 without planes ([inner, outer, batches], layout batched, box extent 1 in the batches), FP32, element strides 1, no interleave, the described swizzle, L2 promotion 128B, out-of-bounds elements +0 (fill none); extents in elements (an argument names a caller integer), strides in bytes; L2 promotion 256B for the 128-byte-swizzled [32, 160] B map"
      else if plain then "cuTensorMapEncodeTiled: rank 2, FP32, element strides 1, no interleave, no swizzle, L2 promotion 128B, out-of-bounds elements +0 (fill none); extents in elements (an argument names a caller integer), outer stride in bytes; L2 promotion 256B for the 128-byte-swizzled [32, 160] B map"
      else if List.for_all (fun m -> batches m=0) maps then "cuTensorMapEncodeTiled: rank 2, or rank 3 with a plane dimension of extent 2 (plane_stride_bytes), FP32, element strides 1, no interleave, the described swizzle, L2 promotion 128B, out-of-bounds elements +0 (fill none); extents in elements (an argument names a caller integer), strides in bytes; L2 promotion 256B for the 128-byte-swizzled [32, 160] B map"
      else "cuTensorMapEncodeTiled: rank 2, rank 3 with a plane dimension of extent 2 (plane_stride_bytes), or rank 4 with a batch dimension (batch_stride_bytes, box extent 1) before the planes, FP32, element strides 1, no interleave, the described swizzle, L2 promotion 128B, out-of-bounds elements +0 (fill none); extents in elements (an argument names a caller integer), strides in bytes; L2 promotion 256B for the 128-byte-swizzled [32, 160] B map");
    "maps",Array (List.mapi (fun j m -> let rank3=planes m<>0 in let rank4=rank3 && batches m<>0 in
      let rawb=raw_batched m in
      if general m then Object [
        "operand",String (native_string m.K.wgm_operand);"argument",int (first+j);
        "view",int (native_nat m.K.wgm_view);"element",String (map_element m);"rank",int 3;"layout",String "general";
        "extents",Array [extent m.K.wgm_inner;extent m.K.wgm_outer;Object ["constant",int (batches m)]];
        "strides_bytes",Array [int (4*native_nat m.K.wgm_stride);int (4*native_nat m.K.wgm_batch_stride)];
        "box",Array [int (native_nat m.K.wgm_box_inner);int (native_nat m.K.wgm_box_outer);int (native_nat m.K.wgm_box_depth)];
        "element_strides",Array [int 1;int 1;int 1];"interleave",String "none";"swizzle",String (swizzle m);
        "l2_promotion",String "128B";"oob_fill",String "zero";"shared_offset_bytes",int (4*native_nat m.K.wgm_stage_word)]
      else Object ([
      "operand",String (native_string m.K.wgm_operand);"argument",int (first+j);
      "view",int (native_nat m.K.wgm_view);"element",String element;"rank",int (if rank4 then 4 else if rank3 || rawb then 3 else 2)] @
      (if rawb then ["layout",String "batched"] else []) @ [
      "extents",Array ([extent m.K.wgm_inner;extent m.K.wgm_outer] @
        (if rank4 || rawb then [Object ["constant",int (batches m)]] else []) @ (if rank3 then [Object ["constant",int 2]] else []));
      "outer_stride_bytes",int (4*native_nat m.K.wgm_stride)] @
      (if rank4 || rawb then ["batch_stride_bytes",int (4*native_nat m.K.wgm_batch_stride)] else []) @
      (if rank3 then ["plane_stride_bytes",int (4*planes m)] else []) @ [
      "box",Array ([int (native_nat m.K.wgm_box_inner);int (native_nat m.K.wgm_box_outer)] @ (if rank4 || rawb then [int 1] else []) @
        (if rank3 then [int 2] else []));
      "element_strides",Array ([int 1;int 1] @ (if rank4 || rawb then [int 1] else []) @ (if rank3 then [int 1] else []));
      "interleave",String "none";"swizzle",String (swizzle m);
      "l2_promotion",String (if planes m=0 && batches m=0 && swizzle m="128B" && native_string m.K.wgm_operand="B" &&
        native_nat m.K.wgm_box_inner=32 && native_nat m.K.wgm_box_outer=160 then "256B" else "128B");"oob_fill",String "zero";
      "shared_offset_bytes",int (4*native_nat m.K.wgm_stage_word)])) maps)]]
(* #1517: the streaming 1x1's X map is the register-A X map [32, P/32, K] plus the caller's images (box extent 1)
   at [stride] words: rank 4, general. The other maps print unchanged. *)
let tensor_maps_json s h = match tensor_maps s h with
  | [] -> conv_tensor_maps_json s h
  | maps -> wg_tensor_maps_json (List.length s.signature.K.function_parameters) maps
let gemm_schedule_json h =
  let describe_schedule name =
    let family = if h.mma_epilogue then "source_api_tf32_mma_gemm_epilogue" else "source_api_tf32_mma_gemm" in
    ["tf32_gemm_schedule",Object ["name",String name;
      "guarded_refinement",String (family ^ "_refinement_views_at_schedule");
      "premised_refinement",String (family ^ "_premised_refinement_views_at_schedule")]] in
  match h.gemm_schedule with
  | Some K.TmTail128 -> describe_schedule "tail-128x128"
  | Some K.TmSteadyPeel -> describe_schedule "steady-peel"
  | Some K.TmTileSetup -> describe_schedule "tile-setup"
  | Some K.TmWide256 -> describe_schedule "wide-128x256"
  | Some K.TmStagedCs -> describe_schedule "staged-cs"
  | Some K.TmSmall64 -> describe_schedule "small-64x64w2"
  | _ -> []
let bfloat_dot_device_premises s h =
  if h.fp8_block then ["device_premises",Array [String "h100_wgmma_e4m3_numerical_conformance"]] else
  match h.bfloat_dot,s.profile.profile_id with
  | Some K.BFloatMma,"a100@v0" -> ["device_premises",Array [String "a100_mma_bf16_numerical_conformance"]]
  | Some K.BFloatMma,"h100@v0" -> ["device_premises",Array [String "h100_wgmma_bf16_numerical_conformance"]]
  | _ -> []
let description_json s h = match describe s h with None -> failwith "foreign handle" | Some d ->
  Object (["identity",String d.identity;"generation",Integer (Int64.of_int d.generation);"source_identity",String d.source_identity;
    "entry_point",String d.entry_point;"argument_abi",Array (List.map (fun x -> String x) d.argument_abi);
    "grid_dim",Array (List.map (fun x -> Integer (Int64.of_int x)) d.launch_grid);"block_dim",Array (List.map (fun x -> Integer (Int64.of_int x)) d.launch_block);
    "dynamic_smem_bytes",Integer d.dynamic_smem;"registry",Array (List.map (fun (name,version) ->
      Object (["name",String name;"version",Integer (Int64.of_int version)] @
              (if name=winograd_pass then ["result_kind",String "pipeline"] else []))) d.registry);
    "participants",Object ["kind",String (match (launch_participants s h) with K.ExplicitParticipants _ -> "explicit" | K.CompleteLaunchParticipants -> "complete");
      "count",String (decimal_z (K.participant_count (launch_shape s h) (launch_participants s h)))];
    "target",target_json s.target.K.selected_identity;"target_profile",String s.profile.profile_id;"build_identity",String build;
    "native_observation",native_observation_policy s;"admission",admission_json ();
    "numerical_contract",numerical_contract_json s;"numerical_evidence",numerical_evidence_json s h;
    "argument_metadata",argument_metadata_json s h] @ value_premises_json s @ tensor_maps_json s h @ gemm_schedule_json h @ bfloat_dot_device_premises s h @
    (if d.cooperative then ["cooperative",Bool true] else []))
type retained_command_session = {
  wire_key:string * string * string * string * string * string;
  wire_session:session; wire_initial:handle;
  mutable wire_current:handle; mutable wire_schedule:proposal list
}
let rec contains_file = function
  | Object fields -> List.exists (fun (key,value) ->
      (key="kind" && value=String "file") || contains_file value) fields
  | Array values -> List.exists contains_file values | _ -> false
(* The admitted profiles and the launch and resource limits of their extracted
   targets, so that runtime descriptions can be compared with them. *)
let profiles_json () =
  let dims d=Array (List.map (fun v -> Integer (native_z v)) [d.K.dim_x;d.K.dim_y;d.K.dim_z]) in
  let target_limits (t:K.baseline_target) =
    let l=t.K.selected_contract.K.baseline_launch and r=t.K.selected_device_resources in
    Object ["selection",target_json t.K.selected_identity;
      "launch_limits",Object ["grid_dim",dims l.K.maximum_grid;"block_dim",dims l.K.maximum_block;
        "block_threads",Integer (native_z l.K.maximum_block_threads)];
      "resource_limits",Object ["static_workgroup_bytes",Integer (native_z r.K.resource_static_workgroup_limit);
        "registers_per_thread",Integer (native_z r.K.resource_register_thread_limit);
        "registers_per_block",Integer (native_z r.K.resource_register_block_limit);
        "local_bytes_per_thread",Integer (native_z r.K.resource_local_thread_limit);
        "stack_bytes_per_thread",Integer (native_z r.K.resource_stack_thread_policy)]] in
  let profile_entry p = Object ["profile",String p.profile_id;
    "targets",Array [target_limits (p.integer_target K.EmptyString);target_limits (p.floating_target K.EmptyString)];
    "f16_mma_envelope",String p.f16_mma_envelope;"tf32_mma_envelope",String p.tf32_mma_envelope;
    "tf32_device_premise",String p.tf32_device_premise;"tf32_progress_premise",String p.tf32_progress_premise;
    "mma_budget_definition",String p.mma_budget_definition] in
  let is_neuron p = p.profile_id = "trn1@v0" || p.profile_id = "trn2@v0" in
  let is_tpu p = p.profile_id = "tpu_v5e@v0" || p.profile_id = "tpu_v6e@v0" in
  let cuda_profiles = List.filter (fun p -> not (is_neuron p) && not (is_tpu p)) target_profiles in
  let neuron_profiles = List.filter is_neuron target_profiles in
  let tpu_profiles = List.filter is_tpu target_profiles in
  Object ["ok",Bool true;"schema",String "kcert.compiler-target-profiles/v1";"default",String default_profile.profile_id;
    "build_identity",String build;
    "profiles",Array (List.map profile_entry cuda_profiles);
    "neuron_profiles",Array (List.map profile_entry neuron_profiles);
    "tpu_profiles",Array (List.map profile_entry tpu_profiles)]
(* Direct dispatch for Wave 1D proved emitters, gated by the selected profile's Coq baseline_target. *)
let emit_proved_json profile_opt r =
  let prof = select_profile profile_opt in
  let target = prof.integer_target K.EmptyString in
  let caps = target.K.selected_contract.K.baseline_capabilities in
  let arch_coq = caps.K.capability_architecture in
  let arch = native_string arch_coq in
  let emitter = field_s "emitter" r in
  let params = match optional "params" r with Some p -> p | None -> Object [] in
  let p_str key default = match optional key params with Some v -> string v | None -> default in
  let p_int key default = match optional key params with Some v -> int v | None -> default in
  let p_int64 key default = match optional key params with Some v -> integer v | None -> default in
  let p_bool key default = match optional key params with Some v -> bool v | None -> default in
  let p_strs key = match optional key params with Some v -> List.map string (array v) | None -> [] in
  let ok_resp ?(cluster=None) ~entry ~theorem ~grid ~block ~abi text =
    Object [
      "ok", Bool true;
      "emitter", String emitter;
      "target_profile", String prof.profile_id;
      "architecture", String arch;
      "entry_point", String entry;
      "grid_dim", Array (List.map (fun x -> Integer (Int64.of_int x)) grid);
      "block_dim", Array (List.map (fun x -> Integer (Int64.of_int x)) block);
      "cluster_dim", (match cluster with None -> Null | Some c -> Array (List.map (fun x -> Integer (Int64.of_int x)) c));
      "argument_abi", Array (List.map (fun x -> String x) abi);
      "emission", String (native_string text);
      "emission_assurance", assurance_json "proved" ~theorem;
    ] in
  let refuse reason = Object ["ok", Bool false; "reason", String reason; "emitter", String emitter; "target_profile", String prof.profile_id] in
  match emitter with
  | "a100_scalar_approx" ->
      let entry = p_str "entry" "a100_approx_kernel" in
      let op_s = p_str "op" "rsqrt" in
      let n = p_int "n" 128 in
      let blk = p_int "block" 64 in
      (match K.parse_a100_approx_op (coq_string op_s) with
       | None -> refuse "invalid-emitter-parameters"
       | Some op ->
           match K.a100_scalar_approx_emit target (coq_string entry) op (nat n) (nat blk) with
           | None -> refuse "target-capability-refused"
           | Some text ->
               let grid_x = (n + blk - 1) / blk in
               let abi = if op = K.A100ApproxDiv then ["pointer";"pointer";"pointer"] else ["pointer";"pointer"] in
               ok_resp ~entry ~theorem:"Kcert.Core.A100ScalarApproxEmission.a100_scalar_approx_target_emit_proved_sound"
                 ~grid:[grid_x;1;1] ~block:[blk;1;1] ~abi text)
  | "cache_hint_load" ->
      let entry = p_str "entry" "cache_hint_load_kernel" in
      let hints = p_strs "hints" in
      let n = p_int "n" 128 in
      let blk = p_int "block" 64 in
      (match K.parse_cache_hint_strings (List.map coq_string hints) with
       | None -> refuse "invalid-emitter-parameters"
       | Some cfg ->
           match K.print_cache_hint_kernel arch_coq (coq_string entry) cfg (nat n) (nat blk) with
           | None -> refuse "target-capability-refused"
           | Some text ->
               let grid_x = (n + blk - 1) / blk in
               ok_resp ~entry ~theorem:"Kcert.Core.CacheHintEmission.cache_hint_load_emit_proved_sound"
                 ~grid:[grid_x;1;1] ~block:[blk;1;1] ~abi:["pointer";"pointer"] text)
  | "cache_hint_cp_async" ->
      let entry = p_str "entry" "cache_hint_cp_async_kernel" in
      let hints = p_strs "hints" in
      let n_words = p_int "n_words" 64 in
      (match K.parse_cache_hint_strings (List.map coq_string hints) with
       | None -> refuse "invalid-emitter-parameters"
       | Some cfg ->
           match K.print_cache_hint_cp_async_kernel arch_coq (coq_string entry) cfg (nat n_words) with
           | None -> refuse "target-capability-refused"
           | Some text ->
               ok_resp ~entry ~theorem:"Kcert.Core.CacheHintEmission.cache_hint_cp_async_emit_proved_sound"
                 ~grid:[1;1;1] ~block:[n_words;1;1] ~abi:["pointer";"pointer"] text)
  | "packed_fp16_alu" ->
      let entry = p_str "entry" "packed_fp16_alu_kernel" in
      let fmt_s = p_str "fmt" "f16x2" in
      let op_s = p_str "op" "add" in
      let n_pairs = p_int "n_pairs" 64 in
      let blk = p_int "block" 64 in
      (match K.parse_packed_fp16_fmt (coq_string fmt_s), K.parse_packed_fp16_op (coq_string op_s) with
       | Some fmt, Some op ->
           (match K.packed_fp16_alu_emit target (coq_string entry) fmt op (nat n_pairs) (nat blk) with
            | None -> refuse "target-capability-refused"
            | Some text ->
                let grid_x = (n_pairs + blk - 1) / blk in
                let abi = match op with
                  | K.PackedTanhApprox -> ["pointer";"pointer"]
                  | K.PackedFma -> ["pointer";"pointer";"pointer";"pointer"]
                  | _ -> ["pointer";"pointer";"pointer"] in
                ok_resp ~entry ~theorem:"Kcert.Core.PackedFp16AluEmission.packed_fp16_alu_emit_proved_sound"
                  ~grid:[grid_x;1;1] ~block:[blk;1;1] ~abi text)
       | _ -> refuse "invalid-emitter-parameters")
  | "cp_async_ring" ->
      let entry = p_str "entry" "cp_async_ring_kernel" in
      let cop_s = p_str "cop" "ca" in
      let stages = p_int "stages" 2 in
      let n_tiles = p_int "n_tiles" 4 in
      let chunks = p_int "chunks_per_tile" 8 in
      let g_len = p_int "g_len_bytes" (n_tiles * chunks * 16) in
      (match K.parse_cp_async_cop (coq_string cop_s) with
       | None -> refuse "invalid-emitter-parameters"
       | Some cop ->
           match K.cp_async_ring_emit target (coq_string entry) cop (nat stages) (nat n_tiles) (nat chunks) (nat g_len) with
           | None -> refuse "target-capability-refused"
           | Some text ->
               ok_resp ~entry ~theorem:"Kcert.Core.CpAsyncVoteEmission.cp_async_ring_emit_proved_sound"
                 ~grid:[1;1;1] ~block:[chunks * 4;1;1] ~abi:["pointer";"pointer"] text)
  | "warp_compact" ->
      let entry = p_str "entry" "warp_compact_kernel" in
      let n_warps = p_int "n_warps" 4 in
      (match K.warp_compact_emit target (coq_string entry) (nat n_warps) with
       | None -> refuse "target-capability-refused"
       | Some text ->
           ok_resp ~entry ~theorem:"Kcert.Core.CpAsyncVoteEmission.warp_compact_emit_proved_sound"
             ~grid:[n_warps;1;1] ~block:[32;1;1] ~abi:["pointer";"pointer";"pointer";"pointer"] text)
  | "int8_mma" ->
      let entry = p_str "entry" "int8_mma_kernel" in
      let sa_s = p_str "sa" "s8" and sb_s = p_str "sb" "s8" in
      let m = p_int64 "m" 16L and n = p_int64 "n" 8L and k = p_int64 "k" 32L and acc0 = p_int64 "acc0_bound" 1000L in
      (match K.parse_int8_sign (coq_string sa_s), K.parse_int8_sign (coq_string sb_s) with
       | Some sa, Some sb ->
           (match K.int8_mma_emit target (coq_string entry) sa sb (z m) (z n) (z k) (z acc0) with
            | None -> refuse "target-capability-refused"
            | Some text ->
                let gx = Int64.to_int (Int64.mul (Int64.div m 16L) (Int64.div n 8L)) in
                ok_resp ~entry ~theorem:"Kcert.Core.SpecializedTcEmission.int8_mma_emit_proved_sound"
                  ~grid:[gx;1;1] ~block:[32;1;1] ~abi:["pointer";"pointer";"pointer";"pointer"] text)
       | _ -> refuse "invalid-emitter-parameters")
  | "int8_wgmma" ->
      let entry = p_str "entry" "int8_wgmma_kernel" in
      let sa_s = p_str "sa" "s8" and sb_s = p_str "sb" "s8" in
      let m = p_int64 "m" 64L and n = p_int64 "n" 16L and k = p_int64 "k" 32L and acc0 = p_int64 "acc0_bound" 1000L in
      (match K.parse_int8_sign (coq_string sa_s), K.parse_int8_sign (coq_string sb_s) with
       | Some sa, Some sb ->
           (match K.int8_wgmma_emit target (coq_string entry) sa sb (z m) (z n) (z k) (z acc0) with
            | None -> refuse "target-capability-refused"
            | Some text ->
                let gx = Int64.to_int (Int64.mul (Int64.div m 64L) (Int64.div n 16L)) in
                ok_resp ~entry ~theorem:"Kcert.Core.SpecializedTcEmission.int8_wgmma_emit_proved_sound"
                  ~grid:[gx;1;1] ~block:[128;1;1] ~abi:["pointer";"pointer";"pointer";"pointer"] text)
       | _ -> refuse "invalid-emitter-parameters")
  | "int4_mma" ->
      let entry = p_str "entry" "int4_mma_kernel" in
      let sa_s = p_str "sa" "s4" and sb_s = p_str "sb" "s4" in
      let k_tiles = p_int "k_tiles" 1 and acc0 = p_int64 "acc0_bound" 1000L in
      (match K.parse_int4_sign (coq_string sa_s), K.parse_int4_sign (coq_string sb_s) with
       | Some sa, Some sb ->
           (match K.int4_mma_emit target (coq_string entry) sa sb (nat k_tiles) (z acc0) with
            | None -> refuse "target-capability-refused"
            | Some text ->
                ok_resp ~entry ~theorem:"Kcert.Core.SpecializedTcEmission.int4_mma_emit_proved_sound"
                  ~grid:[1;1;1] ~block:[32;1;1] ~abi:["pointer";"pointer";"pointer";"pointer"] text)
       | _ -> refuse "invalid-emitter-parameters")
  | "sparse_mma" ->
      let entry = p_str "entry" "sparse_mma_kernel" in
      let ordered = p_bool "ordered_meta" false in
      (match K.sparse_mma_emit target (coq_string entry) ordered with
       | None -> refuse "target-capability-refused"
       | Some text ->
           ok_resp ~entry ~theorem:"Kcert.Core.SpecializedTcEmission.sparse_mma_emit_proved_sound"
             ~grid:[1;1;1] ~block:[32;1;1] ~abi:["pointer";"pointer";"pointer";"pointer";"pointer"] text)
  | "fp64_dmma" ->
      let entry = p_str "entry" "fp64_dmma_kernel" in
      let k_tiles = p_int "k_tiles" 1 in
      (match K.fp64_dmma_emit target (coq_string entry) (nat k_tiles) with
       | None -> refuse "target-capability-refused"
       | Some text ->
           ok_resp ~entry ~theorem:"Kcert.Core.SpecializedTcEmission.fp64_dmma_emit_proved_sound"
             ~grid:[1;1;1] ~block:[32;1;1] ~abi:["pointer";"pointer";"pointer";"pointer"] text)
  | "atomic_reduce" ->
      let entry = p_str "entry" "atomic_reduce_kernel" in
      let op_s = p_str "op" "add.f32" in
      let n_elems = p_int "n_elems" 128 and out_len = p_int "out_len" 16 and blk = p_int "block" 64 in
      (match K.parse_atomic_op (coq_string op_s) with
       | None -> refuse "invalid-emitter-parameters"
       | Some op ->
           match K.atomic_reduce_emit target (coq_string entry) op (nat n_elems) (nat out_len) (nat blk) with
           | None -> refuse "target-capability-refused"
           | Some text ->
               let gx = (n_elems + blk - 1) / blk in
               ok_resp ~entry ~theorem:"Kcert.Core.AtomicsClusterSyncEmission.atomic_reduce_emit_proved_sound"
                 ~grid:[gx;1;1] ~block:[blk;1;1] ~abi:["pointer";"pointer";"pointer"] text)
  | "tma_reduce" ->
      let entry = p_str "entry" "tma_reduce_kernel" in
      let op_s = p_str "op" "add.f32" in
      let box_d0 = p_int "box_d0" 32 in
      (match K.parse_atomic_op (coq_string op_s) with
       | None -> refuse "invalid-emitter-parameters"
       | Some op ->
           match K.tma_reduce_emit target (coq_string entry) op (nat box_d0) with
           | None -> refuse "target-capability-refused"
           | Some text ->
               ok_resp ~entry ~theorem:"Kcert.Core.AtomicsClusterSyncEmission.tma_reduce_emit_proved_sound"
                 ~grid:[1;1;1] ~block:[box_d0;1;1] ~abi:["pointer";"pointer"] text)
  | "cluster_dsmem" ->
      let entry = p_str "entry" "cluster_dsmem_kernel" in
      let mode_s = p_str "mode" "ring" in
      let n_ctas = p_int "n_ctas" 4 in
      (match K.parse_cluster_dsmem_mode (coq_string mode_s) with
       | None -> refuse "invalid-emitter-parameters"
       | Some mode ->
           match K.cluster_dsmem_emit target (coq_string entry) mode (nat n_ctas) with
           | None -> refuse "target-capability-refused"
           | Some text ->
               let thm = match mode with
                 | K.ClusterModeRing -> "Kcert.Core.AtomicsClusterSyncEmission.cluster_dsmem_ring_emit_proved_sound"
                 | K.ClusterModeTreeReduce -> "Kcert.Core.AtomicsClusterSyncEmission.cluster_dsmem_tree_emit_proved_sound" in
               ok_resp ~cluster:(Some [n_ctas;1;1]) ~entry ~theorem:thm ~grid:[n_ctas;1;1] ~block:[32;1;1] ~abi:["pointer";"pointer"] text)
  | "scoped_sync" ->
      let entry = p_str "entry" "scoped_sync_kernel" in
      let sc_s = p_str "scope" "gpu" in
      let style_s = p_str "style" "direct" in
      let n_words = p_int "n_words" 8 in
      (match K.parse_sync_scope (coq_string sc_s), K.parse_sync_style (coq_string style_s) with
       | Some sc, Some style ->
           (match K.scoped_sync_emit target (coq_string entry) sc style (nat n_words) with
            | None -> refuse "target-capability-refused"
            | Some text ->
                let grid, block =
                  if sc_s = "cta" || sc_s = ".cta" then [1;1;1], [64;1;1]
                  else [2;1;1], [32;1;1] in
                let cluster =
                  if sc_s = "cluster" || sc_s = ".cluster" then Some [2;1;1] else None in
                let thm =
                  if prof.profile_id = "h100@v0" && (sc_s = "sys" || sc_s = ".sys") then
                    "Kcert.Core.AtomicsClusterSyncEmission.scoped_sync_sys_gh200_ats_proved_sound"
                  else
                    "Kcert.Core.AtomicsClusterSyncEmission.scoped_sync_emit_proved_sound" in
                ok_resp ~cluster ~entry ~theorem:thm ~grid ~block ~abi:["pointer";"pointer";"pointer";"pointer"] text)
       | _ -> refuse "invalid-emitter-parameters")
  | _ -> refuse "unknown-emitter"

let emit_hopper_wgmma_json profile r =
  let selected=select_profile profile in
  let device=match optional "device" r with Some d -> string d | None -> "cuda:0" in
  let variant_s=field_s "variant" r in
  let m=int (get "m" r) and n=int (get "n" r) and k=int (get "k" r) in
  let symbol=match optional "symbol" r with Some s -> string s | None -> "hopper_gemm" in
  if m<=0 || n<=0 || k<=0 then Object ["ok",Bool false;"reason",String "hopper-wgmma-rejected"] else
  match K.parse_hopper_wgmma_variant [coq_string variant_s] with
  | None -> Object ["ok",Bool false;"reason",String "hopper-wgmma-rejected"]
  | Some v ->
      let target=selected.floating_target (coq_string device) in
      let cfg={K.hgc_variant=v;hgc_m=nat m;hgc_n=nat n;hgc_k=nat k;hgc_symbol=coq_string symbol} in
      match K.hopper_wgmma_emit_config target cfg with
      | K.HopperWgmmaLegacy,_ | _,None -> Object ["ok",Bool false;"reason",String "hopper-wgmma-rejected"]
      | label,Some mlir ->
          let theorem=match label with
            | K.HopperPingPongStMatrixProved -> "Kcert.Core.HopperWgmmaPassesEmission.hopper_pingpong_stmatrix_emit_proved"
            | K.HopperFp16WgmmaProved -> "Kcert.Core.HopperWgmmaPassesEmission.hopper_fp16_wgmma_emit_proved"
            | K.HopperMulticastWgmmaProved -> "Kcert.Core.HopperWgmmaPassesEmission.hopper_multicast_wgmma_emit_proved"
            | K.HopperWgmmaLegacy -> "" in
          let ((gx,gy),gz)=K.hopper_gemm_config_grid_dims cfg in
          let ((cx,cy),cz)=K.hopper_wgmma_variant_cluster_dims v in
          let threads=native_nat (K.hopper_wgmma_variant_threads v) in
          let smem_bytes=native_z (K.hopper_wgmma_variant_smem_bytes v) in
          let out_elem=if K.hopper_wgmma_variant_output_is_f16 v then "f16" else "f32" in
          let tmaps=K.hopper_wgmma_config_tma_descriptors target cfg in
          let abi=["pointer";"pointer";"pointer"] @ List.map (fun _ -> "tensormap") tmaps in
          let int_j x=Integer (Int64.of_int x) in
          let tmaps_json=List.mapi (fun j d -> Object [
            "operand",String (native_string d.K.htd_operand);
            "argument",int_j (3+j);
            "view",int_j (native_nat d.K.htd_view);
            "element",String (native_string d.K.htd_element);
            "rank",int_j 2;
            "extents",Array [int_j (native_nat d.K.htd_inner);int_j (native_nat d.K.htd_outer)];
            "stride_bytes",int_j (2 * native_nat d.K.htd_stride_elems);
            "box",Array [int_j (native_nat d.K.htd_box_inner);int_j (native_nat d.K.htd_box_outer)];
            "swizzle",String (native_string d.K.htd_swizzle)]) tmaps in
          Object [
            "ok",Bool true;
            "schema",String "kcert.hopper-wgmma-emission/v1";
            "target_profile",String selected.profile_id;
            "variant",String (native_string (K.hopper_wgmma_variant_name v));
            "entry_point",String symbol;
            "shape",Object ["m",int_j m;"n",int_j n;"k",int_j k];
            "grid_dim",Array [int_j (native_nat gx);int_j (native_nat gy);int_j (native_nat gz)];
            "block_dim",Array [int_j threads;int_j 1;int_j 1];
            "cluster_dim",Array [int_j (native_nat cx);int_j (native_nat cy);int_j (native_nat cz)];
            "dynamic_smem_bytes",Integer smem_bytes;
            "output_element",String out_elem;
            "argument_abi",Array (List.map (fun a -> String a) abi);
            "tensor_maps",Array tmaps_json;
            "assurance_label",String "async-sync-proved";
            "theorem",String theorem;
            "mlir",String (native_string mlir)]
let extended_source_json ~emit profile r =
  let prof = select_profile profile in
  let target = prof.floating_target (coq_string "cuda:0") in
  let arch_default = native_string target.K.selected_contract.K.baseline_capabilities.K.capability_architecture in
  let family = field_s "family" r in
  let entry = match optional "entry" r with Some (String s) -> s | _ -> "ext_kernel" in
  let params = match optional "params" r with Some p -> p | None -> Object [] in
  let p_str k d = match optional k params with Some (String s) -> s | _ -> d in
  let p_int k d = match optional k params with Some (Integer v) -> Int64.to_int v | _ -> d in
  let p_int64 k d = match optional k params with Some (Integer v) -> v | _ -> d in
  let p_bool k d = match optional k params with Some (Bool b) -> b | _ -> d in
  let arch = p_str "arch" arch_default in
  let refuse reason = Object ["ok",Bool false;"reason",String reason] in
  let build_cfg () =
    match family with
    | "f64" ->
        let kind_s = p_str "kind" "elementwise" in
        let op_s = p_str "op" "addf" in
        let n = p_int "n" 0 in
        let blk = p_int "block" 64 in
        (match K.parse_ext_f64_kernel_kind (coq_string kind_s), K.parse_ext_f64_op (coq_string op_s) with
         | Some kind, Some op ->
             let memrefs =
               match optional "memrefs" params with
               | Some (Array items) ->
                   List.map (fun item ->
                     { K.efm_extent = field_z "extent" item;
                       efm_base_byte = field_z "base_byte" item }) items
               | _ ->
                   let n64 = Int64.of_int n in
                   let out_ext = match kind with K.ExtF64Elementwise -> n64 | K.ExtF64Dot -> 1L in
                   let stride = Int64.mul 8L (if n64 > 0L then n64 else 1L) in
                   [ { K.efm_extent = z n64; efm_base_byte = z 0L };
                     { K.efm_extent = z n64; efm_base_byte = z stride };
                     { K.efm_extent = z out_ext; efm_base_byte = z (Int64.mul 2L stride) } ]
             in
             let cfg = K.ExtCfgF64 {
               K.efk_arch = coq_string arch;
               efk_kind = kind;
               efk_op = op;
               efk_n = nat n;
               efk_block = nat blk;
               efk_memrefs = memrefs;
             } in
             let gx = match kind with
               | K.ExtF64Elementwise -> if blk > 0 then (n + blk - 1) / blk else 1
               | K.ExtF64Dot -> 1 in
             Ok (cfg, [gx;1;1], [blk;1;1], ["pointer";"pointer";"pointer"],
                 "Kcert.Analyses.admission.ExtendedSourceAdmission.check_ext_f64_kernelb_sound",
                 "Kcert.Core.ExtendedSourceEmission.emit_ext_f64_proved_sound")
         | _ -> Error "unsupported-f64-op-or-kind")
    | "bounded_while" ->
        let n = p_int "n" 0 in
        let blk = p_int "block" 64 in
        let max_iters = p_int64 "max_iters" 0L in
        let step_dec = p_int64 "step_dec" 1L in
        let cfg = K.ExtCfgBoundedWhile {
          K.ebw_arch = coq_string arch;
          ebw_n = nat n;
          ebw_block = nat blk;
          ebw_max_iters = z max_iters;
          ebw_step_dec = z step_dec;
        } in
        let gx = if blk > 0 then (n + blk - 1) / blk else 1 in
        Ok (cfg, [gx;1;1], [blk;1;1], ["pointer";"pointer"],
            "Kcert.Analyses.admission.ExtendedSourceAdmission.check_ext_bounded_whileb_sound",
            "Kcert.Core.ExtendedSourceEmission.emit_ext_bounded_while_proved_sound")
    | "atomic_rmw" ->
        let op_s = p_str "op" "" in
        let n_elems = p_int "n_elems" 0 in
        let out_len = p_int "out_len" 0 in
        let blk = p_int "block" 64 in
        let phase_sep = p_bool "phase_separated" false in
        (match K.parse_ext_atomic_rmw_op (coq_string op_s) with
         | None -> Error "unsupported-atomic-rmw-op"
         | Some op ->
             let cfg = K.ExtCfgAtomicRmw {
               K.ear_arch = coq_string arch;
               ear_op = op;
               ear_n_elems = nat n_elems;
               ear_out_len = nat out_len;
               ear_block = nat blk;
               ear_phase_separated = phase_sep;
             } in
             let gx = if blk > 0 then (n_elems + blk - 1) / blk else 1 in
             Ok (cfg, [gx;1;1], [blk;1;1], ["pointer";"pointer";"pointer"],
                 "Kcert.Analyses.admission.ExtendedSourceAdmission.check_ext_atomic_rmwb_sound",
                 "Kcert.Core.ExtendedSourceEmission.emit_ext_atomic_rmw_proved_sound"))
    | "varlen_indirect" ->
        let cu = match optional "cu_seqlens" params with
          | Some (Array items) -> List.map (fun v -> z (integer v)) items
          | _ -> [] in
        let total_tokens = p_int64 "total_tokens" 0L in
        let blk = p_int "block" 64 in
        let batches = max 0 (List.length cu - 1) in
        let batch_ok = match optional "batch_count" params with
          | Some (Integer b) -> Int64.of_int (List.length cu) = Int64.add b 1L
          | Some _ -> false
          | None -> true in
        if not batch_ok then Error "cu-seqlens-batch-count-mismatch" else
        let cfg = K.ExtCfgVarlenIndirect {
          K.evi_arch = coq_string arch;
          evi_cu_seqlens = cu;
          evi_total_tokens = z total_tokens;
          evi_block = nat blk;
        } in
        let gx = if blk > 0 && batches > 0 then (batches + blk - 1) / blk else 1 in
        Ok (cfg, [gx;1;1], [blk;1;1], ["pointer";"pointer";"pointer"],
            "Kcert.Analyses.admission.ExtendedSourceAdmission.check_ext_varlen_indirectb_sound",
            "Kcert.Core.ExtendedSourceEmission.emit_ext_varlen_indirect_proved_sound")
    | _ -> Error "unknown-extended-family"
  in
  match build_cfg () with
  | Error reason -> refuse reason
  | Ok (cfg, grid, block, abi, admit_thm, emit_thm) ->
      if not emit then begin
        if K.admit_extended_source_kernel cfg && K.emit_extended_source_kernel (coq_string arch) (coq_string entry) cfg <> None then
          Object [
            "ok",Bool true;
            "admitted",Bool true;
            "family",String family;
            "target_profile",String prof.profile_id;
            "architecture",String arch;
            "entry_point",String entry;
            "grid_dim",Array (List.map (fun x -> Integer (Int64.of_int x)) grid);
            "block_dim",Array (List.map (fun x -> Integer (Int64.of_int x)) block);
            "argument_abi",Array (List.map (fun s -> String s) abi);
            "theorem",String admit_thm;
          ]
        else
          refuse "extended-admission-rejected"
      end else begin
        match K.emit_extended_source_kernel (coq_string arch) (coq_string entry) cfg with
        | None -> refuse "extended-emission-rejected"
        | Some mlir ->
            Object [
              "ok",Bool true;
              "admitted",Bool true;
              "family",String family;
              "target_profile",String prof.profile_id;
              "architecture",String arch;
              "entry_point",String entry;
              "grid_dim",Array (List.map (fun x -> Integer (Int64.of_int x)) grid);
              "block_dim",Array (List.map (fun x -> Integer (Int64.of_int x)) block);
              "argument_abi",Array (List.map (fun s -> String s) abi);
              "emission",String (native_string mlir);
              "emission_assurance",Object [
                "kind",String "proved-extended-source";
                "admission_theorem",String admit_thm;
                "theorem",String emit_thm;
              ];
            ]
      end

let emit_training_bwd_json profile r =
  let selected=select_profile profile in
  let device=match optional "device" r with Some d -> string d | None -> "cuda:0" in
  let kind_s=field_s "kind" r in
  let symbol=match optional "symbol" r with Some s -> string s | None -> kind_s in
  let m=int (get "m" r) in
  let n=match optional "n" r with Some v -> int v | None -> 1 in
  let d=match optional "d" r with Some v -> int v | None -> 1 in
  let block_threads=match optional "block_threads" r with Some v -> int v | None -> 128 in
  let arch_opt=Option.map string (optional "arch" r) in
  if m<0 || n<0 || d<0 || block_threads<0 then Object ["ok",Bool false;"reason",String "training-bwd-rejected"] else
  match K.parse_training_kernel_kind (coq_string kind_s) with
  | None -> Object ["ok",Bool false;"reason",String "training-bwd-rejected"]
  | Some k ->
      let cfg={K.tk_kind=k;tk_symbol=coq_string symbol;tk_m=nat m;tk_n=nat n;tk_d=nat d;tk_block_threads=nat block_threads} in
      let arch_s,emitted=match arch_opt with
        | Some a -> a,K.emit_training_backward_kernel (coq_string a) cfg
        | None ->
            let target=selected.floating_target (coq_string device) in
            let a=if selected.profile_id="h100@v0" then "sm_90a" else "sm_80" in
            a,K.training_backward_emit_target target cfg in
      match emitted with
      | None -> Object ["ok",Bool false;"reason",String "training-bwd-rejected"]
      | Some mlir ->
          let theorem=match k with
            | K.TrainRmsnormBwd -> "Kcert.Core.TrainingBackwardEmission.rmsnorm_bwd_emit_sound"
            | K.TrainLayernormBwd -> "Kcert.Core.TrainingBackwardEmission.layernorm_bwd_emit_sound"
            | K.TrainCrossEntropyBwd -> "Kcert.Core.TrainingBackwardEmission.cross_entropy_bwd_emit_sound"
            | K.TrainFlashAttnBwd -> "Kcert.Core.TrainingBackwardEmission.flash_attn_bwd_emit_sound"
            | K.TrainFusedAdamW -> "Kcert.Core.TrainingBackwardEmission.fused_adamw_emit_sound" in
          let ((gx,gy),gz)=K.training_kernel_grid_dims cfg in
          let ((bx,by),bz)=K.training_kernel_block_dims cfg in
          let abi=List.map native_string (K.training_kernel_argument_abi k) in
          let int_j x=Integer (Int64.of_int x) in
          Object [
            "ok",Bool true;
            "schema",String "kcert.training-bwd-emission/v1";
            "target_profile",String selected.profile_id;
            "architecture",String arch_s;
            "kind",String (native_string (K.training_kernel_kind_name k));
            "entry_point",String symbol;
            "grid_dim",Array [int_j (native_nat gx);int_j (native_nat gy);int_j (native_nat gz)];
            "block_dim",Array [int_j (native_nat bx);int_j (native_nat by);int_j (native_nat bz)];
            "argument_abi",Array (List.map (fun a -> String a) abi);
            "theorem",String theorem;
            "mlir",String (native_string mlir)]
let command_impl retained text =
  let error reason=json_text (Object ["ok",Bool false;"reason",String reason]) in try
  if String.length text>268435456 then error "request-too-large" else
  let r=parse text in
  let ()=fields ["operation";"device";"normalized_source";"contract";"witness";"numerical_policy";"schedule";"proposal";"caller";"query";"resources";"argument_metadata";"min_blocks_per_sm";"profile";"emitter";"params";"variant";"m";"n";"k";"symbol";"family";"entry";"kind";"d";"block_threads";"arch"] r in
  let profile=Option.map string (optional "profile" r) in
  match profile with Some id when not (known_profile id) -> error "unknown-profile" | _ ->
  if field_s "operation" r="profiles" then (fields ["operation"] r; json_text (profiles_json ())) else
  if field_s "operation" r="capabilities" then (
    fields ["operation"] r;
    json_text (Object ["ok",Bool true;"admission",admission_json ()])) else
  if field_s "operation" r="emit-proved" then (
    fields ["operation";"profile";"emitter";"params"] r;
    json_text (emit_proved_json profile r)) else
  if field_s "operation" r="admit-extended" then (
    fields ["operation";"profile";"family";"entry";"params"] r;
    json_text (extended_source_json ~emit:false profile r)) else
  if field_s "operation" r="emit-extended" then (
    fields ["operation";"profile";"family";"entry";"params"] r;
    json_text (extended_source_json ~emit:true profile r)) else
  if field_s "operation" r="emit-hopper-wgmma" then (
    fields ["operation";"profile";"device";"variant";"m";"n";"k";"symbol"] r;
    json_text (emit_hopper_wgmma_json profile r)) else
  if field_s "operation" r="emit-training-bwd" then (
    fields ["operation";"profile";"device";"kind";"symbol";"m";"n";"d";"block_threads";"arch"] r;
    json_text (emit_training_bwd_json profile r)) else
  let numerical_policy=match optional "numerical_policy" r with None -> "exact" | Some name -> string name in
  let device=field_s "device" r in
  let normalized_source=json_text (get "normalized_source" r) in
  let contract=json_text (get "contract" r) in let witness=json_text (get "witness" r) in
  let key=(device,normalized_source,contract,witness,numerical_policy,(select_profile profile).profile_id) in
  (* File witnesses retain the stateless behavior: their current contents must
     be read again. Actual callers are always parsed and checked afresh below. *)
  let retained=if contains_file (get "witness" r) then None else retained in
  let admitted=match retained with
    | Some cache when (match !cache with Some saved -> saved.wire_key=key | None -> false) ->
        let saved=Option.get !cache in Some(saved.wire_session,saved.wire_initial,Some saved)
    | _ -> match intake_profiled profile ~numerical_policy ~device ~normalized_source ~contract ~witness with
      | None -> None | Some(s,initial) ->
        let saved=match retained with None -> None | Some cache ->
          let saved={wire_key=key;wire_session=s;wire_initial=initial;
            wire_current=initial;wire_schedule=[]} in cache:=Some saved;Some saved in
        Some(s,initial,saved) in
  match admitted with
  | None -> json_text (Object ["ok",Bool false;"reason",String "source-admission-rejected";"diagnostic",admission_diagnostic r])
  | Some (s,initial,saved) -> let schedule=List.map proposal_of_json (array (get "schedule" r)) in
    let replayed=match saved with
      | Some saved when field_s "operation" r<>"replay-describe" && saved.wire_schedule=schedule ->
          Ok saved.wire_current
      | _ -> replay s schedule in
    let remember history current=match saved with None -> () | Some saved ->
      saved.wire_schedule<-history;saved.wire_current<-current in
    match replayed with Error reason -> error (failure_text reason) | Ok h ->
    remember schedule h;
    let success h extra=json_text (Object (["ok",Bool true;"description",description_json s h] @ extra)) in
    let assurance h kind=match List.assoc_opt kind h.native_assurance with
      (* stage0_assurance is for contraction.ordered_fp32_tiles only. *)
      | Some ("ots-proved" | "ots-proved+occupancy-hint" | "generic-serial" as label) -> ["stage0_assurance",String label] | _ -> [] in
    let emitted h kind text=["emission",String text;"emission_assurance",emission_assurance s h kind text] @ assurance h kind in
    match field_s "operation" r with
    | "describe" | "replay-describe" -> success h []
    | "emit" -> (match emit s h with None -> error "emission-rejected" | Some text -> success h (emitted h "emit" text))
    | "emit-native" | "emit-native-bounds" | "emit-native-facts" ->
        (* An optional occupancy request (emit/OccupancyHint.v): without it the emission is unchanged. *)
        let blocks=Option.map (fun value -> z (integer value)) (optional "min_blocks_per_sm" r) in
        (match emit_native_kind s h (field_s "operation" r) with
         | None -> error "native-argument-metadata-unavailable"
         | Some text -> (match blocks with
           | None -> success h (emitted h (field_s "operation" r) text)
           | Some _ -> (match K.occupancy_emission blocks (coq_string text) with
             | None -> error "occupancy-request-rejected"
             | Some hinted ->
                 (* The #1649 theorem covers the text without the hint, so the hinted text gets its own label. *)
                 let fields=List.map (function
                   | "emission",_ -> "emission",String (native_string hinted)
                   | "emission_assurance",label -> "emission_assurance",hinted_assurance label
                   | name,String "ots-proved" -> name,String "ots-proved+occupancy-hint" | field -> field)
                   (emitted h (field_s "operation" r) text) in
                 success h fields)))
    | "apply" -> let proposal=proposal_of_json (get "proposal" r) in
        (match apply s h proposal with Error reason -> error (failure_text reason)
         | Ok next -> remember (schedule@[proposal]) next; success next [])
    | "validate-caller" -> let accepted,premises=validate_caller_status s h (json_text (get "caller" r)) in
        success h (["accepted",Bool accepted] @ (match premises with None -> [] | Some status -> ["value_premises",String status]))
    | "execute" when native_dot h -> error "native-device-observation-required"
    | "execute" -> (match execute s h (json_text (get "caller" r)) with None -> error "caller-rejected" | Some output -> success h ["observation",parse output])
    | "output-budgets" -> (match output_budgets s h (json_text (get "caller" r)) with None -> error "numerical-budget-unavailable" | Some budgets -> success h ["output_budgets",parse budgets])
    | "source-execute" -> (match execute s initial (json_text (get "caller" r)) with None -> error "caller-rejected" | Some output -> success h ["observation",parse output])
    | "query" when h.grid<>None -> error "terminal-grid-stage"
    | "query" -> let q=get "query" r in fields ["candidate";"name";"version";"sites";"witness"] q;
        success h ["analysis",parse (query s h ~candidate:(field_s "candidate" q) ~name:(field_s "name" q) ~version:(int (get "version" q))
          ~sites:(List.map int (array (get "sites" q))) ~witness:(json_text (get "witness" q)))]
    | "resources" -> success h ["accepted",Bool (check_resources s h (json_text (get "resources" r)))]
    | _ -> error "unknown-operation"
  with exn when internal_failure exn ->
      (* OCAMLRUNPARAM=b records where the internal failure was raised. *)
      if Printexc.backtrace_status () then Printexc.print_backtrace stderr;
      json_text (Object ["ok",Bool false;"reason",String "internal-error";"exception",String (internal_name exn)])
    | _ -> error "malformed-request"
let command = command_impl None
(** Retains only checked opaque compiler state. Changed histories and explicit
    replay requests reconstruct all registered transitions from the original. *)
let session_command () = command_impl (Some (ref None))
