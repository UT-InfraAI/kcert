(* Data conversions between OCaml values and extracted core types.
   They construct or read data only; the extracted core checks every value. *)
module K = Kcert_core

let nat n = if n < 0 then invalid_arg "negative natural" else n
let ascii c =
  let v = Char.code c in
  let bit i = v land (1 lsl i) <> 0 in
  K.Ascii (bit 0, bit 1, bit 2, bit 3, bit 4, bit 5, bit 6, bit 7)
let coq_string s =
  let rec go i acc =
    if i < 0 then acc else go (i - 1) (K.String (ascii s.[i], acc))
  in go (String.length s - 1) K.EmptyString
let native_string s =
  let buf = Buffer.create 128 in
  let rec go = function
    | K.EmptyString -> Buffer.contents buf
    | K.String (K.Ascii (a,b,c,d,e,f,g,h), rest) ->
      let v = List.fold_left (fun (i,v) b -> (i+1, v lor (if b then 1 lsl i else 0)))
        (0,0) [a;b;c;d;e;f;g;h] |> snd in
      Buffer.add_char buf (Char.chr v); go rest in go s
let rec positive_unsigned z =
  if z = 1L then K.XH else
  let p = positive_unsigned (Int64.shift_right_logical z 1) in
  if Int64.logand z 1L = 0L then K.XO p else K.XI p
let positive z =
  if z <= 0L then invalid_arg "non-positive integer" else positive_unsigned z
let z_of_int64 z = if z = 0L then K.Z0 else
  if z > 0L then K.Zpos (positive_unsigned z) else K.Zneg (positive_unsigned (Int64.neg z))
let zi n = z_of_int64 (Int64.of_int n)
let coq_n n =
  if n < 0 then invalid_arg "negative natural"
  else if n = 0 then K.N0
  else K.Npos (positive_unsigned (Int64.of_int n))
let max_int64_half = Int64.div Int64.max_int 2L
let min_int64_half = Int64.div Int64.min_int 2L
let rec int64_of_positive = function
  | K.XH -> 1L
  | K.XO p ->
    let v = int64_of_positive p in
    if v > max_int64_half then invalid_arg "integer overflow"
    else Int64.mul 2L v
  | K.XI p ->
    let v = int64_of_positive p in
    if v > max_int64_half then invalid_arg "integer overflow"
    else Int64.add 1L (Int64.mul 2L v)
let rec neg_int64_of_positive = function
  | K.XH -> -1L
  | K.XO p ->
    let v = neg_int64_of_positive p in
    if v < min_int64_half then invalid_arg "integer overflow"
    else Int64.mul 2L v
  | K.XI p ->
    let v = neg_int64_of_positive p in
    if v <= min_int64_half then invalid_arg "integer overflow"
    else Int64.sub (Int64.mul 2L v) 1L
let int64_of_z = function
  | K.Z0 -> 0L
  | K.Zpos p -> int64_of_positive p
  | K.Zneg p -> neg_int64_of_positive p

module Json = struct
  type t =
    | Object of (string * t) list
    | Array of t list
    | String of string
    | Integer of int64
    | Bool of bool
    | Null

  let parse text =
    let at = ref 0 in
    let size = String.length text in
    let rec space () =
      while !at < size && (let c = text.[!at] in c = ' ' || c = '\n' || c = '\r' || c = '\t') do
        incr at
      done
    and expect c =
      space ();
      if !at >= size || text.[!at] <> c then failwith "malformed JSON";
      incr at
    and hex_digit () =
      if !at >= size then failwith "unterminated JSON unicode escape";
      let c = text.[!at] in
      incr at;
      if c >= '0' && c <= '9' then Char.code c - Char.code '0'
      else if c >= 'a' && c <= 'f' then 10 + (Char.code c - Char.code 'a')
      else if c >= 'A' && c <= 'F' then 10 + (Char.code c - Char.code 'A')
      else failwith "invalid JSON unicode escape"
    and read_u4 () =
      let d0 = hex_digit () in
      let d1 = hex_digit () in
      let d2 = hex_digit () in
      let d3 = hex_digit () in
      (d0 lsl 12) lor (d1 lsl 8) lor (d2 lsl 4) lor d3
    and add_utf8 b cp =
      if cp <= 0x7F then
        Buffer.add_char b (Char.chr cp)
      else if cp <= 0x7FF then begin
        Buffer.add_char b (Char.chr (0xC0 lor (cp lsr 6)));
        Buffer.add_char b (Char.chr (0x80 lor (cp land 0x3F)))
      end else if cp <= 0xFFFF then begin
        Buffer.add_char b (Char.chr (0xE0 lor (cp lsr 12)));
        Buffer.add_char b (Char.chr (0x80 lor ((cp lsr 6) land 0x3F)));
        Buffer.add_char b (Char.chr (0x80 lor (cp land 0x3F)))
      end else begin
        Buffer.add_char b (Char.chr (0xF0 lor (cp lsr 18)));
        Buffer.add_char b (Char.chr (0x80 lor ((cp lsr 12) land 0x3F)));
        Buffer.add_char b (Char.chr (0x80 lor ((cp lsr 6) land 0x3F)));
        Buffer.add_char b (Char.chr (0x80 lor (cp land 0x3F)))
      end
    and quoted () =
      expect '"';
      let b = Buffer.create 64 in
      let rec go () =
        if !at >= size then failwith "unterminated JSON string";
        let c = text.[!at] in
        incr at;
        if c = '"' then Buffer.contents b
        else if c = '\\' then begin
          if !at >= size then failwith "unterminated JSON escape";
          let e = text.[!at] in
          incr at;
          (match e with
           | '"' | '\\' | '/' -> Buffer.add_char b e
           | 'b' -> Buffer.add_char b '\b'
           | 'f' -> Buffer.add_char b '\012'
           | 'n' -> Buffer.add_char b '\n'
           | 'r' -> Buffer.add_char b '\r'
           | 't' -> Buffer.add_char b '\t'
           | 'u' ->
             let u1 = read_u4 () in
             if u1 >= 0xD800 && u1 <= 0xDBFF then begin
               if !at + 1 >= size || text.[!at] <> '\\' || text.[!at + 1] <> 'u' then
                 failwith "unpaired JSON high surrogate";
               at := !at + 2;
               let u2 = read_u4 () in
               if u2 < 0xDC00 || u2 > 0xDFFF then
                 failwith "invalid JSON low surrogate";
               let cp = 0x10000 + (((u1 - 0xD800) lsl 10) lor (u2 - 0xDC00)) in
               add_utf8 b cp
             end else if u1 >= 0xDC00 && u1 <= 0xDFFF then
               failwith "unpaired JSON low surrogate"
             else
               add_utf8 b u1
           | _ -> failwith "unsupported JSON escape");
          go ()
        end else if Char.code c < 32 then
          failwith "unsupported JSON control character"
        else (Buffer.add_char b c; go ())
      in go ()
    and literal word result =
      let n = String.length word in
      if !at + n > size || String.sub text !at n <> word then failwith "malformed JSON literal";
      at := !at + n;
      result
    and value depth =
      if depth > 256 then failwith "excessive JSON depth";
      space ();
      if !at >= size then failwith "missing JSON value";
      match text.[!at] with
      | '"' -> String (quoted ())
      | '{' ->
        incr at; space ();
        let rec members seen acc =
          if !at < size && text.[!at] = '}' then (incr at; Object (List.rev acc))
          else
            let key = quoted () in
            if List.mem key seen then failwith "duplicate JSON field";
            expect ':';
            let item = value (depth + 1) in
            space ();
            let acc = (key, item) :: acc in
            if !at < size && text.[!at] = ',' then begin
              incr at; space ();
              if !at < size && text.[!at] = '}' then failwith "trailing comma";
              members (key :: seen) acc
            end else (expect '}'; Object (List.rev acc))
        in members [] []
      | '[' ->
        incr at; space ();
        let rec items acc =
          if !at < size && text.[!at] = ']' then (incr at; Array (List.rev acc))
          else
            let item = value (depth + 1) in
            space ();
            let acc = item :: acc in
            if !at < size && text.[!at] = ',' then begin
              incr at; space ();
              if !at < size && text.[!at] = ']' then failwith "trailing comma";
              items acc
            end else (expect ']'; Array (List.rev acc))
        in items []
      | 't' -> literal "true" (Bool true)
      | 'f' -> literal "false" (Bool false)
      | 'n' -> literal "null" Null
      | '-' | '0'..'9' ->
        let start = !at in
        if text.[!at] = '-' then incr at;
        let digits = !at in
        while !at < size && text.[!at] >= '0' && text.[!at] <= '9' do incr at done;
        if !at = digits || (!at - digits > 1 && text.[digits] = '0') then failwith "invalid JSON integer";
        Integer (Int64.of_string (String.sub text start (!at - start)))
      | _ -> failwith "unsupported JSON value"
    in
    let result = value 0 in
    space ();
    if !at <> size then failwith "trailing JSON bytes";
    result

  let escape_into b s =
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
    Buffer.add_char b '"'

  let rec write_into b = function
    | Null -> Buffer.add_string b "null"
    | Bool true -> Buffer.add_string b "true"
    | Bool false -> Buffer.add_string b "false"
    | Integer v -> Buffer.add_string b (Int64.to_string v)
    | String s -> escape_into b s
    | Array xs ->
      Buffer.add_char b '[';
      List.iteri (fun i x -> if i > 0 then Buffer.add_char b ','; write_into b x) xs;
      Buffer.add_char b ']'
    | Object kvs ->
      Buffer.add_char b '{';
      List.iteri (fun i (k, v) ->
        if i > 0 then Buffer.add_char b ',';
        escape_into b k;
        Buffer.add_char b ':';
        write_into b v) kvs;
      Buffer.add_char b '}'

  let to_string v =
    let b = Buffer.create 256 in
    write_into b v;
    Buffer.contents b

  let rec canonical v =
    match v with
    | Object kvs ->
      let sorted = List.sort (fun (a, _) (b, _) -> String.compare a b) kvs in
      Object (List.map (fun (k, x) -> (k, canonical x)) sorted)
    | Array xs -> Array (List.map canonical xs)
    | other -> other

  let canonical_string v = to_string (canonical v)

  let object_fields = function Object f -> f | _ -> failwith "expected JSON object"
  let get key obj = match List.assoc_opt key (object_fields obj) with Some v -> v | None -> failwith ("missing field " ^ key)
  let optional key obj = List.assoc_opt key (object_fields obj)
  let array = function Array xs -> xs | _ -> failwith "expected JSON array"
  let string = function String s -> s | _ -> failwith "expected JSON string"
  let integer = function Integer n -> n | _ -> failwith "expected JSON integer"
  let bool = function Bool b -> b | _ -> failwith "expected JSON boolean"
  let int v =
    let n = integer v in
    if n < Int64.of_int min_int || n > Int64.of_int max_int then failwith "integer outside native range";
    Int64.to_int n
  let field_s k o = string (get k o)
  let field_i64 k o = integer (get k o)
  let field_int k o = int (get k o)
  let field_b k o = bool (get k o)
  let of_int n = Integer (Int64.of_int n)
  let of_int_list xs = Array (List.map of_int xs)
  let of_string_list xs = Array (List.map (fun s -> String s) xs)
end

let content_hash text = Digest.to_hex (Digest.string text)
