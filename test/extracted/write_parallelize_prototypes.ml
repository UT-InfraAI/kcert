(* Print actual extracted rewrite fixtures. These are not admitted candidates. *)
open Parallelize_probe

let ascii_code (Ascii (b0, b1, b2, b3, b4, b5, b6, b7)) =
  List.fold_left (fun (index, value) bit ->
    (index + 1, value lor (if bit then 1 lsl index else 0)))
    (0, 0) [b0; b1; b2; b3; b4; b5; b6; b7] |> snd

let native_string value =
  let buffer = Buffer.create 2048 in
  let rec append = function
    | EmptyString -> ()
    | String (character, rest) -> Buffer.add_char buffer (Char.chr (ascii_code character)); append rest
  in append value; Buffer.contents buffer

let save name = function
  | None -> failwith (name ^ " prototype did not emit")
  | Some value ->
      let output = open_out_bin ("outputs/relu-parallel-agent/formal-regression/" ^ name ^ "-unaccepted.mlir") in
      output_string output (native_string value); close_out output

let () =
  save "integer" parallel_integer_emission;
  save "floating" parallel_floating_emission;
  print_endline "Actual structural prototypes emitted; registered candidate tests use the public compiler"
