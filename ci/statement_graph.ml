(* Reads compiled library files (.vo) and prints the references of every declaration, for
   ci/hardware_axioms.py (#1694). It links the kernel of the installed Rocq, so declarations,
   names and terms are the ones the kernel checked: notations, section variables, implicit
   arguments and Let definitions are already resolved, and the order and spelling of the
   source do not matter. Opaque proofs are not read.

   Usage: statement_graph PREFIX < list of .vo paths
   Output, one line per item, names fully qualified:
     L <library>                  a library file was read
     T <constant>                 a constant, followed by the references of its type
     B <constant>                 the same constant has a transparent body, followed by its references
     I <mutual inductive>         a mutual inductive type (named by its first block), followed by the
                                  references of its arities and constructor types
     U <constant>                 a constant without a body (an axiom or parameter)
     M <module>                   a module type or functor: its contents are not read
   A reference line is "\t<name>"; only names in a library whose name starts with PREFIX are printed,
   since an installed library cannot mention a declaration of this one. A constructor, a match and a
   primitive projection count as references to their mutual inductive type. References are canonical
   names: after Module A := B, a use of A.x is a reference to B.x. *)
open Names
open Declarations

(* The first field of Library.library_disk (vernac/library.ml), the contents of segment "library". *)
type library_disk = { compiled : Safe_typing.compiled_library; _syntax_objects : Obj.t; _objects : Obj.t }

let segment : library_disk ObjFile.id = ObjFile.make_id "library"

let prefix = Sys.argv.(1)

let local path = match ModPath.dp path with
  | dir -> let name = DirPath.to_string dir in
    String.length name > String.length prefix && String.sub name 0 (String.length prefix) = prefix
  | exception _ -> true (* a functor parameter: printed, so that the caller rejects the unknown name *)

let name kn = ModPath.to_string (KerName.modpath kn) ^ "." ^ Label.to_string (KerName.label kn)

(* References of terms. Terms are shared heavily in memory, so each shared node is visited once. *)
module Seen = Hashtbl.Make (struct type t = Constr.t let equal = ( == ) let hash = Hashtbl.hash end)

let references terms =
  let found = Hashtbl.create 16 and seen = Seen.create 64 in
  let add kn = if local (KerName.modpath kn) then Hashtbl.replace found (name kn) () in
  let mind m = add (MutInd.canonical m) in
  let rec visit c =
    if not (Seen.mem seen c) then begin
      Seen.add seen c ();
      (match Constr.kind c with
       | Constr.Const (k, _) -> add (Constant.canonical k)
       | Constr.Ind ((m, _), _) | Constr.Construct (((m, _), _), _) -> mind m
       | Constr.Case (info, _, _, _, _, _, _) -> mind (fst info.Constr.ci_ind)
       | Constr.Proj (p, _, _) -> mind (Projection.mind p)
       | _ -> ());
      Constr.iter visit c
    end in
  List.iter visit terms;
  Hashtbl.iter (fun n () -> print_char '\t'; print_endline n) found

let item kind id terms = print_endline (kind ^ " " ^ id); references terms

let rec structure path fields = List.iter (field path) fields

and field path (label, body) =
  let id = ModPath.to_string path ^ "." ^ Label.to_string label in
  match body with
  | SFBconst c ->
    item "T" id [ c.const_type ];
    (match c.const_body with
     | Def body -> item "B" id [ body ]
     | OpaqueDef _ | Primitive _ -> ()
     | Undef _ | Symbol _ -> item "U" id [])
  | SFBmind m ->
    let context = List.concat_map (fun d -> Context.Rel.Declaration.fold_constr (fun c l -> c :: l) d []) in
    item "I" id (context m.mind_params_ctxt @ List.concat_map (fun p ->
        context p.mind_arity_ctxt @ Array.to_list p.mind_user_lc) (Array.to_list m.mind_packets))
  | SFBrules _ -> item "U" id []
  | SFBmodtype _ -> item "M" id []
  | SFBmodule m -> signature (MPdot (path, label)) (Mod_declarations.mod_type m)

and signature path = function
  | NoFunctor fields -> structure path fields
  | MoreFunctor _ -> item "M" (ModPath.to_string path) []

let () =
  try
    while true do
      let file = input_line stdin in
      let channel = ObjFile.open_in ~file in
      let disk, _ = ObjFile.marshal_in_segment channel ~segment in
      ObjFile.close_in channel;
      let library = Safe_typing.dirpath_of_library disk.compiled in
      item "L" (DirPath.to_string library) [];
      signature (MPfile library) (Mod_declarations.mod_type (Safe_typing.module_of_library disk.compiled))
    done
  with End_of_file -> ()
