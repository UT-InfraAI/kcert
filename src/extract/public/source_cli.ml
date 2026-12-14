(* The public CLI links only the sealed packed interface; external callers use --worker. *)
let () =
  let command =
    if Array.length Sys.argv = 1
       || (Array.length Sys.argv = 2 && Sys.argv.(1) = "--worker")
    then
      Kcert_verified.Worker.worker_command ()
    else begin
      prerr_endline "usage: source_core [--worker]";
      exit 2
    end
  in
  try while true do
    let line = read_line () in
    print_endline (command line)
  done with End_of_file -> ()
