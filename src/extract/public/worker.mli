(** Stateless LRU-cached worker loop for `source_core --worker`. *)
val worker_command : unit -> (string -> string)
