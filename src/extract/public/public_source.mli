(** Sealed boundary for generic source admission and registered AST passes.
    Text normalization is performed by runtime/compiler/mlir_intake.py.
    Search receives opaque handles and cannot inject an AST or evaluator. *)
type session
type handle
type proposal = {
  candidate : string; name : string; version : int; stage : string;
  generation : int; sites : int list; integers : int64 list; strings : string list;
}
type description = {
  identity : string; generation : int; source_identity : string;
  entry_point : string; argument_abi : string list; launch_grid : int list;
  launch_block : int list; dynamic_smem : int64; cooperative : bool; registry : (string * int) list; numerical_policy : string;
}
type failure = Unknown_pass | Wrong_version | Wrong_stage | Stale_candidate | Unproved_premise | Rewrite_rejected
  | Retired_schedule of string
    (** a request for a retired schedule (the cp.async ring of the ordered FP32 tile passes, #1697); the text names
        the proved replacement *)
(** An internal failure (stack or heap exhaustion, an assertion, a failed
    internal lookup, an extracted-natural overflow), carrying the exception
    name. The functions below return their refusal ([None], [false],
    [Error _] or an ["unproved"] verdict) only for a genuine refusal or a
    malformed request; an internal failure raises [Internal_error] instead,
    and the wire commands answer [{"ok":false,"reason":"internal-error",
    "exception":NAME}]. *)
exception Internal_error of string
val build_identity : unit -> string
val intake : device:string -> normalized_source:string -> contract:string -> witness:string -> (session * handle) option
(** The extracted checker validates the registered profile and derives its
    output scope from the admitted original source. *)
val intake_with_policy : device:string -> normalized_source:string -> contract:string -> witness:string -> numerical_policy:string -> (session * handle) option
(** Intake for an explicit target profile (#562). The functions above select
    the default profile, ["a100@v0"]. An unknown profile id is refused. *)
val intake_with_profile : profile:string -> device:string -> normalized_source:string -> contract:string -> witness:string -> numerical_policy:string -> (session * handle) option
val describe : session -> handle -> description option
val apply : session -> handle -> proposal -> (handle, failure) result
val replay : session -> proposal list -> (handle, failure) result
val emit : session -> handle -> string option
(** For a terminal cooperative stage, evaluate its admitted serial source as the reference. *)
val execute : session -> handle -> string -> string option
(** Checked output budgets derived from the original caller and current recipe. *)
val output_budgets : session -> handle -> string -> string option
val query : session -> handle -> candidate:string -> name:string -> version:int -> sites:int list -> witness:string -> string
val check_resources : session -> handle -> string -> bool
(** Data-only wire command. It rebuilds source admission and registered replay.
    It cannot load a saved candidate or a proof object. *)
val command : string -> string
(** Optional process-local opaque state. Source bindings and complete proposal
    histories must match before an existing checked handle can be reused.
    replay-describe always reconstructs the registered history. Caller data
    and observations are never cached. File witnesses are read afresh. *)
val session_command : unit -> (string -> string)
