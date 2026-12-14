(** Occupancy request examples: the inserted attribute, the bounds and the refusals. *)
From Stdlib Require Import Strings.String ZArith.ZArith.
From Kcert.Emit Require Import NormalizedPrinter OccupancyHint.
Open Scope string_scope.

Definition kernel_line attrs :=
  "    }) {sym_name = ""k"", workgroup_attributions = 0 : i64, " ++ attrs.
Definition module_text attrs :=
  "    ""gpu.func""() <{function_type = () -> ()}> ({" ++ normalized_newline ++ kernel_line attrs ++ occupancy_module_suffix.
Definition launched := module_text "known_grid_size = array<i32: 2, 1, 1>, known_block_size = array<i32: 1024, 1, 1>, gpu.kernel".

Example occupancy_inserted :
  occupancy_emission (Some 2%Z) launched=Some (module_text
    "known_grid_size = array<i32: 2, 1, 1>, known_block_size = array<i32: 1024, 1, 1>, gpu.kernel, nvvm.minctasm = 2 : i32").
Proof. vm_compute;reflexivity. Qed.
Example occupancy_unrequested : occupancy_emission None launched=Some launched.
Proof. reflexivity. Qed.
Example occupancy_bounds : occupancy_emission (Some 0%Z) launched=None /\ occupancy_emission (Some 33%Z) launched=None.
Proof. split;vm_compute;reflexivity. Qed.
(** A printer-chosen hint, a missing known block size and a changed module tail are refused. *)
Example occupancy_existing_hint :
  occupancy_emission (Some 2%Z) (module_text "known_block_size = array<i32: 128, 1, 1>, gpu.kernel, nvvm.minctasm = 2 : i32")=None.
Proof. vm_compute;reflexivity. Qed.
Example occupancy_unknown_block : occupancy_emission (Some 2%Z) (module_text "gpu.kernel")=None.
Proof. vm_compute;reflexivity. Qed.
Example occupancy_changed_tail : occupancy_emission (Some 2%Z) (launched ++ " ")=None.
Proof. vm_compute;reflexivity. Qed.
