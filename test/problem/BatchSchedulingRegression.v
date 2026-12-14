(** Scheduling script data: positions, modes, and exact list lengths. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From Kcert.Forms.batch_schedule Require Import Checked.
Import ListNotations.
Open Scope string_scope.
Example batch_mixed_script : decode_scheduling_script [1%Z;0%Z;2%Z]
  ["store-sink";"load-hoist";"readonly-swap"]=Some [(StoreSink,1%nat);(LoadHoist,0%nat);(ReadonlySwap,2%nat)].
Proof. vm_compute;reflexivity. Qed.
Example batch_unknown_mode : decode_scheduling_script [1%Z] ["unchecked"]=None.
Proof. vm_compute;reflexivity. Qed.
Example batch_negative_position : decode_scheduling_script [(-1)%Z] ["store-sink"]=None.
Proof. vm_compute;reflexivity. Qed.
Example batch_missing_mode : decode_scheduling_script [0%Z;1%Z] ["load-hoist"]=None.
Proof. vm_compute;reflexivity. Qed.
Example batch_extra_mode : decode_scheduling_script [0%Z] ["load-hoist";"load-hoist"]=None.
Proof. vm_compute;reflexivity. Qed.
Example batch_bad_final_mode : decode_scheduling_script [0%Z;1%Z] ["load-hoist";"bad"]=None.
Proof. vm_compute;reflexivity. Qed.
Example batch_bad_final_position : decode_scheduling_script [0%Z;(-1)%Z] ["load-hoist";"store-sink"]=None.
Proof. vm_compute;reflexivity. Qed.
Example batch_zero_position : decode_scheduling_script [0%Z] ["readonly-swap"]=Some [(ReadonlySwap,0%nat)].
Proof. vm_compute;reflexivity. Qed.
