(** Checked scheduling paths, dependencies, scope, and complete admission. *)
From Stdlib Require Import Lists.List.
From Kcert.Spec.ir Require Import Scalar ScalarOps StructuredIR.
From Kcert.Spec.machine Require Import PhaseAdmission.
From Kcert.Analyses Require Import scheduling.ScheduledControl scheduling.ScheduledPath scheduling.ScheduledPool scheduling.ScheduledAdmission.
Import ListNotations.
Open Scope nat_scope.
Definition add:scalar_operation:={|scalar_instruction:=Binary Add;scalar_operands:=[Index;Index];scalar_result:=Index;scalar_properties:=[]|}.
Definition pure:=ScalarInstruction 7 add[2;3].
Definition load:=LoadInstruction 8 4[5].
Definition ending:=RegionEnd YieldExit[7;8].
Definition pair:=RegionDo pure(RegionDo load ending).
Definition swapped:=RegionDo load(RegionDo pure ending).
Example independent_load_moves:scheduled_rewrite_path true[0]pair=Some swapped.
Proof. vm_compute;reflexivity. Qed.
Example independent_readonly_moves:scheduled_rewrite_path false[0]pair=Some swapped.
Proof. vm_compute;reflexivity. Qed.
Example load_address_dependency_refused:scheduled_rewrite_path true[0](RegionDo pure(RegionDo(LoadInstruction 8 4[7])ending))=None.
Proof. vm_compute;reflexivity. Qed.
Example load_view_dependency_refused:scheduled_rewrite_path true[0](RegionDo pure(RegionDo(LoadInstruction 8 7[5])ending))=None.
Proof. vm_compute;reflexivity. Qed.
Example reverse_dependency_refused:scheduled_rewrite_path false[0](RegionDo(ScalarInstruction 7 add[8;3])(RegionDo load ending))=None.
Proof. vm_compute;reflexivity. Qed.
Example repeated_result_refused:scheduled_rewrite_path true[0](RegionDo pure(RegionDo(LoadInstruction 7 4[5])ending))=None.
Proof. vm_compute;reflexivity. Qed.
Example owned_load_load_refused:scheduled_rewrite_path true[0](RegionDo(LoadInstruction 7 4[2])(RegionDo load ending))=None.
Proof. vm_compute;reflexivity. Qed.
Example store_crossing_refused:scheduled_rewrite_path false[0](RegionDo pure(RegionDo(StoreInstruction 4 8[5])ending))=None.
Proof. vm_compute;reflexivity. Qed.
Example preceding_store_refused:scheduled_rewrite_path true[0](RegionDo(StoreInstruction 4 7[5])(RegionDo load ending))=None.
Proof. vm_compute;reflexivity. Qed.
Example pure_pure_uses_readonly_pass:scheduled_rewrite_path false[0](RegionDo pure(RegionDo(ScalarInstruction 8 add[4;5])ending))=
 Some(RegionDo(ScalarInstruction 8 add[4;5])(RegionDo pure ending)).
Proof. vm_compute;reflexivity. Qed.
Example pure_pure_is_not_a_load_move:scheduled_rewrite_path true[0](RegionDo pure(RegionDo(ScalarInstruction 8 add[4;5])ending))=None.
Proof. vm_compute;reflexivity. Qed.
Definition nested:=RegionDo(ForInstruction 0 1 2 9[10;11][12;13][14;15][ScalarType Index;ScalarType Index]
 (RegionDo(IfInstruction 16[17;18][ScalarType Index;ScalarType Index]pair pair)(RegionEnd YieldExit[17;18])))(RegionEnd ReturnExit[]).
Example nested_then_path:exists changed,scheduled_rewrite_path true[0;0;0;0]nested=Some changed.
Proof. eexists;vm_compute;reflexivity. Qed.
Example nested_else_path:exists changed,scheduled_rewrite_path true[0;0;1;0]nested=Some changed.
Proof. eexists;vm_compute;reflexivity. Qed.
Example unknown_branch_refused:scheduled_rewrite_path true[0;0;2;0]nested=None.
Proof. vm_compute;reflexivity. Qed.
Example wrong_path_refused:scheduled_rewrite_path true[99]nested=None.
Proof. vm_compute;reflexivity. Qed.
Example checked_path_supplies_structural_evidence:forall changed,
 scheduled_rewrite_path true[0;0;1;0]nested=Some changed->scheduled_regions nested changed.
Proof. intros; eapply scheduled_rewrite_path_sound; eassumption. Qed.
Example complete_phase_certificate_transports:forall first second,
 phase_source_certificate first->scheduled_state first second->phase_source_certificate second.
Proof. intros first second Certificate Related;exact(scheduled_phase_certificate first second Certificate Related). Qed.

Example preceding_barrier_refused:forall operation,
 scheduled_rewrite_path true[0](RegionDo(BarrierInstruction operation[])(RegionDo load ending))=None.
Proof. intros;vm_compute;reflexivity. Qed.
Example following_barrier_refused:forall operation,
 scheduled_rewrite_path false[0](RegionDo pure(RegionDo(BarrierInstruction operation[])ending))=None.
Proof. intros;vm_compute;reflexivity. Qed.
