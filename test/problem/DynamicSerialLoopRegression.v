(** Bounded dynamic starts share serial typed-loop completion evidence. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar FloatingValue RuntimeBinding RuntimeTypes StructuredIR SequenceAdmission.
From Kcert.Analyses Require Import admission.AdmissionRegistry.
Import ListNotations.
Open Scope Z_scope.
Definition dynamic_start_facts := [(0%nat,AdmissionIndex 0 9);(1%nat,AdmissionIndex 0 9);
  (2%nat,AdmissionIndex 1 2);(3%nat,AdmissionFloating Binary32)].
Definition dynamic_start_loop := RegionDo
  (ForInstruction 0 1 2 4 [5%nat] [3%nat] [6%nat] [FloatingType Binary32] (RegionEnd YieldExit [5%nat]))
  (RegionEnd ReturnExit []).
Example bounded_dynamic_start_has_serial_admission :
  match source_region_admission Index64 ReturnExit dynamic_start_facts dynamic_start_loop with
  | AdmissionAccepted _=>true | AdmissionRejected _=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Example negative_dynamic_start_rejects :
  match source_region_admission Index64 ReturnExit ((0%nat,AdmissionIndex (-1) 9)::tl dynamic_start_facts) dynamic_start_loop with
  | AdmissionAccepted _=>true | AdmissionRejected _=>false end=false.
Proof. vm_compute;reflexivity. Qed.
Example dynamic_step_rejects :
  match source_region_admission Index64 ReturnExit [(0%nat,AdmissionIndex 0 9);(1%nat,AdmissionIndex 0 9);
    (2%nat,AdmissionIndex 1 3);(3%nat,AdmissionFloating Binary32)] dynamic_start_loop with
  | AdmissionAccepted _=>true | AdmissionRejected _=>false end=false.
Proof. vm_compute;reflexivity. Qed.
Example dynamic_start_does_not_remove_body_obligations :
  match source_region_admission Index64 ReturnExit dynamic_start_facts
    (RegionDo (ForInstruction 0 1 2 4 [5%nat] [3%nat] [6%nat] [FloatingType Binary32]
      (RegionEnd YieldExit [7%nat])) (RegionEnd ReturnExit [])) with
  | AdmissionAccepted _=>true | AdmissionRejected _=>false end=false.
Proof. vm_compute;reflexivity. Qed.
