(** * Generic exact transport admission tests, independent of kernel packages. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar FloatingOps FloatingConversions FloatingCompute FloatingMode
  RuntimeBinding StructuredIR SequenceAdmission FloatingTransportTotality.
From Kcert.Spec.machine Require Import ByteEncoding.
From Kcert.Analyses Require Import admission.ProgramAdmission.
Import ListNotations.
Open Scope Z_scope.
Definition transport_facts:admission_facts :=
  [(0%nat,AdmissionFloatingView Binary32 4 true false);
   (1%nat,AdmissionFloatingView Binary32 4 false true);
   (2%nat,AdmissionIndex 0 5);(3%nat,AdmissionIndex 0 1);(4%nat,AdmissionIndex 1 2);
   (5%nat,AdmissionFloating Binary32);(6%nat,AdmissionIndex 0 4)].
Example fp_load_admitted : check_admission_instruction Index64 transport_facts (LoadInstruction 7 0 [6%nat])<>None.
Proof. vm_compute;discriminate. Qed.
Example fp_compare_admitted : check_admission_instruction Index64 ((7%nat,AdmissionFloating Binary32)::transport_facts)
  (FloatingInstruction 8 (FloatCompare Binary32 FloatOrderedLessEqual) [7%nat;5%nat])<>None.
Proof. vm_compute;discriminate. Qed.
Example fp_select_admitted : check_admission_instruction Index64
  ((8%nat,AdmissionScalar (Integer W1))::(7%nat,AdmissionFloating Binary32)::transport_facts)
  (FloatingInstruction 9 (FloatSelect Binary32) [8%nat;5%nat;7%nat])<>None.
Proof. vm_compute;discriminate. Qed.
Example fp_store_admitted : check_admission_instruction Index64 ((9%nat,AdmissionFloating Binary32)::transport_facts)
  (StoreInstruction 1 9 [6%nat])=Some ((9%nat,AdmissionFloating Binary32)::transport_facts).
Proof. reflexivity. Qed.
Example fp_format_mismatch_rejected : check_admission_instruction Index64
  ((7%nat,AdmissionFloating Binary16)::transport_facts)
  (FloatingInstruction 8 (FloatCompare Binary32 FloatOrderedLessEqual) [7%nat;5%nat])=None.
Proof. reflexivity. Qed.
Example fp_arithmetic_outside_transport : floating_transport_total_check (FloatBinary Binary32 NearestEven ComputeAdd)=false.
Proof. reflexivity. Qed.
Example fp_nonpredicate_select_rejected : check_admission_instruction Index64
  ((8%nat,AdmissionScalar (Integer W32))::transport_facts)
  (FloatingInstruction 9 (FloatSelect Binary32) [8%nat;5%nat;5%nat])=None.
Proof. reflexivity. Qed.
Example fp_out_of_bounds_rejected : check_admission_instruction Index64
  ((6%nat,AdmissionIndex 0 5)::transport_facts) (LoadInstruction 7 0 [6%nat])=None.
Proof. reflexivity. Qed.
