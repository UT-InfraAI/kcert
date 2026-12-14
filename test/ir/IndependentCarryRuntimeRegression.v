(** Runtime type checking and defined admission facts have distinct roles. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar FloatingValue RuntimeBinding RuntimeTypes RuntimeStructured StructuredIR SequenceAdmission ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Spec.profiles.a100_v0 Require Import MemoryLayout.
From Kcert.Forms.distribute_carries Require Import CheckedCarryEntry CarryEntryBindings.
From Kcert.Forms.distribute_carries Require Import IndependentCarryReductionEntry IndependentCarrySourceResults IndependentCarryFullEntry.
Import ListNotations.
Open Scope nat_scope.

Example runtime_type_check_alone_accepts_floating_poison:
 runtime_binding_check Index64(FloatingType Binary32)(FloatingBinding(FloatPoison Binary32))=true.
Proof. reflexivity. Qed.
Example actual_floating_admission_excludes_poison:forall iw cfg owner base,
 ~admission_binding_models iw cfg owner base(AdmissionFloating Binary32)(FloatingBinding(FloatPoison Binary32)).
Proof. intros iw cfg owner base[raw[Impossible Valid]];discriminate. Qed.
Example a_reduction_identity_missing_from_the_parent_is_refused:
 forallb(fun id=>entry_identity_memberb id[0;1;2])[1;3]=false.
Proof. reflexivity. Qed.
Example all_reduction_shared_names_must_have_parent_provenance:
 forallb(fun id=>entry_identity_memberb id[0;1;2])[1;2]=true.
Proof. reflexivity. Qed.
Example equal_actual_partial_reads_give_exact_binding_pairs:forall source worker,
 lookup_bindings source[5;9]=Returned[FloatingBinding(FloatBits Binary32 0);FloatingBinding(FloatBits Binary32 2147483648)]->
 lookup_bindings worker[5;9]=Returned[FloatingBinding(FloatBits Binary32 0);FloatingBinding(FloatBits Binary32 2147483648)]->
 Forall(fun pair=>source(fst pair)=worker(snd pair))[(5,5);(9,9)].
Proof. intros;exact(independent_equal_lookups_pairwise[5;9]source worker _ H H0). Qed.
