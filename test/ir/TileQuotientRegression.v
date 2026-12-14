(** Quotient factoring accepts a checked tile and rejects invalid premises. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding StructuredIR SequenceAdmission.
From Kcert.Spec.target Require Import Launch.
From Kcert.Analyses Require Import tiling.TileQuotientLocal contextual.ContextualAdmission.
From Kcert.Forms.loop_tile_ordered Require Import Decoded.
From Kcert.Forms.tile_quotient Require Import Checked.
Import ListNotations.
Open Scope Z_scope.
Definition shape:launch_shape:={|launch_grid:={|dim_x:=1;dim_y:=1;dim_z:=1|};launch_block:={|dim_x:=32;dim_y:=1;dim_z:=1|}|}.
Definition facts:admission_facts:=[(0%nat,AdmissionIndex 0 32);(1%nat,AdmissionIndex 0 4097);(2%nat,AdmissionIndex 32 33);
 (5%nat,AdmissionIndex 0 1);(7%nat,AdmissionIndex 128 129)].
Definition raw:=ForInstruction 0 1 2 3[4]%nat[5]%nat[6]%nat[ScalarType Index]
 (RegionDo(ScalarInstruction 8 tile_quotient_operation[3;7]%nat)(RegionEnd YieldExit[8]%nat)).
Definition old:=ordered_tile_runtime_instruction 100 4 32 raw.
Definition next:=factored_tile_runtime_instruction 100 7 4 32 raw.
Definition checked use_facts width stride divisor candidate:=match old,candidate with
 |Some before,Some after=>match certify_tile_quotient_local Index64(launch_context_scope shape)use_facts width stride divisor
 (certify_contextual_launch_instruction Index64 shape)before after with Some _=>true|None=>false end|_,_=>false end.
Example accepts_checked_quotient:checked facts 4 32 7 next=true.
Proof. vm_compute;reflexivity. Qed.
Example refuses_wrong_width:checked facts 8 32 7 next=false.
Proof. vm_compute;reflexivity. Qed.
Example refuses_wrong_stride:checked facts 4 16 7 next=false.
Proof. vm_compute;reflexivity. Qed.
Example refuses_wrong_divisor:checked facts 4 32 2 next=false.
Proof. vm_compute;reflexivity. Qed.
Example refuses_changed_divisor_range:checked((7%nat,AdmissionIndex 127 129)::facts)4 32 7 next=false.
Proof. vm_compute;reflexivity. Qed.
Example refuses_unfactored_candidate:checked facts 4 32 7 old=false.
Proof. vm_compute;reflexivity. Qed.
Example refuses_untiled_source:tile_quotient_recover raw=None.
Proof. vm_compute;reflexivity. Qed.
