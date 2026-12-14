(** A device outcome of the selected persistent body supplies a concrete machine
    run on private aligned scratch, with the original observable final memory. *)
From Stdlib Require Import Lists.List.
From Kcert.Spec.ir Require Import StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory Interleaving Barrier GridRelease.
From Kcert.Spec.target Require Import GridBarrier.
From Kcert.Analyses.grid Require Import GridStructure GridInit.
From Kcert.Forms.rnn_persistent Require Import RnnPassSerial RnnPreparedCaller RnnScratchRebase.

Definition rnn_launch_memory (initial:byte_memory) : byte_memory := fun id=>option_map rnn_aligned_allocation (initial id).

Theorem rnn_checked_launch_run : forall device,grid_barrier_conformance device ->
 forall spec,persistent_spec_check spec=true ->
 forall launch initial final,grid_launch_body launch=persistent_body spec ->
 rnn_natural_alignment (settings_memory (grid_launch_settings launch)) ->
 grid_runtime_contract launch initial -> device launch initial final ->
 let aligned:=rnn_launch_memory initial in
 rnn_rebased_memory initial aligned /\ grid_runtime_contract launch aligned /\
 launch_ready (grid_launch_settings launch) (grid_launch_capabilities launch) (grid_launch_participants launch) /\
 rnn_grid_machine_outcome launch aligned final.
Proof.
 intros device P1 spec Checked launch initial final Body Align Contract Run aligned.
 assert (Rel:rnn_rebased_memory initial aligned) by (intros id;reflexivity).
 pose proof (grid_structure_launch_ok _ _ _ Checked Body Contract) as Launch.
 pose proof (rnn_device_on_rebased_scratch _ P1 _ _ _ _ Align Rel Launch Run) as Actual.
 split;[exact Rel|split;[eapply rnn_rebased_grid_contract;eassumption|split;[|exact Actual]]].
 destruct Actual as [schedule[state[Exec _]]];eapply rnn_returned_grid_ready;exact Exec.
Qed.

Theorem rnn_actual_launch_run : forall device,grid_barrier_conformance device ->
 forall proposal source spec,rnn_serial_pass proposal source=Some spec ->
 forall launch initial final,grid_launch_body launch=persistent_body spec ->
 rnn_natural_alignment (settings_memory (grid_launch_settings launch)) ->
 grid_runtime_contract launch initial -> device launch initial final ->
 let aligned:=rnn_launch_memory initial in
 rnn_rebased_memory initial aligned /\ grid_runtime_contract launch aligned /\
 launch_ready (grid_launch_settings launch) (grid_launch_capabilities launch) (grid_launch_participants launch) /\
 rnn_grid_machine_outcome launch aligned final.
Proof.
 intros device P1 p source spec Pass;destruct (rnn_serial_pass_sound _ _ _ Pass) as [_ [Checked _]].
 exact (rnn_checked_launch_run device P1 spec Checked).
Qed.
