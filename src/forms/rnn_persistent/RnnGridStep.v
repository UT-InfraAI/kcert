(** An executable terminal step. Every condition concerns source syntax, the
    input schema, the selected target, launch shape, or the intake witness. *)
From Kcert.Analyses.base Require Import Deciders.
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeTypes StaticTypes RuntimeBinding StructuredIR NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.target Require Import Launch Baseline GridBarrier.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref KernelArguments StaticAttributions AttributedInvocation
 LaunchContext Interleaving CompactParticipants NormalizedInvocation.
From Kcert.Spec.problem Require Import InputContract GridSourceRefinement.
From Kcert.Spec.contract Require Import SourceGuarantee.
From Kcert.Analyses.execution Require Import StructuredEquality.
From Kcert.Analyses.grid Require Import RnnStep GridStructure.
From Kcert.Analyses.correspondence Require Import SourceOwnedScratch.
From Kcert.Framework Require Import SourceInputContract SourceFamily SourcePass SourceLaunch GridSourceStage.
From Kcert.Forms.rnn_persistent Require Import RnnKernel RnnFootPairs RnnPassSerial RnnCallerBytes RnnFinalLaunch
 RnnSourceRename RnnInvocationAdmission RnnStageSchema RnnScratchRebase RnnRebasedLaunch RnnGridAdmission RnnGridRefinement.
Import ListNotations.
Open Scope Z_scope.

Definition rnn_attribution_dec (a b:static_attribution) : {a=b}+{a<>b}.
Proof. kdec. Defined.
Definition rnn_parameters_dec (a b:list (nat*runtime_type)) : {a=b}+{a<>b}.
Proof. kdec. Defined.

Definition rnn_index64_dec (iw:index_width):{iw=Index64}+{iw<>Index64}.
Proof. decide equality. Defined.

Definition rnn_target_alignb cfg:=forallb (fun w=>Z.eqb (config_alignment cfg w) (Z.of_nat (storage_bytes w)))
 [Store8;Store16;Store32;Store64].
Lemma rnn_target_alignb_sound : forall cfg,rnn_target_alignb cfg=true -> rnn_natural_alignment cfg.
Proof. intros cfg A;unfold rnn_target_alignb in A;rewrite forallb_forall in A;intros w;apply Z.eqb_eq,A;destruct w;cbn;auto. Qed.

Definition rnn_shared_slotsb grid ext := forallb (fun k=>
 if in_dec rnn_attribution_dec (rnn_shared_attribution k (ext k)) (decoded_function_attributions grid)
 then (4*ext k<?scalar_half Index64 Index)%Z else false) shared_ids.
Lemma rnn_shared_slotsb_sound : forall grid ext,rnn_shared_slotsb grid ext=true ->
 forall k,In k shared_ids -> In (rnn_shared_attribution k (ext k)) (decoded_function_attributions grid) /\
 4*ext k<scalar_half Index64 Index.
Proof. intros grid ext Check;unfold rnn_shared_slotsb in Check;rewrite forallb_forall in Check;intros k K;specialize (Check k K).
 destruct (in_dec _ _ _);[split;[assumption|apply Z.ltb_lt;exact Check]|discriminate]. Qed.

(** The source extents may contain millions of words. Convert the individual
    dimensions before multiplying to keep the executable check proportional
    to the sizes of the dimensions. *)
Definition rnn_serial_extent_binary sd (k:nat) : Z :=
 let D:=Z.of_nat (rn_dirs sd) in let N:=Z.of_nat (rn_rows sd) in
 let H:=Z.of_nat (rn_hidden sd) in let T:=Z.of_nat (rn_steps sd) in
 let B:=Z.of_nat (rn_batch sd) in
 match k with 0%nat=>D*N*H | 1%nat=>D*N | 2%nat=>T*B*D*N | 5%nat=>T*B*D*H | _=>D*B*H end.

Lemma rnn_serial_extent_binary_exact : forall sd k,
 rnn_serial_extent_binary sd k=Z.of_nat (rnn_serial_extent sd k).
Proof.
 intros sd [|[|[|[|[|[|k]]]]]];unfold rnn_serial_extent_binary,rnn_serial_extent;
 repeat rewrite Nat2Z.inj_mul;reflexivity.
Qed.

Definition rnn_certify_mapped_grid_step target first (second:normalized_module) selector schema (shape:launch_shape)
 (before:checked_serial_source target first selector schema) (p:rnn_serial_proposal)
 (renamed:structured_region)
 (Transport:rnn_body_transport (decoded_body (decoded_function_region (serial_plan_kernel _ _ _ _ (serial_source_plan _ _ _ _ before)))) renamed)
 :option (grid_step target first selector schema (SerialSourceStage before)).
Proof.
 pose (sk:=serial_plan_kernel _ _ _ _ (serial_source_plan _ _ _ _ before)).
 pose (kd:=rnn_serial_dims p);pose (sd:=rsp_sd p);pose (dirs:=rn_dirs sd);pose (ext:=rnn_ext kd dirs).
 pose (w:=serial_plan_witness _ _ _ _ (serial_source_plan _ _ _ _ before)).
 pose (input:=serial_input (contract_witness_values _ _ _ _ w) (contract_witness_entries _ _ _ _ w)).
 destruct (rnn_serial_invocation_pass p renamed input) as [spec|] eqn:Inv;[|exact None].
 destruct (proj1 (rnn_serial_invocation_admitted _ _ _ _) Inv) as [_ Pass].
 destruct (certify_owned_candidate_plan (baseline_settings target shape) second selector) as [plan|];[|exact None].
 pose (grid:=owned_candidate_kernel _ _ _ plan).
 destruct (rnn_parameters_dec (decoded_function_parameters grid) (decoded_function_parameters sk)) as [Signature|];[|exact None].
 destruct (check_target_program target (decoded_body (decoded_function_region grid)) (decoded_function_parameters grid)
  (decoded_function_attributions grid)) eqn:Target;[|exact None].
 destruct (structured_region_eq_dec (decoded_body (decoded_function_region grid)) (persistent_body spec)) as [Body|];[|exact None].
 destruct (rnn_index64_dec (source_contract_index target)) as [Width|];[|exact None].
 destruct (rnn_target_alignb (source_contract_memory target)) eqn:Align;[|exact None].
 destruct (list_eq_dec Nat.eq_dec (map fst (decoded_function_parameters sk)) global_ids) as [IDs|];[|exact None].
 destruct (list_eq_dec Nat.eq_dec (rnn_serial_argument_ids (rsp_ids p)) global_ids) as [SerialIDs|];[|exact None].
 destruct (list_eq_dec Nat.eq_dec (map attribution_identity (decoded_function_attributions grid)) shared_ids) as [Attrs|];[|exact None].
 destruct (rnn_stage_schema_check true (map snd (decoded_function_parameters sk)) schema ext) eqn:Schema;[|exact None].
 destruct (forallb (fun k=>Z.eqb (ext k) (rnn_serial_extent_binary sd k)) global_ids) eqn:Sizes;[|exact None].
 destruct (rnn_shared_slotsb grid ext) eqn:Shared;[|exact None].
 destruct (Z.eq_dec (dim_x (launch_block shape)) (z (rd_threads kd))) as [BX|];[|exact None].
 destruct (Z_lt_dec 0 (z (rd_threads kd))) as [Positive|];[|exact None].
 destruct (Z.eq_dec (dim_y (launch_block shape)) 1) as [BY|];[|exact None].
 destruct (Z.eq_dec (dim_z (launch_block shape)) 1) as [BZ|];[|exact None].
 destruct (Z.eq_dec (dim_x (launch_grid shape)) (z dirs*z (rd_hidden kd/rd_units kd))) as [GX|];[|exact None].
 pose (admission:=rnn_owned_grid_admission _ _ _ _ _ _ before plan Signature Target).
 refine (Some (@Build_grid_step target first selector schema (SerialSourceStage before) second admission (eq_sym Signature) _)).
 eapply (rnn_mapped_grid_stage_refines target first second selector schema before (rnn_grid_plan shape) p spec
 (owned_candidate_module _ _ _ plan) grid renamed Transport Pass (owned_candidate_decode _ _ _ plan) (owned_candidate_selected _ _ _ plan) Body Width).
 - apply rnn_target_alignb_sound;exact Align.
 - exact IDs.
 - rewrite Signature;exact IDs.
 - exact SerialIDs.
 - exact Attrs.
 - exact Schema.
 - rewrite forallb_forall in Sizes;intros k K;rewrite <-rnn_serial_extent_binary_exact;apply Z.eqb_eq,Sizes;exact K.
 - apply rnn_shared_slotsb_sound;exact Shared.
 - exact BX.
 - exact Positive.
 - exact BY.
 - exact BZ.
 - exact GX.
Defined.

Definition rnn_certify_grid_step target first (second:normalized_module) selector schema (shape:launch_shape)
 (before:checked_serial_source target first selector schema) (p:rnn_serial_proposal)
 :option (grid_step target first selector schema (SerialSourceStage before)) :=
 rnn_certify_mapped_grid_step target first second selector schema shape before p _ (rnn_body_transport_id _).
