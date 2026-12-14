(** Terminal LSTM and GRU layer grid pass, from the checked B3 serial source. The
    proposal carries only U, batch groups, and threads. All tensor extents,
    SSA identities, gate bodies and cell operations come from that source. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.target Require Import Baseline.
From Kcert.Spec.problem Require Import PassInterface.
From Kcert.Framework Require Import SourceFamily SourceLaunch GridSourceStage.
From Kcert.Forms.rnn_persistent Require Import RnnPassSerial RnnSourceRename RnnGridStep RnnExtractSerial RnnProposalModule RnnExtractGru RnnGruGridStep RnnGruProposal RnnGruLink.
Import ListNotations.
Open Scope string_scope.

Definition rnn_serial_grid_propose target source selector schema (before:checked_serial_source target source selector schema)
 (units groups threads:nat) :option (grid_step target source selector schema (SerialSourceStage before)).
Proof.
 pose (sk:=serial_plan_kernel _ _ _ _ (serial_source_plan _ _ _ _ before)).
 pose (body:=decoded_body (decoded_function_region sk)).
 destruct (rnn_extract_serial body units groups threads) as [raw|];[|exact None].
 destruct (rnn_certify_renamed_body body (rnn_source_names (rsp_cell raw))) as [[mapped Transport]|];[|exact None].
 destruct (rnn_extract_serial mapped units groups threads) as [p|];[|exact None].
 destruct (rnn_proposal_module source selector (rsp_cell raw) p) as [second|];[|exact None].
 exact (rnn_certify_mapped_grid_step target source second selector schema (rnn_proposal_shape p) before p mapped Transport).
Defined.

Definition gru_serial_grid_propose target source selector schema (before:checked_serial_source target source selector schema)
 (units groups threads:nat) :option (grid_step target source selector schema (SerialSourceStage before)).
Proof.
 pose (sk:=serial_plan_kernel _ _ _ _ (serial_source_plan _ _ _ _ before)).
 pose (body:=decoded_body (decoded_function_region sk)).
 destruct (rnn_extract_gru body units groups threads) as [[_ raw]|];[|exact None].
 destruct (rnn_certify_renamed_body body (gru_source_names (rsp_cell raw))) as [[mapped Transport]|];[|exact None].
 destruct (rnn_extract_gru mapped units groups threads) as [[pos p]|];[|exact None].
 destruct (gru_proposal_module source selector (rsp_cell raw) p) as [second|];[|exact None].
 exact (gru_certify_mapped_grid_step target source second selector schema (rnn_proposal_shape p) before p pos mapped Transport).
Defined.

Definition rnn_terminal_extension target selector schema :grid_source_extension target selector schema.
Proof.
 refine {|grid_extension_name:="loop.persistent_rnn";grid_extension_version:=1;grid_extension_apply:=_|}.
 intros source checked params;destruct checked as [before|launched];[|exact None].
 (* sm_80 (a100@v0) and sm_90a (h100@v0): the stage holds under the target's grid premise (grid_premise). *)
 destruct (String.eqb (selection_architecture (selected_identity target)) "sm_80" ||
           String.eqb (selection_architecture (selected_identity target)) "sm_90a");[|exact None].
 destruct params as [sites integers strings];destruct sites;[|exact None];destruct strings;[|exact None].
 destruct integers as [|units more];[exact None|].
 destruct more as [|groups more];[exact None|].
 destruct more as [|threads more];[exact None|].
 destruct more;[|exact None].
 destruct ((0<?units)&&(0<?groups)&&(0<?threads)&&(units<=?threads)&&(groups<=?threads)&&(threads<?4096))%Z;[|exact None].
 destruct (rnn_serial_grid_propose target source selector schema before (Z.to_nat units) (Z.to_nat groups) (Z.to_nat threads)) as [step|].
 - exact (Some step).
 - exact (gru_serial_grid_propose target source selector schema before (Z.to_nat units) (Z.to_nat groups) (Z.to_nat threads)).
Defined.
