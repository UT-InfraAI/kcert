(** Build and decode the candidate from the checked three-gate serial body. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From Kcert.Spec.ir Require Import NormalizedDeclarations StructuredIR Scalar.
From Kcert.Analyses.grid Require Import GridStructure RnnStep RnnGruSerialTemplate.
From Kcert.Forms.rnn_persistent Require Import RnnKernel RnnValueIndex RnnEnv RnnGruLink RnnPass RnnPassSerial RnnExtractGru RnnProposalModule RnnSourceRename RnnNormalized.
Import ListNotations.

Definition gru_proposal_module := rnn_proposal_module_with gru_kernel_dims gru_source_names.

Definition gru_serial_pass (p:rnn_serial_proposal) pos source :=
 let kd:=gru_kernel_dims p in let sd:=rsp_sd p in let cell:=rsp_cell p in
 if gru_serial_check (rsp_ids p) sd pos cell source && gru_linkb kd cell &&
    gru_body_checks kd && rnn_geometry_okb kd && persistent_spec_check (rnn_spec kd) &&
    Nat.leb 1 (rn_dirs sd) && Nat.leb (rn_dirs sd) 2
 then Some (rnn_spec kd) else None.

Lemma gru_serial_pass_sound : forall p pos source spec,gru_serial_pass p pos source=Some spec ->
 let kd:=gru_kernel_dims p in let sd:=rsp_sd p in let cell:=rsp_cell p in
 spec=rnn_spec kd /\ persistent_spec_check spec=true /\ rnn_geometry_ok kd /\ rd_lstm kd=false /\
 gru_body_checks kd=true /\ (1<=rn_dirs sd<=2)%nat /\ rnn_layout_for 3 kd sd /\ gru_linkb kd cell=true /\
 gru_serial_check (rsp_ids p) sd pos cell source=true.
Proof.
 intros p pos source spec P kd sd cell;unfold gru_serial_pass in P;fold kd sd cell in P.
 destruct (_ && _)%bool eqn:Tests in P;[|discriminate];injection P as <-.
 repeat rewrite andb_true_iff in Tests;destruct Tests as [[[[[[Src Link] Body] Geo] C] D1] D2].
 apply Nat.leb_le in D1,D2.
 assert (Three:rn_gates sd=3) by (pose proof Src as Test;unfold gru_serial_check in Test;
   repeat rewrite andb_true_iff in Test;apply Nat.eqb_eq;tauto).
 split;[reflexivity|split;[exact C|split;[apply rnn_geometry_okb_sound;exact Geo|split;[reflexivity|]]]].
 split;[exact Body|split;[auto|split;[|auto]]].
 constructor;try reflexivity;assumption.
Qed.

Definition gru_get_proposal body units groups threads :=
 match rnn_extract_gru body units groups threads with
 | Some (_,raw)=>
   match rnn_certify_renamed_body body (gru_source_names (rsp_cell raw)) with
   | Some (exist _ renamed _)=>match rnn_extract_gru renamed units groups threads with
     | Some (pos,p)=>
       match gru_serial_pass p pos renamed with Some _=>Some (raw,renamed,pos,p) | None=>None end
     | None=>None end
   | None=>None end
 | None=>None end.
