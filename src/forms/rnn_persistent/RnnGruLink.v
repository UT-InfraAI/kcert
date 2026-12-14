(** The GRU's candidate gate publishes gh directly. Its cell receives
    the separately loaded gx candidate and the previous hidden word. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith Lia.
From Kcert.Spec.target Require Import HardwareArithmetic.
From Kcert.Analyses.grid Require Import RnnStep RnnSourceRun RnnGruSerialTemplate.
From Kcert.Forms.rnn_persistent Require Import RnnKernel RnnIds RnnRun RnnRun2 RnnBody RnnLinkBody RnnLinkCell RnnPass RnnPassSerial RnnExtractSerial.
Import ListNotations.
Open Scope nat_scope.

Definition gru_source_names (cell:rnn_cell) id :=
 if id<?8 then id else
 if opt_eqb (Some id) (rc_h cell) then id_hprev else
 match rc_gx cell with
 | [(_,incoming)]=>if Nat.eqb id incoming then id_bgx else rnn_source_names cell id
 | _=>rnn_source_names cell id end.

Definition gru_kernel_dims (p:rnn_serial_proposal) : RnnKernel.rnn_dims :=
 let sd:=rsp_sd p in let cell:=rsp_cell p in
 let gate:=nth 0 (rc_gates cell) rn_default_gate in
 let gx_b:=rn_dirs sd*(3*rn_hidden sd) in let out_b:=rn_dirs sd*rn_hidden sd in
 {|rd_lstm:=false;rd_hidden:=rn_hidden sd;rd_batch:=rn_batch sd;rd_units:=rsp_units p;
   rd_slices:=rn_slices sd;rd_groups:=rsp_groups p;rd_threads:=rsp_threads p;rd_steps:=rn_steps sd;
   rd_gx_t:=rn_batch sd*gx_b;rd_gx_b:=gx_b;rd_out_t:=rn_batch sd*out_b;rd_out_b:=out_b;
   rd_act:=fun candidate=>if candidate then [] else rename (canon gate) (rg_body gate);
   rd_act_out:=fun candidate=>if candidate then id_gh else canon gate (rg_out gate);
   rd_cell:=rc_body cell;rd_cell_h:=rc_hout cell;rd_cell_c:=0|}.

Definition gru_cell_ins := map id_aval (seq 0 3)++[id_bgx;id_hprev].
Definition gru_body_checks kd :=
 body_checkb (rd_act kd false) [id_gh;id_agx] [rd_act_out kd false] &&
 body_checkb (rd_cell kd) gru_cell_ins [rd_cell_h kd].

Definition gru_linkb kd (cell:rnn_cell) :=
 match rc_gates cell,rc_gx cell with
 | [r;u;n],[(2,gx)]=> negb (rd_lstm kd) && gate_linkb kd 0 r && gate_linkb kd 1 u &&
   gru_passthroughb n && instrs_eqb (rd_act kd true) [] && Nat.eqb (rd_act_out kd true) id_gh &&
   instrs_eqb (rc_body cell) (rd_cell kd) && nats_eqb (rc_acts cell) (map id_aval (seq 0 3)) &&
   Nat.eqb gx id_bgx && opt_eqb (rc_c cell) None && opt_eqb (rc_h cell) (Some id_hprev) &&
   Nat.eqb (rc_hout cell) (rd_cell_h kd) && opt_eqb (rc_cout cell) None
 | _,_=>false end.

Lemma gru_link_fields : forall kd cell,gru_linkb kd cell=true ->
 exists r u n,rc_gates cell=[r;u;n] /\ rd_lstm kd=false /\ gate_link kd 0 r /\ gate_link kd 1 u /\
 gru_passthroughb n=true /\ rd_act kd true=[] /\ rd_act_out kd true=id_gh /\
 rc_body cell=rd_cell kd /\ rc_acts cell=map id_aval (seq 0 3) /\ rc_gx cell=[(2,id_bgx)] /\
 rc_c cell=None /\ rc_h cell=Some id_hprev /\ rc_hout cell=rd_cell_h kd /\ rc_cout cell=None.
Proof.
 intros kd cell;unfold gru_linkb;destruct (rc_gates cell) as [|r [|u [|n [|x xs]]]] eqn:G;try discriminate.
 destruct (rc_gx cell) as [|[i id] tail] eqn:X;try discriminate;destruct i as [|[|[|i]]];try discriminate;
 destruct tail;try discriminate;intros E;repeat rewrite andb_true_iff in E.
 destruct E as [[[[[[[[[[[[L A] B] C] D] F] I] J] K] M] N] O] P].
 apply negb_true_iff in L;apply Nat.eqb_eq in K;subst id.
 exists r,u,n;repeat first [assumption|reflexivity|split|apply gate_linkb_sound;assumption|apply instrs_eqb_sound;assumption|
   apply nats_eqb_sound;assumption|apply Nat.eqb_eq;assumption|apply opt_eqb_sound;assumption].
Qed.

Lemma gru_cell_word_link : forall hw kd cell acts gxs c h,gru_linkb kd cell=true -> length acts=3 ->
 rn_cell_h hw cell acts gxs c h=bd_body_word hw (rd_cell kd)
   (combine gru_cell_ins (acts++[gxs 2;h])) (rd_cell_h kd) /\ rn_cell_c hw cell acts gxs c h=c.
Proof.
 intros hw kd cell acts gxs c h Link Len.
 destruct (gru_link_fields _ _ Link) as (r & u & n & _ & _ & _ & _ & _ & _ & _ & Body & Acts & X & C & H & Out & Cout).
 split;[|apply gru_cell_leaves_c_word,Cout].
 unfold rn_cell_h,rn_cell_inputs;rewrite Body,Acts,X,C,H,Out,<-bd_body_word_link.
 destruct acts as [|a [|b [|d [|q l]]]];try discriminate;reflexivity.
Qed.

Lemma gru_gate_word_link : forall hw kd cell g gh gx,gru_linkb kd cell=true -> gru_body_checks kd=true ->
 g<3 -> word_valid gh -> word_valid gx ->
 rn_gate_word hw (nth g (rc_gates cell) rn_default_gate) gh gx =
 bd_body_word hw (rd_act kd (Nat.eqb g 2)) (combine [id_gh;id_agx] [gh;gx]) (rd_act_out kd (Nat.eqb g 2)).
Proof.
 intros hw kd cell g gh gx Link Checks G Vh Vx.
 destruct (gru_link_fields _ _ Link) as (r & u & n & Gates & _ & R & U & N & A & O & _).
 rewrite Gates;destruct (Nat.eq_dec g 2) as [->|Other].
 - cbn [nth Nat.eqb];rewrite (gru_gate_passes_recurrent_word _ _ _ _ N),A,O.
   unfold bd_body_word,bd_word,bd_bind;cbn [combine bd_eval fold_left];reflexivity.
 - assert (G2:(g=?2)=false) by (apply Nat.eqb_neq;exact Other).
   assert (L:gate_link kd g (nth g [r;u;n] rn_default_gate)) by (destruct g as [|[|g]];[exact R|exact U|lia]).
   destruct L as [f [Eb [Eh [Ex [Eo Inj]]]]];rewrite G2 in *.
   unfold gru_body_checks in Checks;apply andb_true_iff in Checks as [Body _].
   destruct (body_checkb_ok hw _ _ _ Body) as [Closed [Distinct [_ [_ [Outs Evals]]]]].
   unfold rn_gate_word,rn_gate_inputs,rs_opt;rewrite Eb,Eh,Ex,Eo,<-bd_body_word_link.
   change [(f id_gh,gh);(f id_agx,gx)] with (combine (map f [id_gh;id_agx]) [gh;gx]).
   apply rename_body_word;[exact Closed|exact Distinct|reflexivity|exact Inj|apply Outs;left;reflexivity|].
   destruct (Evals [gh;gx] eq_refl ltac:(intros w [<-|[<-|[]]];assumption)) as [e [E _]];exists e;exact E.
Qed.
