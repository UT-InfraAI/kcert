(** Scratch-free GRU serial source. The recurrent candidate gate passes gh
    to the cell unchanged; the cell also reads its gx and the previous h. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding StructuredIR.
From Kcert.Analyses.execution Require Import StructuredEquality.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate.
From Kcert.Analyses.grid Require Import RnnStep RnnSourceRun RnnSourceTemplate RnnSerialTemplate.
Import ListNotations.
Open Scope nat_scope.

Record gru_hidden_indices := {gru_h0_index:nat;gru_out_index:nat}.
Definition gru_hidden_load ids positions h :=
 [rt_add (gru_h0_index positions) (si_sbase ids) (si_cj ids);
  rt_add (gru_out_index positions) (si_pbase ids) (si_cj ids);
  st_choose h (si_first ids) (si_cx0 ids) (si_h0 ids) (gru_h0_index positions)
    (si_cx1 ids) (si_out ids) (gru_out_index positions)].

Definition gru_serial_cell ids positions cell :=
 rs_prepend
 (st_cell_index ids++
  concat (map (fun entry=>st_gate_loads ids (fst entry) (snd entry)) (combine (si_gates ids) (rc_gates cell)))++
  (match rc_h cell with Some h=>gru_hidden_load ids positions h | None=>[] end)++
  concat (map (fun gate=>rg_body gate++[StoreInstruction (si_out ids) (rg_out gate) [si_coi ids]]) (rc_gates cell))++
  rc_body cell++[StoreInstruction (si_out ids) (rc_hout cell) [si_coi ids]])
 (RegionEnd YieldExit []).
Definition gru_serial_kernel ids dims positions cell :=
 rs_prepend (st_root ids dims)
  (RegionDo (st_unit_for ids (si_steps ids) (si_g ids)
    (RegionDo (st_unit_for ids (si_cells ids) (si_ce ids) (gru_serial_cell ids positions cell)) (RegionEnd YieldExit [])))
   (RegionDo (st_unit_for ids (si_cells ids) (si_he ids) (st_hn_body ids)) (RegionEnd ReturnExit []))).

Definition gru_passthroughb gate := match rg_body gate,rg_gx gate with
 | [],None=>Nat.eqb (rg_out gate) (rg_gh gate) | _,_=>false end.
Definition gru_serial_cell_check ids cell :=
 match si_gates ids,rc_gates cell,rc_gx cell,rc_h cell,rc_c cell,rc_cout cell with
 | [ri;zi;ni],[r;z;n],[(2,gx)],Some _,None,None=>
   st_gate_okb ri r && st_gate_okb zi z && gru_passthroughb n && Nat.eqb (sgi_gx ni) gx &&
   tc_nat_listb (rc_acts cell) (map rg_out [r;z;n]) &&
   rs_closed (rt_cell_scope cell) (rc_body cell) && tc_wf_inb (rc_hout cell) (map rs_result (rc_body cell))
 | _,_,_,_,_,_=>false end.

Definition gru_serial_check ids dims positions cell source :=
 Nat.eqb (rn_gates dims) 3 && rt_dims_okb dims && gru_serial_cell_check ids cell &&
 structured_region_equalb (rs_erase source) (gru_serial_kernel ids dims positions cell).

Lemma gru_gate_passes_recurrent_word : forall hw gate gh gx,
 gru_passthroughb gate=true -> rn_gate_word hw gate gh gx=gh.
Proof.
 intros hw [body id input output] gh gx H;destruct body,input;cbn in H;try discriminate.
 apply Nat.eqb_eq in H;subst output;unfold rn_gate_word,rn_gate_inputs,rs_body_word,rs_opt,rs_bind,rs_word.
 cbn [rg_body rg_gx rg_gh rg_out rs_eval fold_left];unfold rs_update;rewrite Nat.eqb_refl;reflexivity.
Qed.

Lemma gru_cell_leaves_c_word : forall hw cell acts gxs c h,
 rc_cout cell=None -> rn_cell_c hw cell acts gxs c h=c.
Proof. intros;unfold rn_cell_c;rewrite H;reflexivity. Qed.
