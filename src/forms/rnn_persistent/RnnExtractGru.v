(** Recover a three-gate layer from the actual decoded source. The final
    recognizer compares every operation against the complete GRU template. *)
From Stdlib Require Import Lists.List Bool.Bool.
From Kcert.Spec.ir Require Import StructuredIR.
From Kcert.Analyses.grid Require Import RnnStep RnnGruSerialTemplate RnnSerialTemplate.
From Kcert.Forms.rnn_persistent Require Import RnnPassSerial RnnExtractSerial.
Import ListNotations.

Definition rnn_extract_gru source units groups threads : option (gru_hidden_indices*rnn_serial_proposal) :=
 let root:=rnn_region_list source in
 match rnn_at root 15,rnn_at root 16 with
 | ForInstruction _ _ _ g [] [] [] [] (RegionDo (ForInstruction _ _ _ ce [] [] [] [] body) (RegionEnd _ [])),
   ForInstruction _ _ _ he [] [] [] [] hn=>
   let index:=rnn_region_list body in
   match rnn_at index 54 with
   | IfInstruction _ [h] _ yes no=>
     match rnn_read_gates (map (rnn_id root) [11;12;13]) (skipn 28 index) (skipn 55 index) with
     | Some (([ri;zi;ni] as gate_ids),[r;z;n],cellcode)=>
       match rnn_take_store cellcode with
       | Some (cell,hout,[])=>
         let gates:=[r;z;{|rg_gh:=rg_gh n;rg_gx:=None;rg_body:=rg_body n;rg_out:=rg_out n|}] in
         let ids:=rnn_serial_fields_with_zero root index (rnn_region_list hn) (rnn_id root 14)
           g ce he (rnn_id (rnn_region_list yes) 0) (rnn_id (rnn_region_list no) 0) gate_ids in
         let sd:={|rn_gates:=3;rn_hidden:=rnn_value root 5;rn_batch:=rnn_value root 4;
                   rn_slices:=rnn_value root 3;rn_steps:=rnn_value root 9;rn_dirs:=rnn_value root 7|} in
         let c:={|rc_gates:=gates;rc_body:=cell;rc_acts:=map rg_out gates;rc_gx:=[(2,sgi_gx ni)];
                  rc_c:=None;rc_h:=Some h;rc_hout:=hout;rc_cout:=None|} in
         let positions:={|gru_h0_index:=rnn_id index 52;gru_out_index:=rnn_id index 53|} in
         if gru_serial_check ids sd positions c source then
           Some (positions,{|rsp_ids:=ids;rsp_sd:=sd;rsp_cell:=c;rsp_units:=units;
                             rsp_groups:=groups;rsp_threads:=threads|}) else None
       | _=>None end
     | _=>None end
   | _=>None end
 | _,_=>None end.
