(** Read a B3 LSTM proposal from the decoded serial source. Positions follow
    RnnSerialTemplate's root, cell prefix and two carried folds. The pass later
    checks the entire proposed template against the source. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Arith.PeanoNat.
From Kcert.Spec.ir Require Import Scalar ScalarOps StructuredIR.
From Kcert.Analyses.grid Require Import RnnStep RnnSerialTemplate.
From Kcert.Forms.rnn_persistent Require Import RnnPass RnnPassSerial RnnKernel.
Import ListNotations.
Open Scope nat_scope.

Fixpoint rnn_region_list region:=match region with
 | RegionDo head tail=>head::rnn_region_list tail | RegionEnd _ _=>[] end.
Definition rnn_at (code:list structured_instruction) pos:=nth pos code (UnsupportedInstruction EmptyString).
Definition rnn_result i:=match i with
 | ScalarInstruction id _ _ | FloatingInstruction id _ _ | LoadInstruction id _ _=>id
 | ForInstruction _ _ _ _ _ _ [id] _ _ | IfInstruction _ [id] _ _ _=>id
 | _=>0 end.
Definition rnn_id code pos:=rnn_result (rnn_at code pos).
Definition rnn_value code pos:=match rnn_at code pos with
 | ScalarInstruction _ op []=>match scalar_instruction op with Constant z=>Z.to_nat z | _=>0 end
 | _=>0 end.

Fixpoint rnn_take_store code : option (list structured_instruction*nat*list structured_instruction) :=
 match code with
 | []=>None
 | StoreInstruction _ value _::rest=>Some ([],value,rest)
 | head::rest=>match rnn_take_store rest with Some (prefix,value,tail)=>Some (head::prefix,value,tail) | None=>None end end.

Definition rnn_gate_fields offset code : option (serial_gate_ids*nat) :=
 match rnn_at code 3 with
 | ForInstruction _ _ _ q [acc] _ [total] _ qregion=>
   let qs:=rnn_region_list qregion in
   match rnn_at qs 4 with
   | ForInstruction _ _ _ k [a] _ [dot] _ kregion=>
    let ks:=rnn_region_list kregion in
    match rnn_at ks 4 with
    | IfInstruction _ [hv] _ yes no=>
      Some ({|sgi_offset:=offset;sgi_hj:=rnn_id code 0;sgi_m:=rnn_id code 1;sgi_wrow:=rnn_id code 2;
       sgi_total:=total;sgi_bv:=rnn_id code 4;sgi_gxi:=rnn_id code 6;sgi_gx:=rnn_id code 7;
       sgi_q:=q;sgi_acc:=acc;sgi_qk:=rnn_id qs 0;sgi_wb:=rnn_id qs 1;sgi_s0:=rnn_id qs 2;sgi_s1:=rnn_id qs 3;
       sgi_dot:=dot;sgi_nacc:=rnn_id qs 5;sgi_k:=k;sgi_a:=a;sgi_wi:=rnn_id ks 0;sgi_i0:=rnn_id ks 1;
       sgi_i1:=rnn_id ks 2;sgi_wv:=rnn_id ks 3;sgi_hv:=hv;sgi_x0:=rnn_id (rnn_region_list yes) 0;
       sgi_x1:=rnn_id (rnn_region_list no) 0;sgi_next:=rnn_id ks 5|},rnn_id code 5)
    | _=>None end
   | _=>None end
 | _=>None end.

Fixpoint rnn_read_gates offsets loads actions : option (list serial_gate_ids*list rnn_gate*list structured_instruction) :=
 match offsets with
 | []=>Some ([],[],actions)
 | off::rest=>match rnn_gate_fields off loads,rnn_take_store actions with
   | Some (fields,gh),Some (body,out,following)=>
     match rnn_read_gates rest (skipn 8 loads) following with
     | Some (ids,gates,cell)=>Some (fields::ids,{|rg_gh:=gh;rg_gx:=Some (sgi_gx fields);rg_body:=body;rg_out:=out|}::gates,cell)
     | None=>None end
   | _,_=>None end end.

Definition rnn_serial_fields_with_zero (root index last:list structured_instruction) fzero g ce he cx0 cx1 gate_ids : serial_ids :=
 {|si_w:=0;si_bias:=1;si_gx:=2;si_h0:=3;si_c0:=4;si_out:=5;si_cn:=6;si_hn:=7;
 si_zero:=rnn_id root 0;si_one:=rnn_id root 1;si_ks:=rnn_id root 2;si_slices:=rnn_id root 3;
 si_batch:=rnn_id root 4;si_hidden:=rnn_id root 5;si_rows:=rnn_id root 6;si_dirs:=rnn_id root 7;
 si_last:=rnn_id root 8;si_steps:=rnn_id root 9;si_cells:=rnn_id root 10;si_fzero:=fzero;si_g:=g;si_ce:=ce;
 si_cj:=rnn_id index 0;si_cr:=rnn_id index 1;si_cb:=rnn_id index 2;si_cd:=rnn_id index 3;si_crv:=rnn_id index 4;
 si_cz:=rnn_id index 5;si_ct:=rnn_id index 6;si_gl:=rnn_id index 7;si_gm:=rnn_id index 8;si_pv:=rnn_id index 9;
 si_tp:=rnn_id index 10;si_first:=rnn_id index 11;si_co1:=rnn_id index 12;si_co2:=rnn_id index 13;
 si_co3:=rnn_id index 14;si_co4:=rnn_id index 15;si_co5:=rnn_id index 16;si_coi:=rnn_id index 17;
 si_cgxb:=rnn_id index 18;si_cdn:=rnn_id index 19;si_sb1:=rnn_id index 20;si_sb2:=rnn_id index 21;
 si_sbase:=rnn_id index 22;si_p1:=rnn_id index 23;si_p2:=rnn_id index 24;si_p3:=rnn_id index 25;si_p4:=rnn_id index 26;
 si_pbase:=rnn_id index 27;si_cx0:=cx0;si_cx1:=cx1;si_he:=he;si_hj:=rnn_id last 0;si_hr:=rnn_id last 1;
 si_hb:=rnn_id last 2;si_hd:=rnn_id last 3;si_hz:=rnn_id last 4;si_ht:=rnn_id last 5;si_h1:=rnn_id last 6;
 si_h2:=rnn_id last 7;si_h3:=rnn_id last 8;si_h4:=rnn_id last 9;si_h5:=rnn_id last 10;si_hi:=rnn_id last 11;
 si_hv:=rnn_id last 12;si_gates:=gate_ids|}.

Definition rnn_serial_fields (root index last:list structured_instruction) :=
 rnn_serial_fields_with_zero root index last (rnn_id root 15).

Definition rnn_extract_serial region units groups threads : option rnn_serial_proposal :=
 let root:=rnn_region_list region in
 match rnn_at root 16,rnn_at root 17 with
 | ForInstruction _ _ _ g [] [] [] [] (RegionDo (ForInstruction _ _ _ ce [] [] [] [] body) (RegionEnd _ [])),
   ForInstruction _ _ _ he [] [] [] [] hn=>
   let index:=rnn_region_list body in
   match rnn_at index 60 with
   | IfInstruction _ [c] _ yes no=>
    match rnn_read_gates (map (rnn_id root) [11;12;13;14]) (skipn 28 index) (skipn 61 index) with
    | Some (gate_ids,gates,cellcode)=>match rnn_take_store cellcode with
      | Some (cell,hout,[StoreInstruction _ cout _])=>
       let ids:=rnn_serial_fields root index (rnn_region_list hn) g ce he (rnn_id (rnn_region_list yes) 0)
        (rnn_id (rnn_region_list no) 0) gate_ids in
       Some {|rsp_ids:=ids;rsp_sd:={|rn_gates:=4;rn_hidden:=rnn_value root 5;rn_batch:=rnn_value root 4;
         rn_slices:=rnn_value root 3;rn_steps:=rnn_value root 9;rn_dirs:=rnn_value root 7|};
        rsp_cell:={|rc_gates:=gates;rc_body:=cell;rc_acts:=map rg_out gates;rc_gx:=[];rc_c:=Some c;rc_h:=None;
         rc_hout:=hout;rc_cout:=Some cout|};rsp_units:=units;rsp_groups:=groups;rsp_threads:=threads|}
      | _=>None end
    | _=>None end
   | _=>None end
 | _,_=>None end.

Definition rnn_source_names (cell:rnn_cell) id :=
 if id<?8 then id else
 match index_of id (rc_acts cell) with
 | Some gate=>id_aval gate
 | None=>if opt_eqb (Some id) (rc_c cell) then id_cold else
   match index_of id (map rnn_result (rc_body cell)) with
   | Some position=>body_id (S position)
   | None=>fam 11 id end end.
