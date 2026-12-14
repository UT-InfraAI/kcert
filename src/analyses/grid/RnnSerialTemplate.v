(** * The scratch-free RNN layer source and its check (M11, user decision 2026-11-19: B3).

    One layer as one serial source whose parameters are exactly the grid kernel's eight views
    (w, bias, gx, h0, c0, out, cn, hn): no source scratch, so every caller allocation the source
    writes is an output the kernel also writes.

    root index constants, [+0.0];
    for g < T {
      for e < dirs*B*H {                                                       (cell)
        j = e mod H; r = e / H; b = r mod B; d = r / B;
        t = select(d == 0, g, (T-1) - g); gm = (g + (T-1)) mod T;
        tp = select(d == 0, gm, (T-1) - gm); first = (g == 0);
        orow = (t*B + b)*dirs + d; coi = orow*H + j; cgxb = orow*N; cdn = d*N;
        sbase = (d*B + b)*H; pbase = ((tp*B + b)*dirs + d)*H;
        per gate i: m = d*N + i*H + j; wrow = m*H;
          total = for q < S iter_args(acc = +0.0) {
            wb = wrow + q*KS; s0 = sbase + q*KS; s1 = pbase + q*KS;
            dot = for k < KS iter_args(a = +0.0) {
              hv = if first { h0[s0 + k] } else { out[s1 + k] };
              fma(W[wb + k], hv, a) };
            acc + dot };
          gh_i = total + b_hh[m]; gx_i = gx[cgxb + i*H + j];
        c = if first { c0[e] } else { cn[e] };
        per gate i: its body, then out[coi] = act_i; the cell body;
        out[coi] = h'; cn[e] = c' } }
    for e < dirs*B*H {                                                         (h_n)
      j, b, d as above; t = select(d == 0, T-1, 0); hn[e] = out[((t*B + b)*dirs + d)*H + j] }

    The words are those of [rn_run] (RnnStep.v): the k-ascending FMA chain from +0 per slice
    ([rn_partial]), the slice sum from +0 then [+ b_hh] ([rn_gh]), the gate and cell bodies of
    the cell record. The h of step g is h0 (g = 0) or the out row of step g-1; the c of step g
    is c0 (g = 0) or cn. LSTM form ([rt_lstm cell = true]).

    Each activation is stored once into out[coi] (as M10 stored it in place into gh): a store
    accepts only a valid FP32 word, so the activation is a word, as the cell body's inputs
    need; h' overwrites that position. No read of step g touches row t of step g. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps RuntimeTypes RuntimeBinding StructuredIR FloatingBits FloatingCompute FloatingOps.
From Kcert.Analyses.execution Require Import StructuredEquality.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate.
From Kcert.Analyses.grid Require Import RnnStep RnnSourceRun RnnSourceTemplate.
Import ListNotations.
Open Scope nat_scope.

(** Per gate: index identities, the two folds, the bias and gx loads. *)
Record serial_gate_ids := {
  sgi_offset:nat; sgi_hj:nat; sgi_m:nat; sgi_wrow:nat; sgi_total:nat; sgi_bv:nat; sgi_gxi:nat; sgi_gx:nat;
  sgi_q:nat; sgi_acc:nat; sgi_qk:nat; sgi_wb:nat; sgi_s0:nat; sgi_s1:nat; sgi_dot:nat; sgi_nacc:nat;
  sgi_k:nat; sgi_a:nat; sgi_wi:nat; sgi_i0:nat; sgi_i1:nat; sgi_wv:nat; sgi_hv:nat; sgi_x0:nat; sgi_x1:nat; sgi_next:nat}.

Record serial_ids := {
  si_w:nat; si_bias:nat; si_gx:nat; si_h0:nat; si_c0:nat; si_out:nat; si_cn:nat; si_hn:nat;
  si_zero:nat; si_one:nat; si_ks:nat; si_slices:nat; si_batch:nat; si_hidden:nat; si_rows:nat; si_dirs:nat;
  si_last:nat; si_steps:nat; si_cells:nat; si_fzero:nat;
  si_g:nat;
  si_ce:nat; si_cj:nat; si_cr:nat; si_cb:nat; si_cd:nat; si_crv:nat; si_cz:nat; si_ct:nat;
  si_gl:nat; si_gm:nat; si_pv:nat; si_tp:nat; si_first:nat;
  si_co1:nat; si_co2:nat; si_co3:nat; si_co4:nat; si_co5:nat; si_coi:nat; si_cgxb:nat; si_cdn:nat;
  si_sb1:nat; si_sb2:nat; si_sbase:nat; si_p1:nat; si_p2:nat; si_p3:nat; si_p4:nat; si_pbase:nat;
  si_cx0:nat; si_cx1:nat;
  si_he:nat; si_hj:nat; si_hr:nat; si_hb:nat; si_hd:nat; si_hz:nat; si_ht:nat;
  si_h1:nat; si_h2:nat; si_h3:nat; si_h4:nat; si_h5:nat; si_hi:nat; si_hv:nat;
  si_gates:list serial_gate_ids}.

Section Template.
Variable ids:serial_ids.
Variable dims:rnn_dims.
Variable cell:rnn_cell.
Local Notation H:=(rn_hidden dims).
Local Notation B:=(rn_batch dims).
Local Notation S:=(rn_slices dims).
Local Notation N:=(rn_rows dims).
Local Notation D:=(rn_dirs dims).
Local Notation KS:=(rn_ks dims).

Definition st_constants : list (nat*nat) :=
  [(si_zero ids,0);(si_one ids,1);(si_ks ids,KS);(si_slices ids,S);(si_batch ids,B);(si_hidden ids,H);(si_rows ids,N);
   (si_dirs ids,D);(si_last ids,rn_steps dims-1);(si_steps ids,rn_steps dims);(si_cells ids,D*B*H)]++
  combine (map sgi_offset (si_gates ids)) (map (fun gate=>gate*H) (seq 0 (rn_gates dims))).
Definition st_root :=
  map (fun entry=>rt_const (fst entry) (Z.of_nat (snd entry))) st_constants++
  [FloatingInstruction (si_fzero ids) (FloatConstant Binary32 0%Z) []].

(** [result = if first { view[a] } else { view'[b] }] *)
Definition st_choose result first x0 v0 i0 x1 v1 i1 :=
  IfInstruction first [result] [rt_float]
    (RegionDo (LoadInstruction x0 v0 [i0]) (RegionEnd YieldExit [x0]))
    (RegionDo (LoadInstruction x1 v1 [i1]) (RegionEnd YieldExit [x1])).

Definition st_k_chain (gi:serial_gate_ids) :=
  rs_prepend
    [rt_add (sgi_wi gi) (sgi_wb gi) (sgi_k gi);rt_add (sgi_i0 gi) (sgi_s0 gi) (sgi_k gi);rt_add (sgi_i1 gi) (sgi_s1 gi) (sgi_k gi);
     LoadInstruction (sgi_wv gi) (si_w ids) [sgi_wi gi];
     st_choose (sgi_hv gi) (si_first ids) (sgi_x0 gi) (si_h0 ids) (sgi_i0 gi) (sgi_x1 gi) (si_out ids) (sgi_i1 gi);
     FloatingInstruction (sgi_next gi) (FloatFMA Binary32 NearestEven) [sgi_wv gi;sgi_hv gi;sgi_a gi]]
    (RegionEnd YieldExit [sgi_next gi]).
Definition st_q_chain (gi:serial_gate_ids) :=
  rs_prepend
    [rt_mul (sgi_qk gi) (sgi_q gi) (si_ks ids);rt_add (sgi_wb gi) (sgi_wrow gi) (sgi_qk gi);
     rt_add (sgi_s0 gi) (si_sbase ids) (sgi_qk gi);rt_add (sgi_s1 gi) (si_pbase ids) (sgi_qk gi)]
    (RegionDo (ForInstruction (si_zero ids) (si_ks ids) (si_one ids) (sgi_k gi) [sgi_a gi] [si_fzero ids] [sgi_dot gi] [rt_float]
       (st_k_chain gi))
    (RegionDo (FloatingInstruction (sgi_nacc gi) (FloatBinary Binary32 NearestEven ComputeAdd) [sgi_acc gi;sgi_dot gi])
    (RegionEnd YieldExit [sgi_nacc gi]))).
Definition st_gate_loads (gi:serial_gate_ids) (gate:rnn_gate) :=
  [rt_add (sgi_hj gi) (sgi_offset gi) (si_cj ids);rt_add (sgi_m gi) (si_cdn ids) (sgi_hj gi);
   rt_mul (sgi_wrow gi) (sgi_m gi) (si_hidden ids);
   ForInstruction (si_zero ids) (si_slices ids) (si_one ids) (sgi_q gi) [sgi_acc gi] [si_fzero ids] [sgi_total gi] [rt_float]
     (st_q_chain gi);
   LoadInstruction (sgi_bv gi) (si_bias ids) [sgi_m gi];
   FloatingInstruction (rg_gh gate) (FloatBinary Binary32 NearestEven ComputeAdd) [sgi_total gi;sgi_bv gi];
   rt_add (sgi_gxi gi) (si_cgxb ids) (sgi_hj gi);LoadInstruction (sgi_gx gi) (si_gx ids) [sgi_gxi gi]].

Definition st_cell_index :=
  [rt_rem (si_cj ids) (si_ce ids) (si_hidden ids);rt_div (si_cr ids) (si_ce ids) (si_hidden ids);
   rt_rem (si_cb ids) (si_cr ids) (si_batch ids);rt_div (si_cd ids) (si_cr ids) (si_batch ids);
   rt_sub (si_crv ids) (si_last ids) (si_g ids);ScalarInstruction (si_cz ids) rt_eq [si_cd ids;si_zero ids];
   ScalarInstruction (si_ct ids) rt_select [si_cz ids;si_g ids;si_crv ids];
   rt_add (si_gl ids) (si_g ids) (si_last ids);rt_rem (si_gm ids) (si_gl ids) (si_steps ids);
   rt_sub (si_pv ids) (si_last ids) (si_gm ids);ScalarInstruction (si_tp ids) rt_select [si_cz ids;si_gm ids;si_pv ids];
   ScalarInstruction (si_first ids) rt_eq [si_g ids;si_zero ids];
   rt_mul (si_co1 ids) (si_ct ids) (si_batch ids);rt_add (si_co2 ids) (si_co1 ids) (si_cb ids);
   rt_mul (si_co3 ids) (si_co2 ids) (si_dirs ids);rt_add (si_co4 ids) (si_co3 ids) (si_cd ids);
   rt_mul (si_co5 ids) (si_co4 ids) (si_hidden ids);rt_add (si_coi ids) (si_co5 ids) (si_cj ids);
   rt_mul (si_cgxb ids) (si_co4 ids) (si_rows ids);rt_mul (si_cdn ids) (si_cd ids) (si_rows ids);
   rt_mul (si_sb1 ids) (si_cd ids) (si_batch ids);rt_add (si_sb2 ids) (si_sb1 ids) (si_cb ids);
   rt_mul (si_sbase ids) (si_sb2 ids) (si_hidden ids);
   rt_mul (si_p1 ids) (si_tp ids) (si_batch ids);rt_add (si_p2 ids) (si_p1 ids) (si_cb ids);
   rt_mul (si_p3 ids) (si_p2 ids) (si_dirs ids);rt_add (si_p4 ids) (si_p3 ids) (si_cd ids);
   rt_mul (si_pbase ids) (si_p4 ids) (si_hidden ids)].
Definition st_c_load (c:nat) :=
  [st_choose c (si_first ids) (si_cx0 ids) (si_c0 ids) (si_ce ids) (si_cx1 ids) (si_cn ids) (si_ce ids)].
Definition st_cell_straight :=
  st_cell_index++
  concat (map (fun entry=>st_gate_loads (fst entry) (snd entry)) (combine (si_gates ids) (rc_gates cell)))++
  (match rc_c cell with Some c=>st_c_load c | None=>[] end)++
  concat (map (fun gate=>rg_body gate++[StoreInstruction (si_out ids) (rg_out gate) [si_coi ids]]) (rc_gates cell))++rc_body cell++
  [StoreInstruction (si_out ids) (rc_hout cell) [si_coi ids]]++
  (match rc_cout cell with Some c=>[StoreInstruction (si_cn ids) c [si_ce ids]] | None=>[] end).
Definition st_cell_body := rs_prepend st_cell_straight (RegionEnd YieldExit []).

Definition st_hn_body :=
  rs_prepend
    [rt_rem (si_hj ids) (si_he ids) (si_hidden ids);rt_div (si_hr ids) (si_he ids) (si_hidden ids);
     rt_rem (si_hb ids) (si_hr ids) (si_batch ids);rt_div (si_hd ids) (si_hr ids) (si_batch ids);
     ScalarInstruction (si_hz ids) rt_eq [si_hd ids;si_zero ids];
     ScalarInstruction (si_ht ids) rt_select [si_hz ids;si_last ids;si_zero ids];
     rt_mul (si_h1 ids) (si_ht ids) (si_batch ids);rt_add (si_h2 ids) (si_h1 ids) (si_hb ids);
     rt_mul (si_h3 ids) (si_h2 ids) (si_dirs ids);rt_add (si_h4 ids) (si_h3 ids) (si_hd ids);
     rt_mul (si_h5 ids) (si_h4 ids) (si_hidden ids);rt_add (si_hi ids) (si_h5 ids) (si_hj ids);
     LoadInstruction (si_hv ids) (si_out ids) [si_hi ids];StoreInstruction (si_hn ids) (si_hv ids) [si_he ids]]
    (RegionEnd YieldExit []).

Definition st_unit_for count induction body :=
  ForInstruction (si_zero ids) count (si_one ids) induction [] [] [] [] body.
Definition st_step_body := RegionDo (st_unit_for (si_cells ids) (si_ce ids) st_cell_body) (RegionEnd YieldExit []).
Definition st_kernel :=
  rs_prepend st_root
    (RegionDo (st_unit_for (si_steps ids) (si_g ids) st_step_body)
    (RegionDo (st_unit_for (si_cells ids) (si_he ids) st_hn_body) (RegionEnd ReturnExit []))).

(** ** The check (LSTM form) *)

Definition st_gate_okb (gi:serial_gate_ids) (gate:rnn_gate) :=
  rs_closed (rg_gh gate::match rg_gx gate with Some x=>[x] | None=>[] end) (rg_body gate) &&
  (match rg_gx gate with Some x=>Nat.eqb x (sgi_gx gi) | None=>false end) &&
  tc_wf_inb (rg_out gate) (map rs_result (rg_body gate)).
Definition st_cellb :=
  Nat.eqb (List.length (si_gates ids)) (rn_gates dims) && Nat.eqb (List.length (rc_gates cell)) (rn_gates dims) &&
  forallb (fun entry=>st_gate_okb (fst entry) (snd entry)) (combine (si_gates ids) (rc_gates cell)) &&
  tc_nat_listb (rc_acts cell) (map rg_out (rc_gates cell)) &&
  (match rc_gx cell with []=>true | _=>false end) &&
  rt_bool_option (rc_c cell) && negb (rt_bool_option (rc_h cell)) && rt_lstm cell &&
  rs_closed (rt_cell_scope cell) (rc_body cell) &&
  tc_wf_inb (rc_hout cell) (map rs_result (rc_body cell)) &&
  (match rc_cout cell with Some c=>tc_wf_inb c (map rs_result (rc_body cell)) | None=>false end).

Definition rnn_serial_checkb (kernel:structured_region) :=
  structured_region_equalb (rs_erase kernel) st_kernel && rt_dims_okb dims && st_cellb.
End Template.
