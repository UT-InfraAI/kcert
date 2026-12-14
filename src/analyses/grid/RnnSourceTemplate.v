(** * The RNN layer source template and its check (M10).

    One layer as one serial source (the step's intermediates in source
    scratch: [hs] the h state, [ws] the split-K partials, [gh] the gate
    pre-activations; [cn] the c state for an LSTM):

    root index constants, [+0.0];
    for e < dirs*B*H { hs[e] = h0[e]; [cn[e] = c0[e]] }                      (prologue)
    for g < count {
      for e < dirs*S*N*B {                                                    (partials)
        b = e mod B; r1 = e / B; n = r1 mod N; r2 = r1 / N; q = r2 mod S; d = r2 / S;
        wbase = (d*N + n)*H + q*KS; hbase = (d*B + b)*H + q*KS;
        dot = for k < KS iter_args(acc = +0.0) { fma(W[wbase+k], hs[hbase+k], acc) };
        ws[e] = dot }
      for e < dirs*N*B {                                                      (reduce)
        b = e mod B; m = e / B; d = m / N; n = m mod N; base = d*(S*N*B) + n*B + b;
        total = for q < S iter_args(acc = +0.0) { acc + ws[base + q*(N*B)] };
        gh[e] = total + b_hh[m] }
      for e < dirs*B*H {                                                      (cell)
        j = e mod H; r = e / H; b = r mod B; d = r / B;
        t = select(d == 0, g, (T-1) - g); orow = (t*B + b)*dirs + d;
        per gate i: ghv_i = gh[(d*N + i*H + j)*B + b]; gxv_i = gx[orow*N + i*H + j];
        [c = cn[e]]; [h = hs[e]];
        per gate i: its body, then gh[(d*N + i*H + j)*B + b] = act_i (in place);
        the cell body;
        out[orow*H + j] = h'; hs[e] = h'; [cn[e] = c'] } }

    The partial chain and its order are [gemm_splitk_t]'s (W the left FMA
    operand, k ascending from +0), the reduce is its reduce
    ([addf %acc, %x] over the slices, then [+ bias]); the gate and cell
    bodies are the cell record's lists (RnnStep.v). The check takes the
    identities as a certificate and compares the kernel, scalar properties
    erased, with the template they determine. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps RuntimeTypes RuntimeBinding StructuredIR FloatingBits FloatingCompute FloatingOps.
From Kcert.Analyses.execution Require Import StructuredEquality.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate.
From Kcert.Analyses.grid Require Import RnnStep RnnSourceRun.
Import ListNotations.
Open Scope nat_scope.

(** Per gate: the index identities and the gx load. *)
Record rnn_gate_ids := {rgi_offset:nat; rgi_hj:nat; rgi_m:nat; rgi_p:nat; rgi_x:nat; rgi_y:nat; rgi_gx:nat}.

Record rnn_ids := {
  ri_w:nat; ri_bias:nat; ri_gx:nat; ri_h0:nat; ri_c0:nat; ri_out:nat; ri_cn:nat; ri_hs:nat; ri_ws:nat; ri_gh:nat; ri_count:nat;
  ri_zero:nat; ri_one:nat; ri_ks:nat; ri_slices:nat; ri_batch:nat; ri_hidden:nat; ri_rows:nat; ri_dirs:nat; ri_last:nat;
  ri_cells:nat; ri_parts:nat; ri_reds:nat; ri_snb:nat; ri_nb:nat; ri_fzero:nat;
  ri_pe:nat; ri_ph:nat; ri_pc:nat;
  ri_g:nat;
  ri_ae:nat; ri_ab:nat; ri_a1:nat; ri_an:nat; ri_a2:nat; ri_aq:nat; ri_ad:nat; ri_adn0:nat; ri_adn:nat; ri_awrow:nat; ri_aqk:nat;
  ri_awbase:nat; ri_adb0:nat; ri_adb:nat; ri_ahrow:nat; ri_ahbase:nat;
  ri_ak:nat; ri_aacc:nat; ri_awi:nat; ri_ahi:nat; ri_awv:nat; ri_ahv:nat; ri_anext:nat; ri_adot:nat;
  ri_re:nat; ri_rb:nat; ri_rm:nat; ri_rd:nat; ri_rn:nat; ri_r1:nat; ri_r2:nat; ri_r3:nat; ri_rbase:nat;
  ri_rq:nat; ri_racc:nat; ri_roff:nat; ri_ridx:nat; ri_rx:nat; ri_rnext:nat; ri_rtotal:nat; ri_rbv:nat; ri_rgh:nat;
  ri_ce:nat; ri_cj:nat; ri_cr:nat; ri_cb:nat; ri_cd:nat; ri_crv:nat; ri_cz:nat; ri_ct:nat;
  ri_co1:nat; ri_co2:nat; ri_co3:nat; ri_co4:nat; ri_co5:nat; ri_coi:nat; ri_cgxb:nat; ri_cdn:nat;
  ri_gates:list rnn_gate_ids}.

Definition rt_add r a b := ScalarInstruction r (tc_index_op Add) [a;b].
Definition rt_sub r a b := ScalarInstruction r (tc_index_op Sub) [a;b].
Definition rt_mul r a b := ScalarInstruction r (tc_index_op Mul) [a;b].
Definition rt_div r a b := ScalarInstruction r (tc_index_op DivU) [a;b].
Definition rt_rem r a b := ScalarInstruction r (tc_index_op RemU) [a;b].
Definition rt_const r z := ScalarInstruction r (tc_op (Constant z) [] Index) [].
Definition rt_eq := tc_op (Compare Eq) [Index;Index] (Integer W1).
Definition rt_select := tc_op Select [Integer W1;Index;Index] Index.
Definition rt_float := FloatingType Binary32.

Section Template.
Variable ids:rnn_ids.
Variable dims:rnn_dims.
Variable cell:rnn_cell.
Local Notation H:=(rn_hidden dims).
Local Notation B:=(rn_batch dims).
Local Notation S:=(rn_slices dims).
Local Notation N:=(rn_rows dims).
Local Notation D:=(rn_dirs dims).
Local Notation KS:=(rn_ks dims).
Definition rt_lstm := match rc_cout cell with Some _=>true | None=>false end.

(** The index constants, with their values. *)
Definition rt_constants : list (nat*nat) :=
  [(ri_zero ids,0);(ri_one ids,1);(ri_ks ids,KS);(ri_slices ids,S);(ri_batch ids,B);(ri_hidden ids,H);(ri_rows ids,N);
   (ri_dirs ids,D);(ri_last ids,rn_steps dims-1);(ri_cells ids,D*B*H);(ri_parts ids,D*S*N*B);(ri_reds ids,D*N*B);
   (ri_snb ids,S*N*B);(ri_nb ids,N*B)]++
  combine (map rgi_offset (ri_gates ids)) (map (fun gate=>gate*H) (seq 0 (rn_gates dims))).
Definition rt_root :=
  map (fun entry=>rt_const (fst entry) (Z.of_nat (snd entry))) rt_constants++
  [FloatingInstruction (ri_fzero ids) (FloatConstant Binary32 0%Z) []].

Definition rt_prologue_body :=
  rs_prepend
    ([LoadInstruction (ri_ph ids) (ri_h0 ids) [ri_pe ids];StoreInstruction (ri_hs ids) (ri_ph ids) [ri_pe ids]]++
     (if rt_lstm then [LoadInstruction (ri_pc ids) (ri_c0 ids) [ri_pe ids];StoreInstruction (ri_cn ids) (ri_pc ids) [ri_pe ids]] else []))
    (RegionEnd YieldExit []).

Definition rt_partials_index :=
  [rt_rem (ri_ab ids) (ri_ae ids) (ri_batch ids);rt_div (ri_a1 ids) (ri_ae ids) (ri_batch ids);
   rt_rem (ri_an ids) (ri_a1 ids) (ri_rows ids);rt_div (ri_a2 ids) (ri_a1 ids) (ri_rows ids);
   rt_rem (ri_aq ids) (ri_a2 ids) (ri_slices ids);rt_div (ri_ad ids) (ri_a2 ids) (ri_slices ids);
   rt_mul (ri_adn0 ids) (ri_ad ids) (ri_rows ids);rt_add (ri_adn ids) (ri_adn0 ids) (ri_an ids);
   rt_mul (ri_awrow ids) (ri_adn ids) (ri_hidden ids);rt_mul (ri_aqk ids) (ri_aq ids) (ri_ks ids);
   rt_add (ri_awbase ids) (ri_awrow ids) (ri_aqk ids);
   rt_mul (ri_adb0 ids) (ri_ad ids) (ri_batch ids);rt_add (ri_adb ids) (ri_adb0 ids) (ri_ab ids);
   rt_mul (ri_ahrow ids) (ri_adb ids) (ri_hidden ids);rt_add (ri_ahbase ids) (ri_ahrow ids) (ri_aqk ids)].
Definition rt_partials_chain :=
  rs_prepend
    [rt_add (ri_awi ids) (ri_awbase ids) (ri_ak ids);rt_add (ri_ahi ids) (ri_ahbase ids) (ri_ak ids);
     LoadInstruction (ri_awv ids) (ri_w ids) [ri_awi ids];LoadInstruction (ri_ahv ids) (ri_hs ids) [ri_ahi ids];
     FloatingInstruction (ri_anext ids) (FloatFMA Binary32 NearestEven) [ri_awv ids;ri_ahv ids;ri_aacc ids]]
    (RegionEnd YieldExit [ri_anext ids]).
Definition rt_partials_body :=
  rs_prepend rt_partials_index
    (RegionDo (ForInstruction (ri_zero ids) (ri_ks ids) (ri_one ids) (ri_ak ids) [ri_aacc ids] [ri_fzero ids] [ri_adot ids] [rt_float]
       rt_partials_chain)
    (RegionDo (StoreInstruction (ri_ws ids) (ri_adot ids) [ri_ae ids]) (RegionEnd YieldExit []))).

Definition rt_reduce_index :=
  [rt_rem (ri_rb ids) (ri_re ids) (ri_batch ids);rt_div (ri_rm ids) (ri_re ids) (ri_batch ids);
   rt_div (ri_rd ids) (ri_rm ids) (ri_rows ids);rt_rem (ri_rn ids) (ri_rm ids) (ri_rows ids);
   rt_mul (ri_r1 ids) (ri_rd ids) (ri_snb ids);rt_mul (ri_r2 ids) (ri_rn ids) (ri_batch ids);
   rt_add (ri_r3 ids) (ri_r1 ids) (ri_r2 ids);rt_add (ri_rbase ids) (ri_r3 ids) (ri_rb ids)].
Definition rt_reduce_chain :=
  rs_prepend
    [rt_mul (ri_roff ids) (ri_rq ids) (ri_nb ids);rt_add (ri_ridx ids) (ri_rbase ids) (ri_roff ids);
     LoadInstruction (ri_rx ids) (ri_ws ids) [ri_ridx ids];
     FloatingInstruction (ri_rnext ids) (FloatBinary Binary32 NearestEven ComputeAdd) [ri_racc ids;ri_rx ids]]
    (RegionEnd YieldExit [ri_rnext ids]).
Definition rt_reduce_body :=
  rs_prepend rt_reduce_index
    (RegionDo (ForInstruction (ri_zero ids) (ri_slices ids) (ri_one ids) (ri_rq ids) [ri_racc ids] [ri_fzero ids] [ri_rtotal ids] [rt_float]
       rt_reduce_chain)
    (rs_prepend
       [LoadInstruction (ri_rbv ids) (ri_bias ids) [ri_rm ids];
        FloatingInstruction (ri_rgh ids) (FloatBinary Binary32 NearestEven ComputeAdd) [ri_rtotal ids;ri_rbv ids];
        StoreInstruction (ri_gh ids) (ri_rgh ids) [ri_re ids]]
       (RegionEnd YieldExit []))).

Definition rt_cell_index :=
  [rt_rem (ri_cj ids) (ri_ce ids) (ri_hidden ids);rt_div (ri_cr ids) (ri_ce ids) (ri_hidden ids);
   rt_rem (ri_cb ids) (ri_cr ids) (ri_batch ids);rt_div (ri_cd ids) (ri_cr ids) (ri_batch ids);
   rt_sub (ri_crv ids) (ri_last ids) (ri_g ids);ScalarInstruction (ri_cz ids) rt_eq [ri_cd ids;ri_zero ids];
   ScalarInstruction (ri_ct ids) rt_select [ri_cz ids;ri_g ids;ri_crv ids];
   rt_mul (ri_co1 ids) (ri_ct ids) (ri_batch ids);rt_add (ri_co2 ids) (ri_co1 ids) (ri_cb ids);
   rt_mul (ri_co3 ids) (ri_co2 ids) (ri_dirs ids);rt_add (ri_co4 ids) (ri_co3 ids) (ri_cd ids);
   rt_mul (ri_co5 ids) (ri_co4 ids) (ri_hidden ids);rt_add (ri_coi ids) (ri_co5 ids) (ri_cj ids);
   rt_mul (ri_cgxb ids) (ri_co4 ids) (ri_rows ids);rt_mul (ri_cdn ids) (ri_cd ids) (ri_rows ids)].
Definition rt_gate_loads (gi:rnn_gate_ids) (gate:rnn_gate) :=
  [rt_add (rgi_hj gi) (rgi_offset gi) (ri_cj ids);rt_add (rgi_m gi) (ri_cdn ids) (rgi_hj gi);
   rt_mul (rgi_p gi) (rgi_m gi) (ri_batch ids);rt_add (rgi_x gi) (rgi_p gi) (ri_cb ids);
   LoadInstruction (rg_gh gate) (ri_gh ids) [rgi_x gi];
   rt_add (rgi_y gi) (ri_cgxb ids) (rgi_hj gi);LoadInstruction (rgi_gx gi) (ri_gx ids) [rgi_y gi]].
Definition rs_opt_load (id:option nat) view index :=
  match id with Some i=>[LoadInstruction i view [index]] | None=>[] end.
Definition rt_cell_straight :=
  rt_cell_index++
  concat (map (fun entry=>rt_gate_loads (fst entry) (snd entry)) (combine (ri_gates ids) (rc_gates cell)))++
  rs_opt_load (rc_c cell) (ri_cn ids) (ri_ce ids)++rs_opt_load (rc_h cell) (ri_hs ids) (ri_ce ids)++
  concat (map (fun entry=>rg_body (snd entry)++[StoreInstruction (ri_gh ids) (rg_out (snd entry)) [rgi_x (fst entry)]])
    (combine (ri_gates ids) (rc_gates cell)))++rc_body cell++
  [StoreInstruction (ri_out ids) (rc_hout cell) [ri_coi ids];StoreInstruction (ri_hs ids) (rc_hout cell) [ri_ce ids]]++
  (match rc_cout cell with Some c=>[StoreInstruction (ri_cn ids) c [ri_ce ids]] | None=>[] end).
Definition rt_cell_body := rs_prepend rt_cell_straight (RegionEnd YieldExit []).

Definition rt_unit_for count induction body :=
  ForInstruction (ri_zero ids) count (ri_one ids) induction [] [] [] [] body.
Definition rt_step_body :=
  RegionDo (rt_unit_for (ri_parts ids) (ri_ae ids) rt_partials_body)
  (RegionDo (rt_unit_for (ri_reds ids) (ri_re ids) rt_reduce_body)
  (RegionDo (rt_unit_for (ri_cells ids) (ri_ce ids) rt_cell_body) (RegionEnd YieldExit []))).
Definition rt_kernel :=
  rs_prepend rt_root
    (RegionDo (rt_unit_for (ri_cells ids) (ri_pe ids) rt_prologue_body)
    (RegionDo (rt_unit_for (ri_count ids) (ri_g ids) rt_step_body) (RegionEnd ReturnExit []))).

(** ** The check *)

Definition rt_gate_okb (gi:rnn_gate_ids) (gate:rnn_gate) :=
  rs_closed (rg_gh gate::match rg_gx gate with Some x=>[x] | None=>[] end) (rg_body gate) &&
  (match rg_gx gate with Some x=>Nat.eqb x (rgi_gx gi) | None=>true end) &&
  (tc_wf_inb (rg_out gate) (rg_gh gate::map rs_result (rg_body gate))).
Definition rt_cell_scope :=
  rc_acts cell++map snd (rc_gx cell)++match rc_c cell with Some c=>[c] | None=>[] end++match rc_h cell with Some h=>[h] | None=>[] end.
Definition rt_bool_option (x:option nat) := match x with Some _=>true | None=>false end.
Fixpoint rt_gx_okb (entries:list (nat*nat)) := match entries with
  | []=>true
  | (gate,id)::rest=>Nat.ltb gate (rn_gates dims) && Nat.eqb id (rgi_gx (nth gate (ri_gates ids) (Build_rnn_gate_ids 0 0 0 0 0 0 0))) &&
    rt_gx_okb rest end.
(** Form the product in binary arithmetic. Converting its full natural value
    requires one successor per unit in the extracted standard conversion. *)
Definition rt_size_bound :=
  (Z.of_nat (rn_steps dims+1)*Z.of_nat (B+1)*Z.of_nat (D+1)*
   Z.of_nat (N+1)*Z.of_nat (H+1)*Z.of_nat (S+1))%Z.
Lemma rt_size_bound_exact :
  rt_size_bound = Z.of_nat ((rn_steps dims+1)*(B+1)*(D+1)*(N+1)*(H+1)*(S+1)).
Proof. unfold rt_size_bound; repeat rewrite Nat2Z.inj_mul; reflexivity. Qed.
Definition rt_dims_okb :=
  (0<?rn_gates dims) && (0<?H) && (0<?B) && (0<?S) && (0<?rn_steps dims) && (0<?D) && (D<=?2) &&
  Nat.eqb (S*KS) H &&
  (rt_size_bound<?4611686018427387904)%Z.
Definition rt_cellb :=
  Nat.eqb (List.length (ri_gates ids)) (rn_gates dims) && Nat.eqb (List.length (rc_gates cell)) (rn_gates dims) &&
  forallb (fun entry=>rt_gate_okb (fst entry) (snd entry)) (combine (ri_gates ids) (rc_gates cell)) &&
  tc_nat_listb (rc_acts cell) (map rg_out (rc_gates cell)) &&
  rt_gx_okb (rc_gx cell) &&
  Bool.eqb (rt_bool_option (rc_c cell)) rt_lstm && Bool.eqb (rt_bool_option (rc_h cell)) (negb rt_lstm) &&
  rs_closed rt_cell_scope (rc_body cell) &&
  tc_wf_inb (rc_hout cell) (map rs_result (rc_body cell)) &&
  (match rc_cout cell with Some c=>tc_wf_inb c (map rs_result (rc_body cell)) | None=>true end) &&
  tc_distinctb (map rgi_gx (ri_gates ids)++map rg_gh (rc_gates cell)++
    match rc_c cell with Some c=>[c] | None=>[] end++match rc_h cell with Some h=>[h] | None=>[] end).

Definition rnn_source_checkb (kernel:structured_region) :=
  structured_region_equalb (rs_erase kernel) rt_kernel && rt_dims_okb && rt_cellb.
End Template.
