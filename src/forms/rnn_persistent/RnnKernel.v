(** * The persistent recurrent-layer kernel (decoded StructuredIR), built from its dimensions

    One launch runs every time step of one recurrent layer (both directions) as a grid-barrier loop of the
    shape [GridStructure.persistent_spec]: a prologue (launch identities, the thread's roles and constant index
    arithmetic, its slice of W_hh and its b_hh word into SSA values), the counted loop [for phase = 0 to T step
    1], and per phase the segment of four sub-phases separated by three block barriers, then the grid barrier.

    Block [blk] serves direction [d = blk / (H/U)] and the [U] hidden units from [j0 = (blk mod (H/U)) * U];
    its time step is [t = phase] ([d = 0]) or [T-1-phase] ([d = 1]); [tp] is the previous step ([t -/+ 1]).
    Roles by thread id (data-independent guards):
    - D (dot): [tid < G*U*S*BS]: row [lr = (tid mod GUS) / S], slice [q = tid mod S], rows [b0 .. b0+BR-1]
      ([b0 = (tid / GUS) * BR]); holds [W_hh[d][(lr/U)*H + j0 + lr mod U][q*KS + k]], [k < KS], in registers;
    - A (gate): [tid < G*U*B]: gate [ag = tid / (B*U)], unit [au = (tid / B) mod U], row [ab = tid mod B];
      holds [b_hh[d][ag][j0+au]];
    - B (cell): [tid < U*B]: unit [bu = tid / B], row [bb = tid mod B];
    - every thread, round [r < PER]: the four [h_{t-1}] words [e = tid + r*NT < B*H/4] (the decoded form of the
      float4 transport: four scalar loads, four scalar stores).

    Sub-phases (block barrier after each of the first three):
    1. A: [gx[t][ab][d][ag][j0+au]] to an SSA value; B: c (LSTM, from [c0] at phase 0, else [cn]) or the
       n-gate input word of gx (GRU); all: [h_{t-1}] (from [h0] at phase 0, else [out[tp]]) to shared [hs];
    2. D: [BR] k-ascending FMA chains from +0 over [KS] words ([W] registers times [hs]), stored to shared [part];
    3. A: [((+0 + p_0) + ...) + p_{S-1}], [+ b_hh], the gate body ([rd_act]), stored to shared [act[tid]];
    4. B: the gate words from [act] (GRU: also [h_{t-1}] from [hs]), the cell body ([rd_cell]), [h] to
       [out[t]], (LSTM) [c] to [cn], and at the last phase [h] to [hn].

    The gate and cell bodies are parameters: the source template's own straight-line FP32 instruction lists
    (milestone 10). Their inputs are the fixed ids [id_gh], [id_agx] (gate) and [id_aval g], [id_cold],
    [id_bgx], [id_hprev] (cell); [rd_act_out], [rd_cell_h], [rd_cell_c] name their results.

    Memory: the arguments [whh, bhh, gx, h0, c0, out, cn, hn] (flat FP32 views, ids 0-7) and three workgroup
    scratch arrays [hs] ([B*S*P] words, [P = KS+4]), [part] ([G*U*B*S]), [act] ([G*U*B]) (ids 2000-2002).
    All index arithmetic is [Index]. Every address is affine in (tid, blk, phase) with constant coefficients. *)

From Stdlib Require Import Lists.List ZArith.ZArith NArith.NArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ScalarOps FloatingBits FloatingMode FloatingCompute FloatingOps RuntimeTypes StructuredIR.
From Kcert.Spec.target Require Import Barrier.
From Kcert.Spec.machine Require Import LaunchContext GridRelease.
From Kcert.Analyses Require Import phases.ScalarSteps grid.GridStructure.
Import ListNotations.
Open Scope Z_scope.

Record rnn_dims := {
  rd_lstm : bool;          (* LSTM (4 gates, c carried through cn) or GRU (3 gates) *)
  rd_hidden : nat;         (* H *)
  rd_batch : nat;          (* B *)
  rd_units : nat;          (* U: hidden units per block *)
  rd_slices : nat;         (* S: split-K slices *)
  rd_groups : nat;         (* BS: batch groups of the dot role *)
  rd_threads : nat;        (* NT: threads per block *)
  rd_steps : nat;          (* T *)
  rd_gx_t : nat;           (* gx word strides: time, batch row (the column is d*G*H + g*H + j) *)
  rd_gx_b : nat;
  rd_out_t : nat;          (* out word strides: time, batch row (the column is d*H + j) *)
  rd_out_b : nat;
  rd_act : bool -> list structured_instruction;   (* gate body: candidate gate (true) or the others *)
  rd_act_out : bool -> nat;
  rd_cell : list structured_instruction;
  rd_cell_h : nat;
  rd_cell_c : nat;
}.

(** ** Identities *)
Definition id_whh := 0%nat.  Definition id_bhh := 1%nat.  Definition id_gx := 2%nat.  Definition id_h0 := 3%nat.
Definition id_c0 := 4%nat.   Definition id_out := 5%nat.  Definition id_cn := 6%nat.  Definition id_hn := 7%nat.
(** Every id is [tag + 128 * index]: the arguments are tags 0-7 (index 0), singletons [kid s] tag 8, their
    constant operands [kc s] tag 9, families [fam f i] tags 10-119, the scratch arrays tags 120-122 (index 0),
    and the gate and cell bodies use tag [body_tag] only. *)
Definition id_hs := 120%nat.  Definition id_part := 121%nat.  Definition id_act := 122%nat.
Definition kid (s : nat) := (8 + 128 * s)%nat.
Definition kc (s : nat) := (9 + 128 * s)%nat.
Definition fam (f i : nat) := (f + 128 * i)%nat.
Definition body_tag := 127%nat.
Definition body_id (n : nat) := (body_tag + 128 * n)%nat.

(** Prologue singletons. *)
Definition id_tid := kid 1.    Definition id_blk := kid 2.    Definition id_d := kid 3.     Definition id_jb := kid 4.
Definition id_j0 := kid 5.     Definition id_dot := kid 6.    Definition id_tmg := kid 7.   Definition id_lr := kid 8.
Definition id_q := kid 9.      Definition id_tdg := kid 10.   Definition id_b0 := kid 11.   Definition id_lrg := kid 12.
Definition id_lru := kid 13.   Definition id_rowg := kid 14.  Definition id_row1 := kid 15. Definition id_row := kid 16.
Definition id_dghh := kid 17.  Definition id_rowh := kid 18.  Definition id_wb1 := kid 19.  Definition id_qks := kid 20.
Definition id_wbase := kid 21. Definition id_pa := kid 22.    Definition id_ab := kid 23.   Definition id_tdb := kid 24.
Definition id_au := kid 25.    Definition id_ag := kid 26.    Definition id_aj := kid 27.   Definition id_dgh := kid 28.
Definition id_agh := kid 29.   Definition id_bh1 := kid 30.   Definition id_bidx := kid 31. Definition id_abgx := kid 32.
Definition id_gxc1 := kid 33.  Definition id_gxpart := kid 34. Definition id_cand := kid 35. Definition id_agu := kid 36.
Definition id_agua := kid 37.  Definition id_pbb := kid 38.   Definition id_pbab := kid 39. Definition id_pbase := kid 40.
Definition id_pb := kid 41.    Definition id_bb := kid 42.    Definition id_bu := kid 43.   Definition id_bj := kid 44.
Definition id_bub := kid 45.   Definition id_abase := kid 46. Definition id_db := kid 47.   Definition id_dbbb := kid 48.
Definition id_ch := kid 49.    Definition id_cidx := kid 50.  Definition id_bbob := kid 51. Definition id_dh := kid 52.
Definition id_oc1 := kid 53.   Definition id_ocol := kid 54.  Definition id_bbgx := kid 55. Definition id_bg1 := kid 56.
Definition id_bg2 := kid 57.   Definition id_bgxpart := kid 58. Definition id_bbsp := kid 59. Definition id_bjks := kid 60.
Definition id_bjp := kid 61.   Definition id_bjm := kid 62.   Definition id_hp1 := kid 63.  Definition id_hpidx := kid 64.
Definition id_qp := kid 65.    Definition id_lrb := kid 66.   Definition id_dflag := kid 67. Definition id_zero := kid 68.
Definition id_one := kid 69.   Definition id_tm1 := kid 70.   Definition id_fzero := kid 71. Definition id_abias := kid 72.
Definition id_blb := kid 73.
(** Segment singletons. *)
Definition id_first := kid 200. Definition id_last := kid 201. Definition id_tsub := kid 202. Definition id_t := kid 203.
Definition id_tnext := kid 204. Definition id_tprev := kid 205. Definition id_tp := kid 206. Definition id_orow := kid 207.
Definition id_trow := kid 208.  Definition id_gxrow := kid 209. Definition id_agx := kid 210. Definition id_gidx := kid 211.
Definition id_gld := kid 212.   Definition id_cold := kid 213. Definition id_cin := kid 214.  Definition id_cld := kid 215.
Definition id_bgx := kid 216.   Definition id_bgidx := kid 217. Definition id_bgld := kid 218. Definition id_gh := kid 219.
Definition id_a := kid 220.     Definition id_hprev := kid 221. Definition id_oidx := kid 222.
Definition id_phase := kid 230. Definition id_lo := kid 231.   Definition id_hi := kid 232.   Definition id_st := kid 233.
(** Families. *)
Definition id_kk k := fam 13 k.    Definition id_kq q := fam 14 q.    Definition id_kl l := fam 15 l.
Definition id_kb b := fam 16 b.    Definition id_kr r := fam 17 r.    Definition id_kg g := fam 18 g.
Definition id_widx k := fam 10 k.  Definition id_wl k := fam 11 k.    Definition id_w k := fam 12 k.
Definition id_b0b b := fam 20 b.   Definition id_hb1 b := fam 21 b.   Definition id_hbase b := fam 22 b.
Definition id_pl2 b := fam 23 b.   Definition id_pl3 b := fam 24 b.   Definition id_pidx b := fam 25 b.
Definition id_e r := fam 30 r.     Definition id_ok r := fam 31 r.    Definition id_hb r := fam 32 r.
Definition id_hm r := fam 33 r.    Definition id_hk r := fam 34 r.    Definition id_hbd r := fam 35 r.
Definition id_h0r r := fam 36 r.   Definition id_h0b r := fam 37 r.   Definition id_ob r := fam 38 r.
Definition id_ob2 r := fam 39 r.   Definition id_orb r := fam 40 r.   Definition id_hsb r := fam 41 r.
Definition id_hkks r := fam 42 r.  Definition id_hkp r := fam 43 r.   Definition id_hkm r := fam 44 r.
Definition id_hs1 r := fam 45 r.   Definition id_hsbase r := fam 46 r.
Definition lane (r l : nat) := (4 * r + l)%nat.
Definition id_h0i r l := fam 47 (lane r l).  Definition id_ori r l := fam 48 (lane r l).
Definition id_hsi r l := fam 49 (lane r l).  Definition id_hv r l := fam 50 (lane r l).
Definition id_iv r l := fam 51 (lane r l).   Definition id_lv r l := fam 52 (lane r l).
Definition id_oi r l := fam 53 (lane r l).

Section Kernel.
Variable dims : rnn_dims.
Local Notation H := (rd_hidden dims).
Local Notation B := (rd_batch dims).
Local Notation U := (rd_units dims).
Local Notation SL := (rd_slices dims).
Local Notation BS := (rd_groups dims).
Local Notation NT := (rd_threads dims).
Local Notation T := (rd_steps dims).

Definition r_gates : nat := if rd_lstm dims then 4 else 3.
Local Notation G := r_gates.
Definition r_ks : nat := (H / SL)%nat.
Definition r_pitch : nat := (r_ks + 4)%nat.
Definition r_slab : nat := (SL * r_pitch)%nat.          (* hs words per batch row *)
Definition r_br : nat := (B / BS)%nat.
Definition r_vec : nat := (B * H / 4)%nat.             (* four-word h transfers per phase *)
Definition r_rounds : nat := ((r_vec + NT - 1) / NT)%nat.
Definition r_acc (b k : nat) : nat := if Nat.eqb k 0 then id_fzero else fam 62 (b * (r_ks + 1) + k).
Definition r_hidx (b k : nat) := fam 60 (b * (r_ks + 1) + k).
Definition r_hval (b k : nat) := fam 61 (b * (r_ks + 1) + k).
Definition r_tot (q : nat) : nat := if Nat.eqb q 0 then id_fzero else fam 72 q.
Definition r_pidx3 (q : nat) := fam 70 q.
Definition r_pval (q : nat) := fam 71 q.
Definition r_aidx (g : nat) := fam 80 g.
Definition id_aval (g : nat) := fam 81 g.

(** ** Instruction helpers *)
Definition z := Z.of_nat.
Definition index_compare (p : integer_predicate) :=
  {| scalar_instruction := Compare p; scalar_operands := [Index; Index]; scalar_result := Integer W1; scalar_properties := [] |}.
Definition i_const id value := ScalarInstruction id (index_constant value) [].
Definition i_bin code id left right := ScalarInstruction id (index_binary code) [left; right].
Definition i_cmp p id left right := ScalarInstruction id (index_compare p) [left; right].
(** [s := x op c] with its own constant operand. *)
Definition i_opc code s x (value : Z) := [i_const (kc s) value; i_bin code (kid s) x (kc s)].
Definition i_cmpc p s x (value : Z) := [i_const (kc s) value; i_cmp p (kid s) x (kc s)].
Definition f32 := FloatingType Binary32.
Definition f_add id left right := FloatingInstruction id (FloatBinary Binary32 NearestEven ComputeAdd) [left; right].
Definition f_fma id a b c := FloatingInstruction id (FloatFMA Binary32 NearestEven) [a; b; c].
Definition block code ending := fold_right RegionDo ending code.
Definition yield ids := RegionEnd YieldExit ids.
(** A guarded load of one word: the value, or +0 when the guard is false. *)
Definition guarded_load (guard result loaded view : nat) (pre : list structured_instruction) (index : nat) :=
  IfInstruction guard [result] [f32] (block (pre ++ [LoadInstruction loaded view [index]]) (yield [loaded])) (yield [id_fzero]).
Definition guarded (guard : nat) code := IfInstruction guard [] [] (block code (yield [])) (yield []).
Definition block_barrier (site : N) :=
  BarrierInstruction {| barrier_site := site; barrier_operand_types := []; barrier_result_types := [];
    barrier_properties := [] |} [].
Definition grid_operation :=
  {| barrier_site := 4%N; barrier_operand_types := []; barrier_result_types := [];
     barrier_properties := [grid_barrier_property] |}.

Definition ks_list := seq 0 r_ks.
Definition slice_list := seq 0 SL.
Definition lane_list := seq 0 4.
Definition row_list := seq 0 r_br.
Definition round_list := seq 0 r_rounds.
Definition gate_list := seq 0 G.

(** ** Prologue *)
Definition p_identities := [
  GpuIdentityInstruction id_tid {| identity_kind := GpuThreadId; identity_axis := AxisX; identity_result := Index;
    identity_operands := []; identity_properties := [] |} [];
  GpuIdentityInstruction id_blk {| identity_kind := GpuBlockId; identity_axis := AxisX; identity_result := Index;
    identity_operands := []; identity_properties := [] |} [];
  i_const id_zero 0; i_const id_one 1; i_const id_tm1 (z T - 1);
  FloatingInstruction id_fzero (FloatConstant Binary32 0) []].
Definition p_constants :=
  map (fun k => i_const (id_kk k) (z k)) ks_list ++ map (fun q => i_const (id_kq q) (z q)) slice_list ++
  map (fun l => i_const (id_kl l) (z l)) lane_list ++ map (fun b => i_const (id_kb b) (z b)) row_list ++
  map (fun r => i_const (id_kr r) (z (r * NT))) round_list ++ map (fun g => i_const (id_kg g) (z (g * U * B))) gate_list.
Definition p_block :=
  i_opc DivU 3 id_blk (z (H / U)) ++ i_opc RemU 4 id_blk (z (H / U)) ++ i_opc Mul 5 id_jb (z U) ++
  [i_cmp Ne id_dflag id_d id_zero].
Definition p_dot :=
  i_cmpc ULt 6 id_tid (z (G * U * SL * BS)) ++ i_opc RemU 7 id_tid (z (G * U * SL)) ++ i_opc DivU 8 id_tmg (z SL) ++
  i_opc RemU 9 id_tid (z SL) ++ i_opc DivU 10 id_tid (z (G * U * SL)) ++ i_opc Mul 11 id_tdg (z r_br) ++
  i_opc DivU 12 id_lr (z U) ++ i_opc RemU 13 id_lr (z U) ++ i_opc Mul 14 id_lrg (z H) ++
  [i_bin Add id_row1 id_rowg id_j0; i_bin Add id_row id_row1 id_lru] ++
  i_opc Mul 17 id_d (z (G * H * H)) ++ i_opc Mul 18 id_row (z H) ++ [i_bin Add id_wb1 id_dghh id_rowh] ++
  i_opc Mul 20 id_q (z r_ks) ++ [i_bin Add id_wbase id_wb1 id_qks].
Definition p_gate :=
  i_cmpc ULt 22 id_tid (z (G * U * B)) ++ i_opc RemU 23 id_tid (z B) ++ i_opc DivU 24 id_tid (z B) ++
  i_opc RemU 25 id_tdb (z U) ++ i_opc DivU 26 id_tid (z (B * U)) ++ [i_bin Add id_aj id_j0 id_au] ++
  i_opc Mul 28 id_d (z (G * H)) ++ i_opc Mul 29 id_ag (z H) ++ [i_bin Add id_bh1 id_dgh id_agh; i_bin Add id_bidx id_bh1 id_aj] ++
  i_opc Mul 32 id_ab (z (rd_gx_b dims)) ++ [i_bin Add id_gxc1 id_abgx id_bh1; i_bin Add id_gxpart id_gxc1 id_aj] ++
  i_cmpc Eq 35 id_ag 2 ++ i_opc Mul 36 id_ag (z U) ++ [i_bin Add id_agua id_agu id_au] ++ i_opc Mul 38 id_agua (z B) ++
  [i_bin Add id_pbab id_pbb id_ab] ++ i_opc Mul 40 id_pbab (z SL).
Definition p_cell :=
  i_cmpc ULt 41 id_tid (z (U * B)) ++ i_opc RemU 42 id_tid (z B) ++ i_opc DivU 43 id_tid (z B) ++
  [i_bin Add id_bj id_j0 id_bu] ++ i_opc Mul 45 id_bu (z B) ++ [i_bin Add id_abase id_bub id_bb] ++
  i_opc Mul 47 id_d (z B) ++ [i_bin Add id_dbbb id_db id_bb] ++ i_opc Mul 49 id_dbbb (z H) ++ [i_bin Add id_cidx id_ch id_bj] ++
  i_opc Mul 51 id_bb (z (rd_out_b dims)) ++ i_opc Mul 52 id_d (z H) ++
  [i_bin Add id_oc1 id_bbob id_dh; i_bin Add id_ocol id_oc1 id_bj] ++
  i_opc Mul 55 id_bb (z (rd_gx_b dims)) ++ [i_bin Add id_bg1 id_bbgx id_dgh] ++ i_opc Add 57 id_bg1 (z (2 * H)) ++
  [i_bin Add id_bgxpart id_bg2 id_bj] ++
  i_opc Mul 59 id_bb (z r_slab) ++ i_opc DivU 60 id_bj (z r_ks) ++ i_opc Mul 61 id_bjks (z r_pitch) ++
  i_opc RemU 62 id_bj (z r_ks) ++ [i_bin Add id_hp1 id_bbsp id_bjp; i_bin Add id_hpidx id_hp1 id_bjm].
(** Dot rows: [hs] base [(b0+b)*SP + q*P] and [part] word [(lr*B + b0+b)*S + q]. *)
Definition p_rows :=
  i_opc Mul 65 id_q (z r_pitch) ++ i_opc Mul 66 id_lr (z B) ++
  flat_map (fun b => [i_bin Add (id_b0b b) id_b0 (id_kb b);
    i_const (fam 26 b) (z r_slab); i_bin Mul (id_hb1 b) (id_b0b b) (fam 26 b); i_bin Add (id_hbase b) (id_hb1 b) id_qp;
    i_bin Add (id_pl2 b) id_lrb (id_b0b b); i_const (fam 27 b) (z SL); i_bin Mul (id_pl3 b) (id_pl2 b) (fam 27 b);
    i_bin Add (id_pidx b) (id_pl3 b) id_q]) row_list.
(** Rounds of the h transfer: [e = tid + r*NT], row [hb = e / (H/4)], column [hk = (e mod (H/4))*4]; the
    [h0] word [(d*B + hb)*H + hk + l], the [out] word [tp*out_t + hb*out_b + d*H + hk + l] (the time part is
    added per phase), the [hs] word [hb*SP + (hk/KS)*P + hk mod KS + l]. *)
Definition p_round r := [
  i_bin Add (id_e r) id_tid (id_kr r);
  i_const (fam 90 r) (z r_vec); i_cmp ULt (id_ok r) (id_e r) (fam 90 r);
  i_const (fam 91 r) (z (H / 4)); i_bin DivU (id_hb r) (id_e r) (fam 91 r); i_bin RemU (id_hm r) (id_e r) (fam 91 r);
  i_const (fam 92 r) 4; i_bin Mul (id_hk r) (id_hm r) (fam 92 r);
  i_bin Add (id_hbd r) id_db (id_hb r); i_const (fam 93 r) (z H); i_bin Mul (id_h0r r) (id_hbd r) (fam 93 r);
  i_bin Add (id_h0b r) (id_h0r r) (id_hk r);
  i_const (fam 94 r) (z (rd_out_b dims)); i_bin Mul (id_ob r) (id_hb r) (fam 94 r);
  i_bin Add (id_ob2 r) (id_ob r) id_dh; i_bin Add (id_orb r) (id_ob2 r) (id_hk r);
  i_const (fam 95 r) (z r_slab); i_bin Mul (id_hsb r) (id_hb r) (fam 95 r);
  i_const (fam 96 r) (z r_ks); i_bin DivU (id_hkks r) (id_hk r) (fam 96 r);
  i_const (fam 97 r) (z r_pitch); i_bin Mul (id_hkp r) (id_hkks r) (fam 97 r);
  i_bin RemU (id_hkm r) (id_hk r) (fam 96 r);
  i_bin Add (id_hs1 r) (id_hsb r) (id_hkp r); i_bin Add (id_hsbase r) (id_hs1 r) (id_hkm r)] ++
  flat_map (fun l => [i_bin Add (id_h0i r l) (id_h0b r) (id_kl l); i_bin Add (id_ori r l) (id_orb r) (id_kl l);
    i_bin Add (id_hsi r l) (id_hsbase r) (id_kl l)]) lane_list.
(** The register loads: the W_hh slice (D) and the b_hh word (A). *)
Definition p_weights :=
  IfInstruction id_dot (map id_w ks_list) (map (fun _ => f32) ks_list)
    (block (flat_map (fun k => [i_bin Add (id_widx k) id_wbase (id_kk k); LoadInstruction (id_wl k) id_whh [id_widx k]])
      ks_list) (yield (map id_wl ks_list)))
    (yield (map (fun _ => id_fzero) ks_list)).
Definition p_bias := guarded_load id_pa id_abias id_blb id_bhh [] id_bidx.

Definition r_prologue :=
  p_identities ++ p_constants ++ p_block ++ p_dot ++ p_gate ++ p_cell ++ p_rows ++ flat_map p_round round_list ++
  [p_weights; p_bias].

(** ** Segment *)
(** Sub-phase 1. *)
Definition s_time := [
  i_cmp Eq id_first id_phase id_zero; i_cmp Eq id_last id_phase id_tm1; i_bin Sub id_tsub id_tm1 id_phase;
  ScalarInstruction id_t index_select [id_dflag; id_tsub; id_phase];
  i_bin Add id_tnext id_t id_one; i_bin Sub id_tprev id_t id_one;
  ScalarInstruction id_tp index_select [id_dflag; id_tnext; id_tprev]] ++
  i_opc Mul 207 id_tp (z (rd_out_t dims)) ++ i_opc Mul 208 id_t (z (rd_out_t dims)) ++
  i_opc Mul 209 id_t (z (rd_gx_t dims)).
Definition s_gx := guarded_load id_pa id_agx id_gld id_gx [i_bin Add id_gidx id_gxrow id_gxpart] id_gidx.
Definition s_carry :=
  if rd_lstm dims then
    IfInstruction id_pb [id_cold] [f32]
      (block [IfInstruction id_first [id_cin] [f32]
          (block [LoadInstruction id_cld id_c0 [id_cidx]] (yield [id_cld]))
          (block [LoadInstruction id_cld id_cn [id_cidx]] (yield [id_cld]))] (yield [id_cin]))
      (yield [id_fzero])
  else guarded_load id_pb id_bgx id_bgld id_gx [i_bin Add id_bgidx id_gxrow id_bgxpart] id_bgidx.
Definition s_round_load r :=
  IfInstruction (id_ok r) (map (id_hv r) lane_list) (map (fun _ => f32) lane_list)
    (block [IfInstruction id_first (map (id_iv r) lane_list) (map (fun _ => f32) lane_list)
        (block (map (fun l => LoadInstruction (id_lv r l) id_h0 [id_h0i r l]) lane_list) (yield (map (id_lv r) lane_list)))
        (block (flat_map (fun l => [i_bin Add (id_oi r l) id_orow (id_ori r l); LoadInstruction (id_lv r l) id_out [id_oi r l]])
          lane_list) (yield (map (id_lv r) lane_list)))]
      (yield (map (id_iv r) lane_list)))
    (yield (map (fun _ => id_fzero) lane_list)).
Definition s_round_store r :=
  guarded (id_ok r) (map (fun l => StoreInstruction id_hs (id_hv r l) [id_hsi r l]) lane_list).
Definition s_phase1 := s_time ++ [s_gx; s_carry] ++ map s_round_load round_list ++ map s_round_store round_list.

(** Sub-phase 2: the split-K partial chains. *)
Definition s_chain_step k b :=
  [i_bin Add (r_hidx b k) (id_hbase b) (id_kk k); LoadInstruction (r_hval b k) id_hs [r_hidx b k];
   f_fma (r_acc b (S k)) (id_w k) (r_hval b k) (r_acc b k)].
Definition s_phase2 :=
  [guarded id_dot (flat_map (fun k => flat_map (s_chain_step k) row_list) ks_list ++
     map (fun b => StoreInstruction id_part (r_acc b r_ks) [id_pidx b]) row_list)].

(** Sub-phase 3: the slice reduce, the bias, the gate body. *)
Definition s_reduce_step q :=
  [i_bin Add (r_pidx3 q) id_pbase (id_kq q); LoadInstruction (r_pval q) id_part [r_pidx3 q];
   f_add (r_tot (S q)) (r_tot q) (r_pval q)].
Definition s_gate_body :=
  IfInstruction id_cand [id_a] [f32]
    (block (rd_act dims true) (yield [rd_act_out dims true]))
    (block (rd_act dims false) (yield [rd_act_out dims false])).
Definition s_phase3 :=
  [guarded id_pa (flat_map s_reduce_step slice_list ++ [f_add id_gh (r_tot SL) id_abias; s_gate_body;
     StoreInstruction id_act id_a [id_tid]])].

(** Sub-phase 4: the cell. *)
Definition s_gate_load g := [i_bin Add (r_aidx g) id_abase (id_kg g); LoadInstruction (id_aval g) id_act [r_aidx g]].
Definition s_phase4 :=
  [guarded id_pb (flat_map s_gate_load gate_list ++
     (if rd_lstm dims then [] else [LoadInstruction id_hprev id_hs [id_hpidx]]) ++
     rd_cell dims ++
     [i_bin Add id_oidx id_trow id_ocol; StoreInstruction id_out (rd_cell_h dims) [id_oidx]] ++
     (if rd_lstm dims then [StoreInstruction id_cn (rd_cell_c dims) [id_cidx]] else []) ++
     [guarded id_last [StoreInstruction id_hn (rd_cell_h dims) [id_cidx]]])].

Definition r_segment :=
  s_phase1 ++ [block_barrier 1] ++ s_phase2 ++ [block_barrier 2] ++ s_phase3 ++ [block_barrier 3] ++ s_phase4.

(** ** The persistent kernel *)
Definition rnn_spec : persistent_spec := {|
  persistent_prologue := r_prologue;
  persistent_lower := id_lo; persistent_upper := id_hi; persistent_step := id_st;
  persistent_lower_operation := index_constant 0;
  persistent_upper_operation := index_constant (z T);
  persistent_step_operation := index_constant 1;
  persistent_induction := id_phase;
  persistent_segment := r_segment;
  persistent_grid := grid_operation |}.
End Kernel.
