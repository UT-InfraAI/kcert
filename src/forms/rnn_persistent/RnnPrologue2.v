(** * The prologue of the persistent RNN kernel, continued: rows, rounds, register loads, the whole prologue (milestone 7)

    From the launch environment [env0] ([launch_fresh]) and any memory, the prologue of thread [tid] of block
    [blk] runs to its end and binds exactly its result ids, each to its closed form [rnn_value]. Its only
    memory accesses are the loads of the thread's W_hh slice (dot role) and of its b_hh word (gate role); it
    writes nothing.

    Each instruction group is a lemma over an abstract list [ids] of ids bound before it: the group's operands
    from earlier groups are in [ids] ([Ext]) and its results are not ([Fresh]). [chain] runs a straight-line
    group instruction by instruction ([run_cons_snoc]); [inid] / [notin] decide membership of concrete ids. *)

From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics FloatingBits FloatingValue FloatingOps ExecutionOutcome RuntimeTypes
  RuntimeBinding Structured StructuredIR.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteMemory Memref LaunchContext ThreadStep AccessEvents Trace.
From Kcert.Analyses.phases Require Import PhaseRun SegmentRun SegmentFold ScalarSteps ViewAccess WordMemory.
From Kcert.Forms.rnn_persistent Require Import RnnKernel RnnIds RnnRun RnnIndex RnnEnv RnnPrologue.
Import ListNotations.
Open Scope Z_scope.

Section Prologue.
Variable dims : rnn_dims.
Hypothesis Ok : rnn_geometry_ok dims.
Variables (cfg : byte_memory_config) (limits : launch_limits) (launch : launch_context).
Local Notation context := (PhysicalContext limits launch).
Hypothesis checked : check_execution_context Index64 context = Returned tt.
Hypothesis width : launch_index_width limits = Index64.
Local Notation tid := (gpu_identity_value launch GpuThreadId AxisX).
Local Notation blk := (gpu_identity_value launch GpuBlockId AxisX).
Hypothesis Tid : 0 <= tid < z (rd_threads dims).
Hypothesis Blk : 0 <= blk < 2 * z (rd_hidden dims / rd_units dims).
Variable ld : nat -> nat -> Z -> runtime_binding.
Variable env0 : runtime_environment.
Hypothesis Fresh0 : launch_fresh env0.
Local Notation V := (rnn_value dims tid blk 0 ld).
Local Notation E := (senv V env0).
Variables (expected : region_exit) (types : list runtime_type).
Local Notation run := (code_run Index64 cfg context expected types).

Ltac allcaps :=
  pose proof (c_hidden dims Ok tid blk Tid Blk); pose proof (c_batch dims Ok tid blk Tid Blk); pose proof (c_threads dims Ok tid blk Tid Blk); pose proof (c_units dims Ok tid blk Tid Blk); pose proof (c_slices dims Ok tid blk Tid Blk); pose proof (c_groups dims Ok tid blk Tid Blk); pose proof (c_ks dims Ok tid blk Tid Blk); pose proof (c_pitch dims Ok tid blk Tid Blk); pose proof (c_slab dims Ok tid blk Tid Blk); pose proof (c_br dims Ok tid blk Tid Blk); pose proof (c_hu dims Ok tid blk Tid Blk); pose proof (c_gus dims Ok tid blk Tid Blk); pose proof (c_gusbs dims Ok tid blk Tid Blk); pose proof (c_gub dims Ok tid blk Tid Blk); pose proof (c_bu dims Ok tid blk Tid Blk); pose proof (c_ub dims Ok tid blk Tid Blk); pose proof (c_gh dims Ok tid blk Tid Blk); pose proof (c_ghh dims Ok tid blk Tid Blk); pose proof (c_strides dims Ok tid blk Tid Blk); pose proof (c_steps dims Ok tid blk Tid Blk); pose proof (c_vec dims Ok tid blk Tid Blk); pose proof (c_h4 dims Ok tid blk Tid Blk); pose proof (b_d dims Ok tid blk Tid Blk); pose proof (b_jb dims Ok tid blk Tid Blk); pose proof (b_j0 dims Ok tid blk Tid Blk); pose proof (b_tmg dims Ok tid blk Tid Blk); pose proof (b_lr dims Ok tid blk Tid Blk); pose proof (b_q dims Ok tid blk Tid Blk); pose proof (b_tdg dims Ok tid blk Tid Blk); pose proof (b_b0 dims Ok tid blk Tid Blk); pose proof (b_lrg dims Ok tid blk Tid Blk); pose proof (b_lru dims Ok tid blk Tid Blk); pose proof (b_rowg dims Ok tid blk Tid Blk); pose proof (b_row1 dims Ok tid blk Tid Blk); pose proof (b_row dims Ok tid blk Tid Blk); pose proof (b_dghh dims Ok tid blk Tid Blk); pose proof (b_rowh dims Ok tid blk Tid Blk); pose proof (b_wb1 dims Ok tid blk Tid Blk); pose proof (b_qks dims Ok tid blk Tid Blk); pose proof (b_wbase dims Ok tid blk Tid Blk); pose proof (b_ab dims Ok tid blk Tid Blk); pose proof (b_tdb dims Ok tid blk Tid Blk); pose proof (b_au dims Ok tid blk Tid Blk); pose proof (b_ag dims Ok tid blk Tid Blk); pose proof (b_aj dims Ok tid blk Tid Blk); pose proof (b_dgh dims Ok tid blk Tid Blk); pose proof (b_agh dims Ok tid blk Tid Blk); pose proof (b_bh1 dims Ok tid blk Tid Blk); pose proof (b_bidx dims Ok tid blk Tid Blk); pose proof (b_abgx dims Ok tid blk Tid Blk); pose proof (b_gxc1 dims Ok tid blk Tid Blk); pose proof (b_gxpart dims Ok tid blk Tid Blk); pose proof (b_agu dims Ok tid blk Tid Blk); pose proof (b_agua dims Ok tid blk Tid Blk); pose proof (b_pbb dims Ok tid blk Tid Blk); pose proof (b_pbab dims Ok tid blk Tid Blk); pose proof (b_pbase dims Ok tid blk Tid Blk); pose proof (b_bb dims Ok tid blk Tid Blk); pose proof (b_bu dims Ok tid blk Tid Blk); pose proof (b_bj dims Ok tid blk Tid Blk); pose proof (b_bub dims Ok tid blk Tid Blk); pose proof (b_abase dims Ok tid blk Tid Blk); pose proof (b_db dims Ok tid blk Tid Blk); pose proof (b_dbbb dims Ok tid blk Tid Blk); pose proof (b_ch dims Ok tid blk Tid Blk); pose proof (b_cidx dims Ok tid blk Tid Blk); pose proof (b_bbob dims Ok tid blk Tid Blk); pose proof (b_dh dims Ok tid blk Tid Blk); pose proof (b_oc1 dims Ok tid blk Tid Blk); pose proof (b_ocol dims Ok tid blk Tid Blk); pose proof (b_bbgx dims Ok tid blk Tid Blk); pose proof (b_bg1 dims Ok tid blk Tid Blk); pose proof (b_bg2 dims Ok tid blk Tid Blk); pose proof (b_bgxpart dims Ok tid blk Tid Blk); pose proof (b_bbsp dims Ok tid blk Tid Blk); pose proof (b_bjks dims Ok tid blk Tid Blk); pose proof (b_bjp dims Ok tid blk Tid Blk); pose proof (b_bjm dims Ok tid blk Tid Blk); pose proof (b_hp1 dims Ok tid blk Tid Blk); pose proof (b_hpidx dims Ok tid blk Tid Blk); pose proof (b_qp dims Ok tid blk Tid Blk); pose proof (b_lrb dims Ok tid blk Tid Blk).
Ltac caps_goal := repeat match goal with
  | |- context [rd_hidden dims] => let P := constr:(c_hidden dims Ok tid blk Tid Blk) in let T := type of P in lazymatch goal with _ : T |- _ => fail | _ => pose proof P end
  | |- context [z (rd_batch dims)] => let P := constr:(c_batch dims Ok tid blk Tid Blk) in let T := type of P in lazymatch goal with _ : T |- _ => fail | _ => pose proof P end
  | |- context [z (rd_threads dims)] => let P := constr:(c_threads dims Ok tid blk Tid Blk) in let T := type of P in lazymatch goal with _ : T |- _ => fail | _ => pose proof P end
  | |- context [rd_units dims] => let P := constr:(c_units dims Ok tid blk Tid Blk) in let T := type of P in lazymatch goal with _ : T |- _ => fail | _ => pose proof P end
  | |- context [z (rd_slices dims)] => let P := constr:(c_slices dims Ok tid blk Tid Blk) in let T := type of P in lazymatch goal with _ : T |- _ => fail | _ => pose proof P end
  | |- context [z (rd_groups dims)] => let P := constr:(c_groups dims Ok tid blk Tid Blk) in let T := type of P in lazymatch goal with _ : T |- _ => fail | _ => pose proof P end
  | |- context [z (r_ks dims)] => let P := constr:(c_ks dims Ok tid blk Tid Blk) in let T := type of P in lazymatch goal with _ : T |- _ => fail | _ => pose proof P end
  | |- context [z (r_pitch dims)] => let P := constr:(c_pitch dims Ok tid blk Tid Blk) in let T := type of P in lazymatch goal with _ : T |- _ => fail | _ => pose proof P end
  | |- context [z (r_slab dims)] => let P := constr:(c_slab dims Ok tid blk Tid Blk) in let T := type of P in lazymatch goal with _ : T |- _ => fail | _ => pose proof P end
  | |- context [z (r_br dims)] => let P := constr:(c_br dims Ok tid blk Tid Blk) in let T := type of P in lazymatch goal with _ : T |- _ => fail | _ => pose proof P end
  | |- context [z (rd_hidden dims / rd_units dims)] => let P := constr:(c_hu dims Ok tid blk Tid Blk) in let T := type of P in lazymatch goal with _ : T |- _ => fail | _ => pose proof P end
  | |- context [z (r_gates dims * rd_units dims * rd_slices dims)] => let P := constr:(c_gus dims Ok tid blk Tid Blk) in let T := type of P in lazymatch goal with _ : T |- _ => fail | _ => pose proof P end
  | |- context [z (r_gates dims * rd_units dims * rd_slices dims * rd_groups dims)] => let P := constr:(c_gusbs dims Ok tid blk Tid Blk) in let T := type of P in lazymatch goal with _ : T |- _ => fail | _ => pose proof P end
  | |- context [z (r_gates dims * rd_units dims * rd_batch dims)] => let P := constr:(c_gub dims Ok tid blk Tid Blk) in let T := type of P in lazymatch goal with _ : T |- _ => fail | _ => pose proof P end
  | |- context [z (rd_batch dims * rd_units dims)] => let P := constr:(c_bu dims Ok tid blk Tid Blk) in let T := type of P in lazymatch goal with _ : T |- _ => fail | _ => pose proof P end
  | |- context [z (rd_units dims * rd_batch dims)] => let P := constr:(c_ub dims Ok tid blk Tid Blk) in let T := type of P in lazymatch goal with _ : T |- _ => fail | _ => pose proof P end
  | |- context [z (r_gates dims * rd_hidden dims)] => let P := constr:(c_gh dims Ok tid blk Tid Blk) in let T := type of P in lazymatch goal with _ : T |- _ => fail | _ => pose proof P end
  | |- context [z (r_gates dims * rd_hidden dims * rd_hidden dims)] => let P := constr:(c_ghh dims Ok tid blk Tid Blk) in let T := type of P in lazymatch goal with _ : T |- _ => fail | _ => pose proof P end
  | |- context [rd_gx_t dims] => let P := constr:(c_strides dims Ok tid blk Tid Blk) in let T := type of P in lazymatch goal with _ : T |- _ => fail | _ => pose proof P end
  | |- context [rd_gx_b dims] => let P := constr:(c_strides dims Ok tid blk Tid Blk) in let T := type of P in lazymatch goal with _ : T |- _ => fail | _ => pose proof P end
  | |- context [rd_out_t dims] => let P := constr:(c_strides dims Ok tid blk Tid Blk) in let T := type of P in lazymatch goal with _ : T |- _ => fail | _ => pose proof P end
  | |- context [rd_out_b dims] => let P := constr:(c_strides dims Ok tid blk Tid Blk) in let T := type of P in lazymatch goal with _ : T |- _ => fail | _ => pose proof P end
  | |- context [z (rd_steps dims)] => let P := constr:(c_steps dims Ok tid blk Tid Blk) in let T := type of P in lazymatch goal with _ : T |- _ => fail | _ => pose proof P end
  | |- context [z (r_vec dims)] => let P := constr:(c_vec dims Ok tid blk Tid Blk) in let T := type of P in lazymatch goal with _ : T |- _ => fail | _ => pose proof P end
  | |- context [z (rd_hidden dims / 4)] => let P := constr:(c_h4 dims Ok tid blk Tid Blk) in let T := type of P in lazymatch goal with _ : T |- _ => fail | _ => pose proof P end
  | |- context [v_d dims _] => let P := constr:(b_d dims Ok tid blk Tid Blk) in let T := type of P in lazymatch goal with _ : T |- _ => fail | _ => pose proof P end
  | |- context [v_jb dims _] => let P := constr:(b_jb dims Ok tid blk Tid Blk) in let T := type of P in lazymatch goal with _ : T |- _ => fail | _ => pose proof P end
  | |- context [v_j0 dims _] => let P := constr:(b_j0 dims Ok tid blk Tid Blk) in let T := type of P in lazymatch goal with _ : T |- _ => fail | _ => pose proof P end
  | |- context [v_tmg dims _] => let P := constr:(b_tmg dims Ok tid blk Tid Blk) in let T := type of P in lazymatch goal with _ : T |- _ => fail | _ => pose proof P end
  | |- context [v_lr dims _] => let P := constr:(b_lr dims Ok tid blk Tid Blk) in let T := type of P in lazymatch goal with _ : T |- _ => fail | _ => pose proof P end
  | |- context [v_q dims _] => let P := constr:(b_q dims Ok tid blk Tid Blk) in let T := type of P in lazymatch goal with _ : T |- _ => fail | _ => pose proof P end
  | |- context [v_tdg dims _] => let P := constr:(b_tdg dims Ok tid blk Tid Blk) in let T := type of P in lazymatch goal with _ : T |- _ => fail | _ => pose proof P end
  | |- context [v_b0 dims _] => let P := constr:(b_b0 dims Ok tid blk Tid Blk) in let T := type of P in lazymatch goal with _ : T |- _ => fail | _ => pose proof P end
  | |- context [v_lrg dims _] => let P := constr:(b_lrg dims Ok tid blk Tid Blk) in let T := type of P in lazymatch goal with _ : T |- _ => fail | _ => pose proof P end
  | |- context [v_lru dims _] => let P := constr:(b_lru dims Ok tid blk Tid Blk) in let T := type of P in lazymatch goal with _ : T |- _ => fail | _ => pose proof P end
  | |- context [v_rowg dims _] => let P := constr:(b_rowg dims Ok tid blk Tid Blk) in let T := type of P in lazymatch goal with _ : T |- _ => fail | _ => pose proof P end
  | |- context [v_row1 dims _ _] => let P := constr:(b_row1 dims Ok tid blk Tid Blk) in let T := type of P in lazymatch goal with _ : T |- _ => fail | _ => pose proof P end
  | |- context [v_row dims _ _] => let P := constr:(b_row dims Ok tid blk Tid Blk) in let T := type of P in lazymatch goal with _ : T |- _ => fail | _ => pose proof P end
  | |- context [v_dghh dims _] => let P := constr:(b_dghh dims Ok tid blk Tid Blk) in let T := type of P in lazymatch goal with _ : T |- _ => fail | _ => pose proof P end
  | |- context [v_rowh dims _ _] => let P := constr:(b_rowh dims Ok tid blk Tid Blk) in let T := type of P in lazymatch goal with _ : T |- _ => fail | _ => pose proof P end
  | |- context [v_wb1 dims _ _] => let P := constr:(b_wb1 dims Ok tid blk Tid Blk) in let T := type of P in lazymatch goal with _ : T |- _ => fail | _ => pose proof P end
  | |- context [v_qks dims _] => let P := constr:(b_qks dims Ok tid blk Tid Blk) in let T := type of P in lazymatch goal with _ : T |- _ => fail | _ => pose proof P end
  | |- context [v_wbase dims _ _] => let P := constr:(b_wbase dims Ok tid blk Tid Blk) in let T := type of P in lazymatch goal with _ : T |- _ => fail | _ => pose proof P end
  | |- context [v_ab dims _] => let P := constr:(b_ab dims Ok tid blk Tid Blk) in let T := type of P in lazymatch goal with _ : T |- _ => fail | _ => pose proof P end
  | |- context [v_tdb dims _] => let P := constr:(b_tdb dims Ok tid blk Tid Blk) in let T := type of P in lazymatch goal with _ : T |- _ => fail | _ => pose proof P end
  | |- context [v_au dims _] => let P := constr:(b_au dims Ok tid blk Tid Blk) in let T := type of P in lazymatch goal with _ : T |- _ => fail | _ => pose proof P end
  | |- context [v_ag dims _] => let P := constr:(b_ag dims Ok tid blk Tid Blk) in let T := type of P in lazymatch goal with _ : T |- _ => fail | _ => pose proof P end
  | |- context [v_aj dims _ _] => let P := constr:(b_aj dims Ok tid blk Tid Blk) in let T := type of P in lazymatch goal with _ : T |- _ => fail | _ => pose proof P end
  | |- context [v_dgh dims _] => let P := constr:(b_dgh dims Ok tid blk Tid Blk) in let T := type of P in lazymatch goal with _ : T |- _ => fail | _ => pose proof P end
  | |- context [v_agh dims _] => let P := constr:(b_agh dims Ok tid blk Tid Blk) in let T := type of P in lazymatch goal with _ : T |- _ => fail | _ => pose proof P end
  | |- context [v_bh1 dims _ _] => let P := constr:(b_bh1 dims Ok tid blk Tid Blk) in let T := type of P in lazymatch goal with _ : T |- _ => fail | _ => pose proof P end
  | |- context [v_bidx dims _ _] => let P := constr:(b_bidx dims Ok tid blk Tid Blk) in let T := type of P in lazymatch goal with _ : T |- _ => fail | _ => pose proof P end
  | |- context [v_abgx dims _] => let P := constr:(b_abgx dims Ok tid blk Tid Blk) in let T := type of P in lazymatch goal with _ : T |- _ => fail | _ => pose proof P end
  | |- context [v_gxc1 dims _ _] => let P := constr:(b_gxc1 dims Ok tid blk Tid Blk) in let T := type of P in lazymatch goal with _ : T |- _ => fail | _ => pose proof P end
  | |- context [v_gxpart dims _ _] => let P := constr:(b_gxpart dims Ok tid blk Tid Blk) in let T := type of P in lazymatch goal with _ : T |- _ => fail | _ => pose proof P end
  | |- context [v_agu dims _] => let P := constr:(b_agu dims Ok tid blk Tid Blk) in let T := type of P in lazymatch goal with _ : T |- _ => fail | _ => pose proof P end
  | |- context [v_agua dims _] => let P := constr:(b_agua dims Ok tid blk Tid Blk) in let T := type of P in lazymatch goal with _ : T |- _ => fail | _ => pose proof P end
  | |- context [v_pbb dims _] => let P := constr:(b_pbb dims Ok tid blk Tid Blk) in let T := type of P in lazymatch goal with _ : T |- _ => fail | _ => pose proof P end
  | |- context [v_pbab dims _] => let P := constr:(b_pbab dims Ok tid blk Tid Blk) in let T := type of P in lazymatch goal with _ : T |- _ => fail | _ => pose proof P end
  | |- context [v_pbase dims _] => let P := constr:(b_pbase dims Ok tid blk Tid Blk) in let T := type of P in lazymatch goal with _ : T |- _ => fail | _ => pose proof P end
  | |- context [v_bb dims _] => let P := constr:(b_bb dims Ok tid blk Tid Blk) in let T := type of P in lazymatch goal with _ : T |- _ => fail | _ => pose proof P end
  | |- context [v_bu dims _] => let P := constr:(b_bu dims Ok tid blk Tid Blk) in let T := type of P in lazymatch goal with _ : T |- _ => fail | _ => pose proof P end
  | |- context [v_bj dims _ _] => let P := constr:(b_bj dims Ok tid blk Tid Blk) in let T := type of P in lazymatch goal with _ : T |- _ => fail | _ => pose proof P end
  | |- context [v_bub dims _] => let P := constr:(b_bub dims Ok tid blk Tid Blk) in let T := type of P in lazymatch goal with _ : T |- _ => fail | _ => pose proof P end
  | |- context [v_abase dims _] => let P := constr:(b_abase dims Ok tid blk Tid Blk) in let T := type of P in lazymatch goal with _ : T |- _ => fail | _ => pose proof P end
  | |- context [v_db dims _] => let P := constr:(b_db dims Ok tid blk Tid Blk) in let T := type of P in lazymatch goal with _ : T |- _ => fail | _ => pose proof P end
  | |- context [v_dbbb dims _ _] => let P := constr:(b_dbbb dims Ok tid blk Tid Blk) in let T := type of P in lazymatch goal with _ : T |- _ => fail | _ => pose proof P end
  | |- context [v_ch dims _ _] => let P := constr:(b_ch dims Ok tid blk Tid Blk) in let T := type of P in lazymatch goal with _ : T |- _ => fail | _ => pose proof P end
  | |- context [v_cidx dims _ _] => let P := constr:(b_cidx dims Ok tid blk Tid Blk) in let T := type of P in lazymatch goal with _ : T |- _ => fail | _ => pose proof P end
  | |- context [v_bbob dims _] => let P := constr:(b_bbob dims Ok tid blk Tid Blk) in let T := type of P in lazymatch goal with _ : T |- _ => fail | _ => pose proof P end
  | |- context [v_dh dims _] => let P := constr:(b_dh dims Ok tid blk Tid Blk) in let T := type of P in lazymatch goal with _ : T |- _ => fail | _ => pose proof P end
  | |- context [v_oc1 dims _ _] => let P := constr:(b_oc1 dims Ok tid blk Tid Blk) in let T := type of P in lazymatch goal with _ : T |- _ => fail | _ => pose proof P end
  | |- context [v_ocol dims _ _] => let P := constr:(b_ocol dims Ok tid blk Tid Blk) in let T := type of P in lazymatch goal with _ : T |- _ => fail | _ => pose proof P end
  | |- context [v_bbgx dims _] => let P := constr:(b_bbgx dims Ok tid blk Tid Blk) in let T := type of P in lazymatch goal with _ : T |- _ => fail | _ => pose proof P end
  | |- context [v_bg1 dims _ _] => let P := constr:(b_bg1 dims Ok tid blk Tid Blk) in let T := type of P in lazymatch goal with _ : T |- _ => fail | _ => pose proof P end
  | |- context [v_bg2 dims _ _] => let P := constr:(b_bg2 dims Ok tid blk Tid Blk) in let T := type of P in lazymatch goal with _ : T |- _ => fail | _ => pose proof P end
  | |- context [v_bgxpart dims _ _] => let P := constr:(b_bgxpart dims Ok tid blk Tid Blk) in let T := type of P in lazymatch goal with _ : T |- _ => fail | _ => pose proof P end
  | |- context [v_bbsp dims _] => let P := constr:(b_bbsp dims Ok tid blk Tid Blk) in let T := type of P in lazymatch goal with _ : T |- _ => fail | _ => pose proof P end
  | |- context [v_bjks dims _ _] => let P := constr:(b_bjks dims Ok tid blk Tid Blk) in let T := type of P in lazymatch goal with _ : T |- _ => fail | _ => pose proof P end
  | |- context [v_bjp dims _ _] => let P := constr:(b_bjp dims Ok tid blk Tid Blk) in let T := type of P in lazymatch goal with _ : T |- _ => fail | _ => pose proof P end
  | |- context [v_bjm dims _ _] => let P := constr:(b_bjm dims Ok tid blk Tid Blk) in let T := type of P in lazymatch goal with _ : T |- _ => fail | _ => pose proof P end
  | |- context [v_hp1 dims _ _] => let P := constr:(b_hp1 dims Ok tid blk Tid Blk) in let T := type of P in lazymatch goal with _ : T |- _ => fail | _ => pose proof P end
  | |- context [v_hpidx dims _ _] => let P := constr:(b_hpidx dims Ok tid blk Tid Blk) in let T := type of P in lazymatch goal with _ : T |- _ => fail | _ => pose proof P end
  | |- context [v_qp dims _] => let P := constr:(b_qp dims Ok tid blk Tid Blk) in let T := type of P in lazymatch goal with _ : T |- _ => fail | _ => pose proof P end
  | |- context [v_lrb dims _] => let P := constr:(b_lrb dims Ok tid blk Tid Blk) in let T := type of P in lazymatch goal with _ : T |- _ => fail | _ => pose proof P end
  end.
Ltac bnd := rewrite ?modulus_value; caps_goal; pose proof (c_hu dims Ok tid blk Tid Blk); pose proof (c_threads dims Ok tid blk Tid Blk);
  pose proof (c_hidden dims Ok tid blk Tid Blk); pose proof (c_units dims Ok tid blk Tid Blk); pose proof (c_batch dims Ok tid blk Tid Blk);
  pose proof (c_ks dims Ok tid blk Tid Blk); pose proof (c_br dims Ok tid blk Tid Blk);
  first [lia|nia|unfold z in *; lia].

Ltac vsimpl := unfold_names; repeat first [rewrite value_lane by lia|rewrite value_kid|rewrite value_kc|rewrite value_fam by lia];
  cbn [single_value const_value fam_value round_value lane_value].
Ltac inlist := first [left; reflexivity|right; inlist].
Ltac inid := match goal with
  | |- In ?x (?l ++ [?y]) => apply in_or_app; first [right; left; reflexivity|left; inid]
  | |- In ?x (?l ++ ?m) => apply in_or_app; first [left; inid|right; inid]
  | |- In ?x (_ :: _) => first [left; reflexivity|right; inid]
  | |- In ?x (map _ _) => apply in_map; apply in_seq; lia
  | |- In ?x ?ids => first
      [ match goal with Ext : forall _, In _ _ -> In _ ids |- _ => apply Ext; inid end
      | match goal with ExtF : forall _, (_ < _)%nat -> In _ ids |- _ => apply ExtF; lia end ]
  end.
Ltac notin_hyp Hin :=
  match type of Hin with
  | In _ (_ ++ _) => apply in_app_or in Hin; destruct Hin as [Hin|Hin]; notin_hyp Hin
  | In _ [] => destruct Hin
  | In _ (flat_map _ _) => let y := fresh "y" in let Hy := fresh "Hy" in
      apply in_flat_map in Hin; destruct Hin as [y [Hy Hin]]; apply in_seq in Hy; cbn beta in Hin; notin_hyp Hin
  | In _ (map _ _) => let x := fresh "x" in let Ex := fresh "Ex" in let Hx := fresh "Hx" in
      apply in_map_iff in Hin; destruct Hin as [x [Ex Hx]]; try apply in_seq in Hx; unfold_ids_in Ex; lia
  | In _ (_ :: _) => destruct Hin as [Hin|Hin]; [unfold_ids_in Hin; lia|notin_hyp Hin]
  | In ?r ?ids => first
      [ match goal with Fresh : forall _, In _ _ -> ~ In _ ids |- _ =>
          revert Hin; apply Fresh; cbn [In]; inlist end
      | match goal with Out : forall _ _, (_ < 128)%nat -> _ -> ~ In _ ids |- _ =>
          unfold_ids_in Hin; revert Hin; apply Out; lia end
      | match goal with Args : forall _, In _ ids -> (8 <= _)%nat |- _ =>
          apply Args in Hin; unfold_ids_in Hin; lia end ]
  end.
Ltac notin := let Hin := fresh "Hin" in intro Hin; notin_hyp Hin.
Ltac notin_args Hin :=
  match type of Hin with
  | In _ (_ ++ _) => apply in_app_or in Hin; destruct Hin as [Hin|Hin]; notin_args Hin
  | In _ [] => destruct Hin
  | In _ (flat_map _ _) => let y := fresh "y" in let Hy := fresh "Hy" in
      apply in_flat_map in Hin; destruct Hin as [y [Hy Hin]]; cbn beta in Hin; notin_args Hin
  | In _ (map _ _) => let x := fresh "x" in let Ex := fresh "Ex" in let Hx := fresh "Hx" in
      apply in_map_iff in Hin; destruct Hin as [x [Ex Hx]]; subst; unfold_names; unfold kid, kc, fam, lane; lia
  | In _ (_ :: _) => destruct Hin as [Hin|Hin]; [subst; unfold_names; unfold kid, kc, fam, lane; lia|notin_args Hin]
  end.
Ltac fresh0 := first [apply kid_fresh|apply kc_fresh|apply fam_fresh; [|lia]]; exact Fresh0.
Ltac evalb := match goal with
  | |- eval_scalar _ (index_binary Add) _ = _ => apply eval_index_add; bnd
  | |- eval_scalar _ (index_binary Mul) _ = _ => apply eval_index_multiply; bnd
  | |- eval_scalar _ (index_binary DivU) _ = _ => apply eval_index_divu; bnd
  | |- eval_scalar _ (index_binary RemU) _ = _ => apply eval_index_remu; bnd
  end.
Ltac one_step := match goal with
  | |- code_run _ _ _ _ _ [ScalarInstruction _ (index_constant _) []] _ _ _ _ _ =>
      eapply run_index_const; [exact checked|bnd|vsimpl; reflexivity|notin|fresh0]
  | |- code_run _ _ _ _ _ [ScalarInstruction _ (index_binary _) [_; _]] _ _ _ _ _ =>
      eapply run_index_bin; [exact checked|inid|inid|vsimpl; reflexivity|vsimpl; reflexivity|evalb|vsimpl; reflexivity|notin|fresh0]
  | |- code_run _ _ _ _ _ [ScalarInstruction _ (index_compare _) [_; _]] _ _ _ _ _ =>
      eapply run_index_cmp; [exact checked|inid|inid|vsimpl; reflexivity|vsimpl; reflexivity|bnd|bnd|vsimpl; reflexivity|notin|fresh0]
  | |- code_run _ _ _ _ _ [GpuIdentityInstruction _ _ _] _ _ _ _ _ =>
      eapply run_identity; [exact checked|exact width|vsimpl; reflexivity|notin|fresh0]
  | |- code_run _ _ _ _ _ [FloatingInstruction _ (FloatConstant _ _) _] _ _ _ _ _ =>
      eapply run_float_constant; [exact checked|reflexivity|vsimpl; reflexivity|notin|fresh0]
  end.
Ltac chain := unfold i_const, i_bin, i_cmp; repeat (eapply run_cons_snoc; [one_step|]);
  match goal with |- code_run _ _ _ _ _ (?i :: _) _ _ _ _ _ => idtac "STUCK" i; fail 1 | _ => apply run_nil_end end.

(** ** The dot rows and the transfer rounds *)
Lemma run_rows : forall ids M,
  (forall x, In x [id_q; id_lr; id_b0] -> In x ids) -> (forall b, (b < r_br dims)%nat -> In (id_kb b) ids) ->
  (forall t n, (t < 128)%nat -> (20 <= t <= 27)%nat \/ ((t = 8 \/ t = 9) /\ (n = 65 \/ n = 66))%nat -> ~ In (t + 128 * n)%nat ids) ->
  exists steps, run (p_rows dims) (E ids) M steps (E (ids ++ results_of (p_rows dims))) M /\ run_events steps = [].
Proof.
  intros ids M Ext ExtF Out; unfold p_rows, i_opc; rewrite !results_of_app, results_of_flat_map.
  cbn [results_of flat_map instr_results app i_const i_bin i_cmp].
  set (pre := [kc 65; kid 65; kc 66; kid 66]).
  assert (Pre : exists steps, run [i_const (kc 65) (z (r_pitch dims)); i_bin Mul (kid 65) id_q (kc 65);
      i_const (kc 66) (z (rd_batch dims)); i_bin Mul (kid 66) id_lr (kc 66)] (E ids) M steps (E (ids ++ pre)) M /\
      run_events steps = []).
  { eexists; split; [unfold pre; chain|reflexivity]. }
  destruct Pre as [s1 [R1 E1]].
  destruct (run_flat_seq V Index64 cfg context expected types env0
    (fun b => [i_bin Add (id_b0b b) id_b0 (id_kb b); i_const (fam 26 b) (z (r_slab dims));
      i_bin Mul (id_hb1 b) (id_b0b b) (fam 26 b); i_bin Add (id_hbase b) (id_hb1 b) id_qp;
      i_bin Add (id_pl2 b) id_lrb (id_b0b b); i_const (fam 27 b) (z (rd_slices dims));
      i_bin Mul (id_pl3 b) (id_pl2 b) (fam 27 b); i_bin Add (id_pidx b) (id_pl3 b) id_q])
    (fun b => [id_b0b b; fam 26 b; id_hb1 b; id_hbase b; id_pl2 b; fam 27 b; id_pl3 b; id_pidx b])
    0 (r_br dims) (ids ++ pre) M) as [s2 [R2 E2]].
  { intros b Range.
    assert (Zb : z b < 2^12) by (pose proof (c_br dims Ok tid blk Tid Blk); unfold z in *; lia).
    pose proof (f_b0b dims Ok tid blk Tid Blk b Zb); pose proof (f_hb1 dims Ok tid blk Tid Blk b Zb);
    pose proof (f_hbase dims Ok tid blk Tid Blk b Zb); pose proof (f_pl2 dims Ok tid blk Tid Blk b Zb);
    pose proof (f_pl3 dims Ok tid blk Tid Blk b Zb); pose proof (f_pidx dims Ok tid blk Tid Blk b Zb).
    unfold pre; eexists; split; [chain|reflexivity]. }
  exists (s1 ++ s2); split; [|rewrite run_events_app, E1, E2; reflexivity].
  unfold pre in R1, R2; exact (run_app_ids _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R1 R2).
Qed.

Definition round_ids (r : nat) := (fun r => [id_e r; fam 90 r; id_ok r; fam 91 r; id_hb r; id_hm r; fam 92 r; id_hk r; id_hbd r; fam 93 r; id_h0r r; id_h0b r;
      fam 94 r; id_ob r; id_ob2 r; id_orb r; fam 95 r; id_hsb r; fam 96 r; id_hkks r; fam 97 r; id_hkp r; id_hkm r; id_hs1 r;
      id_hsbase r]) r ++ flat_map (fun l => [id_h0i r l; id_ori r l; id_hsi r l]) (seq 0 4).

Lemma run_rounds : forall ids M,
  (forall x, In x [id_tid; id_db; id_dh] -> In x ids) -> (forall r, (r < r_rounds dims)%nat -> In (id_kr r) ids) ->
  (forall l, (l < 4)%nat -> In (id_kl l) ids) ->
  (forall t n, (t < 128)%nat -> (30 <= t <= 53 \/ 90 <= t <= 97)%nat -> ~ In (t + 128 * n)%nat ids) ->
  exists steps, run (flat_map (p_round dims) (round_list dims)) (E ids) M steps (E (ids ++ flat_map round_ids (round_list dims))) M /\
    run_events steps = [].
Proof.
  intros ids M Ext ExtF ExtL Out; unfold round_list.
  apply (run_flat_seq V Index64 cfg context expected types env0 (p_round dims) round_ids 0 (r_rounds dims) ids M).
  intros r Range.
  assert (Hr : 0 <= z (r * rd_threads dims) < 2^25) by (eapply rounds_cap; try eassumption; lia).
  pose proof (f_e dims Ok tid blk Tid Blk r Hr); pose proof (f_hb dims Ok tid blk Tid Blk r Hr);
  pose proof (f_hm dims Ok tid blk Tid Blk r Hr); pose proof (f_hk dims Ok tid blk Tid Blk r Hr);
  pose proof (f_hbd dims Ok tid blk Tid Blk r Hr); pose proof (f_h0r dims Ok tid blk Tid Blk r Hr);
  pose proof (f_h0b dims Ok tid blk Tid Blk r Hr); pose proof (f_ob dims Ok tid blk Tid Blk r Hr);
  pose proof (f_ob2 dims Ok tid blk Tid Blk r Hr); pose proof (f_orb dims Ok tid blk Tid Blk r Hr);
  pose proof (f_hsb dims Ok tid blk Tid Blk r Hr); pose proof (f_hkks dims Ok tid blk Tid Blk r Hr);
  pose proof (f_hkp dims Ok tid blk Tid Blk r Hr); pose proof (f_hkm dims Ok tid blk Tid Blk r Hr);
  pose proof (f_hs1 dims Ok tid blk Tid Blk r Hr); pose proof (f_hsbase dims Ok tid blk Tid Blk r Hr).
  set (pre := ids ++ flat_map round_ids (seq 0 (r - 0))).
  assert (First : exists steps, run ((fun r => [i_bin Add (id_e r) id_tid (id_kr r);
      i_const (fam 90 r) (z (r_vec dims)); i_cmp ULt (id_ok r) (id_e r) (fam 90 r);
      i_const (fam 91 r) (z (rd_hidden dims / 4)); i_bin DivU (id_hb r) (id_e r) (fam 91 r); i_bin RemU (id_hm r) (id_e r) (fam 91 r);
      i_const (fam 92 r) 4; i_bin Mul (id_hk r) (id_hm r) (fam 92 r);
      i_bin Add (id_hbd r) id_db (id_hb r); i_const (fam 93 r) (z (rd_hidden dims)); i_bin Mul (id_h0r r) (id_hbd r) (fam 93 r);
      i_bin Add (id_h0b r) (id_h0r r) (id_hk r);
      i_const (fam 94 r) (z (rd_out_b dims)); i_bin Mul (id_ob r) (id_hb r) (fam 94 r);
      i_bin Add (id_ob2 r) (id_ob r) id_dh; i_bin Add (id_orb r) (id_ob2 r) (id_hk r);
      i_const (fam 95 r) (z (r_slab dims)); i_bin Mul (id_hsb r) (id_hb r) (fam 95 r);
      i_const (fam 96 r) (z (r_ks dims)); i_bin DivU (id_hkks r) (id_hk r) (fam 96 r);
      i_const (fam 97 r) (z (r_pitch dims)); i_bin Mul (id_hkp r) (id_hkks r) (fam 97 r);
      i_bin RemU (id_hkm r) (id_hk r) (fam 96 r);
      i_bin Add (id_hs1 r) (id_hsb r) (id_hkp r); i_bin Add (id_hsbase r) (id_hs1 r) (id_hkm r)]) r) (E pre) M steps (E (pre ++ (fun r => [id_e r; fam 90 r; id_ok r; fam 91 r; id_hb r; id_hm r; fam 92 r; id_hk r; id_hbd r; fam 93 r; id_h0r r; id_h0b r;
      fam 94 r; id_ob r; id_ob2 r; id_orb r; fam 95 r; id_hsb r; fam 96 r; id_hkks r; fam 97 r; id_hkp r; id_hkm r; id_hs1 r;
      id_hsbase r]) r)) M /\ run_events steps = []).
  { unfold pre, round_ids; cbn beta; eexists; split; [chain|reflexivity]. }
  destruct First as [s1 [R1 E1]].
  destruct (run_flat_seq V Index64 cfg context expected types env0 (fun l => [i_bin Add (id_h0i r l) (id_h0b r) (id_kl l); i_bin Add (id_ori r l) (id_orb r) (id_kl l);
      i_bin Add (id_hsi r l) (id_hsbase r) (id_kl l)]) (fun l => [id_h0i r l; id_ori r l; id_hsi r l]) 0 4 (pre ++ (fun r => [id_e r; fam 90 r; id_ok r; fam 91 r; id_hb r; id_hm r; fam 92 r; id_hk r; id_hbd r; fam 93 r; id_h0r r; id_h0b r;
      fam 94 r; id_ob r; id_ob2 r; id_orb r; fam 95 r; id_hsb r; fam 96 r; id_hkks r; fam 97 r; id_hkp r; id_hkm r; id_hs1 r;
      id_hsbase r]) r) M) as [s2 [R2 E2]].
  { intros l Lane.
    pose proof (f_h0i dims Ok tid blk Tid Blk r Hr l ltac:(lia)); pose proof (f_ori dims Ok tid blk Tid Blk r Hr l ltac:(lia));
    pose proof (f_hsi dims Ok tid blk Tid Blk r Hr l ltac:(lia)).
    unfold pre, round_ids; cbn beta; eexists; split; [chain|reflexivity]. }
  exists (s1 ++ s2); split; [|rewrite run_events_app, E1, E2; reflexivity].
  unfold round_ids; rewrite app_assoc; exact (code_run_app _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R1 R2).
Qed.

(** ** The register loads *)
Lemma flat_map_single : forall (A B : Type) (f : A -> B) l, flat_map (fun x => [f x]) l = map f l.
Proof. intros A B f l; induction l as [|x l IH]; [reflexivity|cbn; rewrite IH; reflexivity]. Qed.

Variables (M : byte_memory) (dw db : memref_descriptor) (ew eb : Z) (domw domb : memory_domain) (basew baseb : Z).
Variables (bytesW bytesB : Z -> list Z).
Local Notation owner := (execution_access_context context).
Hypothesis ViewW : env0 id_whh = Some (FloatingMemrefBinding Binary32 dw).
Hypothesis ReadyW : view_at Index64 cfg owner ReadAccess M dw ew domw basew.
Hypothesis WordW : forall pos, 0 <= pos < ew -> word_at M (view_allocation dw) pos (bytesW pos).
Hypothesis LdW : forall pos, ld 0 id_whh pos = flat_load_binding Index64 cfg (bytesW pos).
Hypothesis RangeW : v_dot dims tid = true -> forall k, (k < r_ks dims)%nat -> 0 <= v_wbase dims tid blk + z k < ew.
Hypothesis ViewB : env0 id_bhh = Some (FloatingMemrefBinding Binary32 db).
Hypothesis ReadyB : view_at Index64 cfg owner ReadAccess M db eb domb baseb.
Hypothesis WordB : forall pos, 0 <= pos < eb -> word_at M (view_allocation db) pos (bytesB pos).
Hypothesis LdB : forall pos, ld 0 id_bhh pos = flat_load_binding Index64 cfg (bytesB pos).
Hypothesis RangeB : v_pa dims tid = true -> 0 <= v_bidx dims tid blk < eb.

Definition w_event pos := word_event owner ReadAccess (view_allocation dw) domw basew pos
  (flat_load_value Index64 cfg (bytesW pos)) (bytesW pos).
Definition b_event pos := word_event owner ReadAccess (view_allocation db) domb baseb pos
  (flat_load_value Index64 cfg (bytesB pos)) (bytesB pos).
Definition weight_events := if v_dot dims tid then map (fun k => w_event (v_wbase dims tid blk + z k)) (ks_list dims) else [].
Definition bias_events := if v_pa dims tid then [b_event (v_bidx dims tid blk)] else [].

Lemma run_weights : forall ids,
  (forall x, In x [id_wbase] -> In x ids) -> (forall k, (k < r_ks dims)%nat -> In (id_kk k) ids) ->
  (forall x, In x [id_dot; id_fzero] -> In x ids) ->
  (forall t n, (t < 128)%nat -> (10 <= t <= 12)%nat -> ~ In (t + 128 * n)%nat ids) ->
  (forall x, In x ids -> (8 <= x)%nat) ->
  exists steps, run [p_weights dims] (E ids) M steps (E (ids ++ map id_w (ks_list dims))) M /\
    run_events steps = weight_events.
Proof.
  intros ids Ext ExtF ExtD Out Args.
  assert (Typed : runtime_arguments_check Index64 (map (fun _ => f32) (ks_list dims)) (map V (map id_w (ks_list dims))) = true).
  { replace (map (fun _ => f32) (ks_list dims)) with (map (fun _ => FloatingType Binary32) (map id_w (ks_list dims)))
      by (rewrite map_map; reflexivity).
    apply words_typed; intros x Inside; apply in_map_iff in Inside as [k [<- _]].
    vsimpl; unfold v_w; destruct (v_dot dims tid); [unfold v_wl; rewrite LdW; apply load_binding_word|].
    exists 0; split; reflexivity. }
  assert (Results : NoDup (map id_w (ks_list dims)) /\ forall r, In r (map id_w (ks_list dims)) -> ~ In r ids /\ env0 r = None).
  { split; [unfold ks_list; apply map_nodup; [intros ? ? Heq; unfold_ids_in Heq; lia|apply seq_NoDup]|]; intros r Inside; apply in_map_iff in Inside as [k [<- _]]; split; [notin|fresh0]. }
  destruct Results as [Unique Fresh].
  destruct (v_dot dims tid) eqn:Dot.
  - destruct (run_flat_seq_ev V Index64 cfg context YieldExit (map (fun _ => f32) (ks_list dims)) env0
      (fun k => [i_bin Add (id_widx k) id_wbase (id_kk k); LoadInstruction (id_wl k) id_whh [id_widx k]])
      (fun k => [id_widx k; id_wl k]) (fun k => [w_event (v_wbase dims tid blk + z k)]) 0 (r_ks dims) ids M)
      as [steps [Run Events]].
    { intros k Range; pose proof (RangeW eq_refl k ltac:(lia)) as Pos.
      eexists; split.
      - eapply run_cons_snoc; [unfold i_bin; one_step|].
        eapply run_cons_snoc; [eapply run_word_load; [exact checked|exact ReadyW|exact Pos|notin|exact ViewW|inid
          |vsimpl; reflexivity|apply WordW; exact Pos|vsimpl; unfold v_wl; apply LdW|notin|fresh0]|].
        apply run_nil_end.
      - reflexivity. }
    exists (None :: steps ++ [None]); split;
      [|change (run_events (steps ++ [None]) = weight_events); rewrite run_events_app, Events;
        cbn [run_events flat_map observation_list]; rewrite app_nil_r; unfold weight_events; rewrite Dot; unfold ks_list;
        apply (flat_map_single _ _ (fun k => w_event (v_wbase dims tid blk + z k)))].
    eapply run_choice with (fc := true); [exact checked|inid|vsimpl; rewrite Dot; reflexivity| |
      |exact Typed|exact Unique|exact Fresh].
    + apply block_yield_run; exact Run.
    + rewrite lookup_bindings_senv; [rewrite !map_map; f_equal; apply map_ext_in; intros k Inside; vsimpl; unfold v_w; rewrite Dot;
        reflexivity|].
      intros x Inside; apply in_map_iff in Inside as [k [<- Ik]]; apply in_or_app; right; apply in_flat_map; exists k;
        split; [exact Ik|right; left; reflexivity].
  - exists [None; None]; split; [|unfold weight_events; rewrite Dot; reflexivity].
    eapply run_choice with (fc := false) (steps := []); [exact checked|inid|vsimpl; rewrite Dot; reflexivity|apply segment_refl
      | |exact Typed|exact Unique|exact Fresh].
    rewrite lookup_bindings_senv; [rewrite !map_map; f_equal; apply map_ext_in; intros k Inside; vsimpl; unfold v_w; rewrite Dot;
      reflexivity|].
    intros x Inside; apply in_map_iff in Inside as [k [<- _]]; inid.
Qed.

Lemma run_bias : forall ids,
  (forall x, In x [id_pa; id_bidx; id_fzero] -> In x ids) ->
  (forall t n, (t < 128)%nat -> (t = 8 /\ (n = 72 \/ n = 73))%nat -> ~ In (t + 128 * n)%nat ids) ->
  (forall x, In x ids -> (8 <= x)%nat) ->
  exists steps, run [p_bias] (E ids) M steps (E (ids ++ [id_abias])) M /\ run_events steps = bias_events.
Proof.
  intros ids Ext Out Args.
  assert (Typed : runtime_arguments_check Index64 [f32] (map V [id_abias]) = true).
  { apply (words_typed V [id_abias]); intros x [<-|[]]; vsimpl; unfold v_abias; destruct (v_pa dims tid);
      [unfold v_blb; rewrite LdB; apply load_binding_word|exists 0; split; reflexivity]. }
  assert (Fresh : forall r, In r [id_abias] -> ~ In r ids /\ env0 r = None) by (intros r [<-|[]]; split; [notin|fresh0]).
  unfold p_bias, guarded_load; cbn [app]; destruct (v_pa dims tid) eqn:Pa.
  - pose proof (RangeB eq_refl) as Pos.
    eexists; split.
    + eapply run_choice with (fc := true); [exact checked|inid|vsimpl; rewrite Pa; reflexivity| | |exact Typed
        |repeat constructor; intros []|exact Fresh].
      * apply block_yield_run; eapply run_cons_snoc; [eapply run_word_load; [exact checked|exact ReadyB|exact Pos|notin|exact ViewB
          |inid|vsimpl; reflexivity|apply WordB; exact Pos|vsimpl; unfold v_blb; apply LdB|notin|fresh0]|apply run_nil_end].
      * rewrite lookup_bindings_senv; [cbn [map]; vsimpl; unfold v_abias; rewrite Pa; reflexivity|].
        intros x [<-|[]]; apply in_or_app; right; left; reflexivity.
    + cbn [run_events flat_map observation_list app]; unfold bias_events; rewrite Pa; reflexivity.
  - exists [None; None]; split; [|unfold bias_events; rewrite Pa; reflexivity].
    eapply run_choice with (fc := false) (steps := []); [exact checked|inid|vsimpl; rewrite Pa; reflexivity|apply segment_refl
      | |exact Typed|repeat constructor; intros []|exact Fresh].
    rewrite lookup_bindings_senv; [cbn [map]; vsimpl; unfold v_abias; rewrite Pa; reflexivity|].
    intros x [<-|[]]; inid.
Qed.

(** ** The whole prologue *)
Definition ids_I1 := ([] ++ ids_identities) ++ ids_constants dims.
Definition ids_I2 := ids_I1 ++ results_of (p_block dims).
Definition ids_I3 := ids_I2 ++ results_of (p_dot dims).
Definition ids_I4 := ids_I3 ++ results_of (p_gate dims).
Definition ids_I5 := ids_I4 ++ results_of (p_cell dims).
Definition ids_I6 := ids_I5 ++ results_of (p_rows dims).
Definition ids_I7 := ids_I6 ++ flat_map round_ids (round_list dims).
Definition ids_I8 := ids_I7 ++ map id_w (ks_list dims).
(** The ids bound by the prologue, in order. *)
Definition prologue_ids := ids_I8 ++ [id_abias].

Ltac expand := unfold ids_I8, ids_I7, ids_I6, ids_I5, ids_I4, ids_I3, ids_I2, ids_I1, ids_identities, ids_constants, round_ids,
  ks_list, slice_list, lane_list, row_list, round_list, gate_list, p_block, p_dot, p_gate, p_cell, p_rows, i_opc, i_cmpc in *;
  rewrite ?results_of_app, ?results_of_flat_map in *; cbn [results_of flat_map instr_results app i_const i_bin i_cmp] in *.
Ltac inmap := repeat rewrite in_app_iff; repeat (first [left; apply in_map; apply in_seq; lia|right]).
Ltac allnot := let r := fresh "r" in let Hr := fresh "Hr" in intros r Hr; expand;
  repeat (destruct Hr as [Hr|Hr]; [subst r; notin|]); destruct Hr.
Ltac allout := let t := fresh "t" in let n := fresh "n" in let Lt := fresh "Lt" in let C := fresh "C" in
  intros t n Lt C; expand; notin.

Theorem run_prologue : exists steps, run (r_prologue dims) (E []) M steps (E prologue_ids) M /\
  run_events steps = weight_events ++ bias_events.
Proof.
  assert (R0 : exists steps, run (p_identities dims) (E []) M steps (E ([] ++ ids_identities)) M /\ run_events steps = [])
    by (eapply run_identities; eassumption).
  assert (R1 : exists steps, run (p_constants dims) (E ([] ++ ids_identities)) M steps (E ids_I1) M /\ run_events steps = [])
    by (eapply run_constants; eassumption).
  assert (R2 : exists steps, run (p_block dims) (E ids_I1) M steps (E ids_I2) M /\ run_events steps = []).
  { eapply run_block; try eassumption; [intros x Hx; expand; destruct Hx as [<-|[<-|[]]]; inid|allnot]. }
  assert (R3 : exists steps, run (p_dot dims) (E ids_I2) M steps (E ids_I3) M /\ run_events steps = []).
  { eapply run_dot; try eassumption; [intros x Hx; expand; destruct Hx as [<-|[<-|[<-|[]]]]; inid|allnot]. }
  assert (R4 : exists steps, run (p_gate dims) (E ids_I3) M steps (E ids_I4) M /\ run_events steps = []).
  { eapply run_gate; try eassumption; [intros x Hx; expand; destruct Hx as [<-|[<-|[<-|[]]]]; inid|allnot]. }
  assert (R5 : exists steps, run (p_cell dims) (E ids_I4) M steps (E ids_I5) M /\ run_events steps = []).
  { eapply run_cell; try eassumption; [intros x Hx; expand; destruct Hx as [<-|[<-|[<-|[<-|[]]]]]; inid|allnot]. }
  assert (R6 : exists steps, run (p_rows dims) (E ids_I5) M steps (E ids_I6) M /\ run_events steps = []).
  { apply run_rows; [intros x Hx; expand; destruct Hx as [<-|[<-|[<-|[]]]]; inid|intros b Hb; expand; inid|allout]. }
  assert (R7 : exists steps, run (flat_map (p_round dims) (round_list dims)) (E ids_I6) M steps (E ids_I7) M /\
    run_events steps = []).
  { apply run_rounds; [intros x Hx; expand; destruct Hx as [<-|[<-|[<-|[]]]]; inid|intros r Hr; expand; inid
      |intros l Hl; expand; inid|allout]. }
  assert (R8 : exists steps, run [p_weights dims] (E ids_I7) M steps (E ids_I8) M /\ run_events steps = weight_events).
  { apply run_weights; [intros x Hx; expand; destruct Hx as [<-|[]]; inid|intros k Hk; expand; inid
      |intros x Hx; expand; destruct Hx as [<-|[<-|[]]]; inid|allout|].
    intros x Hx; expand; notin_args Hx. }
  assert (R9 : exists steps, run [p_bias] (E ids_I8) M steps (E prologue_ids) M /\ run_events steps = bias_events).
  { apply run_bias; [intros x Hx; expand; destruct Hx as [<-|[<-|[<-|[]]]]; inid|allout|].
    intros x Hx; expand; notin_args Hx. }
  destruct R0 as [s0 [Q0 E0]], R1 as [s1 [Q1 E1]], R2 as [s2 [Q2 E2]], R3 as [s3 [Q3 E3]], R4 as [s4 [Q4 E4]],
    R5 as [s5 [Q5 E5]], R6 as [s6 [Q6 E6]], R7 as [s7 [Q7 E7]], R8 as [s8 [Q8 E8]], R9 as [s9 [Q9 E9]].
  exists (s0 ++ s1 ++ s2 ++ s3 ++ s4 ++ s5 ++ s6 ++ s7 ++ s8 ++ s9); split.
  - unfold r_prologue.
    repeat (eapply code_run_app; [eassumption|]).
    exact (code_run_app _ _ _ _ _ [p_weights dims] [p_bias] _ _ _ _ _ _ _ _ Q8 Q9).
  - rewrite !run_events_app, E0, E1, E2, E3, E4, E5, E6, E7, E8, E9; reflexivity.
Qed.
End Prologue.
