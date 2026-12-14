(** * The prologue of the persistent RNN kernel as one thread's run (milestone 7)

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
From Kcert.Forms.rnn_persistent Require Import RnnKernel RnnIds RnnRun RnnIndex RnnEnv.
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
  first [lia|nia|unfold z in *; lia].

Ltac vsimpl := unfold_names; repeat first [rewrite value_lane by lia|rewrite value_kid|rewrite value_kc|rewrite value_fam by lia];
  cbn [single_value const_value fam_value round_value lane_value].
Ltac inlist := first [left; reflexivity|right; inlist].
Ltac inid := match goal with
  | |- In ?x (?l ++ [?y]) => apply in_or_app; first [right; left; reflexivity|left; inid]
  | |- In ?x (?l ++ ?m) => apply in_or_app; first [left; inid|right; inid]
  | |- In ?x (_ :: _) => inlist
  | |- In ?x ?ids => first
      [ match goal with Ext : forall _, In _ _ -> In _ ids |- _ => apply Ext; cbn [In]; inlist end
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
          unfold_ids_in Hin; revert Hin; apply Out; lia end ]
  end.
Ltac notin := let Hin := fresh "Hin" in intro Hin; notin_hyp Hin.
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

(** ** Identities *)
Definition ids_identities := [id_tid; id_blk; id_zero; id_one; id_tm1; id_fzero].
Lemma run_identities : forall M, exists steps,
  run (p_identities dims) (E []) M steps (E ([] ++ ids_identities)) M /\ run_events steps = [].
Proof.
  intros M.
  assert (Ext : forall x, In x [] -> In x ([] : list nat)) by (intros x []).
  assert (Fresh : forall r, In r [] -> ~ In r ([] : list nat)) by (intros r _ []).
  eexists; split; [unfold p_identities, ids_identities; chain|reflexivity].
Qed.

(** ** The constant families *)
Lemma map_nodup : forall (g : nat -> nat) l, (forall x y, g x = g y -> x = y) -> NoDup l -> NoDup (map g l).
Proof.
  intros g l Inj Unique; induction Unique as [|x l Out Unique IH]; cbn [map]; constructor; [|exact IH].
  intros Member; apply in_map_iff in Member as [y [Ey Iy]]; apply Inj in Ey; subst; contradiction.
Qed.
Ltac fam_nodup := apply map_nodup; [intros ? ? Heq; unfold_ids_in Heq; lia|apply seq_NoDup].

Lemma rounds_cap : forall r, (r < r_rounds dims)%nat -> 0 <= z (r * rd_threads dims) < 2^25.
Proof.
  intros r Lt; allcaps; unfold r_rounds in Lt; unfold z in *.
  assert (Le : (r * rd_threads dims <= r_vec dims + rd_threads dims)%nat).
  { destruct (Nat.eq_dec (rd_threads dims) 0) as [Zero|Pos]; [rewrite Zero; lia|].
    pose proof (Nat.div_mod (r_vec dims + rd_threads dims - 1) (rd_threads dims) Pos).
    pose proof (Nat.mod_upper_bound (r_vec dims + rd_threads dims - 1) (rd_threads dims) Pos). nia. }
  lia.
Qed.

Definition ids_constants := map id_kk (ks_list dims) ++ map id_kq (slice_list dims) ++ map id_kl lane_list ++
  map id_kb (row_list dims) ++ map id_kr (round_list dims) ++ map id_kg (gate_list dims).

Ltac famconst := apply run_const_map; [exact checked| |fam_nodup];
  let x := fresh "x" in let Hx := fresh "Hx" in intros x Hx; apply in_seq in Hx;
  split; [|split; [vsimpl; reflexivity|split; [notin|fresh0]]].

Lemma run_constants : forall M, exists steps,
  run (p_constants dims) (E ([] ++ ids_identities)) M steps (E (([] ++ ids_identities) ++ ids_constants)) M /\
    run_events steps = [].
Proof.
  intros M; unfold p_constants, ids_constants, ids_identities, ks_list, slice_list, lane_list, row_list, round_list, gate_list.
  eexists; split.
  - eapply run_app_ids; [famconst; allcaps; unfold z in *; lia|].
    eapply run_app_ids; [famconst; allcaps; unfold z in *; lia|].
    eapply run_app_ids; [famconst; unfold z; lia|].
    eapply run_app_ids; [famconst; allcaps; unfold z in *; lia|].
    eapply run_app_ids; [famconst; pose proof (rounds_cap x ltac:(lia)); lia|].
    famconst; unfold r_gates in Hx; destruct (rd_lstm dims); allcaps; unfold z in *; nia.
  - rewrite !run_events_app, !run_events_none; reflexivity.
Qed.

(** ** The singleton groups *)
Ltac group_run Gdef :=
  intros ids M Ext Fresh; unfold Gdef, i_opc, i_cmpc in *; cbn [results_of flat_map instr_results app i_const i_bin i_cmp] in *;
  eexists; split; [chain|reflexivity].

Lemma run_block : forall ids M,
  (forall x, In x [id_blk; id_zero] -> In x ids) -> (forall r, In r (results_of (p_block dims)) -> ~ In r ids) ->
  exists steps, run (p_block dims) (E ids) M steps (E (ids ++ results_of (p_block dims))) M /\ run_events steps = [].
Proof. group_run p_block. Qed.
Lemma run_dot : forall ids M,
  (forall x, In x [id_tid; id_j0; id_d] -> In x ids) -> (forall r, In r (results_of (p_dot dims)) -> ~ In r ids) ->
  exists steps, run (p_dot dims) (E ids) M steps (E (ids ++ results_of (p_dot dims))) M /\ run_events steps = [].
Proof. group_run p_dot. Qed.
Lemma run_gate : forall ids M,
  (forall x, In x [id_tid; id_j0; id_d] -> In x ids) -> (forall r, In r (results_of (p_gate dims)) -> ~ In r ids) ->
  exists steps, run (p_gate dims) (E ids) M steps (E (ids ++ results_of (p_gate dims))) M /\ run_events steps = [].
Proof. group_run p_gate. Qed.
Lemma run_cell : forall ids M,
  (forall x, In x [id_tid; id_j0; id_d; id_dgh] -> In x ids) -> (forall r, In r (results_of (p_cell dims)) -> ~ In r ids) ->
  exists steps, run (p_cell dims) (E ids) M steps (E (ids ++ results_of (p_cell dims))) M /\ run_events steps = [].
Proof. group_run p_cell. Qed.

End Prologue.
