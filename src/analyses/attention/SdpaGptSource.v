(** Captured GPT QK, broadcast mask, signed scale, row-softmax and PV. The
    external FP32 mask has a larger leading pitch than the score matrix. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps RuntimeTypes StructuredIR FloatingBits FloatingOps FloatingConversions FloatingCompute FloatingSoftware.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate.
From Kcert.Analyses.execution Require Import StructuredEquality.
From Kcert.Analyses.attention Require Import SdpaSourceTemplate.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax WarpFoldCheck.
From Kcert.Analyses.warprow Require Import WarpRowSingleSyntax WarpRowSingleFold WarpRowSingleTail WarpRowPacketCheck WarpRowLayerNormPlan.
Import ListNotations.
Local Open Scope nat_scope.

Definition sdpa_gpt_eq_body len pitch :=
 sdpa_return [sdpa_ci 3 0;sdpa_ci 4 1;sdpa_ci 5 1;sdpa_ci 6 len;sdpa_ci 7 pitch;sdpa_cf 8 0;
  sdpa_for 3 2 4 9 (sdpa_yield [sdpa_idx 10 Add 9 3;sdpa_idx 11 RemU 10 6;sdpa_idx 12 Mul 11 5;
   sdpa_idx 13 DivU 9 6;sdpa_idx 14 RemU 13 6;sdpa_idx 15 Mul 14 7;sdpa_idx 16 Add 12 15;
   LoadInstruction 17 0 [16];sdpa_cmp 18 FloatOrderedLessEqual 17 8;sdpa_cmp 19 FloatOrderedLessEqual 8 17;
   sdpa_bool 20 And 18 19;ScalarInstruction 21 (tc_op (Cast ExtendU) [Integer W1] (Integer W8)) [20];
   StoreInstruction 1 21 [9]] [])].
Definition sdpa_gpt_scale_body word :=
 sdpa_return [sdpa_ci 3 0;sdpa_ci 4 1;sdpa_cf 5 word;
  sdpa_for 3 2 4 6 (sdpa_yield [LoadInstruction 7 0 [6];sdpa_fp 8 ComputeMultiply 7 5;StoreInstruction 1 8 [6]] [])].
Definition sdpa_gpt_fill_body len :=
 sdpa_return [sdpa_ci 4 0;sdpa_ci 5 1;sdpa_ci 6 1;sdpa_ci 7 len;sdpa_cf 8 4286578688;
  ScalarInstruction 9 (tc_op (Constant 0) [] (Integer W8)) [];
  sdpa_for 4 3 5 10 (sdpa_yield [LoadInstruction 11 0 [10];sdpa_idx 12 Add 10 4;sdpa_idx 13 RemU 12 7;
   sdpa_idx 14 Mul 13 6;sdpa_idx 15 DivU 10 7;sdpa_idx 16 RemU 15 7;sdpa_idx 17 Mul 16 7;sdpa_idx 18 Add 14 17;
   LoadInstruction 19 1 [18];ScalarInstruction 20 (tc_op (Compare Ne) [Integer W8;Integer W8] (Integer W1)) [19;9];
   sdpa_sel 21 20 8 11;StoreInstruction 2 21 [10]] [])].

(** The existing warp-row checker verifies the complete fold bodies, lane
    addresses, both oriented trees and the terminal store. Its generic finish
    accepts several pointwise graphs; attention requires precisely 1/S and
    E*(1/S), the software exponential, the original two seeds and row base. *)
Definition sdpa_gpt_softmax_planb parameters main first plan :=
 let packet:=wpp_packet plan in let root:=wf_root main in let head:=wpp_head plan in
 let shared:=wpp_shared1 plan in
 wrp_source_checkb main plan && wrp_kernel_checkb main plan parameters 1 512 (Z.of_nat (16/packet)) (Z.of_nat (32*packet)) &&
 Nat.eqb (wpp_levels plan) 5 && (Nat.eqb packet 1 || Nat.eqb packet 4) &&
 Nat.eqb (wf_rows main) 2 && Nat.eqb (wf_view main) 1 && Nat.eqb (ws_view shared) 0 && Nat.eqb (wh_view head) 0 &&
 Nat.eqb (wh_column head) (wf_column main) && Nat.eqb (wh_base head) (ws_base shared) &&
 wf_instructions_eqb (wf_row_prefix main) [sdpa_idx (ws_base shared) Mul (wf_row main) (wf_columns main)] &&
 rlnp_floating_constantb root (nth O (wf_initial first) O) 4286578688 &&
 rlnp_floating_constantb root (nth O (wf_initial main) O) 0 &&
 wf_instructions_eqb [FloatingInstruction 0 (wpp_exponential plan) [1]] [sdpa_exp 0 1] &&
 match wpp_finish plan,wpp_rest plan with
 | [FloatingInstruction inv _ [unit;sum]],[FloatingInstruction value _ [numer;recip]] =>
    rlnp_floating_constantb root unit 1065353216 && Nat.eqb sum (wpp_sum_root plan) && Nat.eqb numer (wh_numerator head) &&
    Nat.eqb recip inv && Nat.eqb value (wf_value main) &&
    wf_instructions_eqb (wpp_finish plan) [sdpa_fp inv ComputeDivide unit sum] &&
    wf_instructions_eqb (wpp_rest plan) [sdpa_fp value ComputeMultiply numer inv]
 | _,_=>false end.
Definition sdpa_gpt_softmax parameters body := match wrs_describe body with
 | Some (main,first,mid)=>match wrp_make_plan main first mid with
   | Some plan=>if sdpa_gpt_softmax_planb parameters main first plan then Some (wpp_packet plan) else None
   | None=>None end | None=>None end.
Theorem sdpa_gpt_softmax_checked : forall parameters body packet,
 sdpa_gpt_softmax parameters body=Some packet -> exists main first mid plan,
 wrs_describe body=Some(main,first,mid) /\ wrp_make_plan main first mid=Some plan /\
 wrp_source_checkb main plan=true /\ packet=wpp_packet plan /\ sdpa_gpt_softmax_planb parameters main first plan=true.
Proof.
 intros p b packet;unfold sdpa_gpt_softmax;destruct(wrs_describe b)as[[[m f]mid]|]eqn:S;try discriminate.
 destruct(wrp_make_plan m f mid)as[plan|]eqn:M;try discriminate.
 destruct(sdpa_gpt_softmax_planb p m f plan)eqn:C;try discriminate;intros E;inversion E;subst.
 exists m,f,mid,plan;repeat split;try reflexivity;try assumption.
 unfold sdpa_gpt_softmax_planb in C;repeat rewrite Bool.andb_true_iff in C;tauto.
Qed.
