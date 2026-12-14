(** Exact decoded bodies of the packed row-major BMM, per-row stats, and
    direct-division normalization in the L3 frontend. SSA numbers are the
    canonical, function-local identities assigned by normalization. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ScalarOps FloatingBits FloatingCompute FloatingConversions
  FloatingOps FloatingSoftware RuntimeTypes StructuredIR.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate.
From Kcert.Analyses.execution Require Import StructuredEquality.
Import ListNotations.
Local Open Scope nat_scope.

Definition sdpa_return xs := fold_right RegionDo (RegionEnd ReturnExit []) xs.
Definition sdpa_yield xs ids := fold_right RegionDo (RegionEnd YieldExit ids) xs.
Definition sdpa_for lo hi step iv body := ForInstruction lo hi step iv [] [] [] [] body.
Definition sdpa_fold lo hi step iv acc init res body :=
 ForInstruction lo hi step iv [acc] [init] [res] [FloatingType Binary32] body.
Definition sdpa_ci id n := ScalarInstruction id (tc_op (Constant n) [] Index) [].
Definition sdpa_cf id n := FloatingInstruction id (FloatConstant Binary32 n) [].
Definition sdpa_idx id op a b :=
 ScalarInstruction id
   {|scalar_instruction:=Binary op; scalar_operands:=[Index;Index]; scalar_result:=Index;
     scalar_properties:=match op with Add|Mul=>[OverflowFlags false false]|_=>[] end|} [a;b].
Definition sdpa_bool id op a b := ScalarInstruction id (tc_op (Binary op) [Integer W1;Integer W1] (Integer W1)) [a;b].
Definition sdpa_fp id op a b := FloatingInstruction id (FloatBinary Binary32 NearestEven op) [a;b].
Definition sdpa_cmp id pred a b := FloatingInstruction id (FloatCompare Binary32 pred) [a;b].
Definition sdpa_sel id cond a b := FloatingInstruction id (FloatSelect Binary32) [cond;a;b].
Definition sdpa_exp id a := FloatingInstruction id (FloatSoftwareUnary SoftwareFP32ExpApproxV1) [a].

Definition sdpa_bmm_template length k n :=
 sdpa_return [sdpa_ci 6 0;sdpa_ci 7 1;sdpa_ci 8 k;sdpa_ci 9 n;sdpa_ci 10 length;sdpa_ci 11 (k*n);
  sdpa_cf 12 0;sdpa_for 6 3 7 13 (sdpa_yield [
   sdpa_idx 14 DivU 13 10;sdpa_idx 15 Mul 14 11;sdpa_idx 16 Mul 13 8;sdpa_idx 17 Mul 13 9;
   sdpa_for 6 9 7 18 (sdpa_yield [
     sdpa_fold 6 5 7 19 20 12 28 (sdpa_yield [
       sdpa_idx 21 Add 16 19;sdpa_idx 22 Mul 19 9;sdpa_idx 23 Add 22 18;sdpa_idx 24 Add 15 23;
       LoadInstruction 25 0 [21];LoadInstruction 26 1 [24];
       FloatingInstruction 27 (FloatFMA Binary32 NearestEven) [25;26;20]] [27]);
     sdpa_idx 29 Add 17 18;StoreInstruction 2 28 [29]] [])] [])].

Definition sdpa_stats_template length :=
 sdpa_return [sdpa_ci 4 0;sdpa_ci 5 1;sdpa_ci 6 length;sdpa_cf 7 4286578688;sdpa_cf 8 0;
  sdpa_for 4 3 5 9 (sdpa_yield [sdpa_idx 10 Mul 9 6;
   sdpa_for 4 5 5 11 (sdpa_yield [
    sdpa_fold 4 6 5 12 13 7 20 (sdpa_yield [
      sdpa_idx 14 Add 10 12;LoadInstruction 15 0 [14];sdpa_cmp 16 FloatOrderedGreater 15 13;
      sdpa_cmp 17 FloatUnordered 15 15;sdpa_bool 18 Or 16 17;sdpa_sel 19 18 15 13] [19]);
    sdpa_fold 4 6 5 21 22 8 28 (sdpa_yield [
      sdpa_idx 23 Add 10 21;LoadInstruction 24 0 [23];sdpa_fp 25 ComputeSubtract 24 20;
      sdpa_exp 26 25;sdpa_fp 27 ComputeAdd 22 26] [27]);
    sdpa_idx 29 Add 9 11;StoreInstruction 1 20 [29];StoreInstruction 2 28 [29]] [])] [])].

Definition sdpa_apply_template length :=
 sdpa_return [sdpa_ci 5 0;sdpa_ci 6 1;sdpa_ci 7 length;sdpa_cf 8 4286578688;sdpa_cf 9 0;
  sdpa_for 5 4 6 10 (sdpa_yield [
    sdpa_idx 11 DivU 10 7;LoadInstruction 12 1 [11];LoadInstruction 13 2 [11];LoadInstruction 14 0 [10];
    sdpa_fp 15 ComputeSubtract 14 12;sdpa_exp 16 15;sdpa_fp 17 ComputeDivide 16 13;
    sdpa_cmp 18 FloatOrderedLessEqual 12 8;sdpa_cmp 19 FloatOrderedLessEqual 8 12;
    sdpa_bool 20 And 18 19;sdpa_sel 21 20 9 17;StoreInstruction 3 21 [10]] [])].

Definition sdpa_plain_apply_template length :=
 sdpa_return [sdpa_ci 5 0;sdpa_ci 6 1;sdpa_ci 7 length;
  sdpa_for 5 4 6 8 (sdpa_yield [
    sdpa_idx 9 DivU 8 7;LoadInstruction 10 1 [9];LoadInstruction 11 2 [9];LoadInstruction 12 0 [8];
    sdpa_fp 13 ComputeSubtract 12 10;sdpa_exp 14 13;sdpa_fp 15 ComputeDivide 14 11;
    StoreInstruction 3 15 [8]] [])].

Definition sdpa_bodiesb length dim qk stats apply pv :=
 structured_region_equalb qk (sdpa_bmm_template length dim length) &&
 structured_region_equalb stats (sdpa_stats_template length) &&
 (structured_region_equalb apply (sdpa_apply_template length) || structured_region_equalb apply (sdpa_plain_apply_template length)) &&
 structured_region_equalb pv (sdpa_bmm_template length length dim).

Theorem sdpa_bodiesb_sound : forall length dim qk stats apply pv,
 sdpa_bodiesb length dim qk stats apply pv=true ->
 qk=sdpa_bmm_template length dim length /\ stats=sdpa_stats_template length /\
 (apply=sdpa_apply_template length \/ apply=sdpa_plain_apply_template length) /\ pv=sdpa_bmm_template length length dim.
Proof.
 intros;unfold sdpa_bodiesb in H;repeat rewrite Bool.andb_true_iff in H.
 rewrite Bool.orb_true_iff in H;repeat rewrite structured_region_equalb_spec in H;tauto.
Qed.

(** Closed scalar fallback with a structural causal prefix, optional constant
    post-dot scaling and a runtime active row count. Each temporary is numbered
    in the same lexical order as the decoded source. *)
Definition sdpa_fma id a b c := FloatingInstruction id (FloatFMA Binary32 NearestEven) [a;b;c].
Definition sdpa_folds lo hi step iv acc init res body :=
 ForInstruction lo hi step iv acc init res (map (fun _=>FloatingType Binary32) res) body.
Definition sdpa_dot_region start key first qbase (scale:option Z) :=
 [sdpa_idx start RemU key 7;sdpa_idx (start+1) Add first start;sdpa_idx (start+2) Mul (start+1) 8;
  sdpa_fold 5 8 6 (start+3) (start+4) 10 (start+10) (sdpa_yield [
    sdpa_idx (start+5) Add qbase (start+3);sdpa_idx (start+6) Add (start+2) (start+3);
    LoadInstruction (start+7) 0 [start+5];LoadInstruction (start+8) 1 [start+6];
    sdpa_fma (start+9) (start+7) (start+8) (start+4)] [start+9])] ++
 match scale with Some _=>[sdpa_fp (start+11) ComputeMultiply (start+10) 12]|None=>[] end.

Definition sdpa_scalar_template len dim (scale:option Z) (causal:bool) :=
 let s:=match scale with Some _=>1|None=>0 end in
 let row:=12+s in let qbase:=row+1 in let first:=row+3 in
 let col:=row+4+(if causal then 2 else 0) in let live:=if causal then row+5 else 7 in
 let dot:=col+1 in let seed:=dot+10+s in let tile:=seed+1 in
 let old_m:=tile+1 in let old_l:=tile+2 in let old_o:=tile+3 in let endkey:=tile+6 in
 let maxkey:=tile+7 in let mx:=maxkey+1 in let maxdot:=mx+1 in let maxscore:=maxdot+10+s in
 let newmax:=maxscore+3 in let acckey:=newmax+5 in let total:=acckey+1 in let num:=acckey+2 in
 let accdot:=num+1 in let accscore:=accdot+10+s in let accout:=accscore+7 in let final:=accout+2 in
 sdpa_return ([sdpa_ci 5 0;sdpa_ci 6 1;sdpa_ci 7 len;sdpa_ci 8 dim;sdpa_ci 9 64;sdpa_cf 10 0;sdpa_cf 11 1065353216] ++
 (match scale with Some word=>[sdpa_cf 12 word]|None=>[] end) ++
 [sdpa_for 5 4 6 row (sdpa_yield ([sdpa_idx qbase Mul row 8;sdpa_idx (row+2) DivU row 7;sdpa_idx first Mul (row+2) 7] ++
  (if causal then [sdpa_idx (row+4) RemU row 7;sdpa_idx live Add (row+4) 6] else []) ++
  [sdpa_for 5 8 6 col (sdpa_yield (sdpa_dot_region dot 5 first qbase scale ++ [
   sdpa_folds 5 live 9 tile [old_m;old_l;old_o] [seed;10;10] [final;final+1;final+2] (sdpa_yield [
    sdpa_idx (tile+4) Add tile 9;
    ScalarInstruction (tile+5) (tc_op (Compare ULt) [Index;Index] (Integer W1)) [live;tile+4];
    ScalarInstruction endkey (tc_op Select [Integer W1;Index;Index] Index) [tile+5;live;tile+4];
    sdpa_fold tile endkey 6 maxkey mx old_m newmax (sdpa_yield
      (sdpa_dot_region maxdot maxkey first qbase scale ++
       [sdpa_cmp (maxscore+1) FloatOrderedGreater maxscore mx;
        sdpa_sel (maxscore+2) (maxscore+1) maxscore mx]) [maxscore+2]);
    sdpa_fp (newmax+1) ComputeSubtract old_m newmax;sdpa_exp (newmax+2) (newmax+1);
    sdpa_fp (newmax+3) ComputeMultiply old_l (newmax+2);sdpa_fp (newmax+4) ComputeMultiply old_o (newmax+2);
    sdpa_folds tile endkey 6 acckey [total;num] [newmax+3;newmax+4] [accout;accout+1] (sdpa_yield
      (sdpa_dot_region accdot acckey first qbase scale ++ [
        sdpa_fp (accscore+1) ComputeSubtract accscore newmax;sdpa_exp (accscore+2) (accscore+1);
        sdpa_fma (accscore+3) (accscore+2) 11 total;sdpa_idx (accscore+4) Add (accdot+2) col;
        LoadInstruction (accscore+5) 2 [accscore+4];sdpa_fma (accscore+6) (accscore+2) (accscore+5) num])
      [accscore+3;accscore+6])] [newmax;accout;accout+1]);
   sdpa_fp (final+3) ComputeDivide (final+2) (final+1);sdpa_idx (final+4) Add qbase col;
   StoreInstruction 3 (final+3) [final+4]]) [])]) [])]).

Local Open Scope Z_scope.
Definition sdpa_eighth_scale (s:option Z) := match s with
 | Some w => (w mod 2^31 <=? 1040187392) | None => false end.
Definition sdpa_input_power (wide:bool) dim scale := if wide then
 if sdpa_eighth_scale scale then 0 else if dim<=?64 then -1 else -2 else -2.
Definition sdpa_sscale_ok scale := match scale with None=>true |Some raw =>
  (0<=?raw) && (raw<?2^32) && ((raw mod 2^31)<=?1065353216) end.
