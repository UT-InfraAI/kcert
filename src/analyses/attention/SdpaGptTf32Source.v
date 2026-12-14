(** Exact packed BMM word programs of the WGMMA GPT archive. Its QK rounds
    both operands to TF32-RNA; PV contracts high and low operands using
    three ordered FMAs. Input layout and index formulas match the strict cut. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ScalarOps FloatingBits FloatingCompute FloatingConversions
  FloatingOps RuntimeTypes StructuredIR.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate.
From Kcert.Analyses.attention Require Import SdpaSourceTemplate.
Import ListNotations.
Local Open Scope nat_scope.

Definition gpt_word_constant id n := ScalarInstruction id (tc_op (Constant n) [] (Integer W32)) [].
Definition gpt_rna_steps start loaded :=
 [FloatingInstruction start (FloatBitcast false Binary32) [loaded];
  ScalarInstruction (start+1) (tc_word_op And) [start;12];
  ScalarInstruction (start+2) tc_ugt [start+1;13];
  ScalarInstruction (start+3) {|scalar_instruction:=Binary Add;
    scalar_operands:=[Integer W32;Integer W32];scalar_result:=Integer W32;
    scalar_properties:=[OverflowFlags false false]|} [start;14];
  ScalarInstruction (start+4) (tc_word_op And) [start+3;15];
  ScalarInstruction (start+5) tc_select [start+2;16;start+4];
  FloatingInstruction (start+6) (FloatBitcast true Binary32) [start+5]].

Definition gpt_packed_bmm_tf32 len k n (split:bool) :=
 let value:=if split then 64 else 46 in
 let terms:=gpt_rna_steps 32 30 ++
    (if split then
       [sdpa_fp 39 ComputeSubtract 30 38] ++ gpt_rna_steps 40 39 ++ gpt_rna_steps 47 31 ++
       [sdpa_fp 54 ComputeSubtract 31 53] ++ gpt_rna_steps 55 54 ++
       [sdpa_fma 62 46 53 25;sdpa_fma 63 38 61 62;sdpa_fma 64 38 53 63]
     else gpt_rna_steps 39 31 ++ [sdpa_fma 46 38 45 25]) in
 sdpa_return [sdpa_ci 6 0;sdpa_ci 7 1;sdpa_ci 8 k;sdpa_ci 9 n;sdpa_ci 10 len;sdpa_ci 11 (k*n);
   gpt_word_constant 12 2147483647;gpt_word_constant 13 2139095040;gpt_word_constant 14 4096;
   gpt_word_constant 15 4294959104;gpt_word_constant 16 2143289344;sdpa_cf 17 0;
   sdpa_for 6 3 7 18 (sdpa_yield [sdpa_idx 19 DivU 18 10;sdpa_idx 20 Mul 19 11;sdpa_idx 21 Mul 18 8;sdpa_idx 22 Mul 18 9;
    sdpa_for 6 9 7 23 (sdpa_yield [sdpa_fold 6 5 7 24 25 17 (value+1)
      (sdpa_yield ([sdpa_idx 26 Add 21 24;sdpa_idx 27 Mul 24 9;sdpa_idx 28 Add 27 23;sdpa_idx 29 Add 20 28;
                    LoadInstruction 30 0 [26];LoadInstruction 31 1 [29]]++terms) [value]);
     sdpa_idx (value+2) Add 22 23;StoreInstruction 2 (value+1) [value+2]] [])] [])].

Definition gpt_qk_template (source_tf32:bool) dim :=
 if source_tf32 then gpt_packed_bmm_tf32 512 dim 512 false else sdpa_bmm_template 512 dim 512.
Definition gpt_pv_template (source_tf32:bool) dim :=
 if source_tf32 then gpt_packed_bmm_tf32 512 512 dim true else sdpa_bmm_template 512 512 dim.
