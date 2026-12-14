(** Structural facts established by the TF32 source template check. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps RuntimeTypes StructuredIR FloatingBits FloatingCompute FloatingOps.
From Kcert.Spec.machine Require Import Tf32MmaContraction.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate.
Import ListNotations.
Open Scope nat_scope.

Record tc_source_facts syntax ids s : Prop := {
  tsf_body:map tc_erase (wf_body syntax)=tc_body_template syntax ids;
  tsf_row:map tc_erase (wf_row_prefix syntax)=tc_row_template syntax ids;
  tsf_column:wf_column_prefix syntax=[];
  tsf_tail:map tc_erase (wf_tail syntax)=[ScalarInstruction (tid_outidx ids) (tc_index_op Add) [tid_obase ids;wf_column syntax]];
  tsf_index:wf_index syntax=tid_outidx ids;
  tsf_arguments:wf_arguments syntax=[nth 0 (wf_arguments syntax) 0];
  tsf_yields:wf_yields syntax=[tid_next ids];
  tsf_results:wf_results syntax=[wf_value syntax];
  tsf_types:wf_types syntax=[FloatingType Binary32];
  tsf_initial:exists init,wf_initial syntax=[init] /\ tc_root_float_zero (wf_root syntax) init=true;
  tsf_zero:tc_constant_is (wf_root syntax) (wf_zero syntax) Index 0=true;
  tsf_one:tc_constant_is (wf_root syntax) (wf_one syntax) Index 1=true;
  tsf_oc:tc_constant_is (wf_root syntax) (tid_oc ids) Index (Z.of_nat (tc_out_channels s))=true;
  tsf_len:tc_constant_is (wf_root syntax) (tid_len ids) Index (Z.of_nat (tc_length s))=true;
  tsf_bstride:tc_constant_is (wf_root syntax) (tid_bstride ids) Index (Z.of_nat (tc_in_channels s*tc_length s))=true;
  tsf_lout:tc_constant_is (wf_root syntax) (tid_lout ids) Index (Z.of_nat (tc_out_length s))=true;
  tsf_columns:tc_constant_is (wf_root syntax) (wf_columns syntax) Index (Z.of_nat (tc_out_length s))=true;
  tsf_count:wf_count syntax=tid_terms ids;
  tsf_terms:tc_constant_is (wf_root syntax) (tid_terms ids) Index (Z.of_nat (tc_terms s))=true;
  tsf_kw:tc_constant_is (wf_root syntax) (tid_kw ids) Index (Z.of_nat (tc_kernel s))=true;
  tsf_mag:tc_constant_is (wf_root syntax) (tid_mag ids) (Integer W32) 2147483647=true;
  tsf_inf:tc_constant_is (wf_root syntax) (tid_inf ids) (Integer W32) 2139095040=true;
  tsf_half:tc_constant_is (wf_root syntax) (tid_half ids) (Integer W32) 4096=true;
  tsf_keep:tc_constant_is (wf_root syntax) (tid_keep ids) (Integer W32) 4294959104=true;
  tsf_nan:tc_constant_is (wf_root syntax) (tid_nan ids) (Integer W32) 2143289344=true;
  tsf_distinct:tc_distinctb (tc_root_ids ids++tc_row_results ids++tc_body_results ids++
    [tid_outidx ids;tid_input ids;tid_weight ids;wf_view syntax;wf_row syntax;wf_column syntax;wf_induction syntax;
     nth 0 (wf_arguments syntax) 0;wf_value syntax;wf_rows syntax;wf_zero syntax;wf_one syntax])=true;
  tsf_shape:tc_shape_validb s=true;
  tsf_root:tc_root_constantsb (wf_root syntax)=true}.

Theorem tc_source_checkb_sound : forall syntax ids s,tc_source_checkb syntax ids s=true -> tc_source_facts syntax ids s.
Proof.
  intros syntax ids s Checked;unfold tc_source_checkb in Checked;rewrite !tc_fast_z_spec in Checked.
  repeat rewrite Bool.andb_true_iff in Checked.
  destruct Checked as [[[[[[[[[[[[[[[[[[[[[[[[[[[Body Row] Column] Tail] Index] Arguments] Yields] Results] Types] Initial]
    Zero] One] Oc] Len] Bstride] Lout] Columns] Count] Terms] Kw] Mag] Inf] Half] Keep] Nan] Distinct] Shape] RootConstants].
  apply tc_instructions_equalb_spec in Body,Row,Column,Tail.
  unfold tc_nat_listb in Arguments,Yields,Results.
  destruct (list_eq_dec Nat.eq_dec _ _) as [A|];[|discriminate].
  destruct (list_eq_dec Nat.eq_dec (wf_yields syntax) _) as [Y|];[|discriminate].
  destruct (list_eq_dec Nat.eq_dec (wf_results syntax) _) as [Rs|];[|discriminate].
  apply Nat.eqb_eq in Index,Count.
  constructor;try assumption.
  - destruct (wf_types syntax) as [|ty [|]];try discriminate;destruct ty;try discriminate;
    match goal with f:floating_format |- _=>destruct f end;try discriminate;reflexivity.
  - destruct (wf_initial syntax) as [|init [|]];try discriminate;exists init;split;[reflexivity|exact Initial].
Qed.
