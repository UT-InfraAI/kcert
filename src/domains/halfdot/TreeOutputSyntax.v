(** Finite output syntax retains validity reduction and the original fallback. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From Kcert.Spec.ir Require Import Scalar StructuredIR RuntimeBinding.
From Kcert.Analyses Require Import execution.StructuredEquality.
From Kcert.Domains.halfdot Require Import CanonicalOutputSyntax LeaderDecodedSyntax PublishedReductionTree PublishedReductionFastExecution.
Import ListNotations.
Definition tree_output_choice ids original program :=
 IfInstruction(output_condition_id ids)[output_half_id ids][FloatingType Binary16]
 (published_tree_fast_region program(output_fast_half_id ids))(canonical_output_fallback ids original).
Definition tree_output_leader ids original following program := RegionDo
 (leader_decoded_for(output_lower_id ids)(output_upper_id ids)(output_stride_id ids)(output_zero_id ids)(output_one_word_id ids)
 (output_leader_result_id ids)(output_leader_flag_id ids)(output_leader_ids ids))
 (RegionDo(canonical_output_test ids)(RegionDo(tree_output_choice ids original program)following)).
Record checked_tree_output_syntax ids original following actual lanes fresh := {
 tree_output_original:checked_output_original_loop original(output_original_sum_id ids);
 tree_output_lower:output_original_lower _ _ tree_output_original=output_lower_id ids;
 tree_output_stride:output_original_stride _ _ tree_output_original=output_stride_id ids;
 tree_output_seed:output_original_seed _ _ tree_output_original=output_zero_id ids;
 tree_output_program:published_tree_program;
 tree_output_compiled:compile_published_tree(leader_partial_view_id(output_leader_ids ids))fresh lanes=Some tree_output_program;
 tree_output_actual:actual=tree_output_leader ids original following tree_output_program
}.
Definition certify_tree_output_syntax ids original following actual lanes fresh:
 option(checked_tree_output_syntax ids original following actual lanes fresh).
Proof.
 destruct(certify_output_original_loop original(output_original_sum_id ids))as[source|];[|exact None].
 destruct(Nat.eq_dec(output_original_lower _ _ source)(output_lower_id ids))as[Lower|Different];[|exact None].
 destruct(Nat.eq_dec(output_original_stride _ _ source)(output_stride_id ids))as[Stride|Different];[|exact None].
 destruct(Nat.eq_dec(output_original_seed _ _ source)(output_zero_id ids))as[Seed|Different];[|exact None].
 destruct(compile_published_tree(leader_partial_view_id(output_leader_ids ids))fresh lanes)as[program|]eqn:Compiled;[|exact None].
 destruct(structured_region_eq_dec actual(tree_output_leader ids original following program))as[Syntax|Different];[|exact None].
 exact(Some{|tree_output_original:=source;tree_output_lower:=Lower;tree_output_stride:=Stride;tree_output_seed:=Seed;
 tree_output_program:=program;tree_output_compiled:=Compiled;tree_output_actual:=Syntax|}).
Defined.
