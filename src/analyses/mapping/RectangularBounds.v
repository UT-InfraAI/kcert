(** * Loop-bound premises from source facts and caller ranges.
    The checker reserves one complete mapped step below the signed index
    limit. Bounds apply to every caller allowed by the input contract. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR SequenceAdmission.
From Kcert.Spec.machine Require Import ByteMemory FiniteMemory KernelArguments LaunchContext.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import admission.AdmissionCertificate admission.ArgumentAdmission prefix.PurePrefix prefix.PurePrefixFacts.
Import ListNotations.
Open Scope Z_scope.
Definition mapped_axis_bound_check iw facts upper stride := match admission_lookup facts upper with
  | Some (AdmissionIndex lower high)=>(0<=?lower) && (0<?stride) && (stride<?scalar_half iw Index) &&
      (high-1+stride<=?scalar_half iw Index)
  | _=>false end.
Theorem mapped_axis_bound_from_facts : forall iw cfg ctx base facts env upper stride,
  mapped_axis_bound_check iw facts upper stride=true -> admission_environment_models iw cfg ctx base facts env ->
  exists bound,env upper=Some (ScalarBinding (Bits Index bound)) /\
    0<=bound /\ 0<stride<scalar_half iw Index /\ bound+stride<=scalar_half iw Index.
Proof.
  intros iw cfg ctx base facts env upper stride Hcheck Henv;unfold mapped_axis_bound_check in Hcheck.
  destruct (admission_lookup facts upper) as [[ty|lower high|width extent readable writable|format|format extent readable writable|constant_width constant_literal|range_width range_lower range_upper]|]
    eqn:Elookup;try discriminate.
  repeat rewrite Bool.andb_true_iff in Hcheck;destruct Hcheck as [[[Hl Hpositive] Hstride] Hlast].
  apply Z.leb_le in Hl,Hlast;apply Z.ltb_lt in Hpositive,Hstride.
  specialize (Henv upper);rewrite Elookup in Henv.
  destruct Henv as [binding [Ebinding [bound [Ebound [Hvalid Hrange]]]]];subst binding.
  exists bound;split;[exact Ebinding|];lia.
Qed.
Record checked_rectangular_bounds iw cfg schema parameters prefix rows columns grid block := {
  rectangular_bounds_initial:admission_facts;
  rectangular_bounds_generated:derive_parameter_facts iw cfg schema 0 parameters=Some rectangular_bounds_initial;
  rectangular_bounds_prefix:checked_pure_prefix_facts iw rectangular_bounds_initial prefix;
  rectangular_rows_bounded:mapped_axis_bound_check iw (pure_prefix_next_facts _ _ _ rectangular_bounds_prefix) rows grid=true;
  rectangular_columns_bounded:mapped_axis_bound_check iw (pure_prefix_next_facts _ _ _ rectangular_bounds_prefix) columns block=true;
}.
Definition certify_rectangular_bounds (rules:list admission_rule) iw cfg schema parameters prefix rows columns grid block :
  option (checked_rectangular_bounds iw cfg schema parameters prefix rows columns grid block).
Proof.
  destruct (derive_parameter_facts iw cfg schema 0 parameters) as [facts|] eqn:E;[|exact None].
  destruct (certify_pure_prefix_facts rules iw facts prefix) as [checked|];[|exact None].
  destruct (mapped_axis_bound_check iw (pure_prefix_next_facts _ _ _ checked) rows grid) eqn:Hr;[|exact None].
  destruct (mapped_axis_bound_check iw (pure_prefix_next_facts _ _ _ checked) columns block) eqn:Hc;[|exact None].
  exact (Some {|rectangular_bounds_initial:=facts;rectangular_bounds_generated:=E;rectangular_bounds_prefix:=checked;
    rectangular_rows_bounded:=Hr;rectangular_columns_bounded:=Hc|}).
Defined.
Theorem rectangular_bounds_from_caller : forall iw cfg schema parameters prefix rows columns grid block
    (checked:checked_rectangular_bounds iw cfg schema parameters prefix rows columns grid block) context values entries arguments,
  input_contract_valid iw cfg (map snd parameters) schema values entries -> attach_arguments parameters values=Returned arguments ->
  check_execution_context iw context=Returned tt ->
  exists first row_bound column_bound,eval_pure_prefix iw context prefix (argument_environment arguments)=Returned first /\
    first rows=Some (ScalarBinding (Bits Index row_bound)) /\ first columns=Some (ScalarBinding (Bits Index column_bound)) /\
    0<=row_bound /\ 0<grid<scalar_half iw Index /\ row_bound+grid<=scalar_half iw Index /\
    0<=column_bound /\ 0<block<scalar_half iw Index /\ column_bound+block<=scalar_half iw Index.
Proof.
  intros iw cfg schema parameters prefix rows columns grid block checked context values entries arguments Hi Earguments Hcontext.
  destruct (pure_prefix_facts_total _ _ _ (rectangular_bounds_prefix _ _ _ _ _ _ _ _ _ checked)
    cfg context (listed_memory entries) (argument_environment arguments) Hcontext
    ltac:(eapply generated_argument_environment;[exact Hi|exact Earguments|exact (rectangular_bounds_generated _ _ _ _ _ _ _ _ _ checked)]))
    as [first [Efirst Hfirst]].
  destruct (mapped_axis_bound_from_facts _ _ _ _ _ _ _ _ (rectangular_rows_bounded _ _ _ _ _ _ _ _ _ checked) Hfirst)
    as [row_bound [Erow Hrow]].
  destruct (mapped_axis_bound_from_facts _ _ _ _ _ _ _ _ (rectangular_columns_bounded _ _ _ _ _ _ _ _ _ checked) Hfirst)
    as [column_bound [Ecolumn Hcolumn]].
  exists first,row_bound,column_bound;split;[exact Efirst|];split;[exact Erow|];split;[exact Ecolumn|].
  destruct Hrow as [Hr [Hg Hrl]];destruct Hcolumn as [Hc [Hb Hcl]];repeat split;lia.
Qed.
