(** * The serial group chain with its phase-loop fuel bounded by the source fuel (#1639 step 4; STATUS "Chain fuel
    bound"). [gp_chain_of_eval_le]: StageChain.gp_chain_of_eval, where the source evaluation at fuel [fuel] yields
    StageChainLe.gp_chain_le at [sfuel := fuel] (SameGroupUnrollFuel: column runs use at most the nest's fuel, the
    two phase loops strictly less than the column run's). *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeStructured StructuredIR RuntimeTypes.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Analyses.memory Require Import IndexProvenance.
From Kcert.Analyses.prefix Require Import PrefixExecution.
From Kcert.Analyses.samefusion Require Import SameIndexTransport SameIndexLoop SameIndexNest SameIndexNestForm SameGroupSlice
  SameGroupKeepForm SameGroupUnroll SameGroupUnrollFuel.
From Kcert.Forms.loop_map_group_pipeline Require Import Form Total PassCheck StageChain StageChainLe.
Import ListNotations.
Open Scope Z_scope.

Section ChainFuel.
Variables (iw:index_width) (cfg:byte_memory_config) (context:thread_execution_context).
Hypothesis Context : check_execution_context iw context = Returned tt.
Variable plan:group_pipeline_plan.
Local Notation F := (gpp_F plan).
Local Notation P := (Z.to_nat (gpp_D plan)).

Theorem gp_chain_of_eval_le : forall params body zpos Rm padw E0 M0 fuel values final zR,
  group_pipeline_check iw params body zpos Rm padw = Some plan -> gp_totalsb iw params plan = true ->
  0 <= zR < scalar_half iw Index -> E0 (gkf_upper F) = Some (ScalarBinding (Bits Index zR)) ->
  eval_region_in_context fuel iw cfg context ReturnExit [] body E0 M0 = Returned (values, final) ->
  exists s mid, gp_chain_le iw cfg context plan fuel E0 M0 final zR s mid.
Proof.
  intros params body zpos Rm padw E0 M0 fuel values final zR Check Tot RR Row Run.
  destruct (gp_totalsb_primitive _ _ _ Tot) as [PrimP [PrimS PrimX]].
  destruct (gp_check_static _ _ _ _ _ _ _ Check) as [Lo [St [Dlo [Dst [Dup DH]]]]].
  destruct (group_pipeline_check_sound _ _ _ _ _ _ _ Check) as [Shape [_ [_ [_ [_ [D0 _]]]]]].
  rewrite Shape in Run.
  destruct (nest_unroll_le iw cfg context Context _ _ _ _ _ _ _ _ _ _ _ fuel E0 M0 values final zR (gpp_D plan)
    PrimP PrimS RR ltac:(lia) Lo St Dlo Dst Dup (or_intror Row) Run)
    as [E [fP [rP [Pref [ER [s [S0 [SN [Rows Cols]]]]]]]]].
  assert (Mid : forall o, (o < Z.to_nat zR * P)%nat -> exists mid,
    gp_group_run_le iw cfg context plan fuel ER o (s o) mid (s (S o))).
  { intros o Ho; destruct (Cols o Ho) as [Ec [fc [Fc [Bind Body]]]].
    destruct (two_loop_region_returned_le iw cfg context Context _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Body)
      as [rest [local [middle [l1 [h1 [s1 [mid [rest2 [l2 [h2 [s2 [Le [Pre [L1 [H1 [S1 [Loop1 [L2 [H2 [S2 Loop2]]]]]]]]]]]]]]]]]]]].
    pose proof (primitive_prefix_memory _ _ _ _ _ _ _ _ _ _ PrimX Pre) as ->.
    exists mid, Ec, fc, local, rest, l1, h1, s1, rest2, l2, h2, s2.
    split;[exact Bind|split;[exact Pre|split;[exact L1|split;[exact H1|split;[exact S1|split;[exact Loop1|]]]]]].
    split;[exact L2|split;[exact H2|split;[exact S2|split;[exact Loop2|]]]].
    clear - Le Fc;lia. }
  destruct (finite_choice byte_memory M0 (fun o mid => gp_group_run_le iw cfg context plan fuel ER o (s o) mid (s (S o))) _ Mid)
    as [mid Hmid].
  exists s, mid, E, fP, rP, ER; repeat split; assumption.
Qed.
End ChainFuel.
