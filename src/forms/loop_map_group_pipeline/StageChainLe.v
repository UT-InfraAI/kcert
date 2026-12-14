(** * The group chain with a fuel bound on the phase loops (#1639 step 4; STATUS "Chain fuel bound").
    [gp_chain_le ... sfuel] is StageChain.gp_chain whose group runs ([gp_group_run_le]) evaluate both phase loops'
    bodies with fuel [rest, rest2 <= sfuel], so the per-iteration body runs lift to [sfuel]
    (StructuredFuelMonotonicity.region_complete_more_fuel). StageChainFuel.v (PlanHyps agent) produces it from the
    source evaluation at fuel [sfuel]. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeTypes RuntimeStructured
  StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Analyses.prefix Require Import PrefixExecution.
From Kcert.Analyses.samefusion Require Import SameIndexLoop SameGroupKeepForm.
From Kcert.Forms.loop_map_group_pipeline Require Import Form StageChain.
Import ListNotations.
Open Scope Z_scope.

Section ChainLe.
Variables (iw:index_width) (cfg:byte_memory_config) (context:thread_execution_context).
Variable plan:group_pipeline_plan.
Variable sfuel:nat.
Local Notation F := (gpp_F plan).
Local Notation P := (Z.to_nat (gpp_D plan)).

Definition gp_group_run_le (ER:nat -> runtime_environment) (o:nat) (m mid m':byte_memory) : Prop :=
  exists Ec fc local rest l1 h1 s1 rest2 l2 h2 s2,
    bind_fresh (ER (o / P)%nat) (gkf_d F) (ScalarBinding (make_bits iw Index (Z.of_nat (o mod P)))) = Returned Ec /\
    eval_instruction_prefix fc iw cfg context (gkf_X F) Ec m = Returned (S rest, (local, m)) /\
    lookup_scalar local (gkf_lo1 F) = Returned l1 /\ lookup_scalar local (gkf_hi1 F) = Returned h1 /\
    lookup_scalar local (gkf_one1 F) = Returned s1 /\
    eval_runtime_for rest iw [] (flat_loop_body iw (eval_region_in_context rest iw cfg context) local (gkf_i1 F) (gkf_body1 F))
      l1 h1 s1 [] m = Returned ([], mid) /\
    lookup_scalar local (gkf_lo2 F) = Returned l2 /\ lookup_scalar local (gkf_hi2 F) = Returned h2 /\
    lookup_scalar local (gkf_one2 F) = Returned s2 /\
    eval_runtime_for rest2 iw [] (flat_loop_body iw (eval_region_in_context rest2 iw cfg context) local (gkf_i2 F) (gkf_body2 F))
      l2 h2 s2 [] mid = Returned ([], m') /\
    (rest <= sfuel)%nat /\ (rest2 <= sfuel)%nat.

Definition gp_chain_le (E0:runtime_environment) (M0 final:byte_memory) (zR:Z) (s mid:nat -> byte_memory) : Prop :=
  exists E fP rP (ER:nat -> runtime_environment),
    eval_instruction_prefix fP iw cfg context (gkf_prefix F) E0 M0 = Returned (rP, (E, M0)) /\
    s 0%nat = M0 /\ s (Z.to_nat zR * P)%nat = final /\
    (forall r, (r < Z.to_nat zR)%nat -> exists Er0 fs rs m,
       bind_fresh E (gkf_row F) (ScalarBinding (make_bits iw Index (Z.of_nat r))) = Returned Er0 /\
       eval_instruction_prefix fs iw cfg context (gkf_setup F) Er0 m = Returned (rs, (ER r, m))) /\
    (forall o, (o < Z.to_nat zR * P)%nat -> gp_group_run_le ER o (s o) (mid o) (s (S o))).

Lemma gp_chain_le_chain : forall E0 M0 final zR s mid,
  gp_chain_le E0 M0 final zR s mid -> gp_chain iw cfg context plan E0 M0 final zR s mid.
Proof.
  intros E0 M0 final zR s mid [E [fP [rP [ER [Pref [S0 [SN [Rows Cols]]]]]]]].
  exists E, fP, rP, ER; split; [exact Pref|split; [exact S0|split; [exact SN|split; [exact Rows|]]]].
  intros o Ho; destruct (Cols o Ho) as [Ec [fc [local [rest [l1 [h1 [s1 [rest2 [l2 [h2 [s2 G]]]]]]]]]]].
  exists Ec, fc, local, rest, l1, h1, s1, rest2, l2, h2, s2; tauto.
Qed.
End ChainLe.
