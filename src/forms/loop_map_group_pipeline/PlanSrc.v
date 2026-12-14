(** * Source-environment agreement of a kernel thread's phase environment (#1639 step 3b, item (2); STATUS
    "Phase invariant (phase A/B agents)"). [gp_src_agree] states that the prefix environment [envP] of thread
    (block b, lane l) binds every scoped identifier exactly as the source's own evaluation of group b does:
    the source prefix from the argument environment [E0], the row binding [r = b / D], the row setup, the
    column binding [d = b mod D] and the column setup [X] (the environment [local] the source's phase loops
    run in, StageChain.gp_group_run). It is a premise of the phase-A/B iteration proofs (gr_region_forward's
    [gf_env]); it is proved from PrefixRun's run by determinism of the prefix code over [env0] and carried
    through PlanReady.gp_kstart (separate agent). Every memory and fuel is universally quantified: the
    prefix code is primitive and its results do not depend on them. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeStructured StructuredIR RuntimeTypes.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Analyses.prefix Require Import PrefixExecution.
From Kcert.Analyses.samefusion Require Import SameGroupKeepForm.
From Kcert.Forms.loop_map_group_pipeline Require Import Form RunSpec.
Import ListNotations.
Open Scope Z_scope.

Definition gp_src_local (iw:index_width) (cfg:byte_memory_config) (context:thread_execution_context)
    (plan:group_pipeline_plan) (E0:runtime_environment) (b:Z) (local:runtime_environment) : Prop :=
  let F := gpp_F plan in
  exists fP rP E m1 Er0 fs rs ER m2 Ec fc rx m3,
    eval_instruction_prefix fP iw cfg context (gkf_prefix F) E0 m1 = Returned (rP, (E, m1)) /\
    bind_fresh E (gkf_row F) (ScalarBinding (make_bits iw Index (gp_row_of plan b))) = Returned Er0 /\
    eval_instruction_prefix fs iw cfg context (gkf_setup F) Er0 m2 = Returned (rs, (ER, m2)) /\
    bind_fresh ER (gkf_d F) (ScalarBinding (make_bits iw Index (gp_col_of plan b))) = Returned Ec /\
    eval_instruction_prefix fc iw cfg context (gkf_X F) Ec m3 = Returned (rx, (local, m3)).

Definition gp_src_agree (iw:index_width) (cfg:byte_memory_config) (context:thread_execution_context)
    (plan:group_pipeline_plan) (E0:runtime_environment) (b:Z) (envP:runtime_environment) : Prop :=
  forall local, gp_src_local iw cfg context plan E0 b local ->
    forall id, In id (gpp_scope plan) -> local id <> None -> envP id = local id.
