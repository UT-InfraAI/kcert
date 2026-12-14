(** * The block-uniform branch premise (KCert #1649 PR C, P6; APPROVED as a program precondition 2026-12-07)

    The claim. The staged protocol semantics sends all executing roles down one arm of a branch
    (analyses/staged/AsyncProtocolChecker.v, [ExecBranchTrue] / [ExecBranchFalseSome] / [ExecBranchFalseNone]),
    which is faithful only when every thread of the block evaluates the condition identically, and the staged
    validator accepts a branch only on a condition named in the declared block-uniform list [uc]
    (analyses/staged/AsyncOpConsistency.v, [async_cfg_consistent_uniform]). The premise states that every
    condition named in [uc] is block-uniform: at its [k]-th evaluation, every thread of the block obtains the same
    value.

    It is a premise on the kernel's inputs and printed condition computations (for example a condition computed
    from kernel arguments and loop counters only), not on an instruction. [eval c k t v] is the observation "thread
    [t] obtained the value [v] at its [k]-th evaluation of the condition named [c]". It is a parameter of the
    theorems that use the premise, never an axiom.

    Status: APPROVED as a program precondition by the maintainer, 2026-12-07 (#1649). Unchecked until a static
    uniformity check is added. *)
From Stdlib Require Import Lists.List Strings.String.
Import ListNotations.

(** ** The premise *)
Definition ptx_block_uniform_branch (uc : list string) (eval : string -> nat -> nat -> bool -> Prop) : Prop :=
  forall c, In c uc -> forall k t u v w, eval c k t v -> eval c k u w -> v = w.
(** The h100@v0 instance: APPROVED as a program precondition 2026-12-07 (#1649). *)
Definition h100_ptx_block_uniform_branch (uc : list string) (eval : string -> nat -> nat -> bool -> Prop) : Prop :=
  ptx_block_uniform_branch uc eval.
(** The a100@v0 instance: APPROVED as a program precondition 2026-12-07 (#1649). *)
Definition a100_ptx_block_uniform_branch (uc : list string) (eval : string -> nat -> nat -> bool -> Prop) : Prop :=
  ptx_block_uniform_branch uc eval.

(** ** Facts of the model
    Every condition of a list contained in [uc] is block-uniform. *)
Theorem ptx_block_uniform_branch_incl : forall uc eval, ptx_block_uniform_branch uc eval ->
  forall conds, (forall c, In c conds -> In c uc) ->
  forall c, In c conds -> forall k t u v w, eval c k t v -> eval c k u w -> v = w.
Proof.
  intros uc eval Premise conds Hincl c Hc. exact (Premise c (Hincl c Hc)).
Qed.
