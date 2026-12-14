(** * The row count of a caller (#1639 part B, step 3b, stage).
    [gp_row_value]: with the pass facts' row slot ([gpf_row]), every caller that satisfies the input contract
    binds the source's row upper bound to an index [zR] with [0 <= zR <= Rm] below the index half range
    (StageReduce's [row_value]). *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeTypes StructuredIR.
From Kcert.Spec.machine Require Import KernelArguments.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses.samefusion Require Import SameGroupKeepForm.
From Kcert.Forms.loop_map_group_pipeline Require Import Form Contract PassCheck.
Import ListNotations.
Open Scope Z_scope.

Lemma forall2_nth : forall {A B} (R:A -> B -> Prop) l1 l2 n a b,
  Forall2 R l1 l2 -> nth_error l1 n = Some a -> nth_error l2 n = Some b -> R a b.
Proof.
  intros A B R l1 l2 n a b H; revert n; induction H as [|x y l1 l2 Rxy H IH]; intros [|n] N1 N2; try discriminate.
  - injection N1 as <-; injection N2 as <-; exact Rxy.
  - exact (IH n N1 N2).
Qed.

Lemma forall2_nth_right : forall {A B} (R:A -> B -> Prop) l1 l2 n a,
  Forall2 R l1 l2 -> nth_error l1 n = Some a -> exists b, nth_error l2 n = Some b.
Proof.
  intros A B R l1 l2 n a H; revert n; induction H as [|x y l1 l2 Rxy H IH]; intros [|n] N1; try discriminate.
  - exists y; reflexivity.
  - exact (IH n N1).
Qed.

Theorem gp_row_value : forall iw schema params values arguments plan Rm threads grid,
  gp_pass_facts schema params plan Rm threads grid ->
  runtime_arguments_valid iw (map snd params) values ->
  Forall (scalar_requirement_valid iw values) (contract_scalars schema) ->
  attach_arguments params values = Returned arguments ->
  exists zR, 0 <= zR <= Rm /\ zR < scalar_half iw Index /\
    argument_environment arguments (gkf_upper (gpp_F plan)) = Some (ScalarBinding (Bits Index zR)).
Proof.
  intros iw schema params values arguments plan Rm threads grid Facts Types Scalars Attached.
  destruct (gpf_row _ _ _ _ _ _ Facts) as [req [Req [Upper [Lower [Pos Ty]]]]].
  assert (In req (contract_scalars schema)).
  { unfold gp_row_requirement in Req; destruct (contract_scalars schema) as [|r [|? ?]]; try discriminate.
    destruct (0 <=? scalar_lower r); [|discriminate]; injection Req as <-; left; reflexivity. }
  rewrite Forall_forall in Scalars; destruct (Scalars req H) as [value [Int Bounds]].
  rewrite (gp_argument_lookup _ _ _ _ _ Attached Pos).
  destruct (forall2_nth_right _ _ _ _ _ Types Ty) as [binding Nth].
  pose proof (forall2_nth _ _ _ _ _ _ Types Ty Nth) as Check.
  unfold argument_integer in Int; rewrite Nth in Int |- *.
  destruct binding as [[ty bits|ty]| | |]; try discriminate; cbn [runtime_binding_check] in Check;
    try (cbn in Check; discriminate).
  apply andb_true_iff in Check as [TyEq Wf]; cbn [value_type] in TyEq; apply scalar_type_eqb_spec in TyEq; subst ty.
  rewrite Wf in Int; injection Int as <-.
  unfold value_wfb in Wf; apply andb_true_iff in Wf as [W0 W1]; apply Z.leb_le in W0; apply Z.ltb_lt in W1.
  unfold signed_bits, normalize_bits in Bounds.
  rewrite Z.mod_small in Bounds by lia.
  destruct (bits >=? scalar_half iw Index) eqn:Half.
  - exfalso; lia.
  - rewrite Z.geb_leb in Half; apply Z.leb_gt in Half; exists bits; split; [lia|split; [lia|reflexivity]].
Qed.
