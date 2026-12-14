(** * Actual GPU queries for rectangular loop mapping.
    Four fresh index results give each context its row and column residues
    and both strides. Their evaluation preserves every source identity. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import LaunchContext.
From Kcert.Analyses Require Import prefix.PurePrefix prefix.PurePrefixCorrespondence base.BoundedEnvironment execution.IterationFootprints mapping.RectangularLaunchGroups prefix.PurePrefixFreshness admission.MappedCollectiveAdmission.
Import ListNotations.
Open Scope Z_scope.
Definition generated_identity_instruction kind id := GpuIdentityInstruction id
  {|identity_kind:=kind;identity_axis:=AxisX;identity_result:=Index;identity_operands:=[];identity_properties:=[]|} [].
Theorem generated_identity_pure_exact : forall iw limits context kind id env,
  check_execution_context iw (PhysicalContext limits context)=Returned tt ->
  eval_pure_instruction iw (PhysicalContext limits context) (generated_identity_instruction kind id) env=
    bind_fresh env id (ScalarBinding (Bits Index (gpu_identity_value context kind AxisX))).
Proof.
  intros iw limits context kind id env Hcontext.
  unfold eval_pure_instruction;rewrite Hcontext;cbn [generated_identity_instruction lookup_scalars bind_execution].
  unfold eval_gpu_identity;cbn [identity_declaration_check identity_result identity_operands identity_properties scalar_type_eqb andb].
  cbn [check_execution_context] in Hcontext;destruct (index_width_eqb iw (launch_index_width limits)) eqn:Ewidth;[|discriminate].
  rewrite Hcontext;reflexivity.
Qed.
Theorem generated_identity_queries_total : forall queries iw limits context env,
  check_execution_context iw (PhysicalContext limits context)=Returned tt -> NoDup (map (@snd gpu_identity_kind nat) queries) ->
  (forall kind id,In (kind,id) queries -> env id=None) ->
  exists local,eval_pure_prefix iw (PhysicalContext limits context)
    (map (fun '(kind,id)=>generated_identity_instruction kind id) queries) env=Returned local.
Proof.
  intros queries;induction queries as [|[kind id] following IH];intros iw limits context env Hcontext Hunique Hfresh.
  - exists env;reflexivity.
  - inversion Hunique as [|head rest Hnot Htail];subst.
    assert (Eid:env id=None) by (apply (Hfresh kind id);now left).
    set (local:=fun other=>if Nat.eqb other id then Some (ScalarBinding (Bits Index (gpu_identity_value context kind AxisX))) else env other).
    assert (Ebind:bind_fresh env id (ScalarBinding (Bits Index (gpu_identity_value context kind AxisX)))=Returned local).
    { unfold bind_fresh;rewrite Eid;reflexivity. }
    destruct (IH iw limits context local Hcontext Htail) as [after Eafter].
    + intros next_kind next_id Hin;rewrite (bind_fresh_frame _ _ _ _ _ Ebind).
      * apply (Hfresh next_kind next_id);now right.
      * intros E;subst next_id;apply Hnot;apply in_map_iff;exists (next_kind,id);auto.
    + exists after;cbn [map eval_pure_prefix];rewrite (generated_identity_pure_exact _ _ _ _ _ _ Hcontext),Ebind;
        cbn [bind_execution];exact Eafter.
Qed.
Definition rectangular_identity_queries base :=
  [(GpuBlockId,base);(GpuGridDim,(base+1)%nat);(GpuThreadId,(base+2)%nat);(GpuBlockDim,(base+3)%nat)].
Definition rectangular_generated_prefix base := map (fun '(kind,id)=>generated_identity_instruction kind id) (rectangular_identity_queries base).
Lemma rectangular_generated_pure : forall base,forallb pure_prefix_instruction (rectangular_generated_prefix base)=true.
Proof. intros;reflexivity. Qed.
Lemma rectangular_generated_fresh : forall base,forallb (fresh_pure_instructionb base) (rectangular_generated_prefix base)=true.
Proof.
  intros;unfold rectangular_generated_prefix,rectangular_identity_queries,generated_identity_instruction,fresh_pure_instructionb,pure_instruction_result;
    cbn [map forallb];repeat rewrite Bool.andb_true_iff;repeat split;apply Nat.leb_le;lia.
Qed.
Theorem rectangular_generated_preserves_original : forall base iw context first second,
  eval_pure_prefix iw context (rectangular_generated_prefix base) first=Returned second -> environments_agree_below base first second.
Proof. intros;eapply pure_prefix_preserves_below;[apply rectangular_generated_fresh|exact H]. Qed.
Theorem rectangular_generated_total : forall base iw limits context env,
  check_execution_context iw (PhysicalContext limits context)=Returned tt ->
  (forall id,(base<=id<base+4)%nat -> env id=None) ->
  exists local,eval_pure_prefix iw (PhysicalContext limits context) (rectangular_generated_prefix base) env=Returned local.
Proof.
  intros base iw limits context env Hcontext Hfresh;apply generated_identity_queries_total;[exact Hcontext| |].
  - cbn [rectangular_identity_queries map];repeat constructor;cbn;intuition lia.
  - intros kind id Hin;apply Hfresh;cbn [rectangular_identity_queries] in Hin.
    destruct Hin as [E|[E|[E|[E|H]]]];[inversion E|inversion E|inversion E|inversion E|contradiction];lia.
Qed.
Definition rectangular_generated_bindings base grid block context env :=
  env base=Some (ScalarBinding (Bits Index (rectangular_row_owner context))) /\
  env (base+1)%nat=Some (ScalarBinding (Bits Index grid)) /\
  env (base+2)%nat=Some (ScalarBinding (Bits Index (rectangular_column_owner context))) /\
  env (base+3)%nat=Some (ScalarBinding (Bits Index block)).
Theorem rectangular_generated_values : forall base iw limits context grid block env local,
  check_execution_context iw (PhysicalContext limits context)=Returned tt -> context_launch context=rectangular_launch grid block ->
  eval_pure_prefix iw (PhysicalContext limits context) (rectangular_generated_prefix base) env=Returned local ->
  rectangular_generated_bindings base grid block context local.
Proof.
  intros base iw limits context grid block env local Hcontext Hshape E.
  cbn [rectangular_generated_prefix rectangular_identity_queries map eval_pure_prefix] in E.
  rewrite (generated_identity_pure_exact _ _ _ _ _ _ Hcontext) in E.
  destruct (bind_fresh env base (ScalarBinding (Bits Index (gpu_identity_value context GpuBlockId AxisX))))
    as [e1|r| |r|r] eqn:E0;cbn [bind_execution eval_pure_prefix] in E;try discriminate.
  rewrite (generated_identity_pure_exact _ _ _ _ _ _ Hcontext) in E.
  destruct (bind_fresh e1 (base+1)%nat (ScalarBinding (Bits Index (gpu_identity_value context GpuGridDim AxisX))))
    as [e2|r| |r|r] eqn:E1;cbn [bind_execution eval_pure_prefix] in E;try discriminate.
  rewrite (generated_identity_pure_exact _ _ _ _ _ _ Hcontext) in E.
  destruct (bind_fresh e2 (base+2)%nat (ScalarBinding (Bits Index (gpu_identity_value context GpuThreadId AxisX))))
    as [e3|r| |r|r] eqn:E2;cbn [bind_execution eval_pure_prefix] in E;try discriminate.
  rewrite (generated_identity_pure_exact _ _ _ _ _ _ Hcontext) in E.
  destruct (bind_fresh e3 (base+3)%nat (ScalarBinding (Bits Index (gpu_identity_value context GpuBlockDim AxisX))))
    as [e4|r| |r|r] eqn:E3;cbn [bind_execution eval_pure_prefix] in E;try discriminate.
  inversion E;subst local;unfold rectangular_generated_bindings;repeat split.
  - eapply bind_fresh_preserves_existing;[exact E3|];eapply bind_fresh_preserves_existing;[exact E2|];
      eapply bind_fresh_preserves_existing;[exact E1|];eapply bind_fresh_lookup;exact E0.
  - unfold gpu_identity_value in E1;rewrite Hshape in E1;cbn [axis_component rectangular_launch launch_grid dim_x] in E1.
    eapply bind_fresh_preserves_existing;[exact E3|];eapply bind_fresh_preserves_existing;[exact E2|];eapply bind_fresh_lookup;exact E1.
  - eapply bind_fresh_preserves_existing;[exact E3|];eapply bind_fresh_lookup;exact E2.
  - unfold gpu_identity_value in E3;rewrite Hshape in E3;cbn [axis_component rectangular_launch launch_block dim_x] in E3.
    eapply bind_fresh_lookup;exact E3.
Qed.
Theorem rectangular_full_prefix_values : forall prefix base iw limits context grid block env local,
  check_execution_context iw (PhysicalContext limits context)=Returned tt -> context_launch context=rectangular_launch grid block ->
  eval_pure_prefix iw (PhysicalContext limits context) (prefix++rectangular_generated_prefix base) env=Returned local ->
  rectangular_generated_bindings base grid block context local.
Proof.
  intros prefix base iw limits context grid block env local Hcontext Hshape E;rewrite pure_prefix_append in E.
  destruct (eval_pure_prefix _ _ prefix env) as [middle|r| |r|r];cbn [bind_execution] in E;try discriminate.
  eapply rectangular_generated_values;eassumption.
Qed.

(** The original prefix executes in a physical context before the four queries.
    Its checked identity bound supplies query freshness. *)
Theorem rectangular_retained_prefix_total : forall prefix base iw limits source_context context grid block initial first,
  check_execution_context iw source_context=Returned tt ->
  check_execution_context iw (PhysicalContext limits context)=Returned tt -> context_launch context=rectangular_launch grid block ->
  forallb (bounded_scalar_prefix_instructionb base) prefix=true ->
  (forall id,(base<=id<base+4)%nat -> initial id=None) ->
  eval_pure_prefix iw source_context prefix initial=Returned first ->
  exists local,eval_pure_prefix iw (PhysicalContext limits context) (prefix++rectangular_generated_prefix base) initial=Returned local /\
    environments_agree_below base first local /\ rectangular_generated_bindings base grid block context local.
Proof.
  intros prefix base iw limits source_context context grid block initial first Hsource Hphysical Hshape Hbounded Hfresh Efirst.
  destruct (bounded_scalar_prefix_correspondence prefix base iw source_context (PhysicalContext limits context) initial initial first
    Hsource Hphysical (environments_agree_below_refl _ _) Hbounded Efirst) as [middle [Emiddle Hagree]].
  destruct (rectangular_generated_total base iw limits context middle Hphysical) as [local Elocal].
  - intros id Hid;rewrite (bounded_scalar_prefix_frames_above _ _ _ _ _ _ _ Hbounded (proj1 Hid) Emiddle);apply Hfresh;exact Hid.
  - assert (Efull:eval_pure_prefix iw (PhysicalContext limits context) (prefix++rectangular_generated_prefix base) initial=Returned local).
    { rewrite pure_prefix_append,Emiddle;cbn [bind_execution];exact Elocal. }
    exists local;split;[exact Efull|];split.
    + eapply environments_agree_below_trans;[exact Hagree|eapply rectangular_generated_preserves_original;exact Elocal].
    + eapply rectangular_generated_values;eassumption.
Qed.
Definition rectangular_prefix_environment iw limits prefix base initial context :=
  match eval_pure_prefix iw (PhysicalContext limits context) (prefix++rectangular_generated_prefix base) initial with
  | Returned local=>local | _=>initial end.
Theorem rectangular_prefix_environment_correct : forall prefix base limits source_context context grid block initial first,
  check_execution_context (launch_index_width limits) source_context=Returned tt ->
  check_bound_launch_context limits (rectangular_launch grid block) context=Returned tt ->
  forallb (bounded_scalar_prefix_instructionb base) prefix=true ->
  (forall id,(base<=id<base+4)%nat -> initial id=None) ->
  eval_pure_prefix (launch_index_width limits) source_context prefix initial=Returned first ->
  let local:=rectangular_prefix_environment (launch_index_width limits) limits prefix base initial context in
  eval_pure_prefix (launch_index_width limits) (PhysicalContext limits context) (prefix++rectangular_generated_prefix base) initial=Returned local /\
    environments_agree_below base first local /\ rectangular_generated_bindings base grid block context local.
Proof.
  intros prefix base limits source_context context grid block initial first Hsource Hcontext Hbounded Hfresh Efirst.
  destruct (check_bound_launch_context_sound _ _ _ Hcontext) as [Hshape Hvalid].
  destruct (rectangular_retained_prefix_total prefix base _ limits source_context context grid block initial first Hsource
    (bound_context_execution _ _ _ Hcontext) Hshape Hbounded Hfresh Efirst) as [local [Elocal Hlocal]].
  unfold rectangular_prefix_environment;rewrite Elocal;auto.
Qed.
