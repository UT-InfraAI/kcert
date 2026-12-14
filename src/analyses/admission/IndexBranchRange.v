(** Half-open index intervals for a nonwrapping subtraction and for either
    arm of a scalar select. Both operations occur in reverse-time accesses. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics ExecutionOutcome RuntimeBinding StructuredIR SequenceAdmission.
From Kcert.Spec.machine Require Import ByteMemory MemoryTotality LaunchContext.
From Kcert.Analyses.execution Require Import RegionComparison.
Import ListNotations.
Open Scope Z_scope.

Definition range_sub flags := {|scalar_instruction:=Binary Sub;scalar_operands:=[Index;Index];
  scalar_result:=Index;scalar_properties:=flags|}.
Definition range_select := {|scalar_instruction:=Select;scalar_operands:=[Integer W1;Index;Index];
  scalar_result:=Index;scalar_properties:=[]|}.
Definition lookup_interval facts id := match admission_lookup facts id with
  | Some (AdmissionIndex lo hi)=>Some (lo,hi) | _=>None end.
Lemma lookup_interval_model : forall iw cfg ctx base facts env id lo hi,
  admission_environment_models iw cfg ctx base facts env -> lookup_interval facts id=Some (lo,hi) ->
  exists x,env id=Some (ScalarBinding (Bits Index x)) /\ value_well_formed iw (Bits Index x) /\ lo<=x<hi.
Proof.
  intros * Model E;unfold lookup_interval in E;specialize (Model id).
  destruct (admission_lookup facts id) as [f|];[destruct f|];try discriminate.
  inversion E;subst;destruct Model as [b [Eb [x [-> H]]]];eauto.
Qed.
Definition index_branch_check iw facts op ids :=
  match ids with
  | [a;b]=>if scalar_operation_eqb op (range_sub []) || scalar_operation_eqb op (range_sub [OverflowFlags false false])
    then match lookup_interval facts a,lookup_interval facts b with
    | Some (al,au),Some (bl,bu)=>if (0<=?al-bu+1) && (au-bl<=?scalar_modulus iw Index)
      then Some (AdmissionIndex (al-bu+1) (au-bl)) else None | _,_=>None end else None
  | [p;a;b]=>if scalar_operation_eqb op range_select then match admission_lookup facts p,lookup_interval facts a,lookup_interval facts b with
    | Some (AdmissionScalar (Integer W1)),Some (al,au),Some (bl,bu)=>Some (AdmissionIndex (Z.min al bl) (Z.max au bu))
    | _,_,_=>None end else None
  | _=>None end.

Lemma sub_evaluates iw flags x y :
 (flags=[] \/ flags=[OverflowFlags false false]) ->
 value_well_formed iw (Bits Index x) -> value_well_formed iw (Bits Index y) ->
 eval_scalar iw (range_sub flags) [Bits Index x;Bits Index y]=Returned (make_bits iw Index (x-y)).
Proof.
 intros F X Y;destruct F as [F|F];subst flags;unfold eval_scalar;cbn [validate_scalar_operation scalar_arguments_check range_sub
 scalar_operands scalar_type_eqb value_type];rewrite (proj2 (value_wfb_spec _ _) X),(proj2 (value_wfb_spec _ _) Y);reflexivity.
Qed.
Lemma select_evaluates iw c x y :
 value_well_formed iw (Bits (Integer W1) c) -> value_well_formed iw (Bits Index x) -> value_well_formed iw (Bits Index y) ->
 eval_scalar iw range_select [Bits (Integer W1) c;Bits Index x;Bits Index y]=Returned (if c=?0 then Bits Index y else Bits Index x).
Proof.
 intros C X Y;unfold eval_scalar;cbn [validate_scalar_operation scalar_arguments_check range_select scalar_operands
 scalar_type_eqb integer_width_eqb value_type];rewrite (proj2 (value_wfb_spec _ _) C),(proj2 (value_wfb_spec _ _) X),(proj2 (value_wfb_spec _ _) Y).
 cbn [andb bind_execution eval_scalar_payload range_select scalar_instruction scalar_result eval_select_payload payload_of];
 destruct (c=?0);unfold pack_scalar,make_bits;rewrite normalize_bits_small;auto.
Qed.

Theorem index_branch_check_sound : forall iw cfg ctx base facts env op ids fact,
 index_branch_check iw facts op ids=Some fact -> admission_environment_models iw cfg ctx base facts env ->
 exists args value,lookup_scalars env ids=Returned args /\ eval_scalar iw op args=Returned value /\
 admission_binding_models iw cfg ctx base fact (ScalarBinding value).
Proof.
 intros * E M;destruct ids as [|a [|b [|d [|extra tail]]]];cbn [index_branch_check] in E;try discriminate.
 - destruct (_ || _)%bool eqn:Op;[|discriminate].
   destruct (lookup_interval facts a) as [[al au]|] eqn:A;[|discriminate].
   destruct (lookup_interval facts b) as [[bl bu]|] eqn:B;[|discriminate].
   destruct (_ && _)%bool eqn:Bounds;[|discriminate];inversion E;subst fact.
   apply orb_true_iff in Op;destruct (lookup_interval_model _ _ _ _ _ _ _ _ _ M A) as [x [Ex [X Rx]]];
   destruct (lookup_interval_model _ _ _ _ _ _ _ _ _ M B) as [y [Ey [Y Ry]]].
   apply andb_true_iff in Bounds as [L U];apply Z.leb_le in L,U.
   assert (Valid:value_well_formed iw (Bits Index (x-y))) by (cbn;lia).
   exists [Bits Index x;Bits Index y],(make_bits iw Index (x-y));split;[cbn [lookup_scalars];rewrite Ex,Ey;reflexivity|].
   split;[destruct Op as [Op|Op];apply scalar_operation_eqb_spec in Op;subst op;apply sub_evaluates;auto|].
   exists (x-y);unfold make_bits;rewrite (normalize_bits_small _ _ _ Valid);repeat split;auto;lia.
 - destruct (scalar_operation_eqb op range_select) eqn:Op;[|discriminate];apply scalar_operation_eqb_spec in Op;subst op.
   destruct (admission_lookup facts a) as [f|] eqn:F;[destruct f|];try discriminate.
   destruct ty as [width|];try discriminate;destruct width;try discriminate.
   destruct (lookup_interval facts b) as [[al au]|] eqn:A;[|discriminate].
   destruct (lookup_interval facts d) as [[bl bu]|] eqn:B;[|discriminate];inversion E;subst fact.
   pose proof (M a) as C;rewrite F in C;destruct C as [v [Ec [c [-> Vc]]]].
   destruct (lookup_interval_model _ _ _ _ _ _ _ _ _ M A) as [x [Ex [X Rx]]].
   destruct (lookup_interval_model _ _ _ _ _ _ _ _ _ M B) as [y [Ey [Y Ry]]].
   eexists;exists (if c=?0 then Bits Index y else Bits Index x);split;[cbn [lookup_scalars];rewrite Ec,Ex,Ey;reflexivity|].
   split;[apply select_evaluates;assumption|];destruct (c=?0);[exists y;split;[reflexivity|split;[exact Y|lia]]|exists x;split;[reflexivity|split;[exact X|lia]]].
Qed.

Definition check_index_branch_instruction iw facts instruction := match instruction with
 | ScalarInstruction id op ids=>match index_branch_check iw facts op ids with
   | Some fact=>admission_bind facts id fact | None=>None end
 | _=>None end.
Theorem index_branch_instruction_total : forall iw cfg context fuel run facts instruction next base env memory,
 check_execution_context iw context=Returned tt ->
 check_index_branch_instruction iw facts instruction=Some next ->
 admission_environment_models iw cfg (execution_access_context context) base facts env ->
 memory_initialized_extension base memory ->
 exists local final,eval_instruction_in_context iw cfg context fuel run instruction env memory=Returned (local,final) /\
 admission_environment_models iw cfg (execution_access_context context) base next local /\
 memory_initialized_extension base final.
Proof.
 intros * C E M Mem;destruct instruction;cbn [check_index_branch_instruction] in E;try discriminate.
 destruct (index_branch_check iw facts operation operands) as [fact|] eqn:Check;[|discriminate].
 destruct (index_branch_check_sound _ _ _ _ _ _ _ _ _ Check M) as [args [value [Args [Eval Model]]]].
 destruct (admission_bind_sound _ _ _ _ _ _ _ _ _ _ E M Model) as [local [Bind Local]].
 exists local,memory;split;[|auto].
 unfold eval_instruction_in_context;rewrite C;cbn [bind_execution];rewrite Args;cbn [bind_execution].
 rewrite Eval;cbn [bind_execution];rewrite Bind;reflexivity.
Qed.
