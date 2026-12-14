(** * Checked generated indices for a fixed launch shape.
    Identity ranges come from launch coordinates. Index sums and products
    require signed representability before their facts can justify an access. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics ScalarTotality ExecutionOutcome RuntimeBinding StructuredIR SequenceAdmission.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteMemory MemoryTotality LaunchContext.
From Kcert.Analyses Require Import memory.RankOneAccess admission.IndexDivisionAdmission.
From Kcert.Analyses Require Import admission.InstructionAdmissionRules.
Import ListNotations.
Open Scope Z_scope.

Definition identity_admission_fact shape operation :=
  let axis:=identity_axis operation in
  match identity_kind operation with
  | GpuThreadId=>AdmissionIndex 0 (axis_component axis (launch_block shape))
  | GpuBlockId=>AdmissionIndex 0 (axis_component axis (launch_grid shape))
  | GpuBlockDim=>let value:=axis_component axis (launch_block shape) in AdmissionIndex value (value+1)
  | GpuGridDim=>let value:=axis_component axis (launch_grid shape) in AdmissionIndex value (value+1)
  end.
Theorem identity_admission_fact_models : forall iw cfg base limits context shape operation,
  check_execution_context iw (PhysicalContext limits context)=Returned tt -> context_launch context=shape ->
  admission_binding_models iw cfg (physical_access_context context) base (identity_admission_fact shape operation)
    (ScalarBinding (Bits Index (gpu_identity_value context (identity_kind operation) (identity_axis operation)))).
Proof.
  intros iw cfg base limits context shape operation Hcontext Hshape.
  destruct (check_physical_execution_context_sound _ _ _ Hcontext) as [Eiw Hvalid].
  pose proof (gpu_identity_value_range _ _ (identity_kind operation) (identity_axis operation) Hvalid) as Hrange.
  destruct Hvalid as [_ [Hlaunch [Hblock Hthread]]];destruct Hlaunch as [Hgrid [Hdimensions _]].
  unfold identity_admission_fact;rewrite <-Hshape;destruct (identity_kind operation) eqn:Ekind;
    cbn [admission_binding_models];eexists.
  all:split;[reflexivity|split].
  all:try (unfold value_well_formed;rewrite Eiw;pose proof (index_half_modulus (launch_index_width limits));lia).
  - exact (axis_coordinates_range _ _ (identity_axis operation) Hthread).
  - exact (axis_coordinates_range _ _ (identity_axis operation) Hblock).
  - unfold gpu_identity_value;lia.
  - unfold gpu_identity_value;lia.
Qed.

Inductive index_arithmetic := IndexSum | IndexProduct.
Definition index_arithmetic_opcode kind := match kind with IndexSum=>Add | IndexProduct=>Mul end.
Definition index_arithmetic_value kind first second := match kind with IndexSum=>first+second | IndexProduct=>first*second end.
Definition index_arithmetic_operation kind : scalar_operation :=
  {|scalar_instruction:=Binary (index_arithmetic_opcode kind);scalar_operands:=[Index;Index];scalar_result:=Index;scalar_properties:=[]|}.
Definition index_interval kind lower upper other_lower other_upper := match kind with
  | IndexSum=>(lower+other_lower,upper+other_upper-1)
  | IndexProduct=>(lower*other_lower,(upper-1)*(other_upper-1)+1) end.
Definition derive_index_arithmetic_fact iw facts kind first second :=
  match admission_lookup facts first,admission_lookup facts second with
  | Some (AdmissionIndex lower upper),Some (AdmissionIndex other_lower other_upper)=>
      let '(result_lower,result_upper):=index_interval kind lower upper other_lower other_upper in
      if (0<=?lower) && (lower<?upper) && (upper<=?scalar_half iw Index) &&
         (0<=?other_lower) && (other_lower<?other_upper) && (other_upper<=?scalar_half iw Index) &&
         (0<=?result_lower) && (result_lower<?result_upper) && (result_upper<=?scalar_half iw Index)
      then Some (AdmissionIndex result_lower result_upper) else None
  | _,_=>None end.

Theorem index_arithmetic_eval : forall iw kind first second,
  value_well_formed iw (Bits Index first) -> value_well_formed iw (Bits Index second) ->
  eval_scalar iw (index_arithmetic_operation kind) [Bits Index first;Bits Index second]=
    Returned (make_bits iw Index (index_arithmetic_value kind first second)).
Proof.
  intros iw kind first second Hfirst Hsecond;unfold eval_scalar.
  assert (Hoperation:validate_scalar_operation iw (index_arithmetic_operation kind)=true) by (destruct kind;reflexivity).
  rewrite Hoperation;cbn [scalar_arguments_check index_arithmetic_operation scalar_operands value_type scalar_type_eqb].
  rewrite (proj2 (value_wfb_spec _ _) Hfirst),(proj2 (value_wfb_spec _ _) Hsecond).
  destruct kind;reflexivity.
Qed.
Theorem derived_index_arithmetic_total : forall iw cfg ctx base facts env kind first second fact,
  derive_index_arithmetic_fact iw facts kind first second=Some fact ->
  admission_environment_models iw cfg ctx base facts env ->
  exists value,lookup_scalars env [first;second]=Returned value /\
    exists binding,eval_scalar iw (index_arithmetic_operation kind) value=Returned binding /\
      admission_binding_models iw cfg ctx base fact (ScalarBinding binding).
Proof.
  intros iw cfg ctx base facts env kind first second fact Hcheck Henv;unfold derive_index_arithmetic_fact in Hcheck.
  destruct (admission_lookup facts first) as [[ty|lo hi|width extent read write|format|format extent read write|constant_width constant_literal|range_width range_lower range_upper]|] eqn:Efirst;try discriminate.
  destruct (admission_lookup facts second) as [[ty|other_lo other_hi|width extent read write|format|format extent read write|constant_width constant_literal|range_width range_lower range_upper]|] eqn:Esecond;try discriminate.
  destruct (index_interval kind lo hi other_lo other_hi) as [result_lo result_hi] eqn:Einterval.
  destruct (_ && _)%bool eqn:Eranges;[|discriminate].
  inversion Hcheck;subst fact;repeat rewrite Bool.andb_true_iff in Eranges.
  destruct Eranges as [[[[[[[[Hlo Hhi] Hbound] Hother_lo] Hother_hi] Hother_bound] Hresult_lo] Hresult_hi] Hresult_bound].
  apply Z.leb_le in Hlo,Hbound,Hother_lo,Hother_bound,Hresult_lo,Hresult_bound.
  apply Z.ltb_lt in Hhi,Hother_hi,Hresult_hi.
  pose proof (Henv first) as Hfirst;rewrite Efirst in Hfirst.
  pose proof (Henv second) as Hsecond;rewrite Esecond in Hsecond.
  destruct Hfirst as [first_binding [Efirst_binding [x [-> [Hx Hxrange]]]]].
  destruct Hsecond as [second_binding [Esecond_binding [y [-> [Hy Hyrange]]]]].
  assert (Hresult:result_lo<=index_arithmetic_value kind x y<result_hi).
  { destruct kind;cbn [index_interval] in Einterval;inversion Einterval;cbn [index_arithmetic_value];nia. }
  assert (Hvalid:value_well_formed iw (Bits Index (index_arithmetic_value kind x y))).
  { unfold value_well_formed;pose proof (index_half_modulus iw);lia. }
  exists [Bits Index x;Bits Index y];split.
  - cbn [lookup_scalars];rewrite Efirst_binding,Esecond_binding;reflexivity.
  - exists (make_bits iw Index (index_arithmetic_value kind x y));split;[apply index_arithmetic_eval;assumption|].
    unfold make_bits;rewrite (normalize_bits_small _ _ _ Hvalid);eexists;split;[reflexivity|split;[exact Hvalid|exact Hresult]].
Qed.

Definition generated_index_rule iw shape facts instruction : option (nat*admission_fact) := match instruction with
  | GpuIdentityInstruction result operation []=>
      if identity_declaration_check operation then Some (result,identity_admission_fact shape operation) else None
  | ScalarInstruction result {|scalar_instruction:=Binary Add;scalar_operands:=[Index;Index];scalar_result:=Index;scalar_properties:=[]|} [first;second]=>
      match derive_index_arithmetic_fact iw facts IndexSum first second with Some fact=>Some (result,fact) | None=>None end
  | ScalarInstruction result {|scalar_instruction:=Binary Mul;scalar_operands:=[Index;Index];scalar_result:=Index;scalar_properties:=[]|} [first;second]=>
      match derive_index_arithmetic_fact iw facts IndexProduct first second with Some fact=>Some (result,fact) | None=>None end
  | _=>IndexDivisionAdmission.generated_index_division_rule iw facts instruction end.
Definition check_launch_admission_instruction iw shape facts instruction :=
  match generated_index_rule iw shape facts (canonical_index_instruction instruction) with
  | Some (result,fact)=>admission_bind facts result fact
  | None=>check_instruction_rules common_instruction_rules iw facts instruction end.

Theorem generated_index_rule_total : forall iw cfg limits context shape fuel run base facts env memory instruction result fact,
  check_execution_context iw (PhysicalContext limits context)=Returned tt -> context_launch context=shape ->
  generated_index_rule iw shape facts instruction=Some (result,fact) ->
  admission_environment_models iw cfg (physical_access_context context) base facts env ->
  forall next,admission_bind facts result fact=Some next ->
  exists local,eval_instruction_in_context iw cfg (PhysicalContext limits context) fuel run instruction env memory=Returned (local,memory) /\
    admission_environment_models iw cfg (physical_access_context context) base next local.
Proof.
  intros iw cfg limits context shape fuel run base facts env memory instruction result fact Hcontext Hshape Hrule Henv next Hbind.
  assert (Hquotient:IndexDivisionAdmission.generated_index_division_rule iw facts instruction=Some (result,fact) ->
    exists local,eval_instruction_in_context iw cfg (PhysicalContext limits context) fuel run instruction env memory=Returned (local,memory) /\
      admission_environment_models iw cfg (physical_access_context context) base next local).
  { intro E;eapply IndexDivisionAdmission.generated_index_division_rule_total;eassumption. }
  destruct instruction as [id [opcode inputs output properties] operands| | | | | |id operation operands| | | | |];
    cbn [generated_index_rule] in Hrule;try discriminate.
  - destruct opcode as [literal|code| | | |];try discriminate;
      destruct code;try (apply Hquotient;exact Hrule);try discriminate;
      destruct inputs as [|[width|] [|[other_width|] [|extra tail]]];try discriminate;
      destruct output as [width|];try discriminate;destruct properties;try discriminate;
      destruct operands as [|first [|second [|extra tail]]];try discriminate.
    all:destruct (derive_index_arithmetic_fact _ _ _ _ _) as [derived|] eqn:Ederived;[|discriminate].
    all:inversion Hrule;subst result fact.
    all:destruct (derived_index_arithmetic_total _ _ _ _ _ _ _ _ _ _ Ederived Henv)
      as [args [Eargs [binding [Evalue Hbinding]]]].
    all:destruct (admission_bind_sound _ _ _ _ _ _ _ _ _ _ Hbind Henv Hbinding) as [local [Elocal Hlocal]].
    all:exists local;split;[unfold eval_instruction_in_context;rewrite Hcontext;cbn [bind_execution];rewrite Eargs;
      cbn [bind_execution];unfold index_arithmetic_operation,index_arithmetic_opcode in Evalue;rewrite Evalue;cbn [bind_execution];rewrite Elocal;reflexivity|exact Hlocal].
  - destruct operands;[|discriminate];destruct (identity_declaration_check operation) eqn:Eoperation;[|discriminate].
    inversion Hrule;subst result fact.
    pose proof (identity_admission_fact_models iw cfg base limits context shape operation Hcontext Hshape) as Hbinding.
    destruct (admission_bind_sound _ _ _ _ _ _ _ _ _ _ Hbind Henv Hbinding) as [local [Elocal Hlocal]].
    exists local;split;[|exact Hlocal].
    destruct (check_physical_execution_context_sound _ _ _ Hcontext) as [Eiw Hvalid].
    assert (Ewidth:index_width_eqb iw (launch_index_width limits)=true) by (apply index_width_eqb_spec;exact Eiw).
    assert (Echeck:check_launch_context limits context=Returned tt).
    { cbn [check_execution_context] in Hcontext;rewrite Ewidth in Hcontext;exact Hcontext. }
    unfold eval_instruction_in_context;rewrite Hcontext;cbn [bind_execution lookup_scalars];unfold eval_gpu_identity.
    rewrite Eoperation,Ewidth;cbn [andb bind_execution];rewrite Echeck;cbn [bind_execution];rewrite Elocal;reflexivity.
Qed.

Theorem launch_admission_instruction_total : forall iw cfg limits context shape fuel run base facts env memory instruction next,
  check_execution_context iw (PhysicalContext limits context)=Returned tt -> context_launch context=shape ->
  check_launch_admission_instruction iw shape facts instruction=Some next ->
  admission_environment_models iw cfg (physical_access_context context) base facts env ->
  memory_initialized_extension base memory ->
  exists local final,eval_instruction_in_context iw cfg (PhysicalContext limits context) fuel run instruction env memory=Returned (local,final) /\
    admission_environment_models iw cfg (physical_access_context context) base next local /\ memory_initialized_extension base final.
Proof.
  intros iw cfg limits context shape fuel run base facts env memory instruction next Hcontext Hshape Hcheck Henv Hmemory.
  unfold check_launch_admission_instruction in Hcheck.
  destruct (generated_index_rule iw shape facts (canonical_index_instruction instruction)) as [[result fact]|] eqn:Egenerated.
  - destruct (generated_index_rule_total iw cfg limits context shape fuel run base facts env memory (canonical_index_instruction instruction) result fact Hcontext Hshape Egenerated Henv next Hcheck)
      as [local [Estep Hlocal]];rewrite canonical_index_instruction_execution in Estep;exists local,memory;auto.
  - eapply checked_instruction_rules_total;eassumption.
Qed.
