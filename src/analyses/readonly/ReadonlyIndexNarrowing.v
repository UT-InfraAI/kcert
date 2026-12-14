(** compose checked readonly instruction lowering and exact tails. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ExecutionOutcome RuntimeBinding StructuredIR SequenceAdmission.
From Kcert.Spec.machine Require Import ByteMemory MemoryTotality LaunchContext.
From Kcert.Analyses Require Import admission.AdmissionCertificate base.BoundedEnvironment execution.BoundedStructured execution.BoundedExecution base.BoundedBindingDomain readonly.ReadonlyPrefixReadSetTransport readonly.ReadonlyPrefixAdmissionFacts prefix.PurePrefix rewrite.ScalarRematerialization affine.UnsignedIntegerRanges memory.BoundedIndexArithmetic.
From Kcert.Analyses Require Import execution.StructuredEquality.
From Kcert.Analyses Require Import memory.BoundedIndexNarrowing.
Import ListNotations.

Record readonly_narrow_coupling iw bound fresh facts first second := {
  readonly_narrow_extra:nat;
  readonly_narrow_complete:forall fuel cfg context base expected types env target memory values final,
    check_execution_context iw context=Returned tt ->
    admission_environment_models iw cfg (execution_access_context context) base facts env ->
    memory_initialized_extension base memory -> (bound<=fresh)%nat ->
    bounded_structured_region bound first -> environments_agree_below bound env target ->
    environment_absent_above fresh target ->
    eval_region_in_context fuel iw cfg context expected types first env memory=Returned (values,final) ->
    eval_region_in_context (readonly_narrow_extra+fuel)%nat iw cfg context expected types second target memory=
      Returned (values,final)
}.

Lemma bounded_instruction_raise_bound : forall instruction lower upper,
  (lower<=upper)%nat -> bounded_structured_instruction lower instruction ->
  bounded_structured_instruction upper instruction.
Proof.
  intros instruction lower upper Order Bounded.
  unfold bounded_structured_instruction,identities_below in *.
  rewrite Forall_forall in Bounded |- *;intros id Member;specialize (Bounded id Member);lia.
Qed.

Definition unchanged_readonly_tail iw bound fresh facts body : readonly_narrow_coupling iw bound fresh facts body body.
Proof.
  refine {|readonly_narrow_extra:=0|}.
  intros fuel cfg context base expected types env target memory values final Context Models Memory Order Bounded Agree Absent Executed.
  cbn;eapply bounded_region_complete;eassumption.
Defined.

Lemma canonical_unsigned_arithmetic_pure : forall instruction iw context env,
  eval_pure_instruction iw context (canonical_unsigned_arithmetic instruction) env=
    eval_pure_instruction iw context instruction env.
Proof.
  intros [result [opcode inputs output properties] operands| | | | | | | | | | |] iw context env;try reflexivity.
  destruct opcode as [literal|code| | | |];try reflexivity;destruct code;try reflexivity.
  all:destruct properties as [|property [|extra tail]];try reflexivity;
    destruct property as [nsw nuw| |name];try reflexivity;destruct nsw,nuw;reflexivity.
Qed.
Lemma canonical_unsigned_arithmetic_identities : forall instruction,
  structured_instruction_identities (canonical_unsigned_arithmetic instruction)=structured_instruction_identities instruction.
Proof.
  intros [result [opcode inputs output properties] operands| | | | | | | | | | |];try reflexivity.
  destruct opcode as [literal|code| | | |];try reflexivity;destruct code;try reflexivity.
  all:destruct properties as [|property [|extra tail]];try reflexivity;
    destruct property as [nsw nuw| |name];try reflexivity;destruct nsw,nuw;reflexivity.
Qed.

Definition compose_narrow_index_instruction iw bound fresh facts instruction following next width code result first second lower upper
    (Canonical:canonical_unsigned_arithmetic instruction=ScalarInstruction result (unsigned_index_binary_operation code) [first;second])
    (Pure:pure_prefix_instruction instruction=true) (Readonly:readonly_prefix_primitiveb instruction=true)
    (Checked:derive_index_binary_narrow iw facts width code first second=Some (lower,upper))
    (admitted:instruction_admission iw facts instruction)
    (rest:readonly_narrow_coupling iw bound (fresh+3)%nat (instruction_admission_next _ _ _ admitted) following next) :
  readonly_narrow_coupling iw bound fresh facts (RegionDo instruction following)
    (fold_right RegionDo next (narrow_index_binary_prefix width code result first second fresh)).
Proof.
  refine {|readonly_narrow_extra:=(3+readonly_narrow_extra _ _ _ _ _ _ rest)%nat|}.
  intros fuel cfg context base expected types env target memory values final Context Models Memory Order Bounded Agree Absent Executed.
  apply bounded_structured_do in Bounded as [HeadBound TailBound].
  assert (Bounds:bounded_structured_instruction bound
    (ScalarInstruction result (unsigned_index_binary_operation code) [first;second])).
  { rewrite <-Canonical;unfold bounded_structured_instruction;
      rewrite canonical_unsigned_arithmetic_identities;exact HeadBound. }
  unfold bounded_structured_instruction,identities_below in Bounds;
    cbn [structured_instruction_identities] in Bounds.
  inversion Bounds as [|? ? ResultBound Remaining];subst.
  inversion Remaining as [|? ? FirstBound Remaining'];subst.
  inversion Remaining' as [|? ? SecondBound End];subst.
  destruct fuel as [|fuel];[cbn [eval_region_in_context] in Executed;rewrite Context in Executed;discriminate|].
  cbn [eval_region_in_context] in Executed;rewrite Context in Executed;cbn [bind_execution] in Executed.
  destruct (eval_instruction_in_context iw cfg context fuel (eval_region_in_context fuel iw cfg context) instruction env memory)
    as [[local state]|reason| |reason|reason] eqn:Step;cbn [bind_execution] in Executed;try discriminate.
  destruct (readonly_instruction_admitted_after_success iw facts instruction admitted cfg context base env memory fuel
    (eval_region_in_context fuel iw cfg context) local state Readonly Context Models Memory Step) as [Local State].
  rewrite (pure_instruction_memory_independent iw cfg context fuel (eval_region_in_context fuel iw cfg context)
    instruction env memory Pure) in Step.
  destruct (eval_pure_instruction iw context instruction env) as [after_source|reason| |reason|reason] eqn:SourcePure;
    cbn [bind_execution] in Step;try discriminate.
  inversion Step;subst after_source state.
  rewrite <-canonical_unsigned_arithmetic_pure,Canonical in SourcePure.
  destruct (narrow_index_binary_prefix_correspondence iw cfg context base facts env target width code
    first second result fresh bound lower upper local Checked Models Context FirstBound SecondBound ResultBound Order Agree Absent SourcePure)
    as [after [Prefix [Agreement Fresh]]].
  replace (3+readonly_narrow_extra _ _ _ _ _ _ rest+S fuel)%nat with
    (List.length (narrow_index_binary_prefix width code result first second fresh)+
      (readonly_narrow_extra _ _ _ _ _ _ rest+fuel))%nat by (cbn [narrow_index_binary_prefix List.length];lia).
  eapply pure_prefix_region_complete;[exact Context|reflexivity|exact Prefix|].
  eapply (readonly_narrow_complete _ _ _ _ _ _ rest);
    [exact Context|exact Local|exact State|lia|exact TailBound|exact Agreement|exact Fresh|exact Executed].
Defined.

Definition compose_unchanged_readonly_instruction iw bound fresh facts instruction following next
    (Readonly:readonly_prefix_primitiveb instruction=true)
    (checked:instruction_admission iw facts instruction)
    (rest:readonly_narrow_coupling iw bound fresh (instruction_admission_next _ _ _ checked) following next) :
  readonly_narrow_coupling iw bound fresh facts (RegionDo instruction following) (RegionDo instruction next).
Proof.
  refine {|readonly_narrow_extra:=readonly_narrow_extra _ _ _ _ _ _ rest|}.
  intros fuel cfg context base expected types env target memory values final Context Models Memory Order Bounded Agree Absent Executed.
  apply bounded_structured_do in Bounded as [HeadBound TailBound].
  destruct fuel as [|fuel];[cbn [eval_region_in_context] in Executed;rewrite Context in Executed;discriminate|].
  replace (readonly_narrow_extra _ _ _ _ _ _ rest+S fuel)%nat with
    (S (readonly_narrow_extra _ _ _ _ _ _ rest+fuel)) by lia.
  cbn [eval_region_in_context] in Executed |- *;rewrite Context in Executed |- *;
    cbn [bind_execution] in Executed |- *.
  destruct (eval_instruction_in_context iw cfg context fuel (eval_region_in_context fuel iw cfg context) instruction env memory)
    as [[local state]|reason| |reason|reason] eqn:Step;cbn [bind_execution] in Executed;try discriminate.
  destruct (readonly_instruction_admitted_after_success iw facts instruction checked cfg context base env memory fuel
    (eval_region_in_context fuel iw cfg context) local state Readonly Context Models Memory Step) as [Local State].
  destruct (bounded_instruction_complete bound iw cfg context fuel
    (eval_region_in_context fuel iw cfg context) (eval_region_in_context fuel iw cfg context)
    instruction env target memory local state HeadBound Agree
    ltac:(intros expected' types' body first second before out after Bounds Agreement First;
      eapply bounded_region_complete;eassumption) Step) as [after [Next Agreement]].
  rewrite <-(readonly_prefix_primitive_fuel instruction iw cfg context fuel
    (readonly_narrow_extra _ _ _ _ _ _ rest+fuel)%nat
    (eval_region_in_context fuel iw cfg context)
    (eval_region_in_context (readonly_narrow_extra _ _ _ _ _ _ rest+fuel)%nat iw cfg context)
    target memory Readonly),Next;cbn [bind_execution].
  eapply (readonly_narrow_complete _ _ _ _ _ _ rest);[exact Context|exact Local|exact State|exact Order|exact TailBound|exact Agreement| |exact Executed].
  eapply bounded_instruction_absent_above;[eapply bounded_instruction_raise_bound;[exact Order|exact HeadBound]|exact Absent|exact Next].
Defined.

Record index_binary_descriptor instruction := {
  index_binary_code:binary_opcode;
  index_binary_result:nat;
  index_binary_first:nat;
  index_binary_second:nat;
  index_binary_exact:canonical_unsigned_arithmetic instruction=
    ScalarInstruction index_binary_result (unsigned_index_binary_operation index_binary_code)
      [index_binary_first;index_binary_second]
}.
Definition narrowable_index_binary_data instruction := match canonical_unsigned_arithmetic instruction with
  | ScalarInstruction result {|scalar_instruction:=Binary code;scalar_operands:=[Index;Index];
      scalar_result:=Index;scalar_properties:=[]|} [first;second]=>
      match code with Add | Mul | DivU | RemU=>Some ((code,result),(first,second)) | _=>None end
  | _=>None end.
Lemma narrowable_index_binary_data_sound : forall instruction code result first second,
  narrowable_index_binary_data instruction=Some ((code,result),(first,second)) ->
  canonical_unsigned_arithmetic instruction=ScalarInstruction result (unsigned_index_binary_operation code) [first;second].
Proof.
  intros instruction code result first second Data;unfold narrowable_index_binary_data in Data.
  destruct (canonical_unsigned_arithmetic instruction) as [actual [opcode inputs output properties] operands| | | | | | | | | | |]
    eqn:Canonical;try discriminate.
  destruct opcode as [literal|actual_code| | | |];try discriminate.
  destruct inputs as [|[width|] [|[other_width|] [|extra tail]]];try discriminate;
    destruct output as [width|];try discriminate;destruct properties;try discriminate;
    destruct operands as [|left [|right [|extra tail]]];try discriminate.
  destruct actual_code;try discriminate;inversion Data;subst;reflexivity.
Qed.
Definition describe_narrowable_index_binary instruction : option (index_binary_descriptor instruction).
Proof.
  destruct (narrowable_index_binary_data instruction) as [[[code result] [first second]]|] eqn:Data;[|exact None].
  exact (Some {|index_binary_code:=code;index_binary_result:=result;index_binary_first:=first;
    index_binary_second:=second;index_binary_exact:=narrowable_index_binary_data_sound _ _ _ _ _ Data|}).
Defined.

Fixpoint take_exact_instruction_prefix prefix candidate {struct prefix} :
  option {tail:structured_region | candidate=fold_right RegionDo tail prefix}.
Proof.
  destruct prefix as [|instruction following];[exact (Some (exist _ candidate eq_refl))|].
  destruct candidate as [kind ids|actual next];[exact None|].
  destruct (structured_instruction_eq_dec actual instruction) as [Same|Different];[subst actual|exact None].
  destruct (take_exact_instruction_prefix following next) as [[tail Exact]|];[|exact None].
  exact (Some (exist _ tail (f_equal (RegionDo instruction) Exact))).
Defined.

(** Retain one admitted readonly instruction unchanged; [recurse] certifies the tail. *)
Definition certify_unchanged_readonly_instruction iw bound fresh facts instruction following second
    (Readonly:readonly_prefix_primitiveb instruction=true)
    (admitted:instruction_admission iw facts instruction)
    (recurse:forall next,option (readonly_narrow_coupling iw bound fresh
      (instruction_admission_next _ _ _ admitted) following next)) :
  option (readonly_narrow_coupling iw bound fresh facts (RegionDo instruction following) second).
Proof.
  destruct second as [kind ids|actual next];[exact None|].
  destruct (structured_instruction_eq_dec actual instruction) as [Same|Different];[subst actual|exact None].
  destruct (recurse next) as [rest|];[|exact None].
  exact (Some (compose_unchanged_readonly_instruction iw bound fresh facts instruction following next Readonly admitted rest)).
Defined.

(** The unchanged alternative is written at each refusal point, not bound once, so the
    extracted checker never certifies a tail twice.
    A narrowable instruction is certified as narrowed when the candidate holds its exact
    prefix, and otherwise only as an unchanged instruction. A candidate may therefore
    narrow a subset of the eligible instructions; a narrowed prefix must still be exact. *)
Fixpoint certify_readonly_index_narrow iw bound fresh facts (width:integer_width) first second {struct first} :
  option (readonly_narrow_coupling iw bound fresh facts first second).
Proof.
  destruct first as [kind ids|instruction following].
  - destruct (structured_region_eq_dec (RegionEnd kind ids) second) as [Same|Different];[subst second|exact None].
    exact (Some (unchanged_readonly_tail iw bound fresh facts (RegionEnd kind ids))).
  - destruct (readonly_prefix_primitiveb instruction) eqn:Readonly;[|exact None].
    destruct (certify_registered_instruction default_admission_rules iw facts instruction) as [admitted|];[|exact None].
    destruct (describe_narrowable_index_binary instruction) as [descriptor|];[|exact (certify_unchanged_readonly_instruction iw bound fresh facts instruction following second Readonly admitted
      (fun next=>certify_readonly_index_narrow iw bound fresh (instruction_admission_next _ _ _ admitted) width following next))].
    destruct descriptor as [code result left right Canonical].
    destruct (pure_prefix_instruction instruction) eqn:Pure;[|exact (certify_unchanged_readonly_instruction iw bound fresh facts instruction following second Readonly admitted
      (fun next=>certify_readonly_index_narrow iw bound fresh (instruction_admission_next _ _ _ admitted) width following next))].
    destruct (derive_index_binary_narrow iw facts width code left right) as [[lower upper]|] eqn:Checked;[|exact (certify_unchanged_readonly_instruction iw bound fresh facts instruction following second Readonly admitted
      (fun next=>certify_readonly_index_narrow iw bound fresh (instruction_admission_next _ _ _ admitted) width following next))].
    destruct (take_exact_instruction_prefix (narrow_index_binary_prefix width code result left right fresh) second)
      as [[next Exact]|];[|exact (certify_unchanged_readonly_instruction iw bound fresh facts instruction following second Readonly admitted
      (fun next=>certify_readonly_index_narrow iw bound fresh (instruction_admission_next _ _ _ admitted) width following next))].
    subst second.
    destruct (certify_readonly_index_narrow iw bound (fresh+3)%nat (instruction_admission_next _ _ _ admitted)
      width following next) as [rest|];[|exact None].
    exact (Some (compose_narrow_index_instruction iw bound fresh facts instruction following next width code
      result left right lower upper Canonical Pure Readonly Checked admitted rest)).
Defined.
