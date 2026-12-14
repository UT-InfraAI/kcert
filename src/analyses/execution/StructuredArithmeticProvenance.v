(** * Composable typed arithmetic provenance for readonly structured regions.
    Floating arithmetic and non-NaN constants are safe NaN observation origins.
    Branches require every possible yield to be safe. Loop seeds and every
    yielded carry are checked, including the zero-trip execution. This syntactic
    certificate defines observation scope; external target correspondence and
    numerical source/candidate coupling remain separate obligations. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome FloatingOps FloatingResult StructuredIR RuntimeTypes.
From Kcert.Analyses Require Import readonly.ReadonlyRegion.
Import ListNotations.
Open Scope Z_scope.

Definition arithmetic_safe_environment := list (nat*floating_format).
Fixpoint arithmetic_safe_lookup (facts:arithmetic_safe_environment) id := match facts with
  | []=>None | (key,format)::rest=>if Nat.eqb id key then Some format else arithmetic_safe_lookup rest id end.
Definition arithmetic_safe_forget (facts:arithmetic_safe_environment) id := filter (fun item=>negb (Nat.eqb id (fst item))) facts.
Definition arithmetic_safe_bind facts id format := (id,format)::arithmetic_safe_forget facts id.
Definition arithmetic_safe_valueb facts id format := match arithmetic_safe_lookup facts id with
  | Some actual=>floating_format_eqb actual format | None=>false end.
Fixpoint arithmetic_safe_carriesb facts ids types := match ids,types with
  | [],[]=>true
  | id::ids,ScalarType _::types=>arithmetic_safe_carriesb facts ids types
  | id::ids,FloatingType format::types=>arithmetic_safe_valueb facts id format && arithmetic_safe_carriesb facts ids types
  | _,_=>false end.
Fixpoint arithmetic_bind_carries facts ids types : option arithmetic_safe_environment := match ids,types with
  | [],[]=>Some facts
  | id::ids,ScalarType _::types=>arithmetic_bind_carries (arithmetic_safe_forget facts id) ids types
  | id::ids,FloatingType format::types=>arithmetic_bind_carries (arithmetic_safe_bind facts id format) ids types
  | _,_=>None end.
Definition arithmetic_primitive_update facts instruction : option arithmetic_safe_environment := match instruction with
  | ScalarInstruction result _ _ | LoadInstruction result _ _ | DimInstruction result _ _
  | CastInstruction result _ _ | SubViewInstruction result _ _ _ _ _
  | GpuIdentityInstruction result _ _=>Some (arithmetic_safe_forget facts result)
  | FloatingInstruction result operation operands=>let erased:=arithmetic_safe_forget facts result in
    match operation,operands with
    | FloatConstant format raw,[]=>if floating_raw_validb format raw && negb (floating_nanb format raw)
        then Some (arithmetic_safe_bind facts result format) else Some erased
    | FloatBinary format NearestEven _,_ | FloatUnary format NearestEven _,_ | FloatFMA format NearestEven,_
    | FloatFromInteger _ _ format NearestEven,_=>Some (arithmetic_safe_bind facts result format)
    | FloatExtend,_=>Some (arithmetic_safe_bind facts result Binary32)
    | FloatSoftwareUnary _,_ | FloatSoftwareBinary _,_=>Some (arithmetic_safe_bind facts result Binary32)
    | FloatGuardedSoftwareUnary _,_=>Some erased
    | FloatTruncate NearestEven,_=>Some (arithmetic_safe_bind facts result Binary16)
    | FloatCompare _ _,_ | FloatToInteger _ _ _,_=>Some erased
    | FloatSelect format,[_;yes;no]=>if arithmetic_safe_valueb facts yes format && arithmetic_safe_valueb facts no format
        then Some (arithmetic_safe_bind facts result format) else Some erased
    | _,_=>None end
  | _=>None end.

Inductive arithmetic_region_provenance : list runtime_type -> arithmetic_safe_environment -> structured_region -> arithmetic_safe_environment -> Prop :=
  | ArithmeticYield : forall types facts ids,
      arithmetic_safe_carriesb facts ids types=true ->
      arithmetic_region_provenance types facts (RegionEnd YieldExit ids) facts
  | ArithmeticNext : forall types facts instruction next following final,
      arithmetic_instruction_provenance facts instruction next ->
      arithmetic_region_provenance types next following final ->
      arithmetic_region_provenance types facts (RegionDo instruction following) final
with arithmetic_instruction_provenance : arithmetic_safe_environment -> structured_instruction -> arithmetic_safe_environment -> Prop :=
  | ArithmeticPrimitive : forall facts instruction next,
      readonly_instructionb instruction=true -> arithmetic_primitive_update facts instruction=Some next ->
      arithmetic_instruction_provenance facts instruction next
  | ArithmeticIf : forall facts condition results types yes no yf nf next,
      readonly_instructionb (IfInstruction condition results types yes no)=true ->
      arithmetic_region_provenance types facts yes yf -> arithmetic_region_provenance types facts no nf ->
      arithmetic_bind_carries facts results types=Some next ->
      arithmetic_instruction_provenance facts (IfInstruction condition results types yes no) next
  | ArithmeticFor : forall facts lower upper step induction arguments initial results types body bf final next,
      readonly_instructionb (ForInstruction lower upper step induction arguments initial results types body)=true ->
      arithmetic_safe_carriesb facts initial types=true ->
      arithmetic_bind_carries (arithmetic_safe_forget facts induction) arguments types=Some bf ->
      arithmetic_region_provenance types bf body final ->
      arithmetic_bind_carries facts results types=Some next ->
      arithmetic_instruction_provenance facts (ForInstruction lower upper step induction arguments initial results types body) next.

Fixpoint certify_arithmetic_region (fuel:nat) (types:list runtime_type) (facts:arithmetic_safe_environment) (body:structured_region) : option { final:arithmetic_safe_environment &
  arithmetic_region_provenance types facts body final }.
Proof.
  destruct fuel as [|fuel];[exact None|].
  destruct body as [kind ids|instruction following].
  - destruct kind;[|exact None].
    destruct (arithmetic_safe_carriesb facts ids types) eqn:E;[|exact None].
    exact (Some (existT _ facts (ArithmeticYield _ _ _ E))).
  - destruct (readonly_instructionb instruction) eqn:Hread;[|exact None].
    destruct (arithmetic_primitive_update facts instruction) as [next|] eqn:Eprimitive.
    + destruct (certify_arithmetic_region fuel types next following) as [[final Hfollowing]|];[|exact None].
      exact (Some (existT _ final (ArithmeticNext _ _ _ _ _ _
        (ArithmeticPrimitive _ _ _ Hread Eprimitive) Hfollowing))).
    + destruct instruction as [| | | | | | | |condition results carried yes no|lower upper step induction arguments initial results carried nested| |];try (cbn [arithmetic_primitive_update] in Eprimitive;discriminate).
      * destruct (certify_arithmetic_region fuel carried facts yes) as [[yf Hy]|];[|exact None].
        destruct (certify_arithmetic_region fuel carried facts no) as [[nf Hn]|];[|exact None].
        destruct (arithmetic_bind_carries facts results carried) as [next|] eqn:Ebind;[|exact None].
        destruct (certify_arithmetic_region fuel types next following) as [[final Hfollowing]|];[|exact None].
        exact (Some (existT _ final (ArithmeticNext _ _ _ _ _ _
          (ArithmeticIf _ _ _ _ _ _ _ _ _ Hread Hy Hn Ebind) Hfollowing))).
      * destruct (arithmetic_safe_carriesb facts initial carried) eqn:Hseed;[|exact None].
        destruct (arithmetic_bind_carries (arithmetic_safe_forget facts induction) arguments carried) as [bf|] eqn:Eargs;[|exact None].
        destruct (certify_arithmetic_region fuel carried bf nested) as [[bodyfinal Hbody]|];[|exact None].
        destruct (arithmetic_bind_carries facts results carried) as [next|] eqn:Ebind;[|exact None].
        destruct (certify_arithmetic_region fuel types next following) as [[final Hfollowing]|];[|exact None].
        exact (Some (existT _ final (ArithmeticNext _ _ _ _ _ _
          (ArithmeticFor _ _ _ _ _ _ _ _ _ _ _ _ _ Hread Hseed Eargs Hbody Ebind) Hfollowing))).
      * exact None.
Defined.

Theorem arithmetic_region_provenance_readonly : forall types facts body final,
  arithmetic_region_provenance types facts body final -> readonly_regionb body=true.
Proof.
  intros types facts body final H;induction H.
  - reflexivity.
  - assert (Hread:readonly_instructionb instruction=true) by (destruct H;assumption).
    change (readonly_instructionb instruction && readonly_regionb following=true).
    rewrite Hread,IHarithmetic_region_provenance;reflexivity.
Qed.
Theorem arithmetic_region_provenance_yield : forall types facts ids final,
  arithmetic_region_provenance types facts (RegionEnd YieldExit ids) final ->
  facts=final /\ arithmetic_safe_carriesb facts ids types=true.
Proof. intros;inversion H;subst;auto. Qed.
Theorem arithmetic_safe_carries_arity : forall ids types facts,
  arithmetic_safe_carriesb facts ids types=true -> length ids=length types.
Proof.
  induction ids as [|id ids IH];intros types facts H;destruct types as [|ty types];try discriminate;[reflexivity|].
  destruct ty;try discriminate;cbn [arithmetic_safe_carriesb] in H;cbn [length];f_equal;eapply IH;try exact H.
  apply Bool.andb_true_iff in H;exact (proj2 H).
Qed.
Theorem arithmetic_primitive_constant_non_nan : forall facts result format raw next,
  arithmetic_primitive_update facts (FloatingInstruction result (FloatConstant format raw) [])=Some next ->
  arithmetic_safe_valueb next result format=true -> ~ floating_is_nan format raw.
Proof.
  intros facts result format raw next E H;cbn [arithmetic_primitive_update] in E.
  destruct (floating_raw_validb format raw && negb (floating_nanb format raw)) eqn:Hguard.
  - apply Bool.andb_true_iff in Hguard as [_ Hnan];apply Bool.negb_true_iff in Hnan.
    intro Hbad;apply floating_nanb_spec in Hbad;congruence.
  - inversion E;subst next.
    assert (Hlookup:arithmetic_safe_lookup (arithmetic_safe_forget facts result) result=None).
    { clear H E;unfold arithmetic_safe_forget;induction facts as [|[id f] rest IH];[reflexivity|].
      cbn [filter fst];destruct (Nat.eqb result id) eqn:Heq;cbn [negb arithmetic_safe_lookup];[exact IH|rewrite Heq;exact IH]. }
    unfold arithmetic_safe_valueb in H;rewrite Hlookup in H;discriminate.
Qed.

Theorem arithmetic_region_provenance_memory : forall types facts body finalfacts fuel iw cfg context
    expected env memory values final,
  arithmetic_region_provenance types facts body finalfacts ->
  eval_region_in_context fuel iw cfg context expected types body env memory=Returned (values,final) ->
  final=memory.
Proof. intros;eapply readonly_region_memory;[eapply arithmetic_region_provenance_readonly;exact H|exact H0]. Qed.
