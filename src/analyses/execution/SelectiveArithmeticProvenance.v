(** * Selective typed arithmetic provenance for readonly source regions.
    Primitive policy is shared with StructuredArithmeticProvenance. Selected
    carry invariants retain seed safety and close the actual body/yield flow.
    This certificate does not imply complete output publication or numerical
    native coupling; callers must establish those separate scopes. *)
From Stdlib Require Import Lists.List Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome StructuredIR RuntimeTypes.
From Kcert.Analyses Require Import execution.StructuredArithmeticProvenance readonly.ReadonlyRegion.
From Kcert.Analyses.execution Require Import SelectiveCarryMask.
Import ListNotations.

Fixpoint selective_seed_mask facts ids types : option (list bool) := match ids,types with
  | [],[]=>Some []
  | id::ids,ScalarType _::types=>option_map (cons false) (selective_seed_mask facts ids types)
  | id::ids,FloatingType format::types=>option_map (cons (arithmetic_safe_valueb facts id format))
      (selective_seed_mask facts ids types)
  | _,_=>None end.
Fixpoint selective_bind_carries facts ids types flags : option arithmetic_safe_environment :=
  match ids,types,flags with
  | [],[],[]=>Some facts
  | id::ids,ScalarType _::types,false::flags=>
      selective_bind_carries (arithmetic_safe_forget facts id) ids types flags
  | id::ids,FloatingType format::types,selected::flags=>
      selective_bind_carries
        (if selected then arithmetic_safe_bind facts id format else arithmetic_safe_forget facts id)
        ids types flags
  | _,_,_=>None end.

Fixpoint summarize_selective_region (fuel:nat) types facts body : option (list bool) := match fuel with
  | O=>None
  | S fuel=>match body with
    | RegionEnd YieldExit ids=>selective_seed_mask facts ids types
    | RegionEnd ReturnExit _=>None
    | RegionDo instruction following=>
      if readonly_instructionb instruction then
      match arithmetic_primitive_update facts instruction with
      | Some next=>summarize_selective_region fuel types next following
      | None=>match instruction with
        | IfInstruction _ results carried yes no=>
          match summarize_selective_region fuel carried facts yes,
                summarize_selective_region fuel carried facts no with
          | Some yf,Some nf=>match carry_mask_meet yf nf with
            | Some flags=>match selective_bind_carries facts results carried flags with
              | Some next=>summarize_selective_region fuel types next following | None=>None end
            | None=>None end
          | _,_=>None end
        | ForInstruction _ _ _ induction arguments initial results carried nested=>
          match selective_seed_mask facts initial carried with
          | Some seed=>let transfer:=fun flags=>
              match selective_bind_carries (arithmetic_safe_forget facts induction) arguments carried flags with
              | Some bf=>summarize_selective_region fuel carried bf nested | None=>None end in
            match close_carry_mask (S (length carried)) transfer seed with
            | Some flags=>match selective_bind_carries facts results carried flags with
              | Some next=>summarize_selective_region fuel types next following | None=>None end
            | None=>None end
          | None=>None end
        | _=>None end
      end else None
    end end.

Lemma selective_seed_mask_arity : forall facts ids types flags,
  selective_seed_mask facts ids types=Some flags -> length ids=length types /\ length flags=length types.
Proof.
  intros facts ids;induction ids as [|id ids IH];intros types flags E;destruct types as [|ty types];try discriminate.
  - inversion E;auto.
  - destruct ty;try discriminate;
      cbn [selective_seed_mask] in E;
      destruct (selective_seed_mask facts ids types) as [tail|] eqn:T;try discriminate;
      inversion E;subst flags;destruct (IH _ _ T);cbn;auto.
Qed.

Inductive selective_region_provenance : list runtime_type -> arithmetic_safe_environment ->
    structured_region -> list bool -> Prop :=
  | SelectiveYield : forall types facts ids flags,
      selective_seed_mask facts ids types=Some flags ->
      selective_region_provenance types facts (RegionEnd YieldExit ids) flags
  | SelectivePrimitive : forall types facts instruction next following flags,
      readonly_instructionb instruction=true -> arithmetic_primitive_update facts instruction=Some next ->
      selective_region_provenance types next following flags ->
      selective_region_provenance types facts (RegionDo instruction following) flags
  | SelectiveIf : forall types facts condition results carried yes no yf nf selected next following flags,
      readonly_instructionb (IfInstruction condition results carried yes no)=true ->
      selective_region_provenance carried facts yes yf ->
      selective_region_provenance carried facts no nf ->
      carry_mask_meet yf nf=Some selected ->
      selective_bind_carries facts results carried selected=Some next ->
      selective_region_provenance types next following flags ->
      selective_region_provenance types facts
        (RegionDo (IfInstruction condition results carried yes no) following) flags
  | SelectiveFor : forall types facts lower upper step induction arguments initial results carried nested
      seed selected local yielded next following flags,
      readonly_instructionb (ForInstruction lower upper step induction arguments initial results carried nested)=true ->
      selective_seed_mask facts initial carried=Some seed ->
      carry_mask_subset selected seed ->
      selective_bind_carries (arithmetic_safe_forget facts induction) arguments carried selected=Some local ->
      selective_region_provenance carried local nested yielded ->
      carry_mask_meet selected yielded=Some selected ->
      selective_bind_carries facts results carried selected=Some next ->
      selective_region_provenance types next following flags ->
      selective_region_provenance types facts
        (RegionDo (ForInstruction lower upper step induction arguments initial results carried nested) following) flags.

Theorem summarize_selective_region_sound : forall fuel types facts body flags,
  summarize_selective_region fuel types facts body=Some flags ->
  selective_region_provenance types facts body flags.
Proof.
  induction fuel as [|fuel IH];intros types facts body flags E;[discriminate|].
  destruct body as [kind ids|instruction following].
  - destruct kind;[apply SelectiveYield;exact E|discriminate].
  - cbn [summarize_selective_region] in E.
    destruct (readonly_instructionb instruction) eqn:Read;[|discriminate].
    destruct (arithmetic_primitive_update facts instruction) as [next|] eqn:Primitive.
    + eapply SelectivePrimitive;[exact Read|exact Primitive|eapply IH;exact E].
    + destruct instruction as [| | | | | | | |condition results carried yes no|
        lower upper step induction arguments initial results carried nested| |];try discriminate.
      * destruct (summarize_selective_region fuel carried facts yes) as [yf|] eqn:Yes;[|discriminate].
        destruct (summarize_selective_region fuel carried facts no) as [nf|] eqn:No;[|discriminate].
        destruct (carry_mask_meet yf nf) as [selected|] eqn:Meet;[|discriminate].
        destruct (selective_bind_carries facts results carried selected) as [next|] eqn:Bind;[|discriminate].
        eapply SelectiveIf;[exact Read|eapply IH;exact Yes|eapply IH;exact No|exact Meet|exact Bind|eapply IH;exact E].
      * destruct (selective_seed_mask facts initial carried) as [seed|] eqn:Seed;[|discriminate].
        set (transfer:=fun selected=>
          match selective_bind_carries (arithmetic_safe_forget facts induction) arguments carried selected with
          | Some local=>summarize_selective_region fuel carried local nested | None=>None end) in *.
        destruct (close_carry_mask (S (length carried)) transfer seed) as [selected|] eqn:Closed;[|discriminate].
        destruct (selective_bind_carries facts results carried selected) as [next|] eqn:Bind;[|discriminate].
        destruct (close_carry_mask_sound _ _ _ _ Closed) as [Subset [yielded [Yield Fixed]]].
        unfold transfer in Yield.
        destruct (selective_bind_carries (arithmetic_safe_forget facts induction) arguments carried selected)
          as [local|] eqn:Local;[|discriminate].
        eapply SelectiveFor;[exact Read|exact Seed|exact Subset|exact Local|eapply IH;exact Yield|
          exact Fixed|exact Bind|eapply IH;exact E].
Qed.

Theorem selective_region_provenance_readonly : forall types facts body flags,
  selective_region_provenance types facts body flags -> readonly_regionb body=true.
Proof.
  intros types facts body flags H;induction H.
  - reflexivity.
  - change (readonly_instructionb instruction && readonly_regionb following=true).
    rewrite H,IHselective_region_provenance;reflexivity.
  - change (readonly_instructionb (IfInstruction condition results carried yes no) &&
      readonly_regionb following=true).
    rewrite H,IHselective_region_provenance3;reflexivity.
  - change (readonly_instructionb (ForInstruction lower upper step induction arguments initial results carried nested) &&
      readonly_regionb following=true).
    rewrite H,IHselective_region_provenance2;reflexivity.
Qed.

Theorem selective_region_provenance_memory : forall types facts body flags fuel iw cfg context
    expected env memory values final,
  selective_region_provenance types facts body flags ->
  eval_region_in_context fuel iw cfg context expected types body env memory=Returned (values,final) ->
  final=memory.
Proof.
  intros;eapply readonly_region_memory;[eapply selective_region_provenance_readonly;exact H|exact H0].
Qed.

Lemma selective_bind_carries_arity : forall ids types flags facts next,
  selective_bind_carries facts ids types flags=Some next -> length ids=length types /\ length flags=length types.
Proof.
  induction ids as [|id ids IH].
  - intros types flags facts next E;destruct types,flags;
      cbn [selective_bind_carries] in E;try discriminate;auto.
  - intros types flags facts next E;destruct types as [|ty types],flags as [|flag flags];
      cbn [selective_bind_carries] in E;try discriminate.
    all:try (destruct ty).
    all:try (destruct flag).
    all:cbn [selective_bind_carries] in E;try discriminate.
    all:destruct (IH _ _ _ _ E);cbn;auto.
Qed.
