(** * Normalized lazy software-unary conditionals.
    The decoder treats this readonly [scf.if] as one guarded software
    operation. These finite checks only select the syntax that straight-body
    passes may copy; decoded candidates are still checked by each pass. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool.
From Kcert.Spec.ir Require Import NormalizedPrimitive NormalizedStructured.
Import ListNotations.
Open Scope string_scope.

Record normalized_guarded_software_parts := {
  guarded_condition:nat;
  guarded_input:nat;
  guarded_result:nat;
  guarded_local:nat;
}.
(** [scf.if %c -> (f32) { %t = math.exp %x ...; scf.yield %t } else { scf.yield %x }], or the same
    with a declared [math.log]/[math.log1p]/[math.erf]. *)
Definition normalized_guarded_software_shape (instruction:normalized_instruction)
    : option normalized_guarded_software_parts :=
  match instruction with
  | NormalizedIfInstruction source
      (NormalizedRegion _ (NormalizedDo (NormalizedPrimitiveInstruction unary) (NormalizedEnd yes_end)))
      (NormalizedRegion _ (NormalizedEnd no_end))=>
      match primitive_operands source,primitive_results source,primitive_operands unary,primitive_results unary,
        primitive_operands yes_end,primitive_operands no_end with
      | [(condition,_)],[(result,_)],[(input,_)],[(local,_)],[(yielded,_)],[(passed,_)]=>
          if String.eqb (primitive_name source) "scf.if" && Nat.eqb (primitive_region_count source) 2 &&
            existsb (String.eqb (primitive_name unary)) ["math.exp";"math.log";"math.log1p";"math.erf"] &&
            Nat.eqb (primitive_region_count unary) 0 &&
            String.eqb (primitive_name yes_end) "scf.yield" && String.eqb (primitive_name no_end) "scf.yield" &&
            Nat.eqb (List.length (primitive_results yes_end)) 0 && Nat.eqb (List.length (primitive_results no_end)) 0 &&
            Nat.eqb local yielded && Nat.eqb input passed
          then Some {|guarded_condition:=condition;guarded_input:=input;guarded_result:=result;guarded_local:=local|}
          else None
      | _,_,_,_,_,_=>None end
  | _=>None end.
Definition normalized_guarded_software_shapeb instruction :=
  match normalized_guarded_software_shape instruction with Some _=>true | None=>false end.

Definition normalized_rename_primitive (rename:nat->nat) operation : normalized_primitive :=
  {|primitive_name:=primitive_name operation;
    primitive_operands:=map (fun pair=>(rename (fst pair),snd pair)) (primitive_operands operation);
    primitive_results:=map (fun pair=>(rename (fst pair),snd pair)) (primitive_results operation);
    primitive_attributes:=primitive_attributes operation;primitive_region_count:=primitive_region_count operation;
    primitive_static_site:=primitive_static_site operation|}.
(** One renamed copy of the conditional. Region headers and attributes stay. *)
Definition normalized_rename_guarded_software (rename:nat->nat) (instruction:normalized_instruction) :=
  match instruction with
  | NormalizedIfInstruction source
      (NormalizedRegion yes_header (NormalizedDo (NormalizedPrimitiveInstruction unary) (NormalizedEnd yes_end)))
      (NormalizedRegion no_header (NormalizedEnd no_end))=>
      Some (NormalizedIfInstruction (normalized_rename_primitive rename source)
        (NormalizedRegion yes_header (NormalizedDo (NormalizedPrimitiveInstruction (normalized_rename_primitive rename unary))
          (NormalizedEnd (normalized_rename_primitive rename yes_end))))
        (NormalizedRegion no_header (NormalizedEnd (normalized_rename_primitive rename no_end))))
  | _=>None end.
Theorem normalized_rename_guarded_software_defined : forall rename instruction parts,
  normalized_guarded_software_shape instruction=Some parts ->
  exists renamed,normalized_rename_guarded_software rename instruction=Some renamed.
Proof.
  intros rename instruction parts H.
  destruct instruction as [|source [yh yes] [nh no]| |];try discriminate.
  destruct yes as [|[unary| | |] [yes_end| | | |]| | |];try discriminate.
  destruct no;try discriminate.
  eexists;reflexivity.
Qed.
