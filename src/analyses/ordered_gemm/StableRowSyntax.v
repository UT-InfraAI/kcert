(** Source matching for a stable row reduction. Each packet and the final
    fold retain their original order. Scalar programs are compared after
    resolving source SSA names to local definition slots and caller views. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps RuntimeTypes RuntimeBinding StructuredIR
  FloatingBits FloatingCompute FloatingValue FloatingOps FloatingSoftware FloatingConversions.
From Kcert.Analyses.execution Require Import RegionComparison.
From Kcert.Analyses.epilogue Require Import ScalarEpilogue.
From Kcert.Analyses.ordered_gemm Require Import StridedReductionLeaf.
From Kcert.Analyses.samefusion Require Import SameIndexForm.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax.
Import ListNotations.
Local Open Scope nat_scope.

Inductive stable_index := StableElement | StableColumn | StableRow | StableSingleton.
Inductive stable_ref := StableLocal (slot:nat) | StableLiteral (word:Z) | StableCarry.
Inductive stable_instruction :=
  | StableLoad (argument:nat) (coordinate:stable_index)
  | StableApply (op:floating_operation) (operands:list stable_ref).

Record stable_program := { stable_body:list stable_instruction; stable_result:stable_ref }.

Definition stable_index_eq_dec : forall a b:stable_index,{a=b}+{a<>b}.
Proof. decide equality. Defined.
Definition stable_ref_eq_dec : forall a b:stable_ref,{a=b}+{a<>b}.
Proof. decide equality;[apply Nat.eq_dec|apply Z.eq_dec]. Defined.
Definition stable_instruction_eq_dec : forall a b:stable_instruction,{a=b}+{a<>b}.
Proof. decide equality;[apply stable_index_eq_dec|apply Nat.eq_dec|apply list_eq_dec,stable_ref_eq_dec|apply floating_operation_eq_dec]. Defined.
Definition stable_program_eq_dec : forall a b:stable_program,{a=b}+{a<>b}.
Proof. decide equality;[apply stable_ref_eq_dec|apply list_eq_dec,stable_instruction_eq_dec]. Defined.
Definition stable_program_eqb a b := if stable_program_eq_dec a b then true else false.
Lemma stable_program_eqb_spec : forall a b,stable_program_eqb a b=true <-> a=b.
Proof. intros a b;unfold stable_program_eqb;destruct (stable_program_eq_dec a b);intuition discriminate. Qed.

Definition stable_find {A} (bindings:list (nat*A)) id :=
  option_map snd (find (fun binding=>Nat.eqb (fst binding) id) bindings).

Definition stable_value root bindings id := match stable_find bindings id with
  | Some ref=>Some ref
  | None=>option_map StableLiteral (ep_root_literal root id)
  end.

Fixpoint stable_values root bindings ids := match ids with
  | []=>Some []
  | id::rest=>match stable_value root bindings id,stable_values root bindings rest with
    | Some head,Some tail=>Some (head::tail)
    | _,_=>None end
  end.

Definition stable_index_definition root width indices instruction := match instruction with
  | ScalarInstruction id _ [x;size]=>
    match stable_find indices x with
    | Some StableElement=>
      if tc_constant_is root size Index (Z.of_nat width) then
        if tc_instructions_equalb [tc_erase instruction] [ScalarInstruction id (tc_index_op RemU) [x;size]]
        then Some (id,StableColumn)
        else if tc_instructions_equalb [tc_erase instruction] [ScalarInstruction id (tc_index_op DivU) [x;size]]
        then Some (id,StableRow) else None
      else None
    | _=>None end
  | _=>None end.

Definition stable_scalar_op op := match ep_float_kind op,op with
  | Some _,FloatHardwareUnary _ | Some _,FloatHardwareBinary _=>false
  | Some _,_=>true
  | _,_=>false end.

Definition stable_load_index root indices index :=
  match stable_find indices index with
  | Some coordinate=>Some coordinate
  | None=>if tc_constant_is root index Index 0%Z then Some StableSingleton else None
  end.

Lemma stable_literal_singleton_address : forall root indices index,
  stable_find indices index=None ->
  stable_load_index root indices index=Some StableSingleton ->
  tc_constant_is root index Index 0%Z=true.
Proof.
  intros root indices index Unknown Checked.
  unfold stable_load_index in Checked. rewrite Unknown in Checked.
  now destruct (tc_constant_is root index Index 0%Z).
Qed.

Fixpoint stable_program_from width root (resolve:nat->stable_index->option nat) indices bindings slot
    (instructions:list structured_instruction) result : option stable_program :=
  match instructions with
  | []=>option_map (fun ref=>{|stable_body:=[];stable_result:=ref|}) (stable_value root bindings result)
  | head::rest=>
    let bind id op :=
      option_map (fun program=>{|stable_body:=op::stable_body program;stable_result:=stable_result program|})
       (stable_program_from width root resolve indices ((id,StableLocal slot)::bindings) (S slot) rest result) in
    match head with
    | LoadInstruction id view [index]=>match stable_load_index root indices index with
      | Some coordinate=>match resolve view coordinate with
        | Some argument=>bind id (StableLoad argument coordinate)
        | None=>None end
      | None=>None end
    | FloatingInstruction id op operands=>
      if stable_scalar_op op then
        match stable_values root bindings operands with
        | Some refs=>bind id (StableApply op refs)
        | None=>None end
      else None
    | ScalarInstruction _ _ _=>match stable_index_definition root width indices head with
      | Some coord=>stable_program_from width root resolve (coord::indices) bindings slot rest result
      | None=>None end
    | _=>None end
  end.

Definition stable_program_at width root resolve coordinate carry body result :=
  stable_program_from width root resolve [coordinate] carry 0 body result.

Inductive stable_fold_operator := StableMax | StableSum.

Definition stable_fold_seed op := match op with StableMax=>4286578688%Z | StableSum=>0%Z end.

Definition stable_fold_term operator carry next body :
    option (list structured_instruction * nat) :=
  match operator,rev body with
  | StableSum,FloatingInstruction id (FloatBinary Binary32 NearestEven ComputeAdd) [old;value]::rev_body=>
    if Nat.eqb id next && Nat.eqb old carry then Some (rev rev_body,value) else None
  | StableMax,FloatingInstruction id (FloatSelect Binary32) [flag;old;value]::
    FloatingInstruction compare comparison [tested;other]::rev_body=>
    if Nat.eqb id next && Nat.eqb old carry && Nat.eqb flag compare &&
       Nat.eqb tested value && Nat.eqb other carry &&
       floating_operation_eqb comparison (FloatCompare Binary32 FloatOrderedLessEqual) then Some (rev rev_body,value) else None
  | _,_=>None end.

(** Input position [outer*P + lane*Q + step*S] and output position
    [outer*J + lane]. Admission checks these positions on decoded source. *)
Record stable_fold := {
  stable_syntax:warp_fold_syntax;
  stable_address:nat;
  stable_term_body:list structured_instruction;
  stable_term_result:nat;
  stable_after_fold:list structured_instruction;
  stable_fold_result:nat
}.

Definition stable_fold_decode operator P Q S J K body : option stable_fold :=
  match wf_describe body with
  | Some syntax=>
    let root:=wf_root syntax in
    match wf_row_prefix syntax,wf_column_prefix syntax,wf_body syntax,wf_tail syntax,
         wf_arguments syntax,wf_initial syntax,wf_results syntax,wf_types syntax,wf_yields syntax with
    | [base;outbase],[offset;first],step::address::term,out::after,
      [carry],[seed],[total],[FloatingType Binary32],[next]=>
      if tc_root_constantsb root && tc_constant_is root (wf_zero syntax) Index 0%Z &&
         tc_constant_is root (wf_one syntax) Index 1%Z &&
         tc_constant_is root (wf_columns syntax) Index (Z.of_nat J) &&
         tc_constant_is root (wf_count syntax) Index (Z.of_nat K) &&
         (match ep_root_literal root seed with
          | Some word=>Z.eqb word (stable_fold_seed operator)
          | None=>false end) &&
         sr_mul root base (wf_row syntax) P && sr_mul root outbase (wf_row syntax) J &&
         sr_mul root offset (wf_column syntax) Q && sr_add first (tc_result base) (tc_result offset) &&
         sr_mul root step (wf_induction syntax) S && sr_add address (tc_result first) (tc_result step) &&
         sr_add out (tc_result outbase) (wf_column syntax) && Nat.eqb (wf_index syntax) (tc_result out)
      then match stable_fold_term operator carry next term with
        | Some (instructions,value)=>Some {|stable_syntax:=syntax;stable_address:=tc_result address;
           stable_term_body:=instructions;stable_term_result:=value;stable_after_fold:=after;
           stable_fold_result:=total|}
        | None=>None end
      else None
    | _,_,_,_,_,_,_,_,_=>None end
  | None=>None end.

Definition stable_leaf_program width resolve fold :=
  stable_program_at width (wf_root (stable_syntax fold)) resolve
    (stable_address fold,StableElement) [] (stable_term_body fold) (stable_term_result fold).

Definition stable_finish_program width resolve fold :=
  stable_program_at width (wf_root (stable_syntax fold)) resolve
    (wf_index (stable_syntax fold),StableRow) [(stable_fold_result fold,StableCarry)]
    (stable_after_fold fold) (wf_value (stable_syntax fold)).

Definition stable_flat_program width resolve loop :=
  let root:=sl_prefix loop in
  if tc_root_constantsb root && tc_constant_is root (sl_lower loop) Index 0%Z &&
      tc_constant_is root (sl_step loop) Index 1%Z
  then stable_program_at width root resolve (sl_induction loop,StableElement) [] (sl_body loop) (sl_value loop)
  else None.

Definition stable_add := FloatBinary Binary32 NearestEven ComputeAdd.
Definition stable_sub := FloatBinary Binary32 NearestEven ComputeSubtract.
Definition stable_div := FloatBinary Binary32 NearestEven ComputeDivide.

Definition stable_exp_program profile maximum program :=
  let code:=stable_body program in
  let i:=length code in
  {| stable_body:=code++[StableLoad maximum StableRow;
     StableApply stable_sub [stable_result program;StableLocal i];
     StableApply (FloatSoftwareUnary profile) [StableLocal (i+1)]];
     stable_result:=StableLocal (i+2) |}.

Definition stable_normalize_program denominator program :=
  let code:=stable_body program in
  let i:=length code in
  {| stable_body:=code++[StableLoad denominator StableRow;
     StableApply stable_div [stable_result program;StableLocal i]];
     stable_result:=StableLocal (i+1) |}.

Definition stable_lse_prefix profile maximum :=
  [StableApply (FloatSoftwareUnary profile) [StableCarry];StableLoad maximum StableRow;
   StableApply stable_add [StableLocal 0;StableLocal 1]].

Definition stable_prefixb prefix program :=
  if list_eq_dec stable_instruction_eq_dec prefix (firstn (length prefix) (stable_body program)) then true else false.

Definition stable_program_loads program :=
  flat_map (fun instruction=>match instruction with StableLoad a c=>[(a,c)] | _=>[] end) (stable_body program).

Definition stable_matrix_chainb matrix program :=
  match stable_body program with
  | StableLoad a StableElement::rest=>Nat.eqb a matrix &&
     forallb (fun instruction=>match instruction with StableLoad _ StableColumn | StableLoad _ StableSingleton=>true
             | StableApply _ _=>true | _=>false end) rest
  | _=>false end.
