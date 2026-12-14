(** * Shared normalized source rewrite operations.
    Identity scans include nested regions and vector expansions. Generated
    identities are fresh above that scan. Launch updates retain signatures. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar NormalizedTypes NormalizedPrimitive NormalizedVector NormalizedPacket NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import LaunchContext.
From Kcert.Spec.ir Require Import NormalizedMacro.
From Kcert.Analyses.rewrite Require Import NormalizedGuardedSoftware.
Import ListNotations.
Open Scope string_scope.
Open Scope Z_scope.
Open Scope list_scope.
Definition normalized_rewrite_primitive_ids operation := map fst (primitive_operands operation) ++ map fst (primitive_results operation).
Fixpoint normalized_rewrite_region_ids (region:normalized_region) {struct region} : list nat :=
  match region with NormalizedRegion header body=>map fst (normalized_block_arguments header) ++ normalized_rewrite_body_ids body end
with normalized_rewrite_body_ids (body:normalized_body) {struct body} : list nat :=
  match body with NormalizedEnd operation=>normalized_rewrite_primitive_ids operation
  | NormalizedDo instruction tail=>normalized_rewrite_instruction_ids instruction ++ normalized_rewrite_body_ids tail
  | NormalizedVectorDo transport tail=>
      List.concat (map normalized_rewrite_primitive_ids (normalized_vector_expansion transport)) ++ normalized_rewrite_body_ids tail
  | NormalizedPacketDo packet tail=>
      List.concat (map normalized_rewrite_primitive_ids (fp16_packet_expansion packet)) ++ normalized_rewrite_body_ids tail
  | NormalizedMacroDo macro_value tail=>normalized_macro_fresh_base macro_value::
      List.concat(map normalized_rewrite_primitive_ids(normalized_macro_expansion macro_value))++normalized_rewrite_body_ids tail end
with normalized_rewrite_instruction_ids (instruction:normalized_instruction) {struct instruction} : list nat :=
  match instruction with
  | NormalizedPrimitiveInstruction operation=>normalized_rewrite_primitive_ids operation
  | NormalizedForInstruction operation region=>normalized_rewrite_primitive_ids operation ++ normalized_rewrite_region_ids region
  | NormalizedIfInstruction operation yes no=>normalized_rewrite_primitive_ids operation ++ normalized_rewrite_region_ids yes ++ normalized_rewrite_region_ids no
  | UnsupportedStructuredInstruction _=>[] end.
Definition normalized_rewrite_function_ids function := map fst (function_parameters function) ++
  map fst (function_workgroup function) ++ map fst (function_private function) ++
  function_operands function ++ function_results function ++ normalized_rewrite_region_ids (function_body function).
Definition normalized_rewrite_fresh_base function := S (fold_right Nat.max O (normalized_rewrite_function_ids function)).

Lemma normalized_rewrite_fold_max_bound : forall ids id,In id ids -> (id <= fold_right Nat.max O ids)%nat.
Proof.
  induction ids as [|head tail IH];intros id Hin;[contradiction|];cbn in *;destruct Hin as [<-|Hin].
  - apply Nat.le_max_l.
  - eapply Nat.le_trans;[apply IH;exact Hin|apply Nat.le_max_r].
Qed.

Definition normalized_rewrite_gpu_query name id : normalized_instruction :=
  NormalizedPrimitiveInstruction {|primitive_name:=name;primitive_operands:=[];
    primitive_results:=[(id,NormalizedIndex)];primitive_attributes:=[("dimension",DimensionAttribute AxisX)];
    primitive_region_count:=0;primitive_static_site:=N.of_nat id|}.
Definition normalized_rewrite_index_binary name id first second : normalized_instruction :=
  NormalizedPrimitiveInstruction {|primitive_name:=name;primitive_operands:=[(first,NormalizedIndex);(second,NormalizedIndex)];
    primitive_results:=[(id,NormalizedIndex)];primitive_attributes:=[];
    primitive_region_count:=0;primitive_static_site:=N.of_nat id|}.
Definition normalized_rewrite_loop_header original start stride :=
  match primitive_operands original with
  | [(_,NormalizedIndex);upper;(_,NormalizedIndex)]=>Some
      {|primitive_name:=primitive_name original;primitive_operands:=[(start,NormalizedIndex);upper;(stride,NormalizedIndex)];
        primitive_results:=primitive_results original;primitive_attributes:=primitive_attributes original;
        primitive_region_count:=primitive_region_count original;primitive_static_site:=primitive_static_site original|}
  | _=>None end.

Definition normalized_rewrite_index_constant operation :=
  match primitive_operands operation,primitive_results operation,primitive_attributes operation with
  | [],[(id,NormalizedIndex)],[(key,IntegerLiteral value NormalizedIndex)]=>
      if String.eqb (primitive_name operation) "arith.constant" && String.eqb key "value" &&
        Nat.eqb (primitive_region_count operation) 0 then Some (id,value) else None
  | _,_,_=>None end.
Definition normalized_rewrite_prefix_constant operation := String.eqb (primitive_name operation) "arith.constant" &&
  Nat.eqb (List.length (primitive_operands operation)) 0 && Nat.eqb (primitive_region_count operation) 0.
Definition normalized_rewrite_has_constant constants id value :=
  existsb (fun pair=>Nat.eqb id (fst pair) && Z.eqb value (snd pair)) constants.
Definition normalized_rewrite_empty_end name operation := String.eqb (primitive_name operation) name &&
  Nat.eqb (List.length (primitive_operands operation)) 0 && Nat.eqb (List.length (primitive_results operation)) 0 &&
  Nat.eqb (List.length (primitive_attributes operation)) 0 && Nat.eqb (primitive_region_count operation) 0.
Fixpoint normalized_rewrite_straight_body body := match body with
  | NormalizedEnd operation=>normalized_rewrite_empty_end "scf.yield" operation
  | NormalizedDo (NormalizedPrimitiveInstruction operation) tail=>normalized_rewrite_straight_body tail
  (* A lazy software-unary conditional decodes to one guarded primitive. *)
  | NormalizedDo instruction tail=>normalized_guarded_software_shapeb instruction && normalized_rewrite_straight_body tail
  | NormalizedPacketDo packet tail=>fp16_packet_shapeb packet && normalized_rewrite_straight_body tail
  | NormalizedMacroDo macro_value tail=>normalized_macro_shapeb macro_value && normalized_rewrite_straight_body tail
  | _=>false end.

Definition normalized_rewrite_launch_attributes shape attributes :=
  ("known_grid_size",I32DimensionsDeclaration (dimension_values (launch_grid shape))) ::
  ("known_block_size",I32DimensionsDeclaration (dimension_values (launch_block shape))) ::
  filter (fun pair=>negb (String.eqb (fst pair) "known_grid_size" || String.eqb (fst pair) "known_block_size")) attributes.
Definition normalized_rewrite_replace_function function shape body : normalized_function :=
  {|function_operation:=function_operation function;function_symbol:=function_symbol function;
    function_parameters:=function_parameters function;function_returns:=function_returns function;
    function_workgroup:=function_workgroup function;function_private:=function_private function;
    function_attributes:=normalized_rewrite_launch_attributes shape (function_attributes function);
    function_region_count:=function_region_count function;function_extra_fields:=function_extra_fields function;
    function_operands:=function_operands function;function_results:=function_results function;function_body:=body|}.

Definition normalized_rewrite_generated_ids function count := seq (normalized_rewrite_fresh_base function) count.
Theorem normalized_rewrite_generated_ids_fresh : forall function count id,
  In id (normalized_rewrite_generated_ids function count) -> ~In id (normalized_rewrite_function_ids function).
Proof.
  intros function count id Hgenerated Hexisting;unfold normalized_rewrite_generated_ids in Hgenerated;apply in_seq in Hgenerated.
  pose proof (normalized_rewrite_fold_max_bound _ _ Hexisting);unfold normalized_rewrite_fresh_base in Hgenerated;lia.
Qed.
Theorem normalized_rewrite_generated_ids_unique : forall function count,NoDup (normalized_rewrite_generated_ids function count).
Proof. intros;apply seq_NoDup. Qed.
Theorem normalized_rewrite_function_signature_preserved : forall function shape body,
  function_parameters (normalized_rewrite_replace_function function shape body)=function_parameters function /\
  function_returns (normalized_rewrite_replace_function function shape body)=function_returns function /\
  function_symbol (normalized_rewrite_replace_function function shape body)=function_symbol function.
Proof. intros;repeat split;reflexivity. Qed.
