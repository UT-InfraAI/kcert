(** * Serialize only caller-proved native index predicates.
    The ordinary accepted instruction body is retained after a fresh prologue. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding NormalizedTypes NormalizedDeclarations StaticTypes.
From Kcert.Spec.machine Require Import FiniteMemory.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import base.NativeArgumentSeparation base.NativeArgumentAlignment memory.NativeIndexBounds.
From Kcert.Emit Require Import NormalizedPrinter.
Import ListNotations.
Open Scope string_scope.
Definition native_bound_site := ((nat*nat)*Z)%type.
Definition native_bound_name position := "%__kcert_upper_" ++ normalized_natural position.
Definition native_bound_predicate_name position := "%__kcert_in_range_" ++ normalized_natural position.
Definition native_bound_instruction (site:native_bound_site) := let '(position,identity,upper):=site in
  "      " ++ native_bound_name position ++ " = ""arith.constant""() <{value = " ++ normalized_decimal upper ++ " : index}> : () -> index" ++ normalized_newline ++
  "      " ++ native_bound_predicate_name position ++ " = ""arith.cmpi""(" ++ normalized_ssa identity ++ ", " ++ native_bound_name position ++ ") <{predicate = 6 : i64}> : (index, index) -> i1" ++ normalized_newline ++
  "      ""llvm.intr.assume""(" ++ native_bound_predicate_name position ++ ") <{op_bundle_sizes = array<i32>}> : (i1) -> ()" ++ normalized_newline.
Definition native_bound_site_names (site:native_bound_site) :=
  [native_bound_name (fst (fst site));native_bound_predicate_name (fst (fst site))].
Definition native_bound_plan_text sites := normalized_join "" (map native_bound_instruction sites).
Definition native_bound_plan_names sites := flat_map native_bound_site_names sites.
Fixpoint native_bound_plan iw position (parameters:list (nat*normalized_type)) (bounds:list (option Z)) : option (list native_bound_site) :=
  match parameters,bounds with
  | [],[]=>Some []
  | (identity,ty)::parameters,bound::bounds=>
      match native_bound_plan iw (S position) parameters bounds with
      | Some sites=>match bound with
          | None=>Some sites
          | Some upper=>match ty with
              | NormalizedIndex=>if ((0<?upper) && (upper<?scalar_half iw Index))%Z then
                  Some ((position,identity,upper)::sites) else None
              | _=>None end end
      | None=>None end
  | _,_=>None end.
Definition native_bound_site_origin offset parameters bounds (site:native_bound_site) : Prop :=
  exists relative,fst (fst site)=(offset+relative)%nat /\
    nth_error parameters relative=Some (snd (fst site),NormalizedIndex) /\
    nth_error bounds relative=Some (Some (snd site)).
Lemma native_bound_origin_next : forall offset identity ty bound parameters bounds site,
  native_bound_site_origin (S offset) parameters bounds site ->
  native_bound_site_origin offset ((identity,ty)::parameters) (bound::bounds) site.
Proof.
  intros offset identity ty bound parameters bounds site [relative [Position [ParameterOrigin Bound]]].
  exists (S relative);cbn;repeat split;try assumption;lia.
Qed.
Theorem native_bound_plan_origins : forall iw offset parameters bounds sites,
  native_bound_plan iw offset parameters bounds=Some sites ->
  Forall (native_bound_site_origin offset parameters bounds) sites.
Proof.
  intros iw offset parameters;revert offset.
  induction parameters as [|[identity ty] parameters IH];intros offset [|bound bounds] sites Plan;cbn in Plan;try discriminate.
  - inversion Plan;constructor.
  - destruct (native_bound_plan iw (S offset) parameters bounds) as [rest|] eqn:Rest;[|discriminate].
    assert (Tail:Forall (native_bound_site_origin offset ((identity,ty)::parameters) (bound::bounds)) rest).
    { eapply Forall_impl;[|eapply IH;exact Rest].
      intros site Origin;eapply native_bound_origin_next;exact Origin. }
    destruct bound as [upper|].
    + destruct ty;try discriminate.
      destruct ((0<?upper) && (upper<?scalar_half iw Index))%Z eqn:Bounds;[|discriminate].
      inversion Plan;subst sites;constructor;[|exact Tail].
      exists 0%nat;cbn;repeat split;try reflexivity;lia.
    + inversion Plan;subst sites;exact Tail.
Qed.
Definition checked_native_bound_plan iw parameters bounds :=
  match native_bound_plan iw 0 parameters bounds with
  | Some sites=>if distinct_symbolsb (native_bound_plan_names sites) then Some sites else None
  | None=>None end.
Theorem native_bound_names_unique : forall iw parameters bounds sites,
  checked_native_bound_plan iw parameters bounds=Some sites -> NoDup (native_bound_plan_names sites).
Proof.
  intros iw parameters bounds sites Checked;unfold checked_native_bound_plan in Checked.
  destruct (native_bound_plan iw 0 parameters bounds) as [actual|];[|discriminate].
  destruct (distinct_symbolsb (native_bound_plan_names actual)) eqn:Unique;[|discriminate].
  inversion Checked;subst;apply distinct_symbolsb_spec;exact Unique.
Qed.
Theorem native_bound_names_fresh : forall position identity base role,
  native_bound_name position<>normalized_ssa identity /\
  native_bound_predicate_name position<>normalized_ssa identity /\
  native_bound_name position<>normalized_vector_name base role /\
  native_bound_predicate_name position<>normalized_vector_name base role /\
  native_bound_name position<>fp16_packet_name base role /\
  native_bound_predicate_name position<>fp16_packet_name base role.
Proof.
  intros;unfold native_bound_name,native_bound_predicate_name,normalized_ssa,normalized_vector_name,fp16_packet_name;
    repeat split;discriminate.
Qed.
Definition contract_native_bound_plan iw (parameters:list (nat*runtime_type)) schema source :=
  match module_items source with
  | [GpuModuleItem gpu]=>match gpu_module_functions gpu with
    | [function]=>if list_equalb Nat.eqb (map fst parameters) (map fst (function_parameters function)) then
        checked_native_bound_plan iw (function_parameters function)
          (native_index_bound_mask iw (map snd parameters) schema)
      else None
    | _=>None end
  | _=>None end.
Theorem contract_native_bound_plan_predicates_true : forall iw cfg parameters schema source sites values entries,
  input_contract_valid iw cfg (map snd parameters) schema values entries ->
  contract_native_bound_plan iw parameters schema source=Some sites ->
  forall position identity upper,In (position,identity,upper) sites ->
    nth_error parameters position=Some (identity,ScalarType Index) /\
    exists bits,nth_error values position=Some (ScalarBinding (Bits Index bits)) /\ (bits<?upper)%Z=true.
Proof.
  intros iw cfg parameters schema source sites values entries Contract Plan position identity upper Member.
  unfold contract_native_bound_plan in Plan.
  destruct (module_items source) as [|item remaining];[discriminate|].
  destruct item as [reference|gpu|name];try discriminate.
  destruct remaining as [|extra rest];[|discriminate].
  destruct (gpu_module_functions gpu) as [|function [|extra rest]];try discriminate.
  destruct (list_equalb Nat.eqb (map fst parameters) (map fst (function_parameters function))) eqn:Identities;[|discriminate].
  apply (list_equalb_spec _ _ Nat.eqb_eq) in Identities.
  unfold checked_native_bound_plan in Plan.
  destruct (native_bound_plan iw 0 (function_parameters function)
    (native_index_bound_mask iw (map snd parameters) schema)) as [actual|] eqn:Actual;[|discriminate].
  destruct (distinct_symbolsb (native_bound_plan_names actual));[|discriminate].
  inversion Plan;subst actual.
  pose proof (native_bound_plan_origins _ _ _ _ _ Actual) as Origins.
  rewrite Forall_forall in Origins;specialize (Origins (position,identity,upper) Member).
  destruct Origins as [relative [Position [ParameterOrigin Bound]]];cbn in Position,ParameterOrigin,Bound;subst relative.
  pose proof (native_index_upper_type _ _ _ _ _ (native_index_bound_mask_lookup _ _ _ _ _ Bound)) as Typed.
  assert (Identity:nth_error (map fst parameters) position=Some identity).
  { rewrite Identities,nth_error_map,ParameterOrigin;reflexivity. }
  rewrite nth_error_map in Typed,Identity.
  destruct (nth_error parameters position) as [[actual_id actual_type]|] eqn:ActualParameter;[|discriminate].
  cbn in Typed,Identity;inversion Typed;inversion Identity;subst.
  split;[reflexivity|].
  destruct (native_index_bound_mask_sound _ _ _ _ _ _ _ _ Contract Bound) as [bits [Binding [_ [Range _]]]].
  exists bits;split;[exact Binding|apply Z.ltb_lt;exact (proj2 Range)].
Qed.
(** Contract-proved pointer alignment. Each marked argument assumes that its
    aligned native pointer is a multiple of the schema's buffer alignment. *)
Definition native_alignment_site := ((nat*nat)*(Z*string))%type.
Definition native_alignment_name position role := "%__kcert_align_" ++ role ++ "_" ++ normalized_natural position.
Definition native_alignment_instruction (site:native_alignment_site) := let '((position,identity),(alignment,ty)):=site in
  let name:=native_alignment_name position in
  "      " ++ name "pointer" ++ " = memref.extract_aligned_pointer_as_index " ++ normalized_ssa identity ++ " : " ++ ty ++ " -> index" ++ normalized_newline ++
  "      " ++ name "mask" ++ " = arith.constant " ++ normalized_decimal (alignment-1) ++ " : index" ++ normalized_newline ++
  "      " ++ name "residue" ++ " = arith.andi " ++ name "pointer" ++ ", " ++ name "mask" ++ " : index" ++ normalized_newline ++
  "      " ++ name "zero" ++ " = arith.constant 0 : index" ++ normalized_newline ++
  "      " ++ name "aligned" ++ " = arith.cmpi eq, " ++ name "residue" ++ ", " ++ name "zero" ++ " : index" ++ normalized_newline ++
  "      ""llvm.intr.assume""(" ++ name "aligned" ++ ") <{op_bundle_sizes = array<i32>}> : (i1) -> ()" ++ normalized_newline.
Definition native_alignment_site_names (site:native_alignment_site) :=
  map (native_alignment_name (fst (fst site))) ["pointer";"mask";"residue";"zero";"aligned"].
Definition native_alignment_plan_text sites := normalized_join "" (map native_alignment_instruction sites).
Definition native_alignment_plan_names sites := flat_map native_alignment_site_names sites.
Fixpoint native_alignment_plan position (parameters:list (nat*normalized_type)) (alignments:list (option Z))
    : option (list native_alignment_site) :=
  match parameters,alignments with
  | [],[]=>Some []
  | (identity,ty)::parameters,alignment::alignments=>
      match native_alignment_plan (S position) parameters alignments with
      | Some sites=>match alignment with
          | None=>Some sites
          | Some value=>match normalized_print_type ty with
              | Some text=>Some (((position,identity),(value,text))::sites) | None=>None end end
      | None=>None end
  | _,_=>None end.
Definition native_alignment_site_origin offset (parameters:list (nat*normalized_type)) alignments (site:native_alignment_site) : Prop :=
  exists relative ty,fst (fst site)=(offset+relative)%nat /\
    nth_error parameters relative=Some (snd (fst site),ty) /\
    nth_error alignments relative=Some (Some (fst (snd site))).
Theorem native_alignment_plan_origins : forall offset parameters alignments sites,
  native_alignment_plan offset parameters alignments=Some sites ->
  Forall (native_alignment_site_origin offset parameters alignments) sites.
Proof.
  intros offset parameters;revert offset.
  induction parameters as [|[identity ty] parameters IH];intros offset [|alignment alignments] sites Plan;cbn in Plan;try discriminate.
  - inversion Plan;constructor.
  - destruct (native_alignment_plan (S offset) parameters alignments) as [rest|] eqn:Rest;[|discriminate].
    assert (Tail:Forall (native_alignment_site_origin offset ((identity,ty)::parameters) (alignment::alignments)) rest).
    { eapply Forall_impl;[|eapply IH;exact Rest].
      intros site [relative [actual [Position [Located Alignment]]]].
      exists (S relative),actual;cbn;repeat split;try assumption;lia. }
    destruct alignment as [value|].
    + destruct (normalized_print_type ty) as [text|];[|discriminate].
      inversion Plan;subst sites;constructor;[|exact Tail].
      exists 0%nat,ty;cbn;repeat split;try reflexivity;lia.
    + inversion Plan;subst sites;exact Tail.
Qed.
Definition checked_native_alignment_plan parameters alignments :=
  match native_alignment_plan 0 parameters alignments with
  | Some sites=>if distinct_symbolsb (native_alignment_plan_names sites) then Some sites else None
  | None=>None end.
Theorem native_alignment_names_fresh : forall position role identity base other upper,
  native_alignment_name position role<>normalized_ssa identity /\
  native_alignment_name position role<>normalized_vector_name base other /\
  native_alignment_name position role<>fp16_packet_name base other /\
  native_alignment_name position role<>native_bound_name upper /\
  native_alignment_name position role<>native_bound_predicate_name upper.
Proof.
  intros;unfold native_alignment_name,normalized_ssa,normalized_vector_name,fp16_packet_name,native_bound_name,native_bound_predicate_name;
    repeat split;discriminate.
Qed.
Definition contract_native_alignment_plan (parameters:list (nat*runtime_type)) schema source :=
  match module_items source with
  | [GpuModuleItem gpu]=>match gpu_module_functions gpu with
    | [function]=>if list_equalb Nat.eqb (map fst parameters) (map fst (function_parameters function)) then
        checked_native_alignment_plan (function_parameters function) (native_alignment_mask (map snd parameters) schema)
      else None
    | _=>None end
  | _=>None end.
Theorem contract_native_alignment_plan_true : forall iw cfg parameters schema source sites values entries,
  input_contract_valid iw cfg (map snd parameters) schema values entries ->
  contract_native_alignment_plan parameters schema source=Some sites ->
  forall position identity alignment text,In ((position,identity),(alignment,text)) sites ->
    nth_error (map fst parameters) position=Some identity /\
    1<alignment /\ native_aligned_argument (listed_bindings entries) values position alignment.
Proof.
  intros iw cfg parameters schema source sites values entries Contract Plan position identity alignment text Member.
  unfold contract_native_alignment_plan in Plan.
  destruct (module_items source) as [|item remaining];[discriminate|].
  destruct item as [reference|gpu|name];try discriminate.
  destruct remaining as [|extra rest];[|discriminate].
  destruct (gpu_module_functions gpu) as [|function [|extra rest]];try discriminate.
  destruct (list_equalb Nat.eqb (map fst parameters) (map fst (function_parameters function))) eqn:Identities;[|discriminate].
  apply (list_equalb_spec _ _ Nat.eqb_eq) in Identities.
  unfold checked_native_alignment_plan in Plan.
  destruct (native_alignment_plan 0 (function_parameters function)
    (native_alignment_mask (map snd parameters) schema)) as [actual|] eqn:Actual;[|discriminate].
  destruct (distinct_symbolsb (native_alignment_plan_names actual));[|discriminate].
  inversion Plan;subst actual.
  pose proof (native_alignment_plan_origins _ _ _ _ Actual) as Origins.
  rewrite Forall_forall in Origins;specialize (Origins ((position,identity),(alignment,text)) Member).
  destruct Origins as [relative [ty [Position [Located Alignment]]]];cbn in Position,Located,Alignment;subst relative.
  split;[rewrite Identities,nth_error_map,Located;reflexivity|].
  eapply native_alignment_mask_sound;eassumption.
Qed.
Definition print_contract_bounds_module_checked bits capabilities iw (include_noalias:bool)
    (parameters:list (nat*runtime_type)) schema source :=
  match contract_native_bound_plan iw parameters schema source,contract_native_alignment_plan parameters schema source with
  | Some sites,Some aligned=>print_normalized_module_checked_with_native_prefix bits capabilities
      (if include_noalias then native_noalias_mask (map snd parameters) schema else map (fun _=>false) parameters)
      (native_bound_plan_text sites++native_alignment_plan_text aligned) source
  | _,_=>None end.
