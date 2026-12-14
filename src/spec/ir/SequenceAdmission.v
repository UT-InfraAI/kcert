(** * Shared checked admission for straight-line scalar regions.
    Facts describe all values allowed at a site. No sampled output is a proof.
    The checker uses the existing instruction and region interpreters. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics ScalarTotality ExecutionOutcome
  RuntimeBinding RuntimeTypes StaticTypes RuntimeMemory StructuredIR FloatingOps FloatingTransportTotality FloatingArithmeticTotality FloatingMemoryTotality.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref MemoryTotality LaunchContext TypedStorage TypedMemref.
Import ListNotations.
Open Scope Z_scope.

Inductive admission_fact :=
  | AdmissionScalar (ty:scalar_type)
  | AdmissionIndex (lower upper:Z)
  | AdmissionView (width:storage_width) (extent:Z) (readable writable:bool)
  | AdmissionFloating (format:floating_format)
  | AdmissionFloatingView (format:floating_format) (extent:Z) (readable writable:bool)
  | AdmissionIntegerConstant (width:integer_width) (literal:Z)
  | AdmissionIntegerRange (width:integer_width) (lower upper:Z).
Definition admission_facts := list (nat*admission_fact).
Fixpoint admission_lookup (facts:admission_facts) id := match facts with
  | []=>None | (key,fact)::rest=>if Nat.eqb id key then Some fact else admission_lookup rest id end.
Definition admission_scalar_type fact : option scalar_type := match fact with
  | AdmissionScalar ty=>Some ty | AdmissionIndex _ _=>Some Index
  | AdmissionIntegerConstant width _ | AdmissionIntegerRange width _ _=>Some (Integer width) | _=>None end.

Definition admission_binding_models iw cfg ctx base fact binding : Prop := match fact with
  | AdmissionIntegerConstant width literal=>binding=ScalarBinding (make_bits iw (Integer width) literal)
  | AdmissionScalar ty=>exists bits,binding=ScalarBinding (Bits ty bits) /\ value_well_formed iw (Bits ty bits)
  | AdmissionIndex lower upper=>exists bits,binding=ScalarBinding (Bits Index bits) /\
      value_well_formed iw (Bits Index bits) /\ lower<=bits<upper
  | AdmissionIntegerRange width lower upper=>exists bits,binding=ScalarBinding (Bits (Integer width) bits) /\
      value_well_formed iw (Bits (Integer width) bits) /\ lower<=bits<upper
  | AdmissionView width extent readable writable=>exists view,binding=MemrefBinding view /\ view_element view=width /\
      (forall index,0<=index<extent -> readable=true ->
        exists bits,eval_memref_load iw cfg ctx base view [Bits Index index]=Returned (make_bits iw (storage_type width) bits)) /\
      (forall index,0<=index<extent -> writable=true ->
        exists final,eval_memref_store iw cfg ctx base view [Bits Index index]
          (make_bits iw (storage_type width) 0)=Returned final)
  | AdmissionFloating format=>exists raw,binding=FloatingBinding (FloatBits format raw) /\ floating_raw_valid format raw
  | AdmissionFloatingView format extent readable writable=>exists view,binding=FloatingMemrefBinding format view /\
      typed_view_valid {|typed_view_kind:=FloatingStorage format;typed_view_layout:=view|} /\
      (forall index,0<=index<extent -> readable=true -> exists bits,
        eval_memref_load iw cfg ctx base view [Bits Index index]=
          Returned (make_bits iw (storage_type (storage_representation (FloatingStorage format))) bits)) /\
      (forall index,0<=index<extent -> writable=true -> exists final,
        eval_memref_store iw cfg ctx base view [Bits Index index]
          (make_bits iw (storage_type (storage_representation (FloatingStorage format))) 0)=Returned final)
  end.
Definition admission_environment_models iw cfg ctx base facts (env:runtime_environment) : Prop :=
  forall id,match admission_lookup facts id with
  | None=>env id=None
  | Some fact=>exists binding,env id=Some binding /\ admission_binding_models iw cfg ctx base fact binding end.

Fixpoint admission_operands_check facts ids types := match ids,types with
  | [],[]=>true
  | id::rest,ty::types=>match admission_lookup facts id with
      | Some fact=>match admission_scalar_type fact with
          | Some actual=>scalar_type_eqb actual ty && admission_operands_check facts rest types
          | None=>false end
      | None=>false end
  | _,_=>false end.
Definition admission_index_check facts id extent := match admission_lookup facts id with
  | Some (AdmissionIndex lower upper)=>(0<=?lower) && (upper<=?extent)
  | _=>false end.
Definition admission_bind facts id fact := match admission_lookup facts id with
  | None=>Some ((id,fact)::facts) | _=>None end.
Definition admission_result_fact operation := match scalar_instruction operation,scalar_result operation with
  | Constant bits,Index=>AdmissionIndex bits (bits+1)
  | Constant bits,Integer width=>AdmissionIntegerConstant width bits
  | _,ty=>AdmissionScalar ty end.
Definition admission_runtime_type fact := match fact with
  | AdmissionScalar ty=>Some (ScalarType ty) | AdmissionIndex _ _=>Some (ScalarType Index)
  | AdmissionFloating format=>Some (FloatingType format)
  | AdmissionIntegerConstant width _ | AdmissionIntegerRange width _ _=>Some (ScalarType (Integer width)) | _=>None end.
Fixpoint admission_runtime_operands_check facts ids types := match ids,types with
  | [],[]=>true
  | id::rest,ty::types=>match admission_lookup facts id with
      | Some fact=>match admission_runtime_type fact with
          | Some actual=>runtime_type_eqb actual ty && admission_runtime_operands_check facts rest types
          | None=>false end
      | None=>false end
  | _,_=>false end.
Definition admission_type_fact ty := match ty with
  | ScalarType ty=>Some (AdmissionScalar ty) | FloatingType format=>Some (AdmissionFloating format) | _=>None end.

Definition check_admission_instruction iw facts instruction : option admission_facts := match instruction with
  | ScalarInstruction id operation operands=>
      if scalar_total_check iw operation && admission_operands_check facts operands (scalar_operands operation)
      then admission_bind facts id (admission_result_fact operation) else None
  | FloatingInstruction id operation operands=>
      if floating_scalar_total_check operation && admission_runtime_operands_check facts operands (floating_operation_operands operation)
      then match admission_type_fact (floating_operation_result operation) with
        | Some fact=>admission_bind facts id fact | None=>None end else None
  | LoadInstruction id source [index]=>match admission_lookup facts source with
      | Some (AdmissionView width extent true writable)=>
          if admission_index_check facts index extent then admission_bind facts id (AdmissionScalar (storage_type width)) else None
      | Some (AdmissionFloatingView format extent true writable)=>
          if admission_index_check facts index extent then admission_bind facts id (AdmissionFloating format) else None
      | _=>None end
  | StoreInstruction source value [index]=>match admission_lookup facts source with
      | Some (AdmissionView width extent readable true)=>
          if admission_index_check facts index extent && admission_operands_check facts [value] [storage_type width]
          then Some facts else None
      | Some (AdmissionFloatingView format extent readable true)=>
          if admission_index_check facts index extent && admission_runtime_operands_check facts [value] [FloatingType format]
          then Some facts else None
      | _=>None end
  | _=>None end.
Fixpoint check_admission_sequence iw expected facts region : option admission_facts := match region with
  | RegionEnd kind []=>if exit_eqb kind expected then Some facts else None
  | RegionDo instruction following=>match check_admission_instruction iw facts instruction with
      | Some next=>check_admission_sequence iw expected next following | None=>None end
  | _=>None end.
Fixpoint admission_sequence_size region : nat := match region with
  | RegionEnd _ _=>1 | RegionDo _ following=>S (admission_sequence_size following) end.

Lemma admission_scalar_models : forall iw cfg ctx base fact binding ty,
  admission_binding_models iw cfg ctx base fact binding -> admission_scalar_type fact=Some ty ->
  exists bits,binding=ScalarBinding (Bits ty bits) /\ value_well_formed iw (Bits ty bits).
Proof.
  intros iw cfg ctx base [actual|lower upper|width extent readable writable|format|format extent readable writable|constant_width constant_literal|range_width range_lower range_upper] binding ty Hmodel E;cbn in E;try discriminate.
  - inversion E;subst;exact Hmodel.
  - inversion E;subst;destruct Hmodel as [bits [Eb [Hv _]]];exists bits;auto.
  - inversion E;subst;rewrite Hmodel;unfold make_bits;eexists;split;[reflexivity|apply normalize_bits_range].
  - inversion E;subst;destruct Hmodel as [bits [Eb [Hv _]]];exists bits;auto.
Qed.

Theorem admission_operands_sound : forall ids types iw cfg ctx base facts env,
  admission_operands_check facts ids types=true -> admission_environment_models iw cfg ctx base facts env ->
  exists args,lookup_scalars env ids=Returned args /\ scalar_arguments_check iw types args=true /\ Forall nonpoison_scalar args.
Proof.
  induction ids as [|id ids IH];intros [|ty types] iw cfg ctx base facts env Hcheck Henv;cbn in Hcheck;try discriminate.
  - exists [];repeat split;try reflexivity;constructor.
  - destruct (admission_lookup facts id) as [fact|] eqn:Efact;[|discriminate].
    destruct (admission_scalar_type fact) as [actual|] eqn:Etype;[|discriminate].
    apply Bool.andb_true_iff in Hcheck as [Htype Hrest];apply scalar_type_eqb_spec in Htype;subst actual.
    pose proof (Henv id) as Hbinding;rewrite Efact in Hbinding.
    destruct Hbinding as [binding [Ebinding Hmodel]].
    destruct (admission_scalar_models _ _ _ _ _ _ _ Hmodel Etype) as [bits [Ebits Hvalid]];subst binding.
    destruct (IH types iw cfg ctx base facts env Hrest Henv) as [args [Eargs [Hargs Hnon]]].
    exists (Bits ty bits::args);split.
    + cbn [lookup_scalars];rewrite Ebinding,Eargs;reflexivity.
    + split.
      * cbn [scalar_arguments_check value_type];rewrite (proj2 (scalar_type_eqb_spec _ _) eq_refl),
          (proj2 (value_wfb_spec _ _) Hvalid),Hargs;reflexivity.
      * constructor;[exists ty,bits;reflexivity|exact Hnon].
Qed.

Theorem admission_index_sound : forall iw cfg ctx base facts env id extent,
  admission_index_check facts id extent=true -> admission_environment_models iw cfg ctx base facts env ->
  exists index,env id=Some (ScalarBinding (Bits Index index)) /\ value_well_formed iw (Bits Index index) /\ 0<=index<extent.
Proof.
  intros iw cfg ctx base facts env id extent Hcheck Henv;unfold admission_index_check in Hcheck.
  destruct (admission_lookup facts id) as [[ty|lower upper|width capacity readable writable|format|format capacity readable writable|constant_width constant_literal|range_width range_lower range_upper]|] eqn:E;try discriminate.
  apply Bool.andb_true_iff in Hcheck as [Hlo Hhi];apply Z.leb_le in Hlo,Hhi.
  pose proof (Henv id) as Hmodel;rewrite E in Hmodel.
  destruct Hmodel as [binding [Ebinding [index [Eindex [Hvalid Hbounds]]]]];subst binding.
  exists index;split;[exact Ebinding|];split;[exact Hvalid|lia].
Qed.

Theorem admission_bind_sound : forall iw cfg ctx base facts env id fact next binding,
  admission_bind facts id fact=Some next -> admission_environment_models iw cfg ctx base facts env ->
  admission_binding_models iw cfg ctx base fact binding ->
  exists local,bind_fresh env id binding=Returned local /\ admission_environment_models iw cfg ctx base next local.
Proof.
  intros iw cfg ctx base facts env id fact next binding E Henv Hbinding;unfold admission_bind in E.
  destruct (admission_lookup facts id) eqn:Elookup;[discriminate|].
  inversion E;subst next;clear E.
  pose proof (Henv id) as Eempty;rewrite Elookup in Eempty.
  unfold bind_fresh;rewrite Eempty;eexists;split;[reflexivity|].
  intros other;cbn [admission_lookup];destruct (Nat.eqb other id) eqn:Eother.
  - exists binding;split;[reflexivity|exact Hbinding].
  - exact (Henv other).
Qed.

Lemma admission_result_fact_models : forall iw cfg ctx base operation args bits,
  scalar_total_check iw operation=true ->
  eval_scalar iw operation args=Returned (make_bits iw (scalar_result operation) bits) ->
  admission_binding_models iw cfg ctx base (admission_result_fact operation)
    (ScalarBinding (make_bits iw (scalar_result operation) bits)).
Proof.
  intros iw cfg ctx base operation args bits Hcheck E.
  unfold admission_result_fact;destruct (scalar_instruction operation) as [literal|binary|predicate|cast| |name] eqn:Eopcode;
    destruct (scalar_result operation) eqn:Etype;
    try (cbn [admission_binding_models make_bits value_well_formed];
      eexists;split;[reflexivity|apply normalize_bits_range]).
  all:unfold scalar_total_check in Hcheck;apply Bool.andb_true_iff in Hcheck as [Hoperation _].
  all:destruct (validate_scalar_operation_sound _ _ Hoperation) as [_ [_ Hliteral]].
  all:unfold literal_allowed in Hliteral;rewrite Eopcode,Etype in Hliteral.
  all:unfold eval_scalar in E;rewrite Hoperation in E.
  all:destruct (scalar_arguments_check iw (scalar_operands operation) args);[|discriminate].
  all:unfold eval_scalar_payload in E;rewrite Eopcode in E;destruct args;cbn [bind_execution] in E;try discriminate.
  all:rewrite Etype in E;cbn [pack_scalar] in E.
  - cbn [admission_binding_models];unfold make_bits;injection E as Evalue;congruence.
  - cbn [admission_binding_models];inversion E as [Ebits];unfold make_bits;rewrite <-Ebits.
    exists literal;split.
    + unfold make_bits;rewrite (normalize_bits_small iw Index literal Hliteral);reflexivity.
    + split;[exact Hliteral|lia].
Qed.

Lemma admission_runtime_models : forall iw cfg ctx base fact binding ty,
  admission_binding_models iw cfg ctx base fact binding -> admission_runtime_type fact=Some ty ->
  defined_runtime_value iw ty binding.
Proof.
  intros iw cfg ctx base [scalar|lo hi|width extent readable writable|format|format extent readable writable|constant_width constant_literal|range_width range_lower range_upper]
    binding ty Hmodel E;cbn in E;try discriminate;inversion E;subst ty.
  - destruct Hmodel as [bits [-> Hbits]];split;[reflexivity|exact Hbits].
  - destruct Hmodel as [bits [-> [Hbits _]]];split;[reflexivity|exact Hbits].
  - destruct Hmodel as [raw [-> Hraw]];split;[reflexivity|exact Hraw].
  - rewrite Hmodel;unfold make_bits;split;[reflexivity|apply normalize_bits_range].
  - destruct Hmodel as [bits [-> [Hbits _]]];split;[reflexivity|exact Hbits].
Qed.
Theorem admission_runtime_operands_sound : forall ids types iw cfg ctx base facts env,
  admission_runtime_operands_check facts ids types=true -> admission_environment_models iw cfg ctx base facts env ->
  exists args,lookup_bindings env ids=Returned args /\ Forall2 (defined_runtime_value iw) types args.
Proof.
  induction ids as [|id ids IH];intros [|ty types] iw cfg ctx base facts env Hcheck Henv;cbn in Hcheck;try discriminate.
  - exists [];split;[reflexivity|constructor].
  - destruct (admission_lookup facts id) as [fact|] eqn:Efact;[|discriminate].
    destruct (admission_runtime_type fact) as [actual|] eqn:Etype;[|discriminate].
    apply Bool.andb_true_iff in Hcheck as [Htype Hrest];apply runtime_type_eqb_spec in Htype;subst actual.
    pose proof (Henv id) as Hbinding;rewrite Efact in Hbinding;destruct Hbinding as [binding [Ebinding Hmodel]].
    destruct (IH types iw cfg ctx base facts env Hrest Henv) as [args [Eargs Hargs]].
    exists (binding::args);split.
    + cbn [lookup_bindings lookup_binding];rewrite Ebinding,Eargs;reflexivity.
    + constructor;[eapply admission_runtime_models;eassumption|exact Hargs].
Qed.
Lemma admission_type_fact_models : forall iw cfg ctx base ty binding fact,
  admission_type_fact ty=Some fact -> defined_runtime_value iw ty binding ->
  admission_binding_models iw cfg ctx base fact binding.
Proof.
  intros iw cfg ctx base [scalar|view|format|format view] binding fact E H;try discriminate;
    inversion E;subst fact;destruct binding as [value|view|floating|actual view];try destruct value;try destruct floating;
    cbn in H;try contradiction;destruct H as [-> H];eexists;split;reflexivity || exact H.
Qed.

Theorem admission_instruction_total : forall iw cfg context fuel run facts instruction next base env memory,
  check_execution_context iw context=Returned tt ->
  check_admission_instruction iw facts instruction=Some next ->
  admission_environment_models iw cfg (execution_access_context context) base facts env ->
  memory_initialized_extension base memory ->
  exists local final,eval_instruction_in_context iw cfg context fuel run instruction env memory=Returned (local,final) /\
    admission_environment_models iw cfg (execution_access_context context) base next local /\
    memory_initialized_extension base final.
Proof.
  intros iw cfg context fuel run facts instruction next base env memory Hcontext E Henv Hmemory.
  destruct instruction;cbn [check_admission_instruction] in E;try discriminate.
  - destruct (scalar_total_check iw operation && admission_operands_check facts operands (scalar_operands operation)) eqn:Echecks;[|discriminate].
    apply Bool.andb_true_iff in Echecks as [Hop Hoperands].
    destruct (admission_operands_sound _ _ _ _ _ _ _ _ Hoperands Henv) as [args [Eargs [Hargs Hnon]]].
    destruct (scalar_total_check_sound _ _ _ Hop Hargs Hnon) as [bits Escalar].
    pose proof (admission_result_fact_models iw cfg (execution_access_context context) base operation args bits Hop Escalar) as Hvalue.
    destruct (admission_bind_sound _ _ _ _ _ _ _ _ _ _ E Henv Hvalue) as [local [Ebind Hlocal]].
    exists local,memory;split;[|auto].
    unfold eval_instruction_in_context;rewrite Hcontext;cbn [bind_execution];rewrite Eargs;cbn [bind_execution];
      rewrite Escalar;cbn [bind_execution];rewrite Ebind;reflexivity.
  - destruct indices as [|index [|extra rest]];try discriminate.
    destruct (admission_lookup facts view) as [[ty|lower upper|width extent readable writable|format|format extent readable writable|constant_width constant_literal|range_width range_lower range_upper]|] eqn:Eview;try discriminate.
    + destruct readable;[|discriminate].
      destruct (admission_index_check facts index extent) eqn:Eindex;[|discriminate].
      destruct (admission_index_sound _ _ _ _ _ _ _ _ Eindex Henv) as [value [Evalue [Hvalid Hrange]]].
      pose proof (Henv view) as Hview;rewrite Eview in Hview.
      destruct Hview as [binding [Ebinding [descriptor [Edescriptor [Hwidth [Hread Hwrite]]]]]];subst binding.
      destruct (Hread value Hrange eq_refl) as [bits Eload].
      destruct (memref_load_initialized_extension _ _ _ _ _ _ _ _ Hmemory Eload) as [actual Eactual].
      rewrite Hwidth in Eactual.
      assert (Hvalue:admission_binding_models iw cfg (execution_access_context context) base
        (AdmissionScalar (storage_type width)) (ScalarBinding (make_bits iw (storage_type width) actual))).
      { exists (normalize_bits iw (storage_type width) actual);split;[reflexivity|apply make_bits_well_formed]. }
      destruct (admission_bind_sound _ _ _ _ _ _ _ _ _ _ E Henv Hvalue) as [local [Ebind Hlocal]].
      exists local,memory;split;[|auto].
      unfold eval_instruction_in_context;rewrite Hcontext;cbn [bind_execution];unfold lookup_runtime_view;rewrite Ebinding.
      cbn [bind_execution lookup_scalars];rewrite Evalue;cbn [bind_execution].
      rewrite runtime_integer_load_compatibility,Eactual;cbn [bind_execution];rewrite Ebind;reflexivity.
    + destruct readable;[|discriminate].
      destruct (admission_index_check facts index extent) eqn:Eindex;[|discriminate].
      destruct (admission_index_sound _ _ _ _ _ _ _ _ Eindex Henv) as [value [Evalue [Hvalid Hrange]]].
      pose proof (Henv view) as Hview;rewrite Eview in Hview.
      destruct Hview as [binding [Ebinding [descriptor [Edescriptor [Htyped [Hread Hwrite]]]]]];subst binding.
      destruct (Hread value Hrange eq_refl) as [bits Eload].
      destruct (memref_load_initialized_extension _ _ _ _ _ _ _ _ Hmemory Eload) as [actual Eactual].
      change (view_element descriptor=storage_representation (FloatingStorage format)) in Htyped;rewrite Htyped in Eactual.
      assert (Hvalue:admission_binding_models iw cfg (execution_access_context context) base
        (AdmissionFloating format) (FloatingBinding (FloatBits format
          (normalize_bits iw (storage_type (storage_representation (FloatingStorage format))) actual)))).
      { eexists;split;[reflexivity|apply (proj1 (floating_container_valid iw format _));apply make_bits_well_formed]. }
      destruct (admission_bind_sound _ _ _ _ _ _ _ _ _ _ E Henv Hvalue) as [local [Ebind Hlocal]].
      exists local,memory;split;[|auto].
      unfold eval_instruction_in_context;rewrite Hcontext;cbn [bind_execution];unfold lookup_runtime_view;rewrite Ebinding.
      cbn [bind_execution lookup_scalars];rewrite Evalue;cbn [bind_execution].
      rewrite (floating_runtime_load_total _ _ _ _ _ _ _ _ Htyped Eactual);cbn [bind_execution];rewrite Ebind;reflexivity.
  - destruct indices as [|index [|extra rest]];try discriminate.
    destruct (admission_lookup facts view) as [[ty|lower upper|width extent readable writable|format|format extent readable writable|constant_width constant_literal|range_width range_lower range_upper]|] eqn:Eview;try discriminate.
    + destruct writable;[|discriminate].
      destruct (admission_index_check facts index extent && admission_operands_check facts [value] [storage_type width]) eqn:Echecks;[|discriminate].
      inversion E;subst next;clear E;apply Bool.andb_true_iff in Echecks as [Hindex Hvalue].
      destruct (admission_index_sound _ _ _ _ _ _ _ _ Hindex Henv) as [indexvalue [Eindex [Hvalid Hrange]]].
      destruct (admission_operands_sound _ _ _ _ _ _ _ _ Hvalue Henv) as [args [Eargs [Hargs Hnon]]].
      destruct args as [|scalar [|extra rest]];cbn in Hargs;try discriminate;
        try (rewrite Bool.andb_false_r in Hargs;discriminate).
      inversion Hnon as [|? ? Hnonvalue _];subst;destruct Hnonvalue as [actualty [bits Escalar]];subst scalar.
      cbn [scalar_arguments_check value_type] in Hargs;repeat rewrite Bool.andb_true_iff in Hargs.
      destruct Hargs as [[Htype Hbits] _];apply scalar_type_eqb_spec in Htype;subst actualty;apply value_wfb_spec in Hbits.
      assert (Evalue:env value=Some (ScalarBinding (Bits (storage_type width) bits))).
      { cbn [lookup_scalars] in Eargs;destruct (env value) as [[[ty raw|ty]|descriptor|floating|format descriptor]|];try discriminate;
          cbn [bind_execution] in Eargs;inversion Eargs;reflexivity. }
      pose proof (Henv view) as Hview;rewrite Eview in Hview.
      destruct Hview as [binding [Ebinding [descriptor [Edescriptor [Hwidth [Hread Hwrite]]]]]];subst binding.
      destruct (Hwrite indexvalue Hrange eq_refl) as [before Ebefore].
      rewrite <-Hwidth in Ebefore,Hbits.
      destruct (memref_store_ready_total _ _ _ _ _ _ _ _ _ _ Hmemory Ebefore Hbits) as [final [Efinal Hfinal]].
      rewrite Hwidth in Efinal.
      exists env,final;split;[|split;[exact Henv|eapply memory_initialized_extension_trans;eassumption]].
      unfold eval_instruction_in_context;rewrite Hcontext;cbn [bind_execution];unfold lookup_runtime_view;rewrite Ebinding.
      cbn [bind_execution];unfold lookup_binding;rewrite Evalue;cbn [bind_execution lookup_scalars];rewrite Eindex;cbn [bind_execution].
      rewrite runtime_integer_store_compatibility,Efinal;reflexivity.
    + destruct writable;[|discriminate].
      destruct (admission_index_check facts index extent && admission_runtime_operands_check facts [value] [FloatingType format]) eqn:Echecks;[|discriminate].
      inversion E;subst next;clear E;apply Bool.andb_true_iff in Echecks as [Hindex Hvalue].
      destruct (admission_index_sound _ _ _ _ _ _ _ _ Hindex Henv) as [indexvalue [Eindex [Hvalid Hrange]]].
      destruct (admission_runtime_operands_sound _ _ _ _ _ _ _ _ Hvalue Henv) as [args [Eargs Hargs]].
      inversion Hargs as [|? scalar ? rest Hscalar Hrest];subst;inversion Hrest;subst.
      destruct scalar as [integer|descriptor|[actual raw|actual]|actual descriptor];cbn in Hscalar;try contradiction.
      destruct Hscalar as [-> Hraw].
      assert (Evalue:env value=Some (FloatingBinding (FloatBits format raw))).
      { cbn [lookup_bindings lookup_binding] in Eargs;destruct (env value) as [binding|];cbn in Eargs;try discriminate.
        inversion Eargs;reflexivity. }
      pose proof (Henv view) as Hview;rewrite Eview in Hview.
      destruct Hview as [binding [Ebinding [descriptor [Edescriptor [Htyped [Hread Hwrite]]]]]];subst binding.
      destruct (Hwrite indexvalue Hrange eq_refl) as [before Ebefore].
      change (view_element descriptor=storage_representation (FloatingStorage format)) in Htyped;rewrite <-Htyped in Ebefore.
      pose proof (proj2 (floating_container_valid iw format raw) Hraw) as Hbits;rewrite <-Htyped in Hbits.
      destruct (memref_store_ready_total _ _ _ _ _ _ _ _ _ _ Hmemory Ebefore Hbits) as [final [Efinal Hfinal]].
      rewrite Htyped in Efinal.
      exists env,final;split;[|split;[exact Henv|eapply memory_initialized_extension_trans;eassumption]].
      unfold eval_instruction_in_context;rewrite Hcontext;cbn [bind_execution];unfold lookup_runtime_view;rewrite Ebinding.
      cbn [bind_execution];unfold lookup_binding;rewrite Evalue;cbn [bind_execution lookup_scalars];rewrite Eindex;cbn [bind_execution].
      rewrite (floating_runtime_store_equation _ _ _ _ _ _ _ _ Htyped Hraw),Efinal;reflexivity.
  - destruct (floating_scalar_total_check operation && admission_runtime_operands_check facts operands (floating_operation_operands operation)) eqn:Echecks;[|discriminate].
    apply Bool.andb_true_iff in Echecks as [Hop Hoperands].
    destruct (admission_type_fact (floating_operation_result operation)) as [fact|] eqn:Efact;[|discriminate].
    destruct (admission_runtime_operands_sound _ _ _ _ _ _ _ _ Hoperands Henv) as [args [Eargs Hargs]].
    destruct (floating_scalar_total (config_hardware cfg) _ _ _ Hop Hargs) as [value [Evalue Hvalue]].
    pose proof (admission_type_fact_models iw cfg (execution_access_context context) base _ _ _ Efact Hvalue) as Hmodel.
    destruct (admission_bind_sound _ _ _ _ _ _ _ _ _ _ E Henv Hmodel) as [local [Ebind Hlocal]].
    exists local,memory;split;[|auto].
    unfold eval_instruction_in_context;rewrite Hcontext;cbn [bind_execution];rewrite Eargs;cbn [bind_execution];
      rewrite Evalue;cbn [bind_execution];rewrite Ebind;reflexivity.

Qed.

Theorem admission_sequence_total : forall region iw cfg context expected facts next base env memory fuel,
  check_admission_sequence iw expected facts region=Some next ->
  check_execution_context iw context=Returned tt ->
  admission_environment_models iw cfg (execution_access_context context) base facts env ->
  memory_initialized_extension base memory -> (admission_sequence_size region<=fuel)%nat ->
  exists final,eval_region_in_context fuel iw cfg context expected [] region env memory=Returned ([],final) /\
    memory_initialized_extension base final.
Proof.
  induction region as [kind ids|instruction following IH];intros iw cfg context expected facts next base env memory fuel
    E Hcontext Henv Hmemory Hfuel;destruct fuel as [|fuel];cbn [admission_sequence_size] in Hfuel;[lia| |lia|].
  - destruct ids;cbn [check_admission_sequence] in E;[|discriminate].
    destruct (exit_eqb kind expected) eqn:Eexit;[|discriminate].
    exists memory;split;[|exact Hmemory].
    cbn [eval_region_in_context];rewrite Hcontext;cbn [bind_execution];rewrite Eexit;reflexivity.
  - cbn [check_admission_sequence] in E.
    destruct (check_admission_instruction iw facts instruction) as [middle|] eqn:Einstruction;[|discriminate].
    destruct (admission_instruction_total iw cfg context fuel (eval_region_in_context fuel iw cfg context)
      facts instruction middle base env memory Hcontext Einstruction Henv Hmemory)
      as [local [state [Estep [Hlocal Hstate]]]].
    destruct (IH iw cfg context expected middle next base local state fuel E Hcontext Hlocal Hstate ltac:(lia))
      as [final [Efinal Hfinal]].
    exists final;split;[|exact Hfinal].
    cbn [eval_region_in_context];rewrite Hcontext;cbn [bind_execution];rewrite Estep;cbn [bind_execution];exact Efinal.
Qed.
