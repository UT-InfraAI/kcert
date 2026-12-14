(** Integer load provenance supplies actual, nonpoison, canonical raw bits. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith Arith.PeanoNat.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeMemory StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory Memref ByteEncoding TypedStorage TypedMemory.
From Kcert.Analyses Require Import readonly.ReadonlyLoadFacts.
Import ListNotations.
Theorem successful_memref_load_bits:forall iw cfg context memory descriptor args value,
 eval_memref_load iw cfg context memory descriptor args=Returned value->
 exists bits,value=Bits(storage_type(view_element descriptor))bits/\value_well_formed iw value.
Proof.
 intros iw cfg context memory descriptor args value Execute.
 unfold eval_memref_load in Execute.
 destruct(admit_descriptor iw cfg memory descriptor)as[[]|reason| |reason|reason];cbn[bind_execution]in Execute;try discriminate.
 destruct(resolve_memref_access iw descriptor args)as[offset|reason| |reason|reason];cbn[bind_execution]in Execute;try discriminate.
 unfold eval_byte_load in Execute.
 destruct(memory(view_allocation descriptor))as[allocation|];[|discriminate].
 destruct(allocation_validb cfg allocation);[|discriminate].
 destruct(byte_access_check cfg context ReadAccess allocation offset(view_element descriptor));[|discriminate].
 destruct(read_bytes(allocation_cells allocation)offset(storage_bytes(view_element descriptor)))as[bytes|reason| |reason|reason];
 cbn[bind_execution]in Execute;try discriminate.
 injection Execute as <-;exists(normalize_bits iw(storage_type(view_element descriptor))(decode_integer(config_byte_order cfg)bytes));
 split;[reflexivity|apply make_bits_well_formed].
Qed.
Theorem successful_runtime_scalar_load_bits:forall iw cfg context memory source args value,
 eval_runtime_memref_load iw cfg context memory source args=Returned(ScalarBinding value)->
 exists width bits,value=Bits(Integer width)bits/\value_well_formed iw value.
Proof.
 intros iw cfg context memory source args value Execute;destruct source as[scalar|descriptor|floating|format descriptor].
 - rewrite runtime_load_erasure_equation in Execute;discriminate.
 - rewrite runtime_integer_load_compatibility in Execute.
   destruct(eval_memref_load iw cfg context memory descriptor args)as[loaded|reason| |reason|reason]eqn:Load;
   cbn[bind_execution]in Execute;try discriminate;injection Execute as <-.
   destruct(successful_memref_load_bits _ _ _ _ _ _ _ Load)as[bits[Bits Valid]].
   exists(storage_integer(view_element descriptor)),bits;auto.
 - rewrite runtime_load_erasure_equation in Execute;discriminate.
 - rewrite runtime_load_erasure_equation in Execute.
   destruct(runtime_view_check(FloatingMemrefBinding format descriptor));[|discriminate].
   cbn[runtime_view_layout]in Execute.
   destruct(eval_memref_load iw cfg context memory descriptor args)as[loaded|reason| |reason|reason];
   cbn[bind_execution runtime_load_value]in Execute;try discriminate.
   destruct(storage_from_container(FloatingStorage format)loaded);cbn[bind_execution]in Execute;discriminate.
Qed.
Theorem source_read_scalar_bits:forall iw cfg context memory env view indices value,
 source_read iw cfg context memory env view indices=Returned(ScalarBinding value)->
 exists width bits,value=Bits(Integer width)bits/\value_well_formed iw value.
Proof.
 intros iw cfg context memory env view indices value Read;unfold source_read in Read.
 destruct(lookup_runtime_view env view)as[descriptor|reason| |reason|reason];cbn[bind_execution]in Read;try discriminate.
 destruct(lookup_scalars env indices)as[args|reason| |reason|reason];cbn[bind_execution]in Read;try discriminate.
 eapply successful_runtime_scalar_load_bits;exact Read.
Qed.
Fixpoint find_source_load_definition facts result:=match facts with
 |[]=>None|fact::tail=>if Nat.eqb(load_fact_result fact)result then Some fact else find_source_load_definition tail result end.
Theorem find_source_load_definition_sound:forall facts result fact,
 find_source_load_definition facts result=Some fact->In fact facts/\load_fact_result fact=result.
Proof.
 induction facts as[|head tail IH];intros result fact Found;[discriminate|].
 cbn[find_source_load_definition]in Found;destruct(Nat.eqb(load_fact_result head)result)eqn:Same.
 - injection Found as <-;apply Nat.eqb_eq in Same;split;[left;reflexivity|exact Same].
 - destruct(IH _ _ Found)as[Member ResultEqual];split;[right;exact Member|exact ResultEqual].
Qed.
Theorem source_loaded_scalar_bits:forall facts result fact iw cfg context memory env value,
 find_source_load_definition facts result=Some fact->source_load_models iw cfg context memory facts env->
 env result=Some(ScalarBinding value)->exists width bits,value=Bits(Integer width)bits/\value_well_formed iw value.
Proof.
 intros facts result fact iw cfg context memory env value Found Models Binding.
 destruct(find_source_load_definition_sound _ _ _ Found)as[Member Same].
 destruct(Models fact Member)as[loaded[Read Known]];rewrite Same,Binding in Known;injection Known as <-.
 eapply source_read_scalar_bits;exact Read.
Qed.
Theorem source_load_definitions_equal:forall loads first second left right affine aliases iw cfg context memory row column env,
 find_source_load_definition loads first=Some left->find_source_load_definition loads second=Some right->
 source_load_models iw cfg context memory loads env->
 Kcert.Analyses.affine.AffineScalarEvaluation.typed_affine_models row column affine env->
 Kcert.Analyses.affine.AffineValueRelations.source_binding_aliases aliases env->
 source_load_equalb affine aliases(load_fact_view left)(load_fact_indices left)(load_fact_view right)(load_fact_indices right)=true->
 env first=env second.
Proof.
 intros loads first second left right affine aliases iw cfg context memory row column env Left Right Models Affine Aliases Equal.
 destruct(find_source_load_definition_sound _ _ _ Left)as[LeftMember LeftName].
 destruct(find_source_load_definition_sound _ _ _ Right)as[RightMember RightName].
 destruct(Models left LeftMember)as[lhs[LeftRead LeftValue]].
 destruct(Models right RightMember)as[rhs[RightRead RightValue]].
 pose proof(source_load_equalb_sound affine aliases(load_fact_view left)(load_fact_indices left)(load_fact_view right)(load_fact_indices right)
 iw cfg context memory row column env Equal Affine Aliases)as Reads.
 rewrite Reads,RightRead in LeftRead;injection LeftRead as <-.
 rewrite LeftName in LeftValue;rewrite RightName in RightValue;congruence.
Qed.
