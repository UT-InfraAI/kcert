(** * Byte footprints of straight-line memory instructions (issue #1640).
    A rank-one load reads exactly the bytes of the element its resolved offset
    names, and a store writes exactly those bytes. Hence:
    - a store changes no byte outside its written bytes and no allocation header;
    - on two memories with the same headers that agree on a footprint holding
      every accessed byte, a load returns the same value and a store leaves the
      memories agreeing on that footprint.
    These are the per-instruction cases of [iteration_footprint_law] for the
    leaf instructions [Scalar], [Floating], [Load] and [Store]. No axiom. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics FloatingOps ExecutionOutcome RuntimeBinding StructuredIR RuntimeMemory.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref MemoryEquivalence LaunchContext.
From Kcert.Analyses Require Import mapping.NestedOwnership reindex.IterationPermutation.
Import ListNotations.
Open Scope Z_scope.

(** The bytes of one element access lie in [S]. *)
Definition bytes_within (S:footprint) id offset (w:storage_width) : Prop :=
 forall k,0<=k<Z.of_nat(storage_bytes w)->S id(offset+k)=true.

Lemma same_shape_allocation : forall m n id a,same_shape m n->m id=Some a->
 exists b,n id=Some b /\allocation_header a=allocation_header b.
Proof.
 intros m n id a Shape Ma;specialize(Shape id);rewrite Ma in Shape.
 destruct(n id)as[b|];[exists b;auto|contradiction].
Qed.
Lemma same_shape_none : forall m n id,same_shape m n->m id=None->n id=None.
Proof. intros m n id Shape Ma;specialize(Shape id);rewrite Ma in Shape;destruct(n id);[contradiction|reflexivity]. Qed.

(** Allocation checks read only the header. *)
Lemma admit_descriptor_same_shape : forall iw cfg m n d,same_shape m n->admit_descriptor iw cfg m d=admit_descriptor iw cfg n d.
Proof.
 intros iw cfg m n d Shape;unfold admit_descriptor.
 destruct(descriptor_shape_check iw d);[|reflexivity].
 destruct(m(view_allocation d))as[a|]eqn:Ma.
 - destruct(same_shape_allocation m n _ a Shape Ma)as[b[Nb Header]];rewrite Nb.
   destruct a as[ad ab asz al ar aw ac],b as[bd bb bsz bl br bw bc];unfold allocation_header in Header;cbn in Header.
   inversion Header;subst;reflexivity.
 - rewrite(same_shape_none m n _ Shape Ma);reflexivity.
Qed.

Lemma eval_byte_load_local : forall iw cfg ctx m n id offset w S,same_shape m n->agree_on S m n->
 bytes_within S id offset w->eval_byte_load iw cfg ctx m id offset w=eval_byte_load iw cfg ctx n id offset w.
Proof.
 intros iw cfg ctx m n id offset w S Shape[_ Cells]Within;unfold eval_byte_load.
 destruct(m id)as[a|]eqn:Ma.
 - destruct(same_shape_allocation m n _ a Shape Ma)as[b[Nb Header]];rewrite Nb.
   assert(Same:forall address,offset<=address<offset+Z.of_nat(storage_bytes w)->allocation_cells a address=allocation_cells b address).
   { intros address Range.
     assert(Member:S id address=true).
     { replace address with(offset+(address-offset))by lia;apply Within;lia. }
     pose proof(Cells id address Member)as C;unfold memory_cell in C;rewrite Ma,Nb in C;injection C;auto. }
   rewrite(read_bytes_extensional _ _ _ offset Same).
   destruct a as[ad ab asz al ar aw ac],b as[bd bb bsz bl br bw bc];unfold allocation_header in Header;cbn in Header|-*.
   inversion Header;subst;reflexivity.
 - rewrite(same_shape_none m n _ Shape Ma);reflexivity.
Qed.

Theorem memref_load_local : forall iw cfg ctx m n binding args d offset S value,
 runtime_view_layout binding=Some d->resolve_memref_access iw d args=Returned offset->
 bytes_within S(view_allocation d)offset(view_element d)->agree_on S m n->
 eval_runtime_memref_load iw cfg ctx m binding args=Returned value->eval_runtime_memref_load iw cfg ctx n binding args=Returned value.
Proof.
 intros iw cfg ctx m n binding args d offset S value Layout Resolve Within Agree Run.
 rewrite runtime_load_erasure_equation in Run|-*;rewrite Layout in Run|-*.
 destruct(runtime_view_check binding);[|discriminate].
 unfold eval_memref_load in Run|-*;rewrite<-(admit_descriptor_same_shape iw cfg m n d(proj1 Agree)).
 destruct(admit_descriptor iw cfg m d)as[[]|r| |r|r];cbn[bind_execution]in Run|-*;try discriminate.
 rewrite Resolve in Run|-*;cbn[bind_execution]in Run|-*.
 rewrite<-(eval_byte_load_local iw cfg ctx m n _ offset _ S(proj1 Agree)Agree Within);exact Run.
Qed.

Lemma eval_byte_store_shape : forall iw cfg ctx m id offset w v m',eval_byte_store iw cfg ctx m id offset w v=Returned m'->
 exists a z,m id=Some a /\v=Bits(storage_type w)z /\
  m'=replace_allocation m id(with_cells a(write_bytes(allocation_cells a)offset(encode_integer(config_byte_order cfg)w z))).
Proof.
 intros iw cfg ctx m id offset w v m' Run;unfold eval_byte_store in Run.
 destruct v as[t z|t];[|discriminate].
 destruct(scalar_type_eqb t(storage_type w)&&value_wfb iw(Bits t z))eqn:Ok;[|discriminate].
 apply andb_true_iff in Ok;destruct Ok as[SameType _];apply scalar_type_eqb_spec in SameType;subst t.
 destruct(m id)as[a|];[|discriminate].
 destruct(allocation_validb cfg a);[|discriminate].
 destruct(byte_access_check cfg ctx WriteAccess a offset w);[|discriminate].
 inversion Run;subst;exists a,z;auto.
Qed.

(** A store changes no header and no byte outside its element. *)
Theorem memref_store_frame : forall iw cfg ctx m binding args value m' d offset W,
 runtime_view_layout binding=Some d->resolve_memref_access iw d args=Returned offset->
 bytes_within W(view_allocation d)offset(view_element d)->
 eval_runtime_memref_store iw cfg ctx m binding args value=Returned m'->agree_on(footprint_complement W)m m'.
Proof.
 intros iw cfg ctx m binding args value m' d offset W Layout Resolve Within Run.
 rewrite runtime_store_erasure_equation in Run;rewrite Layout in Run.
 destruct(runtime_view_check binding);[|discriminate].
 destruct(runtime_store_value binding value)as[scalar|r| |r|r];cbn[bind_execution]in Run;try discriminate.
 unfold eval_memref_store in Run.
 destruct(admit_descriptor iw cfg m d)as[[]|r| |r|r];cbn[bind_execution]in Run;try discriminate.
 rewrite Resolve in Run;cbn[bind_execution]in Run.
 destruct(eval_byte_store_shape _ _ _ _ _ _ _ _ _ Run)as[a[z[Ma[_ ->]]]].
 split.
 - intros id;unfold replace_allocation;destruct(Nat.eqb id(view_allocation d))eqn:Same.
   + apply Nat.eqb_eq in Same;subst id;rewrite Ma;reflexivity.
   + destruct(m id);auto.
 - intros id address Outside;unfold memory_cell,replace_allocation.
   destruct(Nat.eqb id(view_allocation d))eqn:Same;[|reflexivity].
   apply Nat.eqb_eq in Same;subst id;rewrite Ma;cbn;f_equal.
   symmetry;apply write_bytes_frame;rewrite encode_integer_length.
   destruct(Z_lt_le_dec address offset)as[Low|High];[left;exact Low|right].
   destruct(Z_lt_le_dec address(offset+Z.of_nat(storage_bytes(view_element d))))as[In|Out];[|exact Out].
   exfalso;pose proof(Within(address-offset)ltac:(lia))as Member.
   replace(offset+(address-offset))with address in Member by lia.
   unfold footprint_complement in Outside;rewrite Member in Outside;discriminate.
Qed.

(** On memories agreeing on [S], a store whose bytes lie in [S] succeeds alike and keeps the agreement. *)
Theorem memref_store_local : forall iw cfg ctx m n binding args value m' d offset S,
 runtime_view_layout binding=Some d->resolve_memref_access iw d args=Returned offset->
 bytes_within S(view_allocation d)offset(view_element d)->agree_on S m n->
 eval_runtime_memref_store iw cfg ctx m binding args value=Returned m'->
 exists n',eval_runtime_memref_store iw cfg ctx n binding args value=Returned n' /\agree_on S m' n'.
Proof.
 intros iw cfg ctx m n binding args value m' d offset S Layout Resolve Within[Shape Cells]Run.
 rewrite runtime_store_erasure_equation in Run|-*;rewrite Layout in Run|-*.
 destruct(runtime_view_check binding);[|discriminate].
 destruct(runtime_store_value binding value)as[scalar|r| |r|r];cbn[bind_execution]in Run|-*;try discriminate.
 unfold eval_memref_store in Run|-*;rewrite<-(admit_descriptor_same_shape iw cfg m n d Shape).
 destruct(admit_descriptor iw cfg m d)as[[]|r| |r|r];cbn[bind_execution]in Run|-*;try discriminate.
 rewrite Resolve in Run|-*;cbn[bind_execution]in Run|-*.
 destruct(eval_byte_store_shape _ _ _ _ _ _ _ _ _ Run)as[a[z[Ma[Value Final]]]];subst scalar.
 destruct(same_shape_allocation m n _ a Shape Ma)as[b[Nb Header]].
 exists(replace_allocation n(view_allocation d)(with_cells b(write_bytes(allocation_cells b)offset
  (encode_integer(config_byte_order cfg)(view_element d)z)))).
 split.
 - unfold eval_byte_store in Run|-*;rewrite Ma in Run;rewrite Nb.
   destruct(scalar_type_eqb(storage_type(view_element d))(storage_type(view_element d))&&value_wfb iw(Bits(storage_type(view_element d))z));[|discriminate].
   destruct a as[ad ab asz al ar aw ac],b as[bd bb bsz bl br bw bc];unfold allocation_header in Header;cbn in Header|-*.
   inversion Header;subst.
   cbn in Run|-*.
   destruct(allocation_validb cfg _);[|discriminate].
   destruct(byte_access_check cfg ctx WriteAccess _ offset(view_element d));[reflexivity|discriminate].
 - subst m';split.
   + intros id;unfold replace_allocation;destruct(Nat.eqb id(view_allocation d))eqn:Same.
     * exact Header.
     * exact(Shape id).
   + intros id address Member;unfold memory_cell,replace_allocation.
     destruct(Nat.eqb id(view_allocation d))eqn:Same.
     * cbn;f_equal;unfold write_bytes.
       destruct((offset<=?address)&&(address<?offset+Z.of_nat(length(encode_integer(config_byte_order cfg)(view_element d)z))));[reflexivity|].
       apply Nat.eqb_eq in Same;subst id.
       pose proof(Cells(view_allocation d)address Member)as C;unfold memory_cell in C;rewrite Ma,Nb in C;injection C;auto.
     * exact(Cells id address Member).
Qed.

(** ** Leaf instructions. *)
Definition leaf_access_within iw(S W:footprint)(env:runtime_environment)instruction:Prop:=match instruction with
 |LoadInstruction _ view indices=>forall binding d args offset,env view=Some binding->runtime_view_layout binding=Some d->
   lookup_scalars env indices=Returned args->resolve_memref_access iw d args=Returned offset->bytes_within S(view_allocation d)offset(view_element d)
 |StoreInstruction view _ indices=>forall binding d args offset,env view=Some binding->runtime_view_layout binding=Some d->
   lookup_scalars env indices=Returned args->resolve_memref_access iw d args=Returned offset->bytes_within W(view_allocation d)offset(view_element d)
 |_=>True end.

Lemma lookup_runtime_view_some : forall env view binding,lookup_runtime_view env view=Returned binding->env view=Some binding.
Proof.
 intros env view binding Lookup;unfold lookup_runtime_view in Lookup.
 destruct(env view)as[[]|];inversion Lookup;subst;reflexivity.
Qed.
Lemma runtime_load_layout : forall iw cfg ctx m binding args value,eval_runtime_memref_load iw cfg ctx m binding args=Returned value->
 exists d offset,runtime_view_layout binding=Some d /\resolve_memref_access iw d args=Returned offset.
Proof.
 intros iw cfg ctx m binding args value Run;rewrite runtime_load_erasure_equation in Run.
 destruct(runtime_view_check binding);[|discriminate].
 destruct(runtime_view_layout binding)as[d|]eqn:Layout;[|discriminate].
 unfold eval_memref_load in Run;destruct(admit_descriptor iw cfg m d)as[[]|r| |r|r];cbn[bind_execution]in Run;try discriminate.
 destruct(resolve_memref_access iw d args)as[offset|r| |r|r]eqn:Resolve;cbn[bind_execution]in Run;try discriminate.
 exists d,offset;auto.
Qed.
Lemma runtime_store_layout : forall iw cfg ctx m binding args value m',eval_runtime_memref_store iw cfg ctx m binding args value=Returned m'->
 exists d offset,runtime_view_layout binding=Some d /\resolve_memref_access iw d args=Returned offset.
Proof.
 intros iw cfg ctx m binding args value m' Run;rewrite runtime_store_erasure_equation in Run.
 destruct(runtime_view_check binding);[|discriminate].
 destruct(runtime_view_layout binding)as[d|]eqn:Layout;[|discriminate].
 destruct(runtime_store_value binding value)as[scalar|r| |r|r];cbn[bind_execution]in Run;try discriminate.
 unfold eval_memref_store in Run;destruct(admit_descriptor iw cfg m d)as[[]|r| |r|r];cbn[bind_execution]in Run;try discriminate.
 destruct(resolve_memref_access iw d args)as[offset|r| |r|r]eqn:Resolve;cbn[bind_execution]in Run;try discriminate.
 exists d,offset;auto.
Qed.

Theorem leaf_instruction_frame : forall iw cfg context fuel run instruction env memory local final S W,
 nested_leaf_instructionb instruction=true->leaf_access_within iw S W env instruction->
 eval_instruction_in_context iw cfg context fuel run instruction env memory=Returned(local,final)->
 agree_on(footprint_complement W)memory final.
Proof.
 intros iw cfg context fuel run instruction env memory local final S W Leaf Access Run.
 destruct instruction;cbn in Leaf;try discriminate;unfold eval_instruction_in_context in Run;
 destruct(check_execution_context iw context)as[[]|r| |r|r];cbn[bind_execution]in Run;try discriminate.
 - destruct(lookup_scalars env operands);cbn[bind_execution]in Run;try discriminate.
   destruct(eval_scalar _ _ _);cbn[bind_execution]in Run;try discriminate.
   destruct(bind_fresh _ _ _);cbn[bind_execution]in Run;try discriminate.
   inversion Run;subst;apply agree_on_refl.
 - destruct(lookup_runtime_view env view);cbn[bind_execution]in Run;try discriminate.
   destruct(lookup_scalars env indices);cbn[bind_execution]in Run;try discriminate.
   destruct(eval_runtime_memref_load _ _ _ _ _ _);cbn[bind_execution]in Run;try discriminate.
   destruct(bind_fresh _ _ _);cbn[bind_execution]in Run;try discriminate.
   inversion Run;subst;apply agree_on_refl.
 - destruct(lookup_runtime_view env view)as[binding|r| |r|r]eqn:View;cbn[bind_execution]in Run;try discriminate.
   destruct(lookup_binding env value)as[v|r| |r|r];cbn[bind_execution]in Run;try discriminate.
   destruct(lookup_scalars env indices)as[args|r| |r|r]eqn:Args;cbn[bind_execution]in Run;try discriminate.
   destruct(eval_runtime_memref_store _ _ _ _ _ _ _)as[m'|r| |r|r]eqn:Store;cbn[bind_execution]in Run;try discriminate.
   inversion Run;subst.
   destruct(runtime_store_layout _ _ _ _ _ _ _ _ Store)as[d[offset[Layout Resolve]]].
   exact(memref_store_frame _ _ _ _ _ _ _ _ d offset W Layout Resolve
    (Access binding d args offset(lookup_runtime_view_some _ _ _ View)Layout Args Resolve)Store).
 - destruct(lookup_bindings env operands);cbn[bind_execution]in Run;try discriminate.
   destruct(eval_floating_in _ _ _ _);cbn[bind_execution]in Run;try discriminate.
   destruct(bind_fresh _ _ _);cbn[bind_execution]in Run;try discriminate.
   inversion Run;subst;apply agree_on_refl.
Qed.

Theorem leaf_instruction_local : forall iw cfg context fuel run instruction env memory other local final S W,
 nested_leaf_instructionb instruction=true->(forall id address,W id address=true->S id address=true)->
 leaf_access_within iw S W env instruction->agree_on S memory other->
 eval_instruction_in_context iw cfg context fuel run instruction env memory=Returned(local,final)->
 exists after,eval_instruction_in_context iw cfg context fuel run instruction env other=Returned(local,after) /\agree_on S final after.
Proof.
 intros iw cfg context fuel run instruction env memory other local final S W Leaf Sub Access Agree Run.
 destruct instruction;cbn in Leaf;try discriminate;unfold eval_instruction_in_context in Run|-*;
 destruct(check_execution_context iw context)as[[]|r| |r|r];cbn[bind_execution]in Run|-*;try discriminate.
 - destruct(lookup_scalars env operands);cbn[bind_execution]in Run|-*;try discriminate.
   destruct(eval_scalar _ _ _);cbn[bind_execution]in Run|-*;try discriminate.
   destruct(bind_fresh _ _ _);cbn[bind_execution]in Run|-*;try discriminate.
   inversion Run;subst;exists other;auto.
 - destruct(lookup_runtime_view env view)as[binding|r| |r|r]eqn:View;cbn[bind_execution]in Run|-*;try discriminate.
   destruct(lookup_scalars env indices)as[args|r| |r|r]eqn:Args;cbn[bind_execution]in Run|-*;try discriminate.
   destruct(eval_runtime_memref_load _ _ _ memory _ _)as[v|r| |r|r]eqn:Load;cbn[bind_execution]in Run|-*;try discriminate.
   destruct(runtime_load_layout _ _ _ _ _ _ _ Load)as[d[offset[Layout Resolve]]].
   rewrite(memref_load_local _ _ _ memory other binding args d offset S v Layout Resolve
    (Access binding d args offset(lookup_runtime_view_some _ _ _ View)Layout Args Resolve)Agree Load);cbn[bind_execution].
   destruct(bind_fresh _ _ _);cbn[bind_execution]in Run|-*;try discriminate.
   inversion Run;subst;exists other;auto.
 - destruct(lookup_runtime_view env view)as[binding|r| |r|r]eqn:View;cbn[bind_execution]in Run|-*;try discriminate.
   destruct(lookup_binding env value)as[v|r| |r|r];cbn[bind_execution]in Run|-*;try discriminate.
   destruct(lookup_scalars env indices)as[args|r| |r|r]eqn:Args;cbn[bind_execution]in Run|-*;try discriminate.
   destruct(eval_runtime_memref_store _ _ _ memory _ _ _)as[m'|r| |r|r]eqn:Store;cbn[bind_execution]in Run|-*;try discriminate.
   inversion Run;subst.
   destruct(runtime_store_layout _ _ _ _ _ _ _ _ Store)as[d[offset[Layout Resolve]]].
   assert(Within:bytes_within S(view_allocation d)offset(view_element d)).
   { intros k K;apply Sub;exact(Access binding d args offset(lookup_runtime_view_some _ _ _ View)Layout Args Resolve k K). }
   destruct(memref_store_local _ _ _ memory other binding args v final d offset S Layout Resolve Within Agree Store)as[after[Other Same]].
   rewrite Other;cbn[bind_execution];exists after;auto.
 - destruct(lookup_bindings env operands);cbn[bind_execution]in Run|-*;try discriminate.
   destruct(eval_floating_in _ _ _ _);cbn[bind_execution]in Run|-*;try discriminate.
   destruct(bind_fresh _ _ _);cbn[bind_execution]in Run|-*;try discriminate.
   inversion Run;subst;exists other;auto.
Qed.
