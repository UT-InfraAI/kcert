(** * Allocation-level memory agreement for same-index fusion.
    A load reads, and a store writes, only the allocation of its view. A
    store at one index leaves the cells of every disjoint index unchanged, and
    a load of an index whose cells were last written by a store returns the
    stored binding. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeMemory FloatingValue.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref TypedMemory MemoryEquivalence OperationalMemory.
Import ListNotations.
Open Scope Z_scope.

Definition allocation_agree (m n:byte_memory) id : Prop :=
 match m id,n id with None,None=>True | Some a,Some b=>allocation_equiv a b | _,_=>False end.
Lemma allocation_agree_refl : forall m id,allocation_agree m m id.
Proof. intros m id;unfold allocation_agree;destruct(m id);[apply allocation_equiv_refl|exact I]. Qed.
Lemma allocation_agree_sym : forall m n id,allocation_agree m n id -> allocation_agree n m id.
Proof.
 intros m n id H;unfold allocation_agree in *;destruct(m id),(n id);try contradiction;
 [apply allocation_equiv_sym;exact H|exact I].
Qed.
Lemma allocation_agree_trans : forall m n p id,
 allocation_agree m n id -> allocation_agree n p id -> allocation_agree m p id.
Proof.
 intros m n p id H G;unfold allocation_agree in *;destruct(m id),(n id),(p id);try contradiction;
 [eapply allocation_equiv_trans;eassumption|exact I].
Qed.
Lemma allocation_agree_eq : forall m n id,m id=n id -> allocation_agree m n id.
Proof. intros m n id E;unfold allocation_agree;rewrite E;apply allocation_agree_refl. Qed.
Lemma allocation_agree_equiv : forall m n,byte_memory_equiv m n -> forall id,allocation_agree m n id.
Proof. intros m n H id;exact(H id). Qed.
Lemma equiv_allocation_agree : forall m n,(forall id,allocation_agree m n id) -> byte_memory_equiv m n.
Proof. intros m n H id;exact(H id). Qed.

(** The dead-intermediate relation: equal on every allocation but one. *)
Definition byte_memory_equiv_outside dead (m n:byte_memory) : Prop :=
 forall id,id<>dead -> allocation_agree m n id.
Lemma byte_memory_equiv_outside_weaken : forall dead m n,
 byte_memory_equiv m n -> byte_memory_equiv_outside dead m n.
Proof. intros dead m n H id _;exact(H id). Qed.
Lemma byte_memory_equiv_outside_trans : forall dead m n p,
 byte_memory_equiv_outside dead m n -> byte_memory_equiv_outside dead n p -> byte_memory_equiv_outside dead m p.
Proof. intros dead m n p H G id Different;eapply allocation_agree_trans;[apply H|apply G];exact Different. Qed.

Definition splice_allocation (m n:byte_memory) id : byte_memory :=
 fun other=>if Nat.eqb other id then n id else m other.
Lemma splice_allocation_equiv : forall m n id,allocation_agree m n id -> byte_memory_equiv m (splice_allocation m n id).
Proof.
 intros m n id H other;unfold splice_allocation;destruct(Nat.eqb other id)eqn:E.
 - apply Nat.eqb_eq in E;subst;exact H.
 - apply allocation_agree_refl.
Qed.
Lemma splice_allocation_same : forall m n id,splice_allocation m n id id=n id.
Proof. intros;unfold splice_allocation;rewrite Nat.eqb_refl;reflexivity. Qed.

Lemma memref_load_local : forall iw cfg ctx m n view args,
 m (view_allocation view)=n (view_allocation view) ->
 eval_memref_load iw cfg ctx m view args=eval_memref_load iw cfg ctx n view args.
Proof. intros;unfold eval_memref_load,admit_descriptor,eval_byte_load;rewrite H;reflexivity. Qed.

Theorem runtime_load_agree : forall iw cfg ctx m n binding view args,
 runtime_view_layout binding=Some view -> allocation_agree m n (view_allocation view) ->
 eval_runtime_memref_load iw cfg ctx m binding args=eval_runtime_memref_load iw cfg ctx n binding args.
Proof.
 intros iw cfg ctx m n binding view args Layout Agree.
 rewrite(eval_runtime_memref_load_equiv iw cfg ctx m(splice_allocation m n(view_allocation view))binding args
   (splice_allocation_equiv _ _ _ Agree)).
 rewrite !runtime_load_erasure_equation,Layout;destruct(runtime_view_check binding);[|reflexivity].
 rewrite(memref_load_local iw cfg ctx(splice_allocation m n(view_allocation view))n view args);
 [reflexivity|apply splice_allocation_same].
Qed.

Lemma memref_store_local : forall iw cfg ctx m n view args value final,
 m (view_allocation view)=n (view_allocation view) ->
 eval_memref_store iw cfg ctx m view args value=Returned final ->
 exists other,eval_memref_store iw cfg ctx n view args value=Returned other /\
   other (view_allocation view)=final (view_allocation view).
Proof.
 intros iw cfg ctx m n view args value final Same Store.
 unfold eval_memref_store,admit_descriptor,eval_byte_store in *;rewrite Same in Store.
 destruct(descriptor_shape_check iw view);cbn[bind_execution]in *;[|discriminate].
 destruct(n(view_allocation view))as[allocation|]eqn:Allocation;cbn[bind_execution]in *;[|discriminate].
 destruct(allocation_validb cfg allocation);cbn[bind_execution]in *;[|discriminate].
 destruct(descriptor_allocation_check iw allocation view);cbn[bind_execution]in *;[|discriminate].
 destruct(resolve_memref_access iw view args)as[offset|r| |r|r];cbn[bind_execution]in *;try discriminate.
 destruct value as[ty bits|ty];[|discriminate].
 destruct(scalar_type_eqb ty(storage_type(view_element view))&&value_wfb iw(Bits ty bits));[|discriminate].
 destruct(byte_access_check cfg ctx WriteAccess allocation offset(view_element view));[|discriminate].
 inversion Store;subst final.
 eexists;split;[reflexivity|rewrite !replace_allocation_same;reflexivity].
Qed.

Theorem runtime_store_other : forall iw cfg ctx m binding view args value final other,
 runtime_view_layout binding=Some view ->
 eval_runtime_memref_store iw cfg ctx m binding args value=Returned final ->
 other<>view_allocation view -> final other=m other.
Proof.
 intros iw cfg ctx m binding view args value final other Layout Store Different.
 rewrite runtime_store_erasure_equation,Layout in Store;destruct(runtime_view_check binding);[|discriminate].
 destruct(runtime_store_value binding value)as[scalar|r| |r|r];cbn[bind_execution]in Store;try discriminate.
 eapply eval_memref_store_frame_other;eassumption.
Qed.

Theorem runtime_store_agree : forall iw cfg ctx m n binding view args value final,
 runtime_view_layout binding=Some view -> allocation_agree m n (view_allocation view) ->
 eval_runtime_memref_store iw cfg ctx m binding args value=Returned final ->
 exists other,eval_runtime_memref_store iw cfg ctx n binding args value=Returned other /\
   allocation_agree final other (view_allocation view).
Proof.
 intros iw cfg ctx m n binding view args value final Layout Agree Store.
 pose(spliced:=splice_allocation m n(view_allocation view)).
 pose proof(eval_runtime_memref_store_equiv iw cfg ctx m spliced binding args value
   (splice_allocation_equiv _ _ _ Agree))as Equal.
 rewrite Store in Equal.
 destruct(eval_runtime_memref_store iw cfg ctx spliced binding args value)as[middle|r| |r|r]eqn:Middle;
 cbn in Equal;try contradiction.
 rewrite runtime_store_erasure_equation,Layout in Middle|-*;destruct(runtime_view_check binding);[|discriminate].
 destruct(runtime_store_value binding value)as[scalar|r| |r|r];cbn[bind_execution]in Middle|-*;try discriminate.
 destruct(memref_store_local iw cfg ctx spliced n view args scalar middle(splice_allocation_same _ _ _)Middle)
   as[other[Other Same]].
 exists other;split;[exact Other|].
 eapply allocation_agree_trans;[exact(Equal(view_allocation view))|].
 apply allocation_agree_eq;symmetry;exact Same.
Qed.

(** The cells of one index of a view. *)
Definition index_cells_agree iw view args (m n:byte_memory) : Prop :=
 forall offset,resolve_memref_access iw view args=Returned offset ->
 exists a b,m (view_allocation view)=Some a /\ n (view_allocation view)=Some b /\
 forall address,offset<=address<offset+Z.of_nat(storage_bytes(view_element view)) ->
   allocation_cells a address=allocation_cells b address.
Lemma index_cells_agree_trans : forall iw view args m n p,
 index_cells_agree iw view args m n -> index_cells_agree iw view args n p -> index_cells_agree iw view args m p.
Proof.
 intros iw view args m n p H G offset Offset.
 destruct(H _ Offset)as[a[b[Ea[Eb Cells]]]];destruct(G _ Offset)as[b'[c[Eb'[Ec Cells']]]].
 rewrite Eb in Eb';injection Eb' as <-.
 exists a,c;split;[exact Ea|];split;[exact Ec|];intros address Range;rewrite Cells,Cells' by exact Range;reflexivity.
Qed.
Lemma index_cells_agree_allocation : forall iw view args m n,
 m (view_allocation view)<>None -> allocation_agree m n (view_allocation view) -> index_cells_agree iw view args m n.
Proof.
 intros iw view args m n Present Agree offset _;unfold allocation_agree in Agree.
 destruct(m(view_allocation view))as[a|];[|contradiction];destruct(n(view_allocation view))as[b|];[|contradiction].
 destruct Agree as[_ Cells];exists a,b;auto.
Qed.

Lemma runtime_store_effect : forall iw cfg ctx m binding view args value final,
 runtime_view_layout binding=Some view ->
 eval_runtime_memref_store iw cfg ctx m binding args value=Returned final ->
 exists offset a ty bits,resolve_memref_access iw view args=Returned offset /\ m (view_allocation view)=Some a /\
   runtime_store_value binding value=Returned (Bits ty bits) /\ ty=storage_type(view_element view) /\
   value_well_formed iw (Bits ty bits) /\
   final=replace_allocation m (view_allocation view)
     (with_cells a (write_bytes (allocation_cells a) offset (encode_integer (config_byte_order cfg) (view_element view) bits))).
Proof.
 intros iw cfg ctx m binding view args value final Layout Store.
 rewrite runtime_store_erasure_equation,Layout in Store;destruct(runtime_view_check binding);[|discriminate].
 destruct(runtime_store_value binding value)as[scalar|r| |r|r]eqn:Scalar;cbn[bind_execution]in Store;try discriminate.
 unfold eval_memref_store in Store.
 destruct(admit_descriptor iw cfg m view)as[[]|r| |r|r];cbn[bind_execution]in Store;try discriminate.
 destruct(resolve_memref_access iw view args)as[offset|r| |r|r]eqn:Offset;cbn[bind_execution]in Store;try discriminate.
 unfold eval_byte_store in Store;destruct scalar as[ty bits|ty];[|discriminate].
 destruct(scalar_type_eqb ty(storage_type(view_element view))&&value_wfb iw(Bits ty bits))eqn:Checks;[|discriminate].
 apply Bool.andb_true_iff in Checks as[Typed Wf];apply scalar_type_eqb_spec in Typed;apply value_wfb_spec in Wf.
 destruct(m(view_allocation view))as[a|]eqn:Allocation;[|discriminate].
 destruct(allocation_validb cfg a);[|discriminate].
 destruct(byte_access_check cfg ctx WriteAccess a offset(view_element view));[|discriminate].
 injection Store as <-.
 exists offset,a,ty,bits;split;[reflexivity|];split;[reflexivity|];split;[reflexivity|];
 split;[exact Typed|];split;[exact Wf|reflexivity].
Qed.

Theorem runtime_store_disjoint_cells : forall iw cfg ctx m binding view args other_args value final offset other_offset,
 runtime_view_layout binding=Some view ->
 eval_runtime_memref_store iw cfg ctx m binding other_args value=Returned final ->
 resolve_memref_access iw view args=Returned offset ->
 resolve_memref_access iw view other_args=Returned other_offset ->
 other_offset+Z.of_nat(storage_bytes(view_element view))<=offset \/
   offset+Z.of_nat(storage_bytes(view_element view))<=other_offset ->
 index_cells_agree iw view args m final.
Proof.
 intros iw cfg ctx m binding view args other_args value final offset other_offset Layout Store Offset Other Disjoint.
 destruct(runtime_store_effect _ _ _ _ _ _ _ _ _ Layout Store)as[actual[a[ty[bits[Actual[Allocation[_[_[_ Final]]]]]]]]].
 rewrite Other in Actual;injection Actual as <-.
 intros found Found;rewrite Offset in Found;injection Found as <-.
 exists a,(with_cells a(write_bytes(allocation_cells a)other_offset
   (encode_integer(config_byte_order cfg)(view_element view)bits)));split;[exact Allocation|].
 split;[subst final;apply replace_allocation_same|].
 intros address Range;cbn[with_cells allocation_cells].
 rewrite write_bytes_frame;[reflexivity|].
 rewrite encode_integer_length;lia.
Qed.

Theorem runtime_store_load_roundtrip : forall iw cfg ctx m n binding view args value final loaded,
 runtime_view_layout binding=Some view ->
 eval_runtime_memref_store iw cfg ctx m binding args value=Returned final ->
 index_cells_agree iw view args final n ->
 eval_runtime_memref_load iw cfg ctx n binding args=Returned loaded -> loaded=value.
Proof.
 intros iw cfg ctx m n binding view args value final loaded Layout Store Cells Load.
 destruct(runtime_store_effect _ _ _ _ _ _ _ _ _ Layout Store)as[offset[a[ty[bits[Offset[Allocation[Value[Typed[Wf Final]]]]]]]]].
 destruct(Cells _ Offset)as[a'[b[Ea'[Eb Same]]]].
 subst final;rewrite replace_allocation_same in Ea';injection Ea' as <-.
 rewrite runtime_load_erasure_equation,Layout in Load;destruct(runtime_view_check binding);[|discriminate].
 unfold eval_memref_load in Load.
 destruct(admit_descriptor iw cfg n view)as[[]|r| |r|r];cbn[bind_execution]in Load;try discriminate.
 rewrite Offset in Load;cbn[bind_execution]in Load;unfold eval_byte_load in Load;rewrite Eb in Load.
 destruct(allocation_validb cfg b);[|discriminate].
 destruct(byte_access_check cfg ctx ReadAccess b offset(view_element view));[|discriminate].
 rewrite<-(read_bytes_extensional _ _ _ _ Same)in Load;cbn[with_cells allocation_cells]in Load.
 rewrite<-(encode_integer_length(config_byte_order cfg)(view_element view)bits)in Load.
 rewrite read_bytes_write_same in Load by apply encode_integer_valid.
 cbn[bind_execution]in Load;subst ty.
 rewrite(decode_encode_integer iw _ _ _ Wf)in Load;unfold make_bits in Load;rewrite normalize_bits_small in Load by exact Wf.
 destruct binding as[scalar|layout|floating|format layout];cbn[runtime_store_value runtime_load_value]in Value,Load;try discriminate.
 - destruct value as[scalar|layout'|floating|format' layout'];try discriminate;injection Value as ->;
   injection Load as <-;reflexivity.
 - destruct value as[scalar|layout'|[actual raw|actual]|format' layout'];try discriminate.
   destruct(floating_format_eqb actual format&&floating_raw_validb actual raw)eqn:Checks;[|discriminate].
   injection Value as _ Raw;subst raw;apply Bool.andb_true_iff in Checks as[Format _].
   apply floating_format_eqb_spec in Format;subst actual;cbn in Load;inversion Load;reflexivity.
Qed.

(** Agreement of one allocation outside a set of hidden cells (the in-place relation). *)
Definition allocation_agree_except (m n:byte_memory) id (hidden:Z->Prop) : Prop :=
 match m id,n id with
 | None,None=>True
 | Some a,Some b=>allocation_header a=allocation_header b /\
     forall address,~hidden address -> allocation_cells a address=allocation_cells b address
 | _,_=>False end.
Lemma allocation_agree_except_of_agree : forall m n id hidden,
 allocation_agree m n id -> allocation_agree_except m n id hidden.
Proof.
 intros m n id hidden H;unfold allocation_agree,allocation_agree_except in *;destruct(m id),(n id);try contradiction;
 [destruct H as[Header Cells];split;[exact Header|intros;apply Cells]|exact I].
Qed.
Lemma allocation_agree_of_except : forall m n id (hidden:Z->Prop),
 (forall address,~hidden address) -> allocation_agree_except m n id hidden -> allocation_agree m n id.
Proof.
 intros m n id hidden Empty H;unfold allocation_agree,allocation_agree_except in *;destruct(m id),(n id);try contradiction;
 [destruct H as[Header Cells];split;[exact Header|intros;apply Cells,Empty]|exact I].
Qed.
Lemma allocation_agree_except_weaken : forall m n id (hidden wider:Z->Prop),
 (forall address,hidden address -> wider address) -> allocation_agree_except m n id hidden -> allocation_agree_except m n id wider.
Proof.
 intros m n id hidden wider Wider H;unfold allocation_agree_except in *;destruct(m id),(n id);try contradiction;
 [destruct H as[Header Cells];split;[exact Header|intros address Out;apply Cells;intro;apply Out,Wider;assumption]|exact I].
Qed.
Lemma allocation_agree_except_sym : forall m n id hidden,
 allocation_agree_except m n id hidden -> allocation_agree_except n m id hidden.
Proof.
 intros m n id hidden H;unfold allocation_agree_except in *;destruct(m id),(n id);try contradiction;
 [destruct H as[Header Cells];split;[symmetry;exact Header|intros;symmetry;apply Cells;assumption]|exact I].
Qed.
Lemma allocation_agree_except_trans : forall m n p id (first second:Z->Prop),
 allocation_agree_except m n id first -> allocation_agree_except n p id second ->
 allocation_agree_except m p id (fun address=>first address \/ second address).
Proof.
 intros m n p id first second H G;unfold allocation_agree_except in *;destruct(m id),(n id),(p id);try contradiction;
 [|exact I].
 destruct H as[H1 C1],G as[H2 C2];split;[congruence|intros address Out;rewrite C1,C2;[reflexivity|intro;apply Out;auto..]].
Qed.

Theorem runtime_store_one_except : forall iw cfg ctx m n binding view args value final offset,
 runtime_view_layout binding=Some view ->
 eval_runtime_memref_store iw cfg ctx m binding args value=Returned final ->
 resolve_memref_access iw view args=Returned offset ->
 forall hidden,allocation_agree_except m n (view_allocation view) hidden ->
 allocation_agree_except final n (view_allocation view)
   (fun address=>hidden address \/ (offset<=address<offset+Z.of_nat(storage_bytes(view_element view)))).
Proof.
 intros iw cfg ctx m n binding view args value final offset Layout Store Offset hidden Agree.
 destruct(runtime_store_effect _ _ _ _ _ _ _ _ _ Layout Store)as[actual[a[ty[bits[Actual[Allocation[_[_[_ Final]]]]]]]]].
 rewrite Offset in Actual;injection Actual as <-.
 unfold allocation_agree_except in *;subst final;rewrite replace_allocation_same,Allocation in *.
 destruct(n(view_allocation view));[|contradiction].
 destruct Agree as[Header Cells];split;[exact Header|].
 intros address Out;cbn[with_cells allocation_cells];rewrite write_bytes_frame.
 - apply Cells;intro;apply Out;left;assumption.
 - rewrite encode_integer_length;destruct(Z_lt_le_dec address offset);[left;assumption|right].
   destruct(Z_lt_le_dec address(offset+Z.of_nat(storage_bytes(view_element view))));[exfalso;apply Out;right;lia|lia].
Qed.

Theorem runtime_store_same_except : forall iw cfg ctx m n binding view args value first second offset,
 runtime_view_layout binding=Some view ->
 eval_runtime_memref_store iw cfg ctx m binding args value=Returned first ->
 eval_runtime_memref_store iw cfg ctx n binding args value=Returned second ->
 resolve_memref_access iw view args=Returned offset ->
 forall hidden,allocation_agree_except m n (view_allocation view) hidden ->
 allocation_agree_except first second (view_allocation view)
   (fun address=>hidden address /\ ~(offset<=address<offset+Z.of_nat(storage_bytes(view_element view)))).
Proof.
 intros iw cfg ctx m n binding view args value first second offset Layout StoreM StoreN Offset hidden Agree.
 destruct(runtime_store_effect _ _ _ _ _ _ _ _ _ Layout StoreM)as[o1[a[t1[b1[O1[A1[V1[_[_ F1]]]]]]]]].
 destruct(runtime_store_effect _ _ _ _ _ _ _ _ _ Layout StoreN)as[o2[b[t2[b2[O2[A2[V2[_[_ F2]]]]]]]]].
 rewrite Offset in O1,O2;injection O1 as <-;injection O2 as <-.
 rewrite V1 in V2;injection V2 as <- <-.
 unfold allocation_agree_except in *;subst first second;rewrite !replace_allocation_same;rewrite A1,A2 in Agree.
 destruct Agree as[Header Cells];split;[exact Header|].
 intros address Out;cbn[with_cells allocation_cells];unfold write_bytes.
 destruct((offset<=?address)&&(address<?offset+Z.of_nat(length(encode_integer(config_byte_order cfg)(view_element view)b1))))
   eqn:Inside;[reflexivity|].
 apply Cells;intros Hidden;apply Out;split;[exact Hidden|].
 intros Range;rewrite encode_integer_length in Inside;apply Bool.andb_false_iff in Inside as[L|L];
 [apply Z.leb_gt in L|apply Z.ltb_ge in L];lia.
Qed.

(** One index of one view: equal headers and equal cells at that index (a body reading its own output at its
    index: the fourth relation). *)
Definition index_view_agree iw view args (m n:byte_memory) : Prop :=
 exists a b,m (view_allocation view)=Some a /\ n (view_allocation view)=Some b /\
 allocation_header a=allocation_header b /\
 forall offset,resolve_memref_access iw view args=Returned offset ->
   forall address,offset<=address<offset+Z.of_nat(storage_bytes(view_element view)) ->
     allocation_cells a address=allocation_cells b address.

Lemma memref_load_index_local : forall iw cfg ctx m n view args,
 index_view_agree iw view args m n -> eval_memref_load iw cfg ctx m view args=eval_memref_load iw cfg ctx n view args.
Proof.
 intros iw cfg ctx m n view args[a[b[Ea[Eb[Header Cells]]]]].
 unfold eval_memref_load,admit_descriptor,eval_byte_load;rewrite Ea,Eb.
 destruct(allocation_header_checks cfg ctx ReadAccess 0 Store8 a b Header)as[Valid _].
 rewrite(descriptor_allocation_header_check iw a b view Header),Valid.
 destruct(descriptor_shape_check iw view);cbn[bind_execution];[|reflexivity].
 destruct(allocation_validb cfg b);[|reflexivity].
 destruct(descriptor_allocation_check iw b view);cbn[bind_execution];[|reflexivity].
 destruct(resolve_memref_access iw view args)as[offset|r| |r|r]eqn:Offset;cbn[bind_execution];try reflexivity.
 destruct(allocation_header_checks cfg ctx ReadAccess offset(view_element view)a b Header)as[_ Access].
 rewrite Access;destruct(byte_access_check cfg ctx ReadAccess b offset(view_element view));[|reflexivity].
 rewrite(read_bytes_extensional _ _ _ _(Cells offset eq_refl));reflexivity.
Qed.
Theorem runtime_load_index_agree : forall iw cfg ctx m n binding view args,
 runtime_view_layout binding=Some view -> index_view_agree iw view args m n ->
 eval_runtime_memref_load iw cfg ctx m binding args=eval_runtime_memref_load iw cfg ctx n binding args.
Proof.
 intros iw cfg ctx m n binding view args Layout Agree;rewrite !runtime_load_erasure_equation,Layout.
 destruct(runtime_view_check binding);[|reflexivity];rewrite(memref_load_index_local _ _ _ _ _ _ _ Agree);reflexivity.
Qed.
Lemma index_view_agree_sym : forall iw view args m n,index_view_agree iw view args m n -> index_view_agree iw view args n m.
Proof.
 intros iw view args m n[a[b[Ea[Eb[H C]]]]];exists b,a;split;[exact Eb|];split;[exact Ea|];split;[symmetry;exact H|].
 intros;symmetry;eapply C;eassumption.
Qed.
Lemma index_view_agree_trans : forall iw view args m n p,
 index_view_agree iw view args m n -> index_view_agree iw view args n p -> index_view_agree iw view args m p.
Proof.
 intros iw view args m n p[a[b[Ea[Eb[H C]]]]][b'[c[Eb'[Ec[H' C']]]]];rewrite Eb in Eb';injection Eb' as <-.
 exists a,c;split;[exact Ea|];split;[exact Ec|];split;[congruence|].
 intros offset O address R;rewrite(C offset O address R);exact(C' offset O address R).
Qed.
Lemma index_view_agree_of_agree : forall iw view args m n,
 m (view_allocation view)<>None -> allocation_agree m n (view_allocation view) -> index_view_agree iw view args m n.
Proof.
 intros iw view args m n Present Agree;unfold allocation_agree in Agree.
 destruct(m(view_allocation view))as[a|]eqn:Ea;[|contradiction];destruct(n(view_allocation view))as[b|]eqn:Eb;[|contradiction].
 destruct Agree as[H C];exists a,b;split;[exact Ea|];split;[exact Eb|];split;[exact H|intros;apply C].
Qed.
(** A store at a disjoint index keeps one index's view agreement. *)
Theorem runtime_store_disjoint_view : forall iw cfg ctx m binding view args other_args value final offset other_offset,
 runtime_view_layout binding=Some view ->
 eval_runtime_memref_store iw cfg ctx m binding other_args value=Returned final ->
 resolve_memref_access iw view args=Returned offset ->
 resolve_memref_access iw view other_args=Returned other_offset ->
 other_offset+Z.of_nat(storage_bytes(view_element view))<=offset \/
   offset+Z.of_nat(storage_bytes(view_element view))<=other_offset ->
 index_view_agree iw view args m final.
Proof.
 intros iw cfg ctx m binding view args other_args value final offset other_offset Layout Store Offset Other Disjoint.
 destruct(runtime_store_effect _ _ _ _ _ _ _ _ _ Layout Store)as[actual[a[ty[bits[Actual[Allocation[_[_[_ Final]]]]]]]]].
 rewrite Other in Actual;injection Actual as <-.
 exists a,(with_cells a(write_bytes(allocation_cells a)other_offset
   (encode_integer(config_byte_order cfg)(view_element view)bits)));split;[exact Allocation|].
 split;[subst final;apply replace_allocation_same|];split;[reflexivity|].
 intros found Found address Range;rewrite Offset in Found;injection Found as <-;cbn[with_cells allocation_cells].
 rewrite write_bytes_frame;[reflexivity|];rewrite encode_integer_length;lia.
Qed.
