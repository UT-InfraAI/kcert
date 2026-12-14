(** * Producer inlining (form F3): the decidable check over decoded kernels.
    The producer [A] is a flat result-free loop from the index constant 0 by
    the index constant 1 to a parameter bound to a pipeline index constant,
    whose straight-line primitive body ends in its only store, at the
    induction index, of a rank-one view [T] whose static extent is at most
    that bound. The consumer [B] is any nest of [scf.for] loops over scalar,
    floating, load and store instructions; it reads [T] through its parameter
    [TB] only by single-index loads. The fused kernel [F] takes [A]'s
    parameters followed by [B]'s and runs [A]'s renamed prefix, then [B]'s
    region renamed, with each load of [TB] replaced by [A]'s renamed body
    ([InlineRegion.v]). Every view [B] loads (other than [TB]) or stores is
    separated from [T], and every view [B] stores from every view [A] loads.

    [inline_kernel_fusion]: every caller byte of [F]'s serial outcome equals
    the pipeline [A; B]'s, except those of [T]'s allocation. No premise, no
    numerical foundation: the statement is about serial source semantics. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics FloatingOps ExecutionOutcome RuntimeBinding RuntimeTypes
  Structured RuntimeStructured StructuredIR StaticStructured RuntimeMemory.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref MemoryEquivalence KernelArguments LaunchContext FiniteMemory.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses.base Require Import ContractArguments.
From Kcert.Analyses.rewrite Require Import BodyCorrespondence.
From Kcert.Analyses.vector Require Import VectorScalarRenaming.
From Kcert.Analyses.execution Require Import IterationFootprints ScopedStructuredRenaming StructuredEquality RegionComparison.
From Kcert.Analyses.prefix Require Import PrefixExecution.
From Kcert.Analyses.memory Require Import RankOneAccess.
From Kcert.Analyses.samefusion Require Import SameIndexMemory SameIndexTransport SameIndexLoop SameIndexIteration SameIndexForm
  InlineRegion.
Import ListNotations.
Open Scope nat_scope.

Fixpoint region_take (count:nat) (region:structured_region) : option (list structured_instruction*structured_region) :=
 match count with
 | O=>Some ([],region)
 | S rest=>match region with
   | RegionDo instruction following=>match region_take rest following with
     | Some (taken,tail)=>Some (instruction::taken,tail) | None=>None end
   | RegionEnd _ _=>None end end.
Lemma region_take_sound : forall count region taken tail,region_take count region=Some (taken,tail) ->
 region=fold_right RegionDo tail taken.
Proof.
 induction count as[|count IH];intros region taken tail Take;cbn in Take.
 - injection Take as <- <-;reflexivity.
 - destruct region as[k ids|instruction following];[discriminate|].
   destruct(region_take count following)as[[t r]|]eqn:Rest;[|discriminate].
   injection Take as <- <-;cbn;f_equal;apply IH;exact Rest.
Qed.

Definition instruction_equalb (first second:structured_instruction) :=
 if structured_instruction_eq_dec first second then true else false.
Lemma instruction_equalb_sound : forall a b,instruction_equalb a b=true -> a=b.
Proof. intros a b H;unfold instruction_equalb in H;destruct(structured_instruction_eq_dec a b);[exact e|discriminate]. Qed.

(** ** The renamings *)
Section Check.
Variables (bodyA:list structured_instruction) (iA vA:nat) (topA:list nat) (sigma0 rho:nat->nat) (TB:nat).

Definition inline_block_sigma (e:nat) (block:list structured_instruction) :=
 rename_of (combine (inline_supportA bodyA iA topA) (rho e::map sigma0 topA++fusion_result_ids block)).
Definition inline_blockb (x e:nat) (block:list structured_instruction) :=
 let sigma:=inline_block_sigma e block in
 renamed_primitivesb (inline_supportA bodyA iA topA) sigma bodyA block &&
 scoped_injectiveb (inline_supportA bodyA iA topA) sigma &&
 Nat.eqb (sigma iA) (rho e) && Nat.eqb (sigma vA) (rho x) &&
 forallb (fun a=>Nat.eqb (sigma a) (sigma0 a)) topA.
Lemma inline_blockb_sound : forall x e block,
 inline_blockb x e block=true -> inline_block bodyA iA vA topA sigma0 rho x e block.
Proof.
 intros x e block Check;unfold inline_blockb in Check;repeat rewrite Bool.andb_true_iff in Check.
 destruct Check as[[[[Renamed Injective]I]V]Top].
 exists(inline_block_sigma e block);split;[apply renamed_primitivesb_sound;exact Renamed|].
 split;[apply scoped_injectiveb_sound;exact Injective|].
 apply Nat.eqb_eq in I,V;split;[exact I|split;[exact V|]].
 intros a Member;rewrite forallb_forall in Top;apply Nat.eqb_eq,Top,Member.
Qed.

Fixpoint inline_regionb (body renamed:structured_region) {struct body} : bool :=
 match body with
 | RegionEnd kind ids=>structured_region_equalb renamed (RegionEnd kind (map rho ids))
 | RegionDo instruction following=>
   match instruction with
   | LoadInstruction x view indices=>
     if Nat.eqb view TB then
       match indices with
       | [e]=>match region_take (length bodyA) renamed with
         | Some (block,rest)=>inline_blockb x e block && inline_regionb following rest
         | None=>false end
       | _=>false end
     else match renamed with
       | RegionDo i rest=>instruction_equalb i (LoadInstruction (rho x) (rho view) (map rho indices)) &&
           inline_regionb following rest
       | _=>false end
   | ScalarInstruction result operation operands=>match renamed with
       | RegionDo i rest=>instruction_equalb i (ScalarInstruction (rho result) operation (map rho operands)) &&
           inline_regionb following rest
       | _=>false end
   | FloatingInstruction result operation operands=>match renamed with
       | RegionDo i rest=>instruction_equalb i (FloatingInstruction (rho result) operation (map rho operands)) &&
           inline_regionb following rest
       | _=>false end
   | StoreInstruction view value indices=>match renamed with
       | RegionDo i rest=>instruction_equalb i (StoreInstruction (rho view) (rho value) (map rho indices)) &&
           inline_regionb following rest
       | _=>false end
   | ForInstruction lower upper step induction arguments initial results types nested=>match renamed with
       | RegionDo (ForInstruction lower' upper' step' induction' arguments' initial' results' types' nested') rest=>
         instruction_equalb (ForInstruction lower' upper' step' induction' arguments' initial' results' types' nested')
           (ForInstruction (rho lower) (rho upper) (rho step) (rho induction) (map rho arguments) (map rho initial)
             (map rho results) types nested') &&
         inline_regionb nested nested' && inline_regionb following rest
       | _=>false end
   | IfInstruction condition results types yes no=>match renamed with
       | RegionDo (IfInstruction condition' results' types' yes' no') rest=>
         instruction_equalb (IfInstruction condition' results' types' yes' no')
           (IfInstruction (rho condition) (map rho results) types yes' no') &&
         inline_regionb yes yes' && inline_regionb no no' && inline_regionb following rest
       | _=>false end
   | _=>false end end.

Fixpoint inline_regionb_sound (body:structured_region) {struct body} : forall renamed,
 inline_regionb body renamed=true -> inline_region bodyA iA vA topA sigma0 rho TB body renamed.
Proof.
 destruct body as[kind ids|instruction following];intros renamed Check;cbn[inline_regionb]in Check;cbn[inline_region].
 - apply structured_region_equalb_spec in Check;exact Check.
 - destruct instruction as[result operation operands|x view indices|view value indices|
     result view dimension|result source ty|result source offsets sizes steps ty|
     result operation operands|operation operands|condition results types yes no|
     lower upper step induction arguments initial results types nested|result operation operands|name];
   try discriminate.
   + destruct renamed as[|i rest];[discriminate|];apply Bool.andb_true_iff in Check as[I R].
     exists rest;split;[apply instruction_equalb_sound in I;subst i;reflexivity|exact(inline_regionb_sound following rest R)].
   + destruct(Nat.eqb view TB).
     * destruct indices as[|e[|e' es]];try discriminate.
       destruct(region_take(length bodyA)renamed)as[[block rest]|]eqn:Take;[|discriminate].
       apply Bool.andb_true_iff in Check as[B R].
       exists block,rest;split;[exact(region_take_sound _ _ _ _ Take)|split;
         [exact(inline_blockb_sound _ _ _ B)|exact(inline_regionb_sound following rest R)]].
     * destruct renamed as[|i rest];[discriminate|];apply Bool.andb_true_iff in Check as[I R].
       exists rest;split;[apply instruction_equalb_sound in I;subst i;reflexivity|exact(inline_regionb_sound following rest R)].
   + destruct renamed as[|i rest];[discriminate|];apply Bool.andb_true_iff in Check as[I R].
     exists rest;split;[apply instruction_equalb_sound in I;subst i;reflexivity|exact(inline_regionb_sound following rest R)].
   + destruct renamed as[|i rest];[discriminate|].
     destruct i;try discriminate.
     repeat rewrite Bool.andb_true_iff in Check;destruct Check as[[[I Y]N]R].
     apply instruction_equalb_sound in I;injection I as -> -> ->.
     exists yes0,no0,rest;split;[reflexivity|].
     split;[exact(inline_regionb_sound yes yes0 Y)|split;[exact(inline_regionb_sound no no0 N)|exact(inline_regionb_sound following rest R)]].
   + destruct renamed as[|i rest];[discriminate|].
     destruct i;try discriminate.
     repeat rewrite Bool.andb_true_iff in Check;destruct Check as[[I N]R].
     apply instruction_equalb_sound in I;injection I as -> -> -> -> -> -> -> ->.
     exists body,rest;split;[reflexivity|split;[exact(inline_regionb_sound nested body N)|exact(inline_regionb_sound following rest R)]].
   + destruct renamed as[|i rest];[discriminate|];apply Bool.andb_true_iff in Check as[I R].
     exists rest;split;[apply instruction_equalb_sound in I;subst i;reflexivity|exact(inline_regionb_sound following rest R)].
Qed.

(** The renaming of the consumer's identities, inferred from the two regions. *)
Fixpoint inline_pairs (body renamed:structured_region) {struct body} : list (nat*nat) :=
 match body with
 | RegionEnd _ _=>[]
 | RegionDo instruction following=>
   match instruction with
   | LoadInstruction x view _=>
     if Nat.eqb view TB then
       match region_take (length bodyA) renamed with
       | Some (block,rest)=>(x,match find_position vA (fusion_result_ids bodyA) with
           | Some p=>nth p (fusion_result_ids block) x | None=>x end)::inline_pairs following rest
       | None=>[] end
     else match renamed with RegionDo (LoadInstruction x' _ _) rest=>(x,x')::inline_pairs following rest | _=>[] end
   | ScalarInstruction r _ _=>match renamed with
       RegionDo (ScalarInstruction r' _ _) rest=>(r,r')::inline_pairs following rest | _=>[] end
   | FloatingInstruction r _ _=>match renamed with
       RegionDo (FloatingInstruction r' _ _) rest=>(r,r')::inline_pairs following rest | _=>[] end
   | StoreInstruction _ _ _=>match renamed with RegionDo _ rest=>inline_pairs following rest | _=>[] end
   | ForInstruction _ _ _ induction arguments _ results _ nested=>match renamed with
       | RegionDo (ForInstruction _ _ _ induction' arguments' _ results' _ nested') rest=>
         (induction,induction')::combine arguments arguments'++combine results results'++
         inline_pairs nested nested'++inline_pairs following rest
       | _=>[] end
   | IfInstruction _ results _ yes no=>match renamed with
       | RegionDo (IfInstruction _ results' _ yes' no') rest=>
         combine results results'++inline_pairs yes yes'++inline_pairs no no'++inline_pairs following rest
       | _=>[] end
   | _=>[] end end.
End Check.

(** ** The plan *)
Definition index_constant (z:Z) : scalar_operation :=
 {|scalar_instruction:=Constant z;scalar_operands:=[];scalar_result:=Index;scalar_properties:=[]|}.
Definition index_constantb prefix id (z:Z) :=
 match find_constant id prefix with Some operation=>scalar_operation_eqb operation (index_constant z) | None=>false end.

Record inline_plan := {
 ilp_A:store_loop; ilp_PF:list structured_instruction; ilp_RF:structured_region;
 ilp_positionT:nat; ilp_positionTB:nat; ilp_positionN:nat; ilp_upper:Z; ilp_extent:Z;
 ilp_sigma0:list (nat*nat); ilp_rho:list (nat*nat);
}.

Definition inline_extract (paramsA:list (nat*runtime_type)) bodyA (paramsB:list (nat*runtime_type)) bodyB
    (paramsF:list (nat*runtime_type)) bodyF (linked:nat->nat->bool) (constant:nat->option Z) : option inline_plan :=
 match describe_store_loop bodyA with
 | Some A=>
   let idsA:=map fst paramsA in let idsB:=map fst paramsB in let idsF:=map fst paramsF in
   match find_iteration_view paramsA (sl_view A),find_position (sl_upper A) idsA with
   | Some (pT,_,extent),Some pN=>
     match find (fun q=>linked pT q) (seq 0 (length idsB)),constant pN with
     | Some qT,Some upper=>
       match region_take (length (sl_prefix A)) bodyF with
       | Some (PF,RF)=>
         let sigma0:=combine idsA (firstn (length idsA) idsF)++combine (list_ids (sl_prefix A)) (list_ids PF) in
         let TB:=nth qT idsB O in
         let rho:=combine idsB (skipn (length idsA) idsF)++inline_pairs (sl_body A) (sl_value A) TB bodyB RF in
         Some {|ilp_A:=A;ilp_PF:=PF;ilp_RF:=RF;ilp_positionT:=pT;ilp_positionTB:=qT;ilp_positionN:=pN;
           ilp_upper:=upper;ilp_extent:=extent;ilp_sigma0:=sigma0;ilp_rho:=rho|}
       | None=>None end
     | _,_=>None end
   | _,_=>None end
 | None=>None end.

Lemma inline_extract_sound : forall paramsA bodyA paramsB bodyB paramsF bodyF linked constant plan,
 inline_extract paramsA bodyA paramsB bodyB paramsF bodyF linked constant=Some plan ->
 describe_store_loop bodyA=Some (ilp_A plan) /\
 (exists width,find_iteration_view paramsA (sl_view (ilp_A plan))=Some (ilp_positionT plan,width,ilp_extent plan)) /\
 find_position (sl_upper (ilp_A plan)) (map fst paramsA)=Some (ilp_positionN plan) /\
 constant (ilp_positionN plan)=Some (ilp_upper plan) /\
 bodyF=fold_right RegionDo (ilp_RF plan) (ilp_PF plan) /\
 length (ilp_PF plan)=length (sl_prefix (ilp_A plan)).
Proof.
 intros paramsA bodyA paramsB bodyB paramsF bodyF linked constant plan Extract;unfold inline_extract in Extract.
 destruct(describe_store_loop bodyA)as[A|];[|discriminate].
 destruct(find_iteration_view paramsA(sl_view A))as[[[pT width]extent]|]eqn:View;[|discriminate].
 destruct(find_position(sl_upper A)(map fst paramsA))as[pN|]eqn:Upper;[|discriminate].
 destruct(find(fun q=>linked pT q)(seq 0(length(map fst paramsB))))as[qT|];[|discriminate].
 destruct(constant pN)as[upper|]eqn:Constant;[|discriminate].
 destruct(region_take(length(sl_prefix A))bodyF)as[[PF RF]|]eqn:Take;[|discriminate].
 injection Extract as <-;cbn.
 split;[reflexivity|];split;[exists width;exact View|];split;[exact Upper|];split;[exact Constant|].
 split;[exact(region_take_sound _ _ _ _ Take)|].
 clear -Take;revert bodyF PF RF Take;induction(sl_prefix A)as[|i rest IH];intros bodyF PF RF Take;cbn in Take.
 - injection Take as <- _;reflexivity.
 - destruct bodyF as[k ids|j following];[discriminate|].
   destruct(region_take(length rest)following)as[[t r]|]eqn:Rest;[|discriminate].
   injection Take as <- _;cbn;f_equal;eapply IH;exact Rest.
Qed.

Definition inline_checkb (paramsA paramsB paramsF:list (nat*runtime_type)) bodyB separations
    (linked:nat->nat->bool) (constant:nat->option Z) (plan:inline_plan) : bool :=
 let A:=ilp_A plan in
 let idsA:=map fst paramsA in let idsB:=map fst paramsB in let idsF:=map fst paramsF in
 let sigma0:=rename_of (ilp_sigma0 plan) in let rho:=rename_of (ilp_rho plan) in
 let topA:=idsA++fusion_result_ids (sl_prefix A) in
 let TB:=nth (ilp_positionTB plan) idsB O in
 let nA:=length idsA in
 let pT:=ilp_positionT plan in
 (forallb fusion_primitiveb (sl_prefix A)) &&
 (nat_list_eqb (fusion_load_views (sl_prefix A)) []) &&
 (forallb fusion_primitiveb (sl_body A)) &&
 (memb (sl_value A) (fusion_result_ids (sl_body A))) &&
 (Nat.eqb (length idsF) (nA+length idsB)) &&
 (nat_list_eqb (map sigma0 idsA) (firstn nA idsF)) &&
 (nat_list_eqb (map rho idsB) (skipn nA idsF)) &&
 (renamed_primitivesb topA sigma0 (sl_prefix A) (ilp_PF plan)) &&
 (scoped_injectiveb topA sigma0) &&
 (inline_regionb (sl_body A) (sl_induction A) (sl_value A) topA sigma0 rho TB bodyB (ilp_RF plan)) &&
 (index_constantb (sl_prefix A) (sl_lower A) 0) &&
 (index_constantb (sl_prefix A) (sl_step A) 1) &&
 (linked pT (ilp_positionTB plan)) &&
 (option_nat_eqb (nth_error idsA pT) (Some (sl_view A))) &&
 (option_nat_eqb (nth_error idsB (ilp_positionTB plan)) (Some TB)) &&
 (match constant (ilp_positionN plan) with Some z=>Z.eqb z (ilp_upper plan) | None=>false end) &&
 (Z.leb 0 (ilp_extent plan)) && (Z.leb (ilp_extent plan) (ilp_upper plan)) && (Z.ltb (ilp_upper plan) (2^31)) &&
 (forallb (fun view=>match find_position view idsA with Some p=>separatedb separations p pT | None=>false end)
   (fusion_load_views (sl_body A))) &&
 (forallb (fun view=>Nat.eqb view TB || match find_position view idsB with
     Some q=>separatedb separations (nA+q) pT | None=>false end) (region_load_views bodyB)) &&
 (forallb (fun view=>match find_position view idsB with
     Some q=>separatedb separations (nA+q) pT && forallb (fun lv=>match find_position lv idsA with
       Some p=>separatedb separations p (nA+q) | None=>false end) (fusion_load_views (sl_body A))
     | None=>false end) (region_store_views bodyB)).

Definition inline_check paramsA bodyA paramsB bodyB paramsF bodyF separations linked constant : option inline_plan :=
 match inline_extract paramsA bodyA paramsB bodyB paramsF bodyF linked constant with
 | Some plan=>if inline_checkb paramsA paramsB paramsF bodyB separations linked constant plan then Some plan else None
 | None=>None end.

(** ** Helper facts *)
Lemma index_constant_value : forall iw z value,
 eval_scalar iw (index_constant z) []=Returned value -> value=make_bits iw Index z.
Proof.
 intros iw z value E;unfold eval_scalar in E.
 destruct(validate_scalar_operation iw(index_constant z));[|discriminate].
 cbn in E;injection E as <-;reflexivity.
Qed.
Lemma index_constantb_sound : forall prefix id z,index_constantb prefix id z=true ->
 In (ScalarInstruction id (index_constant z) []) prefix.
Proof.
 intros prefix id z H;unfold index_constantb in H.
 destruct(find_constant id prefix)as[operation|]eqn:F;[|discriminate].
 apply scalar_operation_eqb_spec in H;subst operation;apply find_constant_sound;exact F.
Qed.
Lemma half_large : forall iw,(2^31<=scalar_half iw Index)%Z.
Proof. destruct iw;vm_compute;discriminate. Qed.
Lemma make_bits_small : forall iw z,(0<=z<2^31)%Z -> make_bits iw Index z=Bits Index z.
Proof.
 intros iw z R;unfold make_bits,normalize_bits;f_equal;apply Z.mod_small.
 pose proof(half_large iw);pose proof(index_modulus_twice iw);lia.
Qed.
Lemma loop_value_small : forall iw z,(0<=z<2^31)%Z -> loop_value iw (Bits Index z)=z.
Proof.
 intros iw z R;cbn[loop_value];apply signed_nonnegative_index.
 pose proof(half_large iw);lia.
Qed.

Lemma argument_environment_position : forall parameters values arguments id value,
 attach_arguments parameters values=Returned arguments -> argument_environment arguments id=Some value ->
 exists q,nth_error (map fst parameters) q=Some id /\ nth_error values q=Some value.
Proof.
 induction parameters as[|[pid ty]rest IH];intros[|v later]arguments id value Attach Env;cbn in Attach;try discriminate.
 - injection Attach as <-;discriminate.
 - destruct(attach_arguments rest later)as[tail|r| |r|r]eqn:Tail;cbn[bind_execution]in Attach;try discriminate.
   injection Attach as <-;unfold argument_environment in Env;cbn in Env.
   destruct(Nat.eqb id pid)eqn:Same.
   + apply Nat.eqb_eq in Same;subst;injection Env as <-;exists O;split;reflexivity.
   + destruct(IH _ _ _ _ Tail Env)as[q[Q V]];exists(S q);split;assumption.
Qed.

Lemma resolve_rank_one_offset : forall iw view z offset,
 view_offset view=0%Z -> view_strides view=[1%Z] ->
 resolve_memref_access iw view [Bits Index z]=Returned offset ->
 offset=(Z.of_nat (storage_bytes (view_element view))*z)%Z.
Proof.
 intros iw view z offset Off Str R;unfold resolve_memref_access in R;cbn[decode_indices]in R.
 destruct(value_wfb iw(Bits Index z));[|discriminate].
 destruct(indices_check(view_extents view)[z]);[|discriminate].
 destruct(nonnegative_indexb iw(view_offset view+dot_indices[z](view_strides view)));[|discriminate].
 injection R as <-;unfold memref_byte_offset;rewrite Off,Str;cbn[dot_indices];f_equal;lia.
Qed.

(** ** The producer's table *)
Section Producer.
Variables (iw:index_width) (cfg:byte_memory_config) (context:thread_execution_context).
Hypothesis Context : check_execution_context iw context=Returned tt.
Variables (prefix body:list structured_instruction) (lower upper step iA TA vA:nat).
Variables (EA0:runtime_environment) (M0 finalA:byte_memory) (fuelA:nat) (valuesA:list runtime_binding).
Variables (bT:runtime_binding) (dT:memref_descriptor) (extent upperZ:Z).
Hypothesis PrimPrefix : forallb fusion_primitiveb prefix=true.
Hypothesis PrimBody : forallb fusion_primitiveb body=true.
Hypothesis Lower : In (ScalarInstruction lower (index_constant 0) []) prefix.
Hypothesis Step : In (ScalarInstruction step (index_constant 1) []) prefix.
Hypothesis UpperBound : EA0 upper=Some (ScalarBinding (Bits Index upperZ)).
Hypothesis UpperRange : (0<=extent<=upperZ)%Z /\ (upperZ<2^31)%Z.
Hypothesis BoundTA : EA0 TA=Some bT.
Hypothesis LayoutT : runtime_view_layout bT=Some dT.
Hypothesis OffsetT : view_offset dT=0%Z.
Hypothesis StridesT : view_strides dT=[1%Z].
Hypothesis RunA : eval_region_in_context fuelA iw cfg context ReturnExit []
  (flat_region prefix lower upper step iA (store_region TA vA iA body)) EA0 M0=Returned (valuesA,finalA).

Lemma lookup_scalar_some : forall env id value,lookup_scalar env id=Returned value -> env id=Some (ScalarBinding value).
Proof. intros env id value E;unfold lookup_scalar in E;destruct(env id)as[[v| | | ]|];try discriminate;injection E as ->;reflexivity. Qed.

Theorem inline_producer : exists fuelP remP EA1,
 eval_instruction_prefix fuelP iw cfg context prefix EA0 M0=Returned (remP,(EA1,M0)) /\
 (forall id,id<>view_allocation dT -> allocation_agree finalA M0 id) /\
 forall z,(0<=z<extent)%Z -> exists EAz fuelz rem EAz' sAz value,
   bind_fresh EA1 iA (ScalarBinding (Bits Index z))=Returned EAz /\
   eval_instruction_prefix fuelz iw cfg context body EAz sAz=Returned (rem,(EAz',sAz)) /\
   (forall id,id<>view_allocation dT -> allocation_agree sAz M0 id) /\ EAz' vA=Some value /\
   (forall m loaded,allocation_agree m finalA (view_allocation dT) ->
     eval_runtime_memref_load iw cfg (execution_access_context context) m bT [Bits Index z]=Returned loaded -> loaded=value).
Proof.
 destruct UpperRange as[[Ext0 ExtUp]UpSmall].
 destruct(flat_loop_region_returned _ _ _ _ _ _ _ _ _ _ _ _ _ _ Context RunA)
   as[rest[EA1[middle[lo[hi[st[Prefix[Lo[Hi[St Loop]]]]]]]]]].
 pose proof(primitive_prefix_memory _ _ _ _ _ _ _ _ _ _ PrimPrefix Prefix)as Mid;subst middle.
 destruct(prefix_constant_value _ _ _ _ _ _ _ _ _ _ _ _ Prefix Lower)as[lv[LV LE]].
 destruct(prefix_constant_value _ _ _ _ _ _ _ _ _ _ _ _ Prefix Step)as[sv[SV SE]].
 apply index_constant_value in LV,SV.
 unfold lookup_scalar in Lo,St,Hi;rewrite LE in Lo;rewrite SE in St;injection Lo as <-;injection St as <-.
 rewrite(instruction_prefix_preserves_existing _ _ _ _ _ _ _ _ _ _ Prefix _ _ UpperBound)in Hi;injection Hi as <-.
 subst lv sv.
 destruct(eval_runtime_for_run _ _ _ _ _ _ _ _ _ Loop)as[_[_ Run]].
 rewrite(make_bits_small iw 0 ltac:(lia)),(make_bits_small iw 1 ltac:(lia))in Run.
 rewrite !loop_value_small in Run by lia.
 destruct(run_typed_for_loop_run _ _ _ _ _ _ _ _ _ Run)as[_[count[states[S0[Sn LR]]]]].
 set(g:=flat_loop_body iw(eval_region_in_context rest iw cfg context)EA1 iA(store_region TA vA iA body))in *.
 assert(FreshEnv:forall id value,EA0 id=Some value -> EA1 id=Some value)
   by exact(instruction_prefix_preserves_existing _ _ _ _ _ _ _ _ _ _ Prefix).
 assert(TA1:EA1 TA=Some bT) by(apply FreshEnv,BoundTA).
 (* one iteration *)
 assert(Iteration:forall k,(k<count)%nat -> (Z.of_nat k<upperZ)%Z /\ exists EAk fz rem EAk' stored,
   bind_fresh EA1 iA(ScalarBinding(Bits Index(Z.of_nat k)))=Returned EAk /\
   eval_instruction_prefix fz iw cfg context body EAk(states k)=Returned(rem,(EAk',states k)) /\
   EAk' vA=Some stored /\
   eval_runtime_memref_store iw cfg(execution_access_context context)(states k)bT[Bits Index(Z.of_nat k)]stored=
     Returned(states(S k))).
 { intros k K;destruct(loop_run_steps _ _ _ _ _ _ _ LR k K)as[Below G].
   replace(0+Z.of_nat k*1)%Z with(Z.of_nat k)in Below,G by lia.
   split;[exact Below|].
   unfold g in G;destruct(flat_loop_body_returned _ _ _ _ _ _ _ _ G)as[EAk[BindK RunK]].
   rewrite make_bits_small in BindK by lia.
   destruct(store_tail_returned _ _ _ _ _ _ _ _ _ _ _ _ Context RunK)
     as[rem[EAk'[mid[binding[stored[args[PrefK[ViewK[ValK[IdxK StoreK]]]]]]]]]].
   pose proof(primitive_prefix_memory _ _ _ _ _ _ _ _ _ _ PrimBody PrefK)as MidK;subst mid.
   destruct(bind_fresh_shape _ _ _ _ BindK)as[FreeK[HereK OtherK]].
   pose proof(instruction_prefix_preserves_existing _ _ _ _ _ _ _ _ _ _ PrefK)as PresK.
   assert(TAk:EAk' TA=Some bT).
   { apply PresK;rewrite OtherK;[exact TA1|intro E;subst;rewrite TA1 in FreeK;discriminate]. }
   rewrite(lookup_runtime_view_layout _ _ _ _ TAk LayoutT)in ViewK;injection ViewK as <-.
   cbn[lookup_scalars]in IdxK;rewrite(PresK _ _ HereK)in IdxK;cbn[bind_execution]in IdxK;injection IdxK as <-.
   exists EAk,rest,rem,EAk',stored;split;[exact BindK|split;[exact PrefK|split;[exact(lookup_binding_some _ _ _ ValK)|exact StoreK]]]. }
 (* the frame *)
 assert(Frame:forall k,(k<=count)%nat -> forall id,id<>view_allocation dT -> allocation_agree(states k)M0 id).
 { induction k as[|k IH];intros K id Different;[rewrite S0;apply allocation_agree_refl|].
   destruct(Iteration k ltac:(lia))as[_[EAk[fz[rem[EAk'[stored[_[_[_ StoreK]]]]]]]]].
   eapply allocation_agree_trans;[apply allocation_agree_eq;exact(runtime_store_other _ _ _ _ _ _ _ _ _ _ LayoutT StoreK Different)|].
   apply IH;[lia|exact Different]. }
 (* the offsets of two iterations *)
 assert(Offset:forall k,(k<count)%nat -> exists offset,
   resolve_memref_access iw dT[Bits Index(Z.of_nat k)]=Returned offset /\
   offset=(Z.of_nat(storage_bytes(view_element dT))*Z.of_nat k)%Z /\ states(S k)(view_allocation dT)<>None).
 { intros k K;destruct(Iteration k K)as[_[EAk[fz[rem[EAk'[stored[_[_[_ StoreK]]]]]]]]].
   destruct(runtime_store_effect _ _ _ _ _ _ _ _ _ LayoutT StoreK)as[offset[a[ty[bits[R[_[_[_[_ Final]]]]]]]]].
   exists offset;split;[exact R|split;[exact(resolve_rank_one_offset _ _ _ _ OffsetT StridesT R)|]].
   rewrite Final,replace_allocation_same;discriminate. }
 (* cells of an earlier iteration survive the later ones *)
 assert(Cells:forall k j,(k<count)%nat -> (S k<=j<=count)%nat ->
   index_cells_agree iw dT[Bits Index(Z.of_nat k)](states(S k))(states j)).
 { intros k j K;induction j as[|j IH];intros J;[lia|].
   destruct(Nat.eq_dec j k)as[->|Later].
   - destruct(Offset k K)as[offset[R[_ Present]]].
     apply index_cells_agree_allocation;[exact Present|apply allocation_agree_refl].
   - eapply index_cells_agree_trans;[apply IH;lia|].
     destruct(Iteration j ltac:(lia))as[_[EAj[fz[rem[EAj'[stored[_[_[_ StoreJ]]]]]]]]].
     destruct(Offset k K)as[ok[Rk[Ok _]]];destruct(Offset j ltac:(lia))as[oj[Rj[Oj _]]].
     eapply runtime_store_disjoint_cells;[exact LayoutT|exact StoreJ|exact Rk|exact Rj|].
     pose proof(storage_bytes_positive(view_element dT))as Bytes.
     right;subst ok oj;nia. }
 exists fuelA,(S rest),EA1;split;[exact Prefix|split].
 { intros id Different;rewrite<-Sn;apply Frame;[lia|exact Different]. }
 intros z Range.
 pose proof(loop_run_stop _ _ _ _ _ _ _ LR)as Stop.
 assert(K:(Z.to_nat z<count)%nat) by lia.
 assert(Zk:Z.of_nat(Z.to_nat z)=z) by lia.
 destruct(Iteration _ K)as[_[EAk[fz[rem[EAk'[stored[BindK[PrefK[ValK StoreK]]]]]]]]].
 rewrite Zk in BindK,StoreK.
 exists EAk,fz,rem,EAk',(states(Z.to_nat z)),stored;split;[exact BindK|split;[exact PrefK|split;[|split;[exact ValK|]]]].
 - intros id D;apply Frame;[lia|exact D].
 - intros m loaded Agree Load.
   pose proof(Cells _ count K ltac:(lia))as Later;rewrite Zk,Sn in Later.
   destruct(Offset _ K)as[offset[R _]];rewrite Zk in R.
   destruct(Later _ R)as[a[b[_[Fb _]]]].
   eapply runtime_store_load_roundtrip;[exact LayoutT|exact StoreK| |exact Load].
   eapply index_cells_agree_trans;[exact Later|].
   apply index_cells_agree_allocation;[rewrite Fb;discriminate|exact(allocation_agree_sym _ _ _ Agree)].
Qed.
End Producer.

(** ** The kernel theorem *)
Theorem inline_kernel_fusion : forall iw cfg context paramsA bodyA paramsB bodyB paramsF bodyF schemaA separations
 linked constant plan argsA argsB argumentsA argumentsB argumentsF entries fuelA fuelB fuelF M0 MB0
 valuesA valuesB valuesF finalA finalB finalF,
 check_execution_context iw context=Returned tt ->
 inline_check paramsA bodyA paramsB bodyB paramsF bodyF separations linked constant=Some plan ->
 (forall p q,linked p q=true -> nth_error argsA p=nth_error argsB q) ->
 (forall p z,constant p=Some z -> nth_error argsA p=Some (ScalarBinding (Bits Index z))) ->
 NoDup (map fst paramsA) -> NoDup (map fst paramsB) -> NoDup (map fst paramsF) ->
 attach_arguments paramsA argsA=Returned argumentsA -> attach_arguments paramsB argsB=Returned argumentsB ->
 attach_arguments paramsF (argsA++argsB)=Returned argumentsF ->
 input_contract_valid iw cfg (map snd paramsA) schemaA argsA entries ->
 Forall (argument_separation (argsA++argsB)) separations ->
 byte_memory_equiv MB0 finalA ->
 eval_region_in_context fuelA iw cfg context ReturnExit [] bodyA (argument_environment argumentsA) M0=Returned (valuesA,finalA) ->
 eval_region_in_context fuelB iw cfg context ReturnExit [] bodyB (argument_environment argumentsB) MB0=Returned (valuesB,finalB) ->
 eval_region_in_context fuelF iw cfg context ReturnExit [] bodyF (argument_environment argumentsF) M0=Returned (valuesF,finalF) ->
 exists view,argument_view argsA (ilp_positionT plan)=Some view /\
   byte_memory_equiv_outside (view_allocation view) finalB finalF.
Proof.
 intros iw cfg context paramsA bodyA paramsB bodyB paramsF bodyF schemaA separations linked constant plan
   argsA argsB argumentsA argumentsB argumentsF entries fuelA fuelB fuelF M0 MB0 valuesA valuesB valuesF finalA finalB finalF
   Context Check Linked Constant IdsA IdsB IdsF AttachA AttachB AttachF ContractA Separated EquivB RunA RunB RunF.
 unfold inline_check in Check.
 destruct(inline_extract paramsA bodyA paramsB bodyB paramsF bodyF linked constant)as[found|]eqn:Extract;[|discriminate].
 destruct(inline_checkb paramsA paramsB paramsF bodyB separations linked constant found)eqn:Valid;[|discriminate].
 injection Check as Found;subst found.
 destruct(inline_extract_sound _ _ _ _ _ _ _ _ _ Extract)as[DescA[[width View][UpperPos[ConstN[ShapeF LengthPF]]]]].
 apply describe_store_loop_sound in DescA.
 unfold inline_checkb in Valid;cbv beta zeta in Valid;repeat rewrite Bool.andb_true_iff in Valid.
 destruct Valid as[[[[[[[[[[[[[[[[[[[[[PrimPrefix LoadFreePrefix]PrimBody]ValueIn]LengthF]SigmaParams]RhoParams]
   RenamedPrefix]Injective0]Region]LowerC]StepC]LinkT]PosT]PosTB]UpperC]Ext0]ExtUp]UpSmall]SepLoadsA]SepLoadsB]SepStoresB].
 apply nat_list_eqb_spec in LoadFreePrefix,SigmaParams,RhoParams.
 apply Nat.eqb_eq in LengthF.
 apply renamed_primitivesb_sound in RenamedPrefix.
 apply scoped_injectiveb_sound in Injective0.
 apply memb_sound in ValueIn.
 apply option_nat_eqb_sound in PosT,PosTB.
 apply index_constantb_sound in LowerC,StepC.
 apply Z.leb_le in Ext0,ExtUp;apply Z.ltb_lt in UpSmall.
 rewrite ConstN,Z.eqb_refl in UpperC;clear UpperC.
 set(A:=ilp_A plan)in *.
 set(sigma0:=rename_of(ilp_sigma0 plan))in *;set(rho:=rename_of(ilp_rho plan))in *.
 set(EA0:=argument_environment argumentsA);set(EB0:=argument_environment argumentsB);set(EF0:=argument_environment argumentsF).
 set(pT:=ilp_positionT plan)in *;set(qT:=ilp_positionTB plan)in *.
 set(TB:=nth qT(map fst paramsB)O)in *.
 set(topA:=map fst paramsA++fusion_result_ids(sl_prefix A))in *.
 pose proof(attach_length _ _ _ AttachA)as LengthA;pose proof(attach_length _ _ _ AttachB)as LengthB.
 (* the intermediate *)
 destruct(attach_lookup _ _ _ _ _ IdsA AttachA PosT)as[bT[ValueT EnvT]].
 destruct(attach_lookup _ _ _ _ _ IdsB AttachB PosTB)as[bT'[ValueTB EnvTB]].
 rewrite<-(Linked _ _ LinkT),ValueT in ValueTB;injection ValueTB as <-.
 destruct(find_iteration_view_sound _ _ _ _ _ View)as[ty[ParamTy Shape]].
 assert(Signature:nth_error(map snd paramsA)pT=Some ty) by(rewrite nth_error_map,ParamTy;reflexivity).
 assert(Layout:exists dT,runtime_view_layout bT=Some dT /\ argument_view argsA pT=Some dT /\
   view_offset dT=0%Z /\ view_extents dT=[ilp_extent plan] /\ view_strides dT=[1%Z]).
 { destruct(iteration_view_shape_sound _ _ _ Shape)as[->|[format ->]].
   - destruct(input_contract_rank_one_view _ _ _ _ _ _ _ _ _ _ ContractA Signature ValueT)
       as[view[allocation[->[Arg[_[_[_[_[_[_[Off[Ext Str]]]]]]]]]]]].
     exists view;auto.
   - destruct(input_contract_rank_one_floating_view _ _ _ _ _ _ _ _ _ _ _ ContractA Signature ValueT)
       as[view[allocation[->[Arg[_[_[_[_[_[_[Off[Ext[Str _]]]]]]]]]]]]].
     exists view;auto. }
 destruct Layout as[dT[LayoutT[ArgT[OffsetT[ExtentT StridesT]]]]].
 (* the upper bound *)
 apply find_position_sound in UpperPos.
 destruct(attach_lookup _ _ _ _ _ IdsA AttachA UpperPos)as[bN[ValueN EnvN]].
 rewrite(Constant _ _ ConstN)in ValueN;injection ValueN as <-.
 (* the producer *)
 rewrite DescA in RunA.
 destruct(inline_producer iw cfg context Context(sl_prefix A)(sl_body A)(sl_lower A)(sl_upper A)(sl_step A)
   (sl_induction A)(sl_view A)(sl_value A)EA0 M0 finalA fuelA valuesA bT dT(ilp_extent plan)(ilp_upper plan)
   PrimPrefix PrimBody LowerC StepC EnvN ltac:(lia)EnvT LayoutT OffsetT StridesT RunA)
   as[fuelP[remP[EA1[PrefixA[FrameA TableA]]]]].
 (* the fused kernel's prefix *)
 rewrite ShapeF in RunF.
 destruct(region_prefix_returned _ _ _ _ _ _ _ _ _ _ _ _ RunF)as[remF[EF1[mF1[PrefixF RunRF]]]].
 pose proof(renamed_primitives_primitive _ _ _ _ RenamedPrefix)as PrimPF;rewrite PrimPrefix in PrimPF;symmetry in PrimPF.
 pose proof(primitive_prefix_memory _ _ _ _ _ _ _ _ _ _ PrimPF PrefixF)as MF1;subst mF1.
 assert(ParamsA:forall id,In id(map fst paramsA) -> EA0 id<>None /\ EA0 id=EF0(sigma0 id)).
 { intros id Member;apply In_nth_error in Member as[p Position].
   destruct(attach_lookup _ _ _ _ _ IdsA AttachA Position)as[value[Value Env]].
   assert(Bound:p<length(map fst paramsA)) by(apply nth_error_Some;congruence).
   assert(PositionF:nth_error(map fst paramsF)p=Some(sigma0 id)).
   { rewrite<-(firstn_skipn(length(map fst paramsA))(map fst paramsF)),nth_error_app1 by(rewrite length_firstn;lia).
     rewrite<-SigmaParams,nth_error_map,Position;reflexivity. }
   destruct(attach_lookup _ _ _ _ _ IdsF AttachF PositionF)as[value'[ValueF' EnvF]].
   rewrite nth_error_app1 in ValueF' by lia;rewrite Value in ValueF';injection ValueF' as <-.
   unfold EA0,EF0;rewrite Env,EnvF;split;[discriminate|reflexivity]. }
 assert(StartPrefix:scoped_renamed_environment(fun id=>In id topA)sigma0 EA0 EF0).
 { intros id Member.
   destruct(in_dec Nat.eq_dec id(map fst paramsA))as[Param|NotParam];[exact(proj2(ParamsA id Param))|].
   assert(Result:In id(fusion_result_ids(sl_prefix A))).
   { apply in_app_or in Member as[M|M];[contradiction|exact M]. }
   rewrite(primitive_prefix_results_fresh _ _ _ _ _ _ _ _ _ _ _ PrimPrefix PrefixA Result).
   symmetry;eapply(primitive_prefix_results_fresh _ _ _ _ _ _ _ _ _ _ _ PrimPF PrefixF).
   rewrite(renamed_primitives_results _ _ _ _ RenamedPrefix);apply in_map;exact Result. }
 destruct(primitive_prefix_transport _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Context PrimPrefix RenamedPrefix Injective0
   StartPrefix ltac:(intros view Member;rewrite LoadFreePrefix in Member;contradiction)PrefixA PrefixF)
   as[_[_ RelPrefix]].
 pose proof(instruction_prefix_preserves_existing _ _ _ _ _ _ _ _ _ _ PrefixA)as PresA.
 pose proof(instruction_prefix_preserves_existing _ _ _ _ _ _ _ _ _ _ PrefixF)as PresF.
 (* the allocations the producer loads *)
 set(LA:=fun id=>exists view,In view(fusion_load_views(sl_body A)) /\ exists b d,EA0 view=Some b /\
   runtime_view_layout b=Some d /\ view_allocation d=id).
 assert(ValueT':nth_error(argsA++argsB)pT=Some bT).
 { rewrite nth_error_app1 by(eapply nth_error_bound;exact ValueT);exact ValueT. }
 assert(ArgViewT:argument_view(argsA++argsB)pT=Some dT) by(rewrite(argument_view_layout _ _ _ ValueT');exact LayoutT).
 assert(LoadA:forall view,In view(fusion_load_views(sl_body A)) -> exists p b d,
   nth_error(map fst paramsA)p=Some view /\ nth_error argsA p=Some b /\ EA0 view=Some b /\
   runtime_view_layout b=Some d /\ view_allocation d<>view_allocation dT).
 { intros view Member;rewrite forallb_forall in SepLoadsA;specialize(SepLoadsA view Member).
   destruct(find_position view(map fst paramsA))as[p|]eqn:Find;[|discriminate].
   apply find_position_sound in Find.
   destruct(attach_lookup _ _ _ _ _ IdsA AttachA Find)as[b[Value Env]].
   destruct(separatedb_sound _ _ _ _ Separated SepLoadsA)as[lv[tv[Lv[Tv Dt]]]].
   rewrite ArgViewT in Tv;injection Tv as <-.
   assert(ValueP:nth_error(argsA++argsB)p=Some b) by(rewrite nth_error_app1 by(eapply nth_error_bound;exact Value);exact Value).
   rewrite(argument_view_layout _ _ _ ValueP)in Lv.
   exists p,b,lv;auto. }
 assert(LANotT:forall id,LA id -> id<>view_allocation dT).
 { intros id[view[Member[b[d[Eb[Ld <-]]]]]].
   destruct(LoadA view Member)as[p[b'[d'[_[_[Eb'[Ld' Different]]]]]]].
   rewrite Eb in Eb';injection Eb' as <-;rewrite Ld in Ld';injection Ld' as <-;exact Different. }
 (* the consumer's region against the fused region *)
 assert(Sim:valuesB=valuesF /\ inline_memory dT M0 finalA LA finalB finalF).
 { eapply(inline_region_execution iw cfg context Context(sl_body A)(sl_induction A)(sl_value A)topA sigma0 rho TB
     EA1 EB0 bT dT(ilp_extent plan)M0 finalA LA PrimBody LayoutT ExtentT EnvTB).
   - intros a Member;apply in_app_or in Member as[Param|Result].
     + destruct(ParamsA a Param)as[Present _];destruct(EA0 a)eqn:E;[rewrite(PresA _ _ E);discriminate|contradiction].
     + exact(primitive_prefix_results_bound _ _ _ _ _ _ _ _ _ _ _ PrimPrefix PrefixA Result).
   - intros view Member;destruct(LoadA view Member)as[p[b[d[_[_[Eb[Ld _]]]]]]].
     exists b,d;split;[exact(PresA _ _ Eb)|split;[exact Ld|exists view;split;[exact Member|exists b,d;auto]]].
   - intros z Range;destruct(TableA z Range)as[EAz[fz[rem[EAz'[sAz[value[B[P[F[V L]]]]]]]]]].
     exists EAz,fz,rem,EAz',sAz,value;split;[exact B|split;[exact P|split;[|split;[exact V|exact L]]]].
     intros id LAid;exact(F id(LANotT id LAid)).
   - exact ValueIn.
   - exact(inline_regionb_sound _ _ _ _ _ _ _ _ _ Region).
   - split.
     + intros view Member NotTB;rewrite forallb_forall in SepLoadsB;specialize(SepLoadsB view Member).
       apply Nat.eqb_neq in NotTB;rewrite NotTB in SepLoadsB;cbn[orb]in SepLoadsB.
       destruct(find_position view(map fst paramsB))as[q|]eqn:Find;[|discriminate].
       apply find_position_sound in Find.
       destruct(attach_lookup _ _ _ _ _ IdsB AttachB Find)as[b[Value Env]].
       destruct(separatedb_sound _ _ _ _ Separated SepLoadsB)as[lv[tv[Lv[Tv Dt]]]].
       rewrite ArgViewT in Tv;injection Tv as <-.
       assert(ValueQ:nth_error(argsA++argsB)(length(map fst paramsA)+q)=Some b).
       { rewrite nth_error_app2 by lia;rewrite LengthA.
         replace(length(map fst paramsA)+q-length(map fst paramsA))with q by lia;exact Value. }
       rewrite(argument_view_layout _ _ _ ValueQ)in Lv.
       exists b,lv;auto.
     + intros view Member;rewrite forallb_forall in SepStoresB;specialize(SepStoresB view Member).
       destruct(find_position view(map fst paramsB))as[q|]eqn:Find;[|discriminate].
       apply Bool.andb_true_iff in SepStoresB as[SepT SepA].
       apply find_position_sound in Find.
       destruct(attach_lookup _ _ _ _ _ IdsB AttachB Find)as[b[Value Env]].
       destruct(separatedb_sound _ _ _ _ Separated SepT)as[sv[tv[Sv[Tv Dt]]]].
       rewrite ArgViewT in Tv;injection Tv as <-.
       assert(ValueQ:nth_error(argsA++argsB)(length(map fst paramsA)+q)=Some b).
       { rewrite nth_error_app2 by lia;rewrite LengthA.
         replace(length(map fst paramsA)+q-length(map fst paramsA))with q by lia;exact Value. }
       rewrite(argument_view_layout _ _ _ ValueQ)in Sv.
       exists b,sv;split;[exact Env|split;[exact Sv|split;[exact Dt|]]].
       intros[lview[LMember[lb[ld[Elb[Lld Same]]]]]].
       rewrite forallb_forall in SepA;specialize(SepA lview LMember).
       destruct(find_position lview(map fst paramsA))as[p|]eqn:FindL;[|discriminate].
       apply find_position_sound in FindL.
       destruct(attach_lookup _ _ _ _ _ IdsA AttachA FindL)as[lb'[ValueL EnvL]].
       unfold EA0 in Elb;rewrite Elb in EnvL;injection EnvL as <-.
       destruct(separatedb_sound _ _ _ _ Separated SepA)as[lv[sv'[Lv[Sv' Dl]]]].
       rewrite(argument_view_layout _ _ _ ValueQ),Sv in Sv';injection Sv' as <-.
       assert(ValueP:nth_error(argsA++argsB)p=Some lb) by(rewrite nth_error_app1 by(eapply nth_error_bound;exact ValueL);exact ValueL).
       rewrite(argument_view_layout _ _ _ ValueP),Lld in Lv;injection Lv as <-.
       exact(Dl Same).
   - split;[intros id value E;exact E|split].
     + intros id value E.
       destruct(argument_environment_position _ _ _ _ _ AttachB E)as[q[Pos Val]].
       assert(Bound:q<length(map fst paramsB)) by(apply nth_error_Some;congruence).
       assert(PositionF:nth_error(map fst paramsF)(length(map fst paramsA)+q)=Some(rho id)).
       { rewrite<-(firstn_skipn(length(map fst paramsA))(map fst paramsF)),nth_error_app2 by(rewrite length_firstn;lia).
         rewrite length_firstn,Nat.min_l by lia;replace(length(map fst paramsA)+q-length(map fst paramsA))with q by lia.
         rewrite<-RhoParams,nth_error_map,Pos;reflexivity. }
       destruct(attach_lookup _ _ _ _ _ IdsF AttachF PositionF)as[value'[ValueF' EnvF]].
       rewrite nth_error_app2 in ValueF' by lia;rewrite LengthA in ValueF'.
       replace(length(map fst paramsA)+q-length(map fst paramsA))with q in ValueF' by lia.
       rewrite Val in ValueF';injection ValueF' as <-.
       apply PresF;exact EnvF.
     + intros a value Member E;rewrite<-(RelPrefix a Member);exact E.
   - split;[|split].
     + intros id Different;eapply allocation_agree_trans;[apply allocation_agree_equiv;exact EquivB|exact(FrameA id Different)].
     + apply allocation_agree_equiv;exact EquivB.
     + intros id _;apply allocation_agree_refl.
   - exact RunB.
   - exact RunRF. }
 destruct Sim as[_[Outside _]].
 exists dT;split;[exact ArgT|exact Outside].
Qed.
