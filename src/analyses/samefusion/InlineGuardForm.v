(** * Guarded producer inlining (form F3g, #1638): the decidable check over decoded kernels.
    Form F3 ([InlineForm.v]) asks the producer's loop bound to be a pipeline
    index constant covering [T]. F3g drops that: the bound is any parameter
    [N] of [A], and every inlined site of the fused kernel [F] tests
    [e < N] (signed) first, running [A]'s renamed body when it holds and
    loading [T[e]] otherwise ([InlineGuardRegion.v]). The rest of the shape
    is F3's: [A] is a flat result-free loop from the index constant 0 by the
    index constant 1, its straight-line primitive body ends in its only store,
    at the induction index, of a rank-one view [T] (static extent at most
    2^31); [B] is any [scf.for] nest of scalar, floating, load and store
    instructions reading [T] only by single-index loads; [F] takes [A]'s
    parameters then [B]'s and runs [A]'s renamed prefix, then [B]'s region.

    [guard_kernel_fusion]: every caller byte of [F]'s serial outcome equals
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
  InlineRegion InlineForm InlineGuardRegion.
Import ListNotations.
Open Scope nat_scope.

(** ** The site shapes *)
Definition guard_site_split (renamed:structured_region) :=
 match renamed with
 | RegionDo (ScalarInstruction c operation operands) (RegionDo (IfInstruction c' results types yes no) rest)=>
   Some (c,operation,operands,c',results,types,yes,no,rest)
 | _=>None end.
Lemma guard_site_split_sound : forall renamed c operation operands c' results types yes no rest,
 guard_site_split renamed=Some (c,operation,operands,c',results,types,yes,no,rest) ->
 renamed=RegionDo (ScalarInstruction c operation operands) (RegionDo (IfInstruction c' results types yes no) rest).
Proof.
 intros renamed c operation operands c' results types yes no rest Split.
 destruct renamed as[k ids|i following];[discriminate|];destruct i;try discriminate.
 destruct following as[k ids|i following];[discriminate|];destruct i;try discriminate.
 cbn in Split;injection Split as -> -> -> -> -> -> -> -> ->;reflexivity.
Qed.

(** ** The check *)
Section Check.
Variables (bodyA:list structured_instruction) (iA vA nA:nat) (topA:list nat) (sigma0 rho:nat->nat) (TB:nat).

Definition guard_block_sigma (e:nat) (block:list structured_instruction) :=
 rename_of (combine (inline_supportA bodyA iA topA) (rho e::map sigma0 topA++fusion_result_ids block)).
Definition guard_blockb (y e:nat) (block:list structured_instruction) :=
 let sigma:=guard_block_sigma e block in
 renamed_primitivesb (inline_supportA bodyA iA topA) sigma bodyA block &&
 scoped_injectiveb (inline_supportA bodyA iA topA) sigma &&
 Nat.eqb (sigma iA) (rho e) && Nat.eqb (sigma vA) y &&
 forallb (fun a=>Nat.eqb (sigma a) (sigma0 a)) topA.
Lemma guard_blockb_sound : forall y e block,
 guard_blockb y e block=true -> guard_block bodyA iA vA topA sigma0 rho y e block.
Proof.
 intros y e block Check;unfold guard_blockb in Check;repeat rewrite Bool.andb_true_iff in Check.
 destruct Check as[[[[Renamed Injective]I]V]Top].
 exists(guard_block_sigma e block);split;[apply renamed_primitivesb_sound;exact Renamed|].
 split;[apply scoped_injectiveb_sound;exact Injective|].
 apply Nat.eqb_eq in I,V;split;[exact I|split;[exact V|]].
 intros a Member;rewrite forallb_forall in Top;apply Nat.eqb_eq,Top,Member.
Qed.

Definition guard_yesb (e:nat) (yes:structured_region) :=
 match region_take (length bodyA) yes with
 | Some (block,tail)=>match tail with
   | RegionEnd _ [y]=>structured_region_equalb tail (RegionEnd YieldExit [y]) && guard_blockb y e block
   | _=>false end
 | None=>false end.
Definition guard_nob (e:nat) (no:structured_region) :=
 match no with
 | RegionDo (LoadInstruction y0 _ _) _=>
   structured_region_equalb no (RegionDo (LoadInstruction y0 (rho TB) [rho e]) (RegionEnd YieldExit [y0]))
 | _=>false end.

Fixpoint guard_regionb (body renamed:structured_region) {struct body} : bool :=
 match body with
 | RegionEnd kind ids=>structured_region_equalb renamed (RegionEnd kind (map rho ids))
 | RegionDo instruction following=>
   match instruction with
   | LoadInstruction x view indices=>
     if Nat.eqb view TB then
       match indices with
       | [e]=>match guard_site_split renamed with
         | Some (c,operation,operands,c',results,types,yes,no,rest)=>
           scalar_operation_eqb operation guard_compare && nat_list_eqb operands [rho e;sigma0 nA] &&
           Nat.eqb c' c && nat_list_eqb results [rho x] && guard_yesb e yes && guard_nob e no &&
           guard_regionb following rest
         | None=>false end
       | _=>false end
     else match renamed with
       | RegionDo i rest=>instruction_equalb i (LoadInstruction (rho x) (rho view) (map rho indices)) &&
           guard_regionb following rest
       | _=>false end
   | ScalarInstruction result operation operands=>match renamed with
       | RegionDo i rest=>instruction_equalb i (ScalarInstruction (rho result) operation (map rho operands)) &&
           guard_regionb following rest
       | _=>false end
   | FloatingInstruction result operation operands=>match renamed with
       | RegionDo i rest=>instruction_equalb i (FloatingInstruction (rho result) operation (map rho operands)) &&
           guard_regionb following rest
       | _=>false end
   | StoreInstruction view value indices=>match renamed with
       | RegionDo i rest=>instruction_equalb i (StoreInstruction (rho view) (rho value) (map rho indices)) &&
           guard_regionb following rest
       | _=>false end
   | ForInstruction lower upper step induction arguments initial results types nested=>match renamed with
       | RegionDo (ForInstruction lower' upper' step' induction' arguments' initial' results' types' nested') rest=>
         instruction_equalb (ForInstruction lower' upper' step' induction' arguments' initial' results' types' nested')
           (ForInstruction (rho lower) (rho upper) (rho step) (rho induction) (map rho arguments) (map rho initial)
             (map rho results) types nested') &&
         guard_regionb nested nested' && guard_regionb following rest
       | _=>false end
   | IfInstruction condition results types yes no=>match renamed with
       | RegionDo (IfInstruction condition' results' types' yes' no') rest=>
         instruction_equalb (IfInstruction condition' results' types' yes' no')
           (IfInstruction (rho condition) (map rho results) types yes' no') &&
         guard_regionb yes yes' && guard_regionb no no' && guard_regionb following rest
       | _=>false end
   | _=>false end end.

Lemma guard_site_sound : forall x e renamed following (related:structured_region->Prop),
 (forall rest,guard_regionb following rest=true -> related rest) ->
 match guard_site_split renamed with
 | Some (c,operation,operands,c',results,types,yes,no,rest)=>
   scalar_operation_eqb operation guard_compare && nat_list_eqb operands [rho e;sigma0 nA] &&
   Nat.eqb c' c && nat_list_eqb results [rho x] && guard_yesb e yes && guard_nob e no &&
   guard_regionb following rest
 | None=>false end=true ->
 guard_site bodyA iA vA nA topA sigma0 rho TB x e renamed following related.
Proof.
 intros x e renamed following related Rec Check.
 destruct(guard_site_split renamed)as[[[[[[[[[c operation]operands]c']results]types]yes]no]rest]|]eqn:Split;[|discriminate].
 apply guard_site_split_sound in Split;subst renamed.
 repeat rewrite Bool.andb_true_iff in Check.
 destruct Check as[[[[[[Op Operands]C]Results]Yes]No]Rest].
 apply scalar_operation_eqb_spec in Op;apply nat_list_eqb_spec in Operands,Results;apply Nat.eqb_eq in C.
 subst operation operands c' results.
 unfold guard_yesb in Yes.
 destruct(region_take(length bodyA)yes)as[[block tail]|]eqn:Take;[|discriminate].
 destruct tail as[k[|y[|y' ys]]|i r];try discriminate.
 apply Bool.andb_true_iff in Yes as[Tail Block].
 apply structured_region_equalb_spec in Tail;injection Tail as ->.
 apply region_take_sound in Take;subst yes.
 unfold guard_nob in No.
 destruct no as[k ids|i r];[discriminate|];destruct i;try discriminate.
 apply structured_region_equalb_spec in No;rewrite No.
 exists c,types,y,result,block,rest;split;[reflexivity|].
 split;[exact(guard_blockb_sound _ _ _ Block)|exact(Rec _ Rest)].
Qed.

Fixpoint guard_regionb_sound (body:structured_region) {struct body} : forall renamed,
 guard_regionb body renamed=true -> guard_region bodyA iA vA nA topA sigma0 rho TB body renamed.
Proof.
 destruct body as[kind ids|instruction following];intros renamed Check;cbn[guard_regionb]in Check;cbn[guard_region].
 - apply structured_region_equalb_spec in Check;exact Check.
 - destruct instruction as[result operation operands|x view indices|view value indices|
     result view dimension|result source ty|result source offsets sizes steps ty|
     result operation operands|operation operands|condition results types yes no|
     lower upper step induction arguments initial results types nested|result operation operands|name];
   try discriminate.
   + destruct renamed as[|i rest];[discriminate|];apply Bool.andb_true_iff in Check as[I R].
     exists rest;split;[apply instruction_equalb_sound in I;subst i;reflexivity|exact(guard_regionb_sound following rest R)].
   + destruct(Nat.eqb view TB).
     * destruct indices as[|e[|e' es]];try discriminate.
       exact(guard_site_sound x e renamed following _ (guard_regionb_sound following) Check).
     * destruct renamed as[|i rest];[discriminate|];apply Bool.andb_true_iff in Check as[I R].
       exists rest;split;[apply instruction_equalb_sound in I;subst i;reflexivity|exact(guard_regionb_sound following rest R)].
   + destruct renamed as[|i rest];[discriminate|];apply Bool.andb_true_iff in Check as[I R].
     exists rest;split;[apply instruction_equalb_sound in I;subst i;reflexivity|exact(guard_regionb_sound following rest R)].
   + destruct renamed as[|i rest];[discriminate|].
     destruct i;try discriminate.
     repeat rewrite Bool.andb_true_iff in Check;destruct Check as[[[I Y]N]R].
     apply instruction_equalb_sound in I;injection I as -> -> ->.
     exists yes0,no0,rest;split;[reflexivity|].
     split;[exact(guard_regionb_sound yes yes0 Y)|split;[exact(guard_regionb_sound no no0 N)|exact(guard_regionb_sound following rest R)]].
   + destruct renamed as[|i rest];[discriminate|].
     destruct i;try discriminate.
     repeat rewrite Bool.andb_true_iff in Check;destruct Check as[[I N]R].
     apply instruction_equalb_sound in I;injection I as -> -> -> -> -> -> -> ->.
     exists body,rest;split;[reflexivity|split;[exact(guard_regionb_sound nested body N)|exact(guard_regionb_sound following rest R)]].
   + destruct renamed as[|i rest];[discriminate|];apply Bool.andb_true_iff in Check as[I R].
     exists rest;split;[apply instruction_equalb_sound in I;subst i;reflexivity|exact(guard_regionb_sound following rest R)].
Qed.

(** The renaming of the consumer's identities, inferred from the two regions. *)
Fixpoint guard_pairs (body renamed:structured_region) {struct body} : list (nat*nat) :=
 match body with
 | RegionEnd _ _=>[]
 | RegionDo instruction following=>
   match instruction with
   | LoadInstruction x view _=>
     if Nat.eqb view TB then
       match guard_site_split renamed with
       | Some (_,_,_,_,[x'],_,_,_,rest)=>(x,x')::guard_pairs following rest
       | _=>[] end
     else match renamed with RegionDo (LoadInstruction x' _ _) rest=>(x,x')::guard_pairs following rest | _=>[] end
   | ScalarInstruction r _ _=>match renamed with
       RegionDo (ScalarInstruction r' _ _) rest=>(r,r')::guard_pairs following rest | _=>[] end
   | FloatingInstruction r _ _=>match renamed with
       RegionDo (FloatingInstruction r' _ _) rest=>(r,r')::guard_pairs following rest | _=>[] end
   | StoreInstruction _ _ _=>match renamed with RegionDo _ rest=>guard_pairs following rest | _=>[] end
   | ForInstruction _ _ _ induction arguments _ results _ nested=>match renamed with
       | RegionDo (ForInstruction _ _ _ induction' arguments' _ results' _ nested') rest=>
         (induction,induction')::combine arguments arguments'++combine results results'++
         guard_pairs nested nested'++guard_pairs following rest
       | _=>[] end
   | IfInstruction _ results _ yes no=>match renamed with
       | RegionDo (IfInstruction _ results' _ yes' no') rest=>
         combine results results'++guard_pairs yes yes'++guard_pairs no no'++guard_pairs following rest
       | _=>[] end
   | _=>[] end end.
End Check.

(** ** The plan *)
Record guard_plan := {
 gp_A:store_loop; gp_PF:list structured_instruction; gp_RF:structured_region;
 gp_positionT:nat; gp_positionTB:nat; gp_positionN:nat; gp_extent:Z;
 gp_sigma0:list (nat*nat); gp_rho:list (nat*nat);
}.

Definition guard_extract (paramsA:list (nat*runtime_type)) bodyA (paramsB:list (nat*runtime_type)) bodyB
    (paramsF:list (nat*runtime_type)) bodyF (linked:nat->nat->bool) : option guard_plan :=
 match describe_store_loop bodyA with
 | Some A=>
   let idsA:=map fst paramsA in let idsB:=map fst paramsB in let idsF:=map fst paramsF in
   match find_iteration_view paramsA (sl_view A),find_position (sl_upper A) idsA with
   | Some (pT,_,extent),Some pN=>
     match find (fun q=>linked pT q) (seq 0 (length idsB)) with
     | Some qT=>
       match region_take (length (sl_prefix A)) bodyF with
       | Some (PF,RF)=>
         let sigma0:=combine idsA (firstn (length idsA) idsF)++combine (list_ids (sl_prefix A)) (list_ids PF) in
         let TB:=nth qT idsB O in
         let rho:=combine idsB (skipn (length idsA) idsF)++guard_pairs TB bodyB RF in
         Some {|gp_A:=A;gp_PF:=PF;gp_RF:=RF;gp_positionT:=pT;gp_positionTB:=qT;gp_positionN:=pN;
           gp_extent:=extent;gp_sigma0:=sigma0;gp_rho:=rho|}
       | None=>None end
     | None=>None end
   | _,_=>None end
 | None=>None end.

Lemma guard_extract_sound : forall paramsA bodyA paramsB bodyB paramsF bodyF linked plan,
 guard_extract paramsA bodyA paramsB bodyB paramsF bodyF linked=Some plan ->
 describe_store_loop bodyA=Some (gp_A plan) /\
 (exists width,find_iteration_view paramsA (sl_view (gp_A plan))=Some (gp_positionT plan,width,gp_extent plan)) /\
 find_position (sl_upper (gp_A plan)) (map fst paramsA)=Some (gp_positionN plan) /\
 bodyF=fold_right RegionDo (gp_RF plan) (gp_PF plan).
Proof.
 intros paramsA bodyA paramsB bodyB paramsF bodyF linked plan Extract;unfold guard_extract in Extract.
 destruct(describe_store_loop bodyA)as[A|];[|discriminate].
 destruct(find_iteration_view paramsA(sl_view A))as[[[pT width]extent]|]eqn:View;[|discriminate].
 destruct(find_position(sl_upper A)(map fst paramsA))as[pN|]eqn:Upper;[|discriminate].
 destruct(find(fun q=>linked pT q)(seq 0(length(map fst paramsB))))as[qT|];[|discriminate].
 destruct(region_take(length(sl_prefix A))bodyF)as[[PF RF]|]eqn:Take;[|discriminate].
 injection Extract as <-;cbn.
 split;[reflexivity|];split;[exists width;exact View|];split;[exact Upper|].
 exact(region_take_sound _ _ _ _ Take).
Qed.

Definition guard_checkb (paramsA paramsB paramsF:list (nat*runtime_type)) bodyB separations
    (linked:nat->nat->bool) (plan:guard_plan) : bool :=
 let A:=gp_A plan in
 let idsA:=map fst paramsA in let idsB:=map fst paramsB in let idsF:=map fst paramsF in
 let sigma0:=rename_of (gp_sigma0 plan) in let rho:=rename_of (gp_rho plan) in
 let topA:=idsA++fusion_result_ids (sl_prefix A) in
 let TB:=nth (gp_positionTB plan) idsB O in
 let nA:=length idsA in
 let pT:=gp_positionT plan in
 (forallb fusion_primitiveb (sl_prefix A)) &&
 (nat_list_eqb (fusion_load_views (sl_prefix A)) []) &&
 (forallb fusion_primitiveb (sl_body A)) &&
 (memb (sl_value A) (fusion_result_ids (sl_body A))) &&
 (Nat.eqb (length idsF) (nA+length idsB)) &&
 (nat_list_eqb (map sigma0 idsA) (firstn nA idsF)) &&
 (nat_list_eqb (map rho idsB) (skipn nA idsF)) &&
 (renamed_primitivesb topA sigma0 (sl_prefix A) (gp_PF plan)) &&
 (scoped_injectiveb topA sigma0) &&
 (guard_regionb (sl_body A) (sl_induction A) (sl_value A) (sl_upper A) topA sigma0 rho TB bodyB (gp_RF plan)) &&
 (index_constantb (sl_prefix A) (sl_lower A) 0) &&
 (index_constantb (sl_prefix A) (sl_step A) 1) &&
 (linked pT (gp_positionTB plan)) &&
 (option_nat_eqb (nth_error idsA pT) (Some (sl_view A))) &&
 (option_nat_eqb (nth_error idsB (gp_positionTB plan)) (Some TB)) &&
 (option_nat_eqb (nth_error idsA (gp_positionN plan)) (Some (sl_upper A))) &&
 (Z.leb 0 (gp_extent plan)) && (Z.leb (gp_extent plan) (2^31)) &&
 (forallb (fun view=>match find_position view idsA with Some p=>separatedb separations p pT | None=>false end)
   (fusion_load_views (sl_body A))) &&
 (forallb (fun view=>Nat.eqb view TB || match find_position view idsB with
     Some q=>separatedb separations (nA+q) pT | None=>false end) (region_load_views bodyB)) &&
 (forallb (fun view=>match find_position view idsB with
     Some q=>separatedb separations (nA+q) pT && forallb (fun lv=>match find_position lv idsA with
       Some p=>separatedb separations p (nA+q) | None=>false end) (fusion_load_views (sl_body A))
     | None=>false end) (region_store_views bodyB)).

Definition guard_check paramsA bodyA paramsB bodyB paramsF bodyF separations linked : option guard_plan :=
 match guard_extract paramsA bodyA paramsB bodyB paramsF bodyF linked with
 | Some plan=>if guard_checkb paramsA paramsB paramsF bodyB separations linked plan then Some plan else None
 | None=>None end.

(** ** Helper facts *)
Lemma make_bits_half : forall iw z,(0<=z<scalar_half iw Index)%Z -> make_bits iw Index z=Bits Index z.
Proof.
 intros iw z R;unfold make_bits,normalize_bits;f_equal;apply Z.mod_small.
 pose proof(index_modulus_twice iw);lia.
Qed.

(** A store at a disjoint index keeps one index's view agreement, also when that index does not resolve. *)
Lemma runtime_store_away_view : forall iw cfg ctx m binding view args other_args value final other_offset,
 runtime_view_layout binding=Some view ->
 eval_runtime_memref_store iw cfg ctx m binding other_args value=Returned final ->
 resolve_memref_access iw view other_args=Returned other_offset ->
 (forall offset,resolve_memref_access iw view args=Returned offset ->
   other_offset+Z.of_nat(storage_bytes(view_element view))<=offset \/
   offset+Z.of_nat(storage_bytes(view_element view))<=other_offset)%Z ->
 index_view_agree iw view args m final.
Proof.
 intros iw cfg ctx m binding view args other_args value final other_offset Layout Store Other Disjoint.
 destruct(resolve_memref_access iw view args)as[offset|r| |r|r]eqn:Offset.
 1:exact(runtime_store_disjoint_view _ _ _ _ _ _ _ _ _ _ _ _ Layout Store Offset Other(Disjoint _ eq_refl)).
 all:destruct(runtime_store_effect _ _ _ _ _ _ _ _ _ Layout Store)as[actual[a[ty[bits[Actual[Allocation[_[_[_ Final]]]]]]]]];
   rewrite Other in Actual;injection Actual as <-;
   exists a,(with_cells a(write_bytes(allocation_cells a)other_offset
     (encode_integer(config_byte_order cfg)(view_element view)bits)));split;[exact Allocation|];
   split;[subst final;apply replace_allocation_same|];split;[reflexivity|];
   intros found Found;rewrite Offset in Found;discriminate.
Qed.

(** ** The producer's table, with a runtime bound *)
Section Producer.
Variables (iw:index_width) (cfg:byte_memory_config) (context:thread_execution_context).
Hypothesis Context : check_execution_context iw context=Returned tt.
Variables (prefix body:list structured_instruction) (lower upper step iA TA vA:nat).
Variables (EA0:runtime_environment) (M0 finalA:byte_memory) (fuelA:nat) (valuesA:list runtime_binding).
Variables (bT:runtime_binding) (dT:memref_descriptor).
Hypothesis PrimPrefix : forallb fusion_primitiveb prefix=true.
Hypothesis PrimBody : forallb fusion_primitiveb body=true.
Hypothesis Lower : In (ScalarInstruction lower (index_constant 0) []) prefix.
Hypothesis Step : In (ScalarInstruction step (index_constant 1) []) prefix.
Hypothesis BoundTA : EA0 TA=Some bT.
Hypothesis LayoutT : runtime_view_layout bT=Some dT.
Hypothesis OffsetT : view_offset dT=0%Z.
Hypothesis StridesT : view_strides dT=[1%Z].
Hypothesis RunA : eval_region_in_context fuelA iw cfg context ReturnExit []
  (flat_region prefix lower upper step iA (store_region TA vA iA body)) EA0 M0=Returned (valuesA,finalA).

Theorem guard_producer : exists fuelP remP EA1 hi,
 eval_instruction_prefix fuelP iw cfg context prefix EA0 M0=Returned (remP,(EA1,M0)) /\
 lookup_scalar EA1 upper=Returned hi /\
 (forall id,id<>view_allocation dT -> allocation_agree finalA M0 id) /\
 (forall z,(0<=z)%Z -> (z<loop_value iw hi)%Z -> exists EAz fuelz rem EAz' sAz value,
   bind_fresh EA1 iA (ScalarBinding (Bits Index z))=Returned EAz /\
   eval_instruction_prefix fuelz iw cfg context body EAz sAz=Returned (rem,(EAz',sAz)) /\
   (forall id,id<>view_allocation dT -> allocation_agree sAz M0 id) /\ EAz' vA=Some value /\
   (forall m loaded,allocation_agree m finalA (view_allocation dT) ->
     eval_runtime_memref_load iw cfg (execution_access_context context) m bT [Bits Index z]=Returned loaded -> loaded=value)) /\
 (forall z,(0<=z)%Z -> (loop_value iw hi<=z)%Z ->
   eval_runtime_memref_load iw cfg (execution_access_context context) M0 bT [Bits Index z]=
   eval_runtime_memref_load iw cfg (execution_access_context context) finalA bT [Bits Index z]).
Proof.
 destruct(flat_loop_region_returned _ _ _ _ _ _ _ _ _ _ _ _ _ _ Context RunA)
   as[rest[EA1[middle[lo[hi[st[Prefix[Lo[Hi[St Loop]]]]]]]]]].
 pose proof(primitive_prefix_memory _ _ _ _ _ _ _ _ _ _ PrimPrefix Prefix)as Mid;subst middle.
 destruct(prefix_constant_value _ _ _ _ _ _ _ _ _ _ _ _ Prefix Lower)as[lv[LV LE]].
 destruct(prefix_constant_value _ _ _ _ _ _ _ _ _ _ _ _ Prefix Step)as[sv[SV SE]].
 apply index_constant_value in LV,SV.
 unfold lookup_scalar in Lo,St;rewrite LE in Lo;rewrite SE in St;injection Lo as <-;injection St as <-.
 subst lv sv.
 destruct(eval_runtime_for_run _ _ _ _ _ _ _ _ _ Loop)as[_[_ Run]].
 rewrite(make_bits_small iw 0 ltac:(lia)),(make_bits_small iw 1 ltac:(lia))in Run.
 rewrite !loop_value_small in Run by lia.
 set(hiZ:=loop_value iw hi)in *.
 destruct(run_typed_for_loop_run _ _ _ _ _ _ _ _ _ Run)as[_[count[states[S0[Sn LR]]]]].
 set(g:=flat_loop_body iw(eval_region_in_context rest iw cfg context)EA1 iA(store_region TA vA iA body))in *.
 assert(FreshEnv:forall id value,EA0 id=Some value -> EA1 id=Some value)
   by exact(instruction_prefix_preserves_existing _ _ _ _ _ _ _ _ _ _ Prefix).
 assert(TA1:EA1 TA=Some bT) by(apply FreshEnv,BoundTA).
 (* one iteration *)
 assert(Iteration:forall k,(k<count)%nat -> (Z.of_nat k<hiZ)%Z /\ exists EAk fz rem EAk' stored,
   bind_fresh EA1 iA(ScalarBinding(Bits Index(Z.of_nat k)))=Returned EAk /\
   eval_instruction_prefix fz iw cfg context body EAk(states k)=Returned(rem,(EAk',states k)) /\
   EAk' vA=Some stored /\
   eval_runtime_memref_store iw cfg(execution_access_context context)(states k)bT[Bits Index(Z.of_nat k)]stored=
     Returned(states(S k))).
 { intros k K;destruct(loop_run_steps _ _ _ _ _ _ _ LR k K)as[Below G].
   pose proof(loop_run_next _ _ _ _ _ _ _ LR k K)as Next;unfold signed_index_range in Next.
   replace(0+Z.of_nat k*1)%Z with(Z.of_nat k)in Below,G by lia.
   replace(0+Z.of_nat(S k)*1)%Z with(Z.of_nat k+1)%Z in Next by lia.
   split;[exact Below|].
   unfold g in G;destruct(flat_loop_body_returned _ _ _ _ _ _ _ _ G)as[EAk[BindK RunK]].
   rewrite make_bits_half in BindK by lia.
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
 (* the offsets of the iterations *)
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
 pose proof(loop_run_stop _ _ _ _ _ _ _ LR)as Stop.
 exists fuelA,(S rest),EA1,hi;split;[exact Prefix|split;[exact Hi|split]].
 { intros id Different;rewrite<-Sn;apply Frame;[lia|exact Different]. }
 split.
 - intros z Z0 Below.
   assert(K:(Z.to_nat z<count)%nat) by lia.
   assert(Zk:Z.of_nat(Z.to_nat z)=z) by lia.
   destruct(Iteration _ K)as[_[EAk[fz[rem[EAk'[stored[BindK[PrefK[ValK StoreK]]]]]]]]].
   rewrite Zk in BindK,StoreK.
   exists EAk,fz,rem,EAk',(states(Z.to_nat z)),stored;split;[exact BindK|split;[exact PrefK|split;[|split;[exact ValK|]]]].
   + intros id D;apply Frame;[lia|exact D].
   + intros m loaded Agree Load.
     pose proof(Cells _ count K ltac:(lia))as Later;rewrite Zk,Sn in Later.
     destruct(Offset _ K)as[offset[R _]];rewrite Zk in R.
     destruct(Later _ R)as[a[b[_[Fb _]]]].
     eapply runtime_store_load_roundtrip;[exact LayoutT|exact StoreK| |exact Load].
     eapply index_cells_agree_trans;[exact Later|].
     apply index_cells_agree_allocation;[rewrite Fb;discriminate|exact(allocation_agree_sym _ _ _ Agree)].
 - intros z Z0 Above.
   assert(Same:forall j,(j<=count)%nat ->
     eval_runtime_memref_load iw cfg(execution_access_context context)(states O)bT[Bits Index z]=
     eval_runtime_memref_load iw cfg(execution_access_context context)(states j)bT[Bits Index z]).
   { induction j as[|j IH];intros J;[reflexivity|].
     rewrite IH by lia.
     destruct(Iteration j ltac:(lia))as[Below[EAj[fz[rem[EAj'[stored[_[_[_ StoreJ]]]]]]]]].
     destruct(Offset j ltac:(lia))as[oj[Rj[Oj _]]].
     apply(runtime_load_index_agree _ _ _ _ _ _ dT);[exact LayoutT|].
     eapply runtime_store_away_view;[exact LayoutT|exact StoreJ|exact Rj|].
     intros offset R;rewrite(resolve_rank_one_offset _ _ _ _ OffsetT StridesT R).
     pose proof(storage_bytes_positive(view_element dT))as Bytes.
     left;subst oj;nia. }
   rewrite<-S0,<-Sn;apply Same;lia.
Qed.
End Producer.

(** ** The kernel theorem *)
Theorem guard_kernel_fusion : forall iw cfg context paramsA bodyA paramsB bodyB paramsF bodyF schemaA separations
 linked plan argsA argsB argumentsA argumentsB argumentsF entries fuelA fuelB fuelF M0 MB0
 valuesA valuesB valuesF finalA finalB finalF,
 check_execution_context iw context=Returned tt ->
 guard_check paramsA bodyA paramsB bodyB paramsF bodyF separations linked=Some plan ->
 (forall p q,linked p q=true -> nth_error argsA p=nth_error argsB q) ->
 NoDup (map fst paramsA) -> NoDup (map fst paramsB) -> NoDup (map fst paramsF) ->
 attach_arguments paramsA argsA=Returned argumentsA -> attach_arguments paramsB argsB=Returned argumentsB ->
 attach_arguments paramsF (argsA++argsB)=Returned argumentsF ->
 input_contract_valid iw cfg (map snd paramsA) schemaA argsA entries ->
 Forall (argument_separation (argsA++argsB)) separations ->
 byte_memory_equiv MB0 finalA ->
 eval_region_in_context fuelA iw cfg context ReturnExit [] bodyA (argument_environment argumentsA) M0=Returned (valuesA,finalA) ->
 eval_region_in_context fuelB iw cfg context ReturnExit [] bodyB (argument_environment argumentsB) MB0=Returned (valuesB,finalB) ->
 eval_region_in_context fuelF iw cfg context ReturnExit [] bodyF (argument_environment argumentsF) M0=Returned (valuesF,finalF) ->
 exists view,argument_view argsA (gp_positionT plan)=Some view /\
   byte_memory_equiv_outside (view_allocation view) finalB finalF.
Proof.
 intros iw cfg context paramsA bodyA paramsB bodyB paramsF bodyF schemaA separations linked plan
   argsA argsB argumentsA argumentsB argumentsF entries fuelA fuelB fuelF M0 MB0 valuesA valuesB valuesF finalA finalB finalF
   Context Check Linked IdsA IdsB IdsF AttachA AttachB AttachF ContractA Separated EquivB RunA RunB RunF.
 unfold guard_check in Check.
 destruct(guard_extract paramsA bodyA paramsB bodyB paramsF bodyF linked)as[found|]eqn:Extract;[|discriminate].
 destruct(guard_checkb paramsA paramsB paramsF bodyB separations linked found)eqn:Valid;[|discriminate].
 injection Check as Found;subst found.
 destruct(guard_extract_sound _ _ _ _ _ _ _ _ Extract)as[DescA[[width View][UpperPos ShapeF]]].
 apply describe_store_loop_sound in DescA.
 unfold guard_checkb in Valid;cbv beta zeta in Valid;repeat rewrite Bool.andb_true_iff in Valid.
 destruct Valid as[[[[[[[[[[[[[[[[[[[[PrimPrefix LoadFreePrefix]PrimBody]ValueIn]LengthF]SigmaParams]RhoParams]
   RenamedPrefix]Injective0]Region]LowerC]StepC]LinkT]PosT]PosTB]PosN]Ext0]ExtSmall]SepLoadsA]SepLoadsB]SepStoresB].
 apply nat_list_eqb_spec in LoadFreePrefix,SigmaParams,RhoParams.
 apply Nat.eqb_eq in LengthF.
 apply renamed_primitivesb_sound in RenamedPrefix.
 apply scoped_injectiveb_sound in Injective0.
 apply memb_sound in ValueIn.
 apply option_nat_eqb_sound in PosT,PosTB,PosN.
 apply index_constantb_sound in LowerC,StepC.
 apply Z.leb_le in Ext0,ExtSmall.
 set(A:=gp_A plan)in *.
 set(sigma0:=rename_of(gp_sigma0 plan))in *;set(rho:=rename_of(gp_rho plan))in *.
 set(EA0:=argument_environment argumentsA);set(EB0:=argument_environment argumentsB);set(EF0:=argument_environment argumentsF).
 set(pT:=gp_positionT plan)in *;set(qT:=gp_positionTB plan)in *.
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
   view_offset dT=0%Z /\ view_extents dT=[gp_extent plan] /\ view_strides dT=[1%Z]).
 { destruct(iteration_view_shape_sound _ _ _ Shape)as[->|[format ->]].
   - destruct(input_contract_rank_one_view _ _ _ _ _ _ _ _ _ _ ContractA Signature ValueT)
       as[view[allocation[->[Arg[_[_[_[_[_[_[Off[Ext Str]]]]]]]]]]]].
     exists view;auto.
   - destruct(input_contract_rank_one_floating_view _ _ _ _ _ _ _ _ _ _ _ ContractA Signature ValueT)
       as[view[allocation[->[Arg[_[_[_[_[_[_[Off[Ext[Str _]]]]]]]]]]]]].
     exists view;auto. }
 destruct Layout as[dT[LayoutT[ArgT[OffsetT[ExtentT StridesT]]]]].
 (* the producer *)
 rewrite DescA in RunA.
 destruct(guard_producer iw cfg context Context(sl_prefix A)(sl_body A)(sl_lower A)(sl_upper A)(sl_step A)
   (sl_induction A)(sl_view A)(sl_value A)EA0 M0 finalA fuelA valuesA bT dT
   PrimPrefix PrimBody LowerC StepC EnvT LayoutT OffsetT StridesT RunA)
   as[fuelP[remP[EA1[hi[PrefixA[HiA[FrameA[TableA UntouchedA]]]]]]]].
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
 assert(NTop:In(sl_upper A)topA).
 { apply in_or_app;left;apply nth_error_In with(gp_positionN plan);exact PosN. }
 (* the consumer's region against the fused region *)
 assert(Sim:valuesB=valuesF /\ guard_memory dT M0 finalA LA finalB finalF).
 { eapply(guard_region_execution iw cfg context Context(sl_body A)(sl_induction A)(sl_value A)(sl_upper A)topA sigma0 rho TB
     EA1 EB0 bT dT(gp_extent plan)hi M0 finalA LA PrimBody LayoutT ExtentT ExtSmall EnvTB).
   - intros a Member;apply in_app_or in Member as[Param|Result].
     + destruct(ParamsA a Param)as[Present _];destruct(EA0 a)eqn:E;[rewrite(PresA _ _ E);discriminate|contradiction].
     + exact(primitive_prefix_results_bound _ _ _ _ _ _ _ _ _ _ _ PrimPrefix PrefixA Result).
   - exact NTop.
   - exact(lookup_scalar_some _ _ _ HiA).
   - intros view Member;destruct(LoadA view Member)as[p[b[d[_[_[Eb[Ld _]]]]]]].
     exists b,d;split;[exact(PresA _ _ Eb)|split;[exact Ld|exists view;split;[exact Member|exists b,d;auto]]].
   - intros z Range Below;destruct(TableA z(proj1 Range)Below)as[EAz[fz[rem[EAz'[sAz[value[B[P[F[V L]]]]]]]]]].
     exists EAz,fz,rem,EAz',sAz,value;split;[exact B|split;[exact P|split;[|split;[exact V|exact L]]]].
     intros id LAid;exact(F id(LANotT id LAid)).
   - intros z Range Above mB mF loaded AgreeB AgreeF Load.
     rewrite(runtime_load_agree _ _ _ mF M0 _ _ _ LayoutT AgreeF),UntouchedA by lia.
     rewrite<-(runtime_load_agree _ _ _ mB finalA _ _ _ LayoutT AgreeB);exact Load.
   - exact ValueIn.
   - exact(guard_regionb_sound _ _ _ _ _ _ _ _ _ _ Region).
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
   - split;[|split;[|split]].
     + intros id Different;eapply allocation_agree_trans;[apply allocation_agree_equiv;exact EquivB|exact(FrameA id Different)].
     + apply allocation_agree_equiv;exact EquivB.
     + intros id _;apply allocation_agree_refl.
     + apply allocation_agree_refl.
   - exact RunB.
   - exact RunRF. }
 destruct Sim as[_[Outside _]].
 exists dT;split;[exact ArgT|exact Outside].
Qed.
