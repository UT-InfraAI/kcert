(** * The decidable same-index fusion check over decoded kernels (form F1, flat).
    A producer [A] and a consumer [B] are flat result-free loops whose bodies
    end in their only store at the induction index. [B] loads the producer's
    output view [T] exactly once, at its induction index. The fused kernel
    [F] takes [A]'s parameters followed by [B]'s, runs [A]'s prefix, [B]'s
    prefix, and one loop whose body is [A]'s body, the store of [T] when it
    is kept, and [B]'s body without the load of [T], whose result is [A]'s
    stored value. The check infers the two SSA renamings from [F] and
    verifies [F] against them. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ExecutionOutcome RuntimeBinding RuntimeTypes StructuredIR StaticStructured RuntimeMemory.
From Kcert.Spec.machine Require Import ByteMemory Memref MemoryEquivalence KernelArguments LaunchContext FiniteMemory.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses.base Require Import ContractArguments.
From Kcert.Analyses.rewrite Require Import BodyCorrespondence.
From Kcert.Analyses.mapping Require Import SerialElementwiseForm.
From Kcert.Analyses.execution Require Import IterationControl IterationFootprints ScopedStructuredRenaming StructuredEquality RegionComparison.
From Kcert.Analyses.samefusion Require Import SameIndexMemory SameIndexTransport SameIndexLoop SameIndexIteration.
Import ListNotations.
Open Scope nat_scope.

Fixpoint split_store_region region : option (list structured_instruction*nat*nat*nat) :=
 match region with
 | RegionEnd _ _=>None
 | RegionDo instruction following=>
   match following with
   | RegionEnd YieldExit []=>match instruction with
     | StoreInstruction view value [index]=>Some ([],view,value,index) | _=>None end
   | _=>match split_store_region following with
     | Some (instructions,view,value,index)=>Some (instruction::instructions,view,value,index) | None=>None end
   end end.
Theorem split_store_region_sound : forall region instructions view value index,
 split_store_region region=Some (instructions,view,value,index) -> region=store_region view value index instructions.
Proof.
 induction region as[kind ids|instruction following IH];intros instructions view value index Split;[discriminate|].
 cbn[split_store_region]in Split.
 destruct following as[[] [|id ids]|next rest]eqn:Following.
 - destruct instruction;try discriminate;destruct indices as[|i[|j js]];try discriminate;injection Split as <- <- <- <-;reflexivity.
 - cbn in Split;discriminate.
 - cbn in Split;discriminate.
 - cbn in Split;discriminate.
 - subst following;destruct(split_store_region(RegionDo next rest))as[[[[l v]x]i]|]eqn:Rest;[|discriminate].
   injection Split as <- <- <- <-;rewrite(IH _ _ _ _ eq_refl);reflexivity.
Qed.

Record store_loop := {
 sl_prefix:list structured_instruction; sl_lower:nat; sl_upper:nat; sl_step:nat; sl_induction:nat;
 sl_body:list structured_instruction; sl_view:nat; sl_value:nat;
}.
Definition describe_store_loop region : option store_loop :=
 match describe_serial_elementwise region with
 | Some description=>match split_store_region (elementwise_body description) with
   | Some (instructions,view,value,index)=>if Nat.eqb index (elementwise_induction description) then
       Some {|sl_prefix:=elementwise_prefix description;sl_lower:=elementwise_lower description;
         sl_upper:=elementwise_upper description;sl_step:=elementwise_step description;
         sl_induction:=elementwise_induction description;sl_body:=instructions;sl_view:=view;sl_value:=value|}
     else None
   | None=>None end
 | None=>None end.
Theorem describe_store_loop_sound : forall region loop,describe_store_loop region=Some loop ->
 region=flat_region (sl_prefix loop) (sl_lower loop) (sl_upper loop) (sl_step loop) (sl_induction loop)
   (store_region (sl_view loop) (sl_value loop) (sl_induction loop) (sl_body loop)).
Proof.
 intros region loop Describe;unfold describe_store_loop in Describe.
 destruct(describe_serial_elementwise region)as[description|]eqn:Elementwise;[|discriminate].
 destruct(split_store_region(elementwise_body description))as[[[[instructions view]value]index]|]eqn:Split;[|discriminate].
 destruct(Nat.eqb index(elementwise_induction description))eqn:Index;[|discriminate].
 apply Nat.eqb_eq in Index;subst index;injection Describe as <-;cbn.
 rewrite(describe_serial_elementwise_sound _ _ Elementwise);unfold described_elementwise_region,iteration_prefix_region,
   iteration_loop_region,flat_region;rewrite(split_store_region_sound _ _ _ _ _ Split);reflexivity.
Qed.

Definition load_matchb view index instruction := match instruction with
 | LoadInstruction _ source [i]=>Nat.eqb source view && Nat.eqb i index | _=>false end.
Definition load_result instruction := match instruction with LoadInstruction result _ _=>result | _=>O end.
Fixpoint split_first_load view index instructions : option (list structured_instruction*nat*list structured_instruction) :=
 match instructions with
 | []=>None
 | instruction::following=>if load_matchb view index instruction then Some ([],load_result instruction,following)
   else match split_first_load view index following with
     | Some (before,result,after)=>Some (instruction::before,result,after) | None=>None end end.
Theorem split_first_load_sound : forall view index instructions before result after,
 split_first_load view index instructions=Some (before,result,after) ->
 instructions=before++[LoadInstruction result view [index]]++after.
Proof.
 intros view index;induction instructions as[|instruction following IH];intros before result after Split;[discriminate|].
 cbn[split_first_load]in Split;destruct(load_matchb view index instruction)eqn:Match.
 - injection Split as <- <- <-;destruct instruction;try discriminate;destruct indices as[|i[|j js]];try discriminate.
   cbn in Match;apply Bool.andb_true_iff in Match as[V I];apply Nat.eqb_eq in V,I;subst;reflexivity.
 - destruct(split_first_load view index following)as[[[b r]a]|]eqn:Rest;[|discriminate].
   injection Split as <- <- <-;rewrite(IH _ _ _ eq_refl);reflexivity.
Qed.

Definition instruction_ids instruction := match elementwise_instruction_ids instruction with Some ids=>ids | None=>[] end.
Definition list_ids instructions := flat_map instruction_ids instructions.
Definition rename_of (table:list (nat*nat)) id :=
 match find (fun pair=>Nat.eqb (fst pair) id) table with Some (_,target)=>target | None=>id end.
Fixpoint find_position id (ids:list nat) : option nat :=
 match ids with []=>None | head::rest=>if Nat.eqb head id then Some O else option_map S (find_position id rest) end.
Lemma find_position_sound : forall id ids position,find_position id ids=Some position -> nth_error ids position=Some id.
Proof.
 intros id;induction ids as[|head rest IH];intros position Find;cbn in Find;[discriminate|].
 destruct(Nat.eqb head id)eqn:Same;[injection Find as <-;apply Nat.eqb_eq in Same;subst;reflexivity|].
 destruct(find_position id rest)as[p|]eqn:Rest;cbn in Find;[injection Find as <-;exact(IH _ eq_refl)|discriminate].
Qed.
Fixpoint find_constant id instructions : option scalar_operation :=
 match instructions with
 | []=>None
 | instruction::rest=>match instruction with
   | ScalarInstruction result operation []=>if Nat.eqb result id then Some operation else find_constant id rest
   | _=>find_constant id rest end end.
Lemma find_constant_sound : forall id instructions operation,
 find_constant id instructions=Some operation -> In (ScalarInstruction id operation []) instructions.
Proof.
 intros id;induction instructions as[|instruction rest IH];intros operation Find;[discriminate|].
 cbn[find_constant]in Find;destruct instruction;try(right;apply IH;exact Find).
 destruct operands;[|right;apply IH;exact Find].
 destruct(Nat.eqb result id)eqn:Same;[injection Find as <-;apply Nat.eqb_eq in Same;subst;left;reflexivity|right;apply IH;exact Find].
Qed.
Definition memb (id:nat) ids := existsb (Nat.eqb id) ids.
Lemma memb_sound : forall id ids,memb id ids=true -> In id ids.
Proof. intros id ids H;apply existsb_exists in H as[x[Member Same]];apply Nat.eqb_eq in Same;subst;exact Member. Qed.
Lemma memb_complete : forall id ids,In id ids -> memb id ids=true.
Proof. intros id ids H;apply existsb_exists;exists id;split;[exact H|apply Nat.eqb_refl]. Qed.
Definition option_nat_eqb (first second:option nat) :=
 match first,second with Some a,Some b=>Nat.eqb a b | None,None=>true | _,_=>false end.
Lemma option_nat_eqb_sound : forall a b,option_nat_eqb a b=true -> a=b.
Proof. intros[a|][b|]H;cbn in H;try discriminate;[apply Nat.eqb_eq in H;subst|];reflexivity. Qed.
Definition instructions_eqb (first second:list structured_instruction) :=
 if list_eq_dec structured_instruction_eq_dec first second then true else false.
Lemma instructions_eqb_sound : forall a b,instructions_eqb a b=true -> a=b.
Proof. intros a b H;unfold instructions_eqb in H;destruct(list_eq_dec _ a b);[exact e|discriminate]. Qed.
Definition separatedb (separations:list (nat*nat)) first second :=
 existsb (fun pair=>(Nat.eqb (fst pair) first && Nat.eqb (snd pair) second) ||
   (Nat.eqb (fst pair) second && Nat.eqb (snd pair) first)) separations.
Lemma separatedb_sound : forall values separations first second,
 Forall (argument_separation values) separations -> separatedb separations first second=true ->
 exists left right,argument_view values first=Some left /\ argument_view values second=Some right /\
   view_allocation left<>view_allocation right.
Proof.
 intros values separations first second All Check;apply existsb_exists in Check as[[a b][Member Match]].
 rewrite Forall_forall in All;destruct(All _ Member)as[left[right[Left[Right Different]]]];cbn in Left,Right,Match.
 apply Bool.orb_true_iff in Match as[Match|Match];apply Bool.andb_true_iff in Match as[A B];apply Nat.eqb_eq in A,B;subst.
 - exists left,right;auto.
 - exists right,left;auto.
Qed.
Definition bound_linkb (idsA idsB:list nat) prefixA prefixB (linked:nat->nat->bool) first second :=
 match find_position first idsA,find_position second idsB with
 | Some p,Some q=>linked p q
 | _,_=>match find_constant first prefixA,find_constant second prefixB with
   | Some operation,Some operation'=>scalar_operation_eqb operation operation' | _,_=>false end end.
Definition rank_one_positionb (parameters:list (nat*runtime_type)) id position :=
 match find_iteration_view parameters id with Some (found,_,_)=>Nat.eqb found position | None=>false end.

Record same_index_plan := {
 sip_A:store_loop; sip_B:store_loop; sip_F:store_loop;
 sip_preB:list structured_instruction; sip_xB:nat; sip_postB:list structured_instruction;
 sip_TB:nat; sip_positionT:nat; sip_positionTB:nat; sip_positionU:nat;
 sip_PA:list structured_instruction; sip_PB:list structured_instruction;
 sip_FA:list structured_instruction; sip_K:list structured_instruction;
 sip_FP:list structured_instruction; sip_FQ:list structured_instruction;
 sip_sigma:list (nat*nat); sip_rho:list (nat*nat);
}.

Definition same_index_extract (paramsA:list (nat*runtime_type)) bodyA (paramsB:list (nat*runtime_type)) bodyB
    (paramsF:list (nat*runtime_type)) bodyF (linked:nat->nat->bool) (keep:bool) : option same_index_plan :=
 match describe_store_loop bodyA,describe_store_loop bodyB,describe_store_loop bodyF with
 | Some A,Some B,Some F=>
   let idsA:=map fst paramsA in let idsB:=map fst paramsB in let idsF:=map fst paramsF in
   match find_position (sl_view A) idsA with
   | Some pT=>match find (fun q=>linked pT q) (seq 0 (length idsB)) with
     | Some qT=>match nth_error idsB qT with
       | Some TB=>match split_first_load TB (sl_induction B) (sl_body B),find_position (sl_view B) idsB with
         | Some (pre,xB,post),Some qU=>
           let PA:=firstn (length (sl_prefix A)) (sl_prefix F) in let PB:=skipn (length (sl_prefix A)) (sl_prefix F) in
           let FA:=firstn (length (sl_body A)) (sl_body F) in let R1:=skipn (length (sl_body A)) (sl_body F) in
           let K:=firstn (if keep then 1 else 0) R1 in let R2:=skipn (if keep then 1 else 0) R1 in
           let FP:=firstn (length pre) R2 in let FQ:=skipn (length pre) R2 in
           let sigma:=combine idsA (firstn (length idsA) idsF)++combine (list_ids (sl_prefix A)) (list_ids PA)++
             combine [sl_lower A;sl_upper A;sl_step A;sl_induction A] [sl_lower F;sl_upper F;sl_step F;sl_induction F]++
             combine (list_ids (sl_body A)) (list_ids FA) in
           let rho:=[(sl_induction B,sl_induction F);(xB,rename_of sigma (sl_value A));(sl_view B,sl_view F)]++
             combine idsB (skipn (length idsA) idsF)++combine (list_ids (sl_prefix B)) (list_ids PB)++
             combine (list_ids pre) (list_ids FP)++combine (list_ids post) (list_ids FQ)++
             [(sl_view B,sl_view F);(sl_value B,sl_value F)] in
           Some {|sip_A:=A;sip_B:=B;sip_F:=F;sip_preB:=pre;sip_xB:=xB;sip_postB:=post;sip_TB:=TB;
             sip_positionT:=pT;sip_positionTB:=qT;sip_positionU:=qU;sip_PA:=PA;sip_PB:=PB;
             sip_FA:=FA;sip_K:=K;sip_FP:=FP;sip_FQ:=FQ;sip_sigma:=sigma;sip_rho:=rho|}
         | _,_=>None end
       | None=>None end
     | None=>None end
   | None=>None end
 | _,_,_=>None end.

Theorem same_index_extract_sound : forall paramsA bodyA paramsB bodyB paramsF bodyF linked keep plan,
 same_index_extract paramsA bodyA paramsB bodyB paramsF bodyF linked keep=Some plan ->
 describe_store_loop bodyA=Some (sip_A plan) /\ describe_store_loop bodyB=Some (sip_B plan) /\
 describe_store_loop bodyF=Some (sip_F plan) /\
 sl_body (sip_B plan)=sip_preB plan++[LoadInstruction (sip_xB plan) (sip_TB plan) [sl_induction (sip_B plan)]]++sip_postB plan /\
 sl_prefix (sip_F plan)=sip_PA plan++sip_PB plan /\
 sl_body (sip_F plan)=sip_FA plan++sip_K plan++sip_FP plan++sip_FQ plan.
Proof.
 intros paramsA bodyA paramsB bodyB paramsF bodyF linked keep plan Extract;unfold same_index_extract in Extract.
 destruct(describe_store_loop bodyA)as[A|];[|discriminate];destruct(describe_store_loop bodyB)as[B|];[|discriminate].
 destruct(describe_store_loop bodyF)as[F|];[|discriminate].
 destruct(find_position(sl_view A)(map fst paramsA))as[pT|];[|discriminate].
 destruct(find(fun q=>linked pT q)(seq 0(length(map fst paramsB))))as[qT|];[|discriminate].
 destruct(nth_error(map fst paramsB)qT)as[TB|];[|discriminate].
 destruct(split_first_load TB(sl_induction B)(sl_body B))as[[[pre xB]post]|]eqn:Split;[|discriminate].
 destruct(find_position(sl_view B)(map fst paramsB))as[qU|];[|discriminate].
 injection Extract as <-;cbn.
 split;[reflexivity|];split;[reflexivity|];split;[reflexivity|];split;[exact(split_first_load_sound _ _ _ _ _ _ Split)|].
 split;[symmetry;apply firstn_skipn|].
 rewrite firstn_skipn,firstn_skipn;symmetry;apply firstn_skipn.
Qed.

Definition same_index_checkb (paramsA paramsB paramsF:list (nat*runtime_type)) separations (linked:nat->nat->bool) (keep:bool)
    (plan:same_index_plan) : bool :=
 let A:=sip_A plan in let B:=sip_B plan in let F:=sip_F plan in
 let idsA:=map fst paramsA in let idsB:=map fst paramsB in let idsF:=map fst paramsF in
 let sigma:=rename_of (sip_sigma plan) in let rho:=rename_of (sip_rho plan) in
 let topA:=idsA++fusion_result_ids (sl_prefix A) in let topB:=idsB++fusion_result_ids (sl_prefix B) in
 let suppA:=fusion_supportA topA (sl_body A) (sl_induction A) in
 let suppB:=fusion_supportB topB (sip_preB plan) (sip_postB plan) (sl_induction B) in
 (forallb fusion_primitiveb (sl_prefix A)) &&
 (forallb fusion_primitiveb (sl_prefix B)) &&
 (forallb fusion_primitiveb (sl_body A)) &&
 (forallb fusion_primitiveb (sip_preB plan)) &&
 (forallb fusion_primitiveb (sip_postB plan)) &&
 (nat_list_eqb (fusion_load_views (sl_prefix A)) []) &&
 (nat_list_eqb (fusion_load_views (sl_prefix B)) []) &&
 (Nat.eqb (length idsF) (length idsA+length idsB)) &&
 (nat_list_eqb (map sigma idsA) (firstn (length idsA) idsF)) &&
 (nat_list_eqb (map rho idsB) (skipn (length idsA) idsF)) &&
 (renamed_primitivesb topA sigma (sl_prefix A) (sip_PA plan)) &&
 (renamed_primitivesb topB rho (sl_prefix B) (sip_PB plan)) &&
 (renamed_primitivesb suppA sigma (sl_body A) (sip_FA plan)) &&
 (renamed_primitivesb suppB rho (sip_preB plan) (sip_FP plan)) &&
 (renamed_primitivesb (sip_xB plan::suppB) rho (sip_postB plan) (sip_FQ plan)) &&
 (instructions_eqb (sip_K plan) (keep_store keep (sigma (sl_view A)) (sigma (sl_value A)) (sigma (sl_induction A)))) &&
 (Nat.eqb (sl_lower F) (sigma (sl_lower A))) &&
 (Nat.eqb (sl_upper F) (sigma (sl_upper A))) &&
 (Nat.eqb (sl_step F) (sigma (sl_step A))) &&
 (Nat.eqb (sl_induction F) (sigma (sl_induction A))) &&
 (Nat.eqb (sl_view F) (rho (sl_view B))) &&
 (Nat.eqb (sl_value F) (rho (sl_value B))) &&
 (Nat.eqb (rho (sl_induction B)) (sigma (sl_induction A))) &&
 (Nat.eqb (rho (sip_xB plan)) (sigma (sl_value A))) &&
 (scoped_injectiveb suppA sigma) &&
 (scoped_injectiveb (sip_xB plan::suppB) rho) &&
 (negb (memb (sip_xB plan) suppB)) &&
 (memb (sl_view A) topA) &&
 (memb (sl_value A) suppA) &&
 (memb (sl_view B) topB) &&
 (memb (sl_value B) (sip_xB plan::suppB)) &&
 (memb (sl_lower A) topA) &&
 (memb (sl_upper A) topA) &&
 (memb (sl_step A) topA) &&
 (bound_linkb idsA idsB (sl_prefix A) (sl_prefix B) linked (sl_lower A) (sl_lower B)) &&
 (bound_linkb idsA idsB (sl_prefix A) (sl_prefix B) linked (sl_upper A) (sl_upper B)) &&
 (bound_linkb idsA idsB (sl_prefix A) (sl_prefix B) linked (sl_step A) (sl_step B)) &&
 (rank_one_positionb paramsA (sl_view A) (sip_positionT plan)) &&
 (linked (sip_positionT plan) (sip_positionTB plan)) &&
 (option_nat_eqb (nth_error idsA (sip_positionT plan)) (Some (sl_view A))) &&
 (option_nat_eqb (nth_error idsB (sip_positionTB plan)) (Some (sip_TB plan))) &&
 (option_nat_eqb (nth_error idsB (sip_positionU plan)) (Some (sl_view B))) &&
 (separatedb separations (sip_positionT plan) (length idsA+sip_positionU plan)) &&
 (forallb (fun view=>match find_position view idsA with Some p=>separatedb separations p (sip_positionT plan) && separatedb separations p (length idsA+sip_positionU plan) | None=>false end) (fusion_load_views (sl_body A))) &&
 (forallb (fun view=>match find_position view idsB with Some q=>separatedb separations (length idsA+q) (sip_positionT plan) && separatedb separations (length idsA+q) (length idsA+sip_positionU plan) | None=>false end) (fusion_load_views (sip_preB plan++sip_postB plan))).
Definition same_index_check paramsA bodyA paramsB bodyB paramsF bodyF separations linked keep : option same_index_plan :=
 match same_index_extract paramsA bodyA paramsB bodyB paramsF bodyF linked keep with
 | Some plan=>if same_index_checkb paramsA paramsB paramsF separations linked keep plan then Some plan else None
 | None=>None end.

Lemma attach_lookup : forall parameters values arguments position id,
 NoDup (map fst parameters) -> attach_arguments parameters values=Returned arguments ->
 nth_error (map fst parameters) position=Some id ->
 exists value,nth_error values position=Some value /\ argument_environment arguments id=Some value.
Proof.
 intros parameters values arguments position id Ids Attach Position.
 destruct(attach_arguments_exact _ _ _ Attach)as[Signature Values].
 assert(ArgIds:map argument_identity arguments=map fst parameters).
 { rewrite<-Signature;unfold argument_signature;rewrite map_map;reflexivity. }
 rewrite<-ArgIds in Position;rewrite nth_error_map in Position.
 destruct(nth_error arguments position)as[argument|]eqn:Argument;[|discriminate];injection Position as <-.
 exists(argument_binding argument);split.
 - rewrite<-Values,nth_error_map,Argument;reflexivity.
 - apply lookup_argument_member;[unfold argument_ids;rewrite ArgIds;exact Ids|eapply nth_error_In;exact Argument].
Qed.
Lemma attach_length : forall parameters values arguments,
 attach_arguments parameters values=Returned arguments -> length values=length (map fst parameters).
Proof.
 intros parameters values arguments Attach;destruct(attach_arguments_exact _ _ _ Attach)as[Signature Values].
 rewrite<-Values,<-Signature;unfold argument_signature;rewrite !length_map;reflexivity.
Qed.
Lemma nth_error_bound : forall (A:Type) (values:list A) position value,nth_error values position=Some value -> position<length values.
Proof. intros A values position value E;apply nth_error_Some;congruence. Qed.
Lemma argument_view_layout : forall values position binding,
 nth_error values position=Some binding -> argument_view values position=runtime_view_layout binding.
Proof. intros values position binding E;unfold argument_view;rewrite E;destruct binding;reflexivity. Qed.

Lemma bound_linkb_sound : forall paramsA paramsB argsA argsB argumentsA argumentsB prefixA prefixB linked first second,
 (forall p q,linked p q=true -> nth_error argsA p=nth_error argsB q) ->
 NoDup (map fst paramsA) -> NoDup (map fst paramsB) ->
 attach_arguments paramsA argsA=Returned argumentsA -> attach_arguments paramsB argsB=Returned argumentsB ->
 bound_linkb (map fst paramsA) (map fst paramsB) prefixA prefixB linked first second=true ->
 bound_link prefixA prefixB (map fst paramsA) (map fst paramsB)
   (argument_environment argumentsA) (argument_environment argumentsB) first second.
Proof.
 intros paramsA paramsB argsA argsB argumentsA argumentsB prefixA prefixB linked first second
   Linked IdsA IdsB AttachA AttachB Check;unfold bound_linkb in Check;unfold bound_link.
 destruct(find_position first(map fst paramsA))as[p|]eqn:FindA;
 destruct(find_position second(map fst paramsB))as[q|]eqn:FindB.
 1:{ left;apply find_position_sound in FindA,FindB.
     destruct(attach_lookup _ _ _ _ _ IdsA AttachA FindA)as[value[ValueA EnvA]].
     destruct(attach_lookup _ _ _ _ _ IdsB AttachB FindB)as[value'[ValueB EnvB]].
     rewrite(Linked _ _ Check),ValueB in ValueA;injection ValueA as ->.
     split;[eapply nth_error_In;exact FindA|];split;[eapply nth_error_In;exact FindB|congruence]. }
 all:right;destruct(find_constant first prefixA)as[op|]eqn:ConstA;[|discriminate];
   destruct(find_constant second prefixB)as[op'|]eqn:ConstB;[|discriminate];
   apply scalar_operation_eqb_spec in Check;subst op';exists op;split;apply find_constant_sound;assumption.
Qed.

Theorem same_index_kernel_fusion : forall iw cfg context paramsA bodyA paramsB bodyB paramsF bodyF schemaA separations linked keep plan
 argsA argsB argumentsA argumentsB argumentsF entries fuelA fuelB fuelF M0 MB0 valuesA valuesB valuesF finalA finalB finalF,
 check_execution_context iw context=Returned tt ->
 same_index_check paramsA bodyA paramsB bodyB paramsF bodyF separations linked keep=Some plan ->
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
 exists view,argument_view argsA (sip_positionT plan)=Some view /\
   byte_memory_equiv_outside (view_allocation view) finalB finalF /\ (keep=true -> byte_memory_equiv finalB finalF).
Proof.
 intros iw cfg context paramsA bodyA paramsB bodyB paramsF bodyF schemaA separations linked keep plan
   argsA argsB argumentsA argumentsB argumentsF entries fuelA fuelB fuelF M0 MB0 valuesA valuesB valuesF finalA finalB finalF
   Context Check Linked IdsA IdsB IdsF AttachA AttachB AttachF ContractA Separated EquivB RunA RunB RunF.
 unfold same_index_check in Check.
 destruct(same_index_extract paramsA bodyA paramsB bodyB paramsF bodyF linked keep)as[found|]eqn:Extract;[|discriminate].
 destruct(same_index_checkb paramsA paramsB paramsF separations linked keep found)eqn:Valid;[|discriminate].
 injection Check as Found;subst found.
 destruct(same_index_extract_sound _ _ _ _ _ _ _ _ _ Extract)as[DescA[DescB[DescF[ShapeB[ShapeP ShapeF]]]]].
 apply describe_store_loop_sound in DescA,DescB,DescF.
 unfold same_index_checkb in Valid;cbv beta zeta in Valid.
 repeat rewrite Bool.andb_true_iff in Valid.
 destruct Valid as [[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[PrimPrefixA PrimPrefixB] PrimA] PrimPre] PrimPost] LoadFreeA] LoadFreeB] LengthF] SigmaParams] RhoParams] RenamedPrefixA] RenamedPrefixB] RenamedA] RenamedPre] RenamedPost] KeepShape] LowerF] UpperF] StepF] InductionF] ViewF] ValueF] LinkIndex] LinkValue] InjectiveA] InjectiveB] LoadFresh] StoredA] ValueA] OutputB] OutputValue] LowerA] UpperA] StepA] LinkLo] LinkHi] LinkSt] RankT] LinkT] PosT] PosTB] PosU] SepTU] SepLoadsA] SepLoadsB].
 apply renamed_primitivesb_sound in RenamedPrefixA,RenamedPrefixB,RenamedA,RenamedPre,RenamedPost.
 apply nat_list_eqb_spec in LoadFreeA,LoadFreeB,SigmaParams,RhoParams.
 apply Nat.eqb_eq in LengthF,LowerF,UpperF,StepF,InductionF,ViewF,ValueF,LinkIndex,LinkValue.
 apply instructions_eqb_sound in KeepShape.
 apply scoped_injectiveb_sound in InjectiveA,InjectiveB.
 apply Bool.negb_true_iff in LoadFresh.
 assert(Fresh:~In(sip_xB plan)(fusion_supportB(map fst paramsB++fusion_result_ids(sl_prefix(sip_B plan)))
   (sip_preB plan)(sip_postB plan)(sl_induction(sip_B plan)))).
 { intro Member;apply memb_complete in Member;rewrite Member in LoadFresh;discriminate. }
 apply memb_sound in StoredA,ValueA,OutputB,OutputValue,LowerA,UpperA,StepA.
 apply option_nat_eqb_sound in PosT,PosTB,PosU.
 set(A:=sip_A plan)in *;set(B:=sip_B plan)in *;set(F:=sip_F plan)in *.
 set(sigma:=rename_of(sip_sigma plan))in *;set(rho:=rename_of(sip_rho plan))in *.
 set(EA0:=argument_environment argumentsA);set(EB0:=argument_environment argumentsB);set(EF0:=argument_environment argumentsF).
 pose proof(attach_length _ _ _ AttachA)as LengthA;pose proof(attach_length _ _ _ AttachB)as LengthB.
 (* parameters *)
 assert(ParamsA:forall id,In id(map fst paramsA) -> EA0 id<>None /\ EA0 id=EF0(sigma id)).
 { intros id Member;apply In_nth_error in Member as[p Position].
   destruct(attach_lookup _ _ _ _ _ IdsA AttachA Position)as[value[Value Env]].
   assert(Bound:p<length(map fst paramsA)) by(apply nth_error_Some;congruence).
   assert(PositionF:nth_error(map fst paramsF)p=Some(sigma id)).
   { rewrite<-(firstn_skipn(length(map fst paramsA))(map fst paramsF)),nth_error_app1 by(rewrite length_firstn;lia).
     rewrite<-SigmaParams,nth_error_map,Position;reflexivity. }
   destruct(attach_lookup _ _ _ _ _ IdsF AttachF PositionF)as[value'[ValueF' EnvF]].
   rewrite nth_error_app1 in ValueF' by lia;rewrite Value in ValueF';injection ValueF' as <-.
   unfold EA0,EF0;rewrite Env,EnvF;split;[discriminate|reflexivity]. }
 assert(ParamsB:forall id,In id(map fst paramsB) -> EB0 id<>None /\ EB0 id=EF0(rho id)).
 { intros id Member;apply In_nth_error in Member as[q Position].
   destruct(attach_lookup _ _ _ _ _ IdsB AttachB Position)as[value[Value Env]].
   assert(PositionF:nth_error(map fst paramsF)(length(map fst paramsA)+q)=Some(rho id)).
   { rewrite<-(firstn_skipn(length(map fst paramsA))(map fst paramsF)),nth_error_app2 by(rewrite length_firstn;lia).
     rewrite length_firstn,Nat.min_l by lia;replace(length(map fst paramsA)+q-length(map fst paramsA))with q by lia.
     rewrite<-RhoParams,nth_error_map,Position;reflexivity. }
   destruct(attach_lookup _ _ _ _ _ IdsF AttachF PositionF)as[value'[ValueF' EnvF]].
   rewrite nth_error_app2 in ValueF' by lia;rewrite LengthA in ValueF'.
   replace(length(map fst paramsA)+q-length(map fst paramsA))with q in ValueF' by lia.
   rewrite Value in ValueF';injection ValueF' as <-.
   unfold EB0,EF0;rewrite Env,EnvF;split;[discriminate|reflexivity]. }
 (* the intermediate and the output *)
 destruct(attach_lookup _ _ _ _ _ IdsA AttachA PosT)as[bT[ValueT EnvT]].
 destruct(attach_lookup _ _ _ _ _ IdsB AttachB PosTB)as[bT'[ValueTB EnvTB]].
 rewrite<-(Linked _ _ LinkT),ValueT in ValueTB;injection ValueTB as <-.
 destruct(attach_lookup _ _ _ _ _ IdsB AttachB PosU)as[bU[ValueU EnvU]].
 unfold rank_one_positionb in RankT.
 destruct(find_iteration_view paramsA(sl_view A))as[[[found width]extent]|]eqn:View;[|discriminate].
 apply Nat.eqb_eq in RankT;subst found.
 destruct(find_iteration_view_sound _ _ _ _ _ View)as[ty[ParamTy Shape]].
 assert(Signature:nth_error(map snd paramsA)(sip_positionT plan)=Some ty) by(rewrite nth_error_map,ParamTy;reflexivity).
 assert(Layout:exists dT,runtime_view_layout bT=Some dT /\ argument_view argsA(sip_positionT plan)=Some dT /\
   view_offset dT=0%Z /\ view_strides dT=[1%Z]).
 { destruct(iteration_view_shape_sound _ _ _ Shape)as[->|[format ->]].
   - destruct(input_contract_rank_one_view _ _ _ _ _ _ _ _ _ _ ContractA Signature ValueT)
       as[view[allocation[->[Arg[_[_[_[_[_[_[Off[_ Str]]]]]]]]]]]].
     exists view;split;[reflexivity|];split;[exact Arg|];split;[exact Off|exact Str].
   - destruct(input_contract_rank_one_floating_view _ _ _ _ _ _ _ _ _ _ _ ContractA Signature ValueT)
       as[view[allocation[->[Arg[_[_[_[_[_[_[Off[_[Str _]]]]]]]]]]]]].
     exists view;split;[reflexivity|];split;[exact Arg|];split;[exact Off|exact Str]. }
 destruct Layout as[dT[LayoutT[ArgT[OffsetT StridesT]]]].
 assert(ValueT':nth_error(argsA++argsB)(sip_positionT plan)=Some bT).
 { rewrite nth_error_app1 by(eapply nth_error_bound;exact ValueT);exact ValueT. }
 assert(ValueU':nth_error(argsA++argsB)(length(map fst paramsA)+sip_positionU plan)=Some bU).
 { rewrite nth_error_app2 by lia;rewrite LengthA.
   replace(length(map fst paramsA)+sip_positionU plan-length(map fst paramsA))with(sip_positionU plan)by lia;exact ValueU. }
 destruct(separatedb_sound _ _ _ _ Separated SepTU)as[left[right[Left[Right DistinctTU]]]].
 rewrite(argument_view_layout _ _ _ ValueT'),LayoutT in Left;injection Left as <-.
 rewrite(argument_view_layout _ _ _ ValueU')in Right.
 assert(LoadsA:loads_outside(sl_body A)EA0(view_allocation dT)(view_allocation right)).
 { intros view Member;rewrite forallb_forall in SepLoadsA;specialize(SepLoadsA view Member).
   destruct(find_position view(map fst paramsA))as[p|]eqn:Find;[|discriminate].
   apply Bool.andb_true_iff in SepLoadsA as[SepT SepU];apply find_position_sound in Find.
   destruct(attach_lookup _ _ _ _ _ IdsA AttachA Find)as[value[Value Env]].
   destruct(separatedb_sound _ _ _ _ Separated SepT)as[lv[tv[Lv[Tv Dt]]]].
   destruct(separatedb_sound _ _ _ _ Separated SepU)as[lv'[uv[Lv'[Uv Du]]]].
   rewrite Lv in Lv';injection Lv' as <-.
   assert(ValueP:nth_error(argsA++argsB)p=Some value) by(rewrite nth_error_app1 by(eapply nth_error_bound;exact Value);exact Value).
   rewrite(argument_view_layout _ _ _ ValueP)in Lv.
   rewrite(argument_view_layout _ _ _ ValueT'),LayoutT in Tv;injection Tv as <-.
   rewrite(argument_view_layout _ _ _ ValueU'),Right in Uv;injection Uv as <-.
   exists value,lv;split;[exact Env|];split;[exact Lv|];split;[exact Dt|exact Du]. }
 assert(LoadsB:loads_outside(sip_preB plan++sip_postB plan)EB0(view_allocation dT)(view_allocation right)).
 { intros view Member;rewrite forallb_forall in SepLoadsB;specialize(SepLoadsB view Member).
   destruct(find_position view(map fst paramsB))as[q|]eqn:Find;[|discriminate].
   apply Bool.andb_true_iff in SepLoadsB as[SepT SepU];apply find_position_sound in Find.
   destruct(attach_lookup _ _ _ _ _ IdsB AttachB Find)as[value[Value Env]].
   destruct(separatedb_sound _ _ _ _ Separated SepT)as[lv[tv[Lv[Tv Dt]]]].
   destruct(separatedb_sound _ _ _ _ Separated SepU)as[lv'[uv[Lv'[Uv Du]]]].
   rewrite Lv in Lv';injection Lv' as <-.
   assert(ValueQ:nth_error(argsA++argsB)(length(map fst paramsA)+q)=Some value).
   { rewrite nth_error_app2 by lia;rewrite LengthA.
     replace(length(map fst paramsA)+q-length(map fst paramsA))with q by lia;exact Value. }
   rewrite(argument_view_layout _ _ _ ValueQ)in Lv.
   rewrite(argument_view_layout _ _ _ ValueT'),LayoutT in Tv;injection Tv as <-.
   rewrite(argument_view_layout _ _ _ ValueU'),Right in Uv;injection Uv as <-.
   exists value,lv;split;[exact Env|];split;[exact Lv|];split;[exact Dt|exact Du]. }
 pose proof(bound_linkb_sound _ _ _ _ _ _ _ _ _ _ _ Linked IdsA IdsB AttachA AttachB LinkLo)as LinkLo'.
 pose proof(bound_linkb_sound _ _ _ _ _ _ _ _ _ _ _ Linked IdsA IdsB AttachA AttachB LinkHi)as LinkHi'.
 pose proof(bound_linkb_sound _ _ _ _ _ _ _ _ _ _ _ Linked IdsA IdsB AttachA AttachB LinkSt)as LinkSt'.
 rewrite DescA in RunA;rewrite DescB,ShapeB in RunB.
 rewrite DescF,ShapeP,ShapeF,KeepShape,LowerF,UpperF,StepF,InductionF,ViewF,ValueF in RunF.
 pose proof(fused_region iw cfg context Context keep sigma rho
   (map fst paramsA++fusion_result_ids(sl_prefix A))(map fst paramsB++fusion_result_ids(sl_prefix B))
   (sl_body A)(sip_preB plan)(sip_postB plan)(sip_FA plan)(sip_FP plan)(sip_FQ plan)
   (sl_view A)(sl_value A)(sl_induction A)(sip_xB plan)(sip_TB plan)(sl_view B)(sl_value B)(sl_induction B)
   PrimA PrimPre PrimPost RenamedA RenamedPre RenamedPost InjectiveA InjectiveB Fresh StoredA ValueA OutputB OutputValue
   LinkIndex LinkValue(sl_prefix A)(sl_prefix B)(sip_PA plan)(sip_PB plan)(map fst paramsA)(map fst paramsB)
   (sl_lower A)(sl_upper A)(sl_step A)(sl_lower B)(sl_upper B)(sl_step B)eq_refl eq_refl
   PrimPrefixA PrimPrefixB LoadFreeA LoadFreeB RenamedPrefixA RenamedPrefixB LowerA UpperA StepA
   EA0 EB0 EF0 fuelA fuelB fuelF M0 MB0 valuesA valuesB valuesF finalA finalB finalF bT dT bU right
   ParamsA ParamsB LinkLo' LinkHi' LinkSt' EnvT EnvTB LayoutT OffsetT StridesT EnvU Right DistinctTU LoadsA LoadsB EquivB
   RunA RunB RunF)as Result.
 exists dT;split;[exact ArgT|exact Result].
Qed.

Fixpoint replace_nth (values:list nat) position value : list nat :=
 match values,position with
 | [],_=>[] | _::rest,O=>value::rest | head::rest,S position=>head::replace_nth rest position value end.
Lemma replace_nth_same : forall values position value,position<length values -> nth_error (replace_nth values position value) position=Some value.
Proof. induction values as[|h r IH];intros[|p]v B;cbn in *;try lia;[reflexivity|apply IH;lia]. Qed.
Lemma replace_nth_other : forall values position other value,other<>position ->
 nth_error (replace_nth values position value) other=nth_error values other.
Proof.
 induction values as[|h r IH];intros[|p][|o]v D;cbn;try reflexivity;[congruence|apply IH;lia].
Qed.

Definition same_index_inplace_checkb (paramsA paramsB paramsF:list (nat*runtime_type)) separations (linked:nat->nat->bool)
    (plan:same_index_plan) : bool :=
 let A:=sip_A plan in let B:=sip_B plan in let F:=sip_F plan in
 let idsA:=map fst paramsA in let idsB:=map fst paramsB in let idsF:=map fst paramsF in
 let sigma:=rename_of (sip_sigma plan) in let rho:=rename_of (sip_rho plan) in
 let topA:=idsA++fusion_result_ids (sl_prefix A) in let topB:=idsB++fusion_result_ids (sl_prefix B) in
 let suppA:=fusion_supportA topA (sl_body A) (sl_induction A) in
 let suppB:=fusion_supportB topB (sip_preB plan) (sip_postB plan) (sl_induction B) in
 (forallb fusion_primitiveb (sl_prefix A)) &&
 (forallb fusion_primitiveb (sl_prefix B)) &&
 (forallb fusion_primitiveb (sl_body A)) &&
 (forallb fusion_primitiveb (sip_preB plan)) &&
 (forallb fusion_primitiveb (sip_postB plan)) &&
 (nat_list_eqb (fusion_load_views (sl_prefix A)) []) &&
 (nat_list_eqb (fusion_load_views (sl_prefix B)) []) &&
 (Nat.eqb (length idsF) (length idsA+length idsB)) &&
 (nat_list_eqb (map sigma idsA) (firstn (length idsA) idsF)) &&
 (nat_list_eqb (map rho idsB) (skipn (length idsA) idsF) || nat_list_eqb (map rho idsB) (replace_nth (skipn (length idsA) idsF) (sip_positionTB plan) (sigma (sl_view A)))) &&
 (renamed_primitivesb topA sigma (sl_prefix A) (sip_PA plan)) &&
 (renamed_primitivesb topB rho (sl_prefix B) (sip_PB plan)) &&
 (renamed_primitivesb suppA sigma (sl_body A) (sip_FA plan)) &&
 (renamed_primitivesb suppB rho (sip_preB plan) (sip_FP plan)) &&
 (renamed_primitivesb (sip_xB plan::suppB) rho (sip_postB plan) (sip_FQ plan)) &&
 (instructions_eqb (sip_K plan) (keep_store false (sigma (sl_view A)) (sigma (sl_value A)) (sigma (sl_induction A)))) &&
 (Nat.eqb (sl_lower F) (sigma (sl_lower A))) &&
 (Nat.eqb (sl_upper F) (sigma (sl_upper A))) &&
 (Nat.eqb (sl_step F) (sigma (sl_step A))) &&
 (Nat.eqb (sl_induction F) (sigma (sl_induction A))) &&
 (Nat.eqb (sl_view F) (rho (sl_view B))) &&
 (Nat.eqb (sl_value F) (rho (sl_value B))) &&
 (Nat.eqb (rho (sl_induction B)) (sigma (sl_induction A))) &&
 (Nat.eqb (rho (sip_xB plan)) (sigma (sl_value A))) &&
 (scoped_injectiveb suppA sigma) &&
 (scoped_injectiveb (sip_xB plan::suppB) rho) &&
 (negb (memb (sip_xB plan) suppB)) &&
 (memb (sl_view A) topA) &&
 (memb (sl_value A) suppA) &&
 (memb (sl_view B) topB) &&
 (memb (sl_value B) (sip_xB plan::suppB)) &&
 (memb (sl_lower A) topA) &&
 (memb (sl_upper A) topA) &&
 (memb (sl_step A) topA) &&
 (bound_linkb idsA idsB (sl_prefix A) (sl_prefix B) linked (sl_lower A) (sl_lower B)) &&
 (bound_linkb idsA idsB (sl_prefix A) (sl_prefix B) linked (sl_upper A) (sl_upper B)) &&
 (bound_linkb idsA idsB (sl_prefix A) (sl_prefix B) linked (sl_step A) (sl_step B)) &&
 (rank_one_positionb paramsA (sl_view A) (sip_positionT plan)) &&
 (linked (sip_positionT plan) (sip_positionTB plan)) &&
 (option_nat_eqb (nth_error idsA (sip_positionT plan)) (Some (sl_view A))) &&
 (option_nat_eqb (nth_error idsB (sip_positionTB plan)) (Some (sip_TB plan))) &&
 (option_nat_eqb (nth_error idsB (sip_positionU plan)) (Some (sl_view B))) &&
 (forallb (fun view=>match find_position view idsA with Some p=>separatedb separations p (sip_positionT plan) && separatedb separations p (length idsA+sip_positionU plan) | None=>false end) (fusion_load_views (sl_body A))) &&
 (forallb (fun view=>match find_position view idsB with Some q=>separatedb separations (length idsA+q) (sip_positionT plan) && separatedb separations (length idsA+q) (length idsA+sip_positionU plan) | None=>false end) (fusion_load_views (sip_preB plan++sip_postB plan))) &&
 (Nat.eqb (sl_view B) (sip_TB plan)).
(** The in-place consumer: [B] stores its result into the intermediate itself ([U = T]); [F] stores [B]'s result
    at [T[i]] through [B]'s parameter and never stores [A]'s value. Relation: [bitwise/v1]. *)
Definition same_index_inplace_check paramsA bodyA paramsB bodyB paramsF bodyF separations linked : option same_index_plan :=
 match same_index_extract paramsA bodyA paramsB bodyB paramsF bodyF linked false with
 | Some plan=>if same_index_inplace_checkb paramsA paramsB paramsF separations linked plan then Some plan else None
 | None=>None end.

Theorem same_index_kernel_fusion_inplace : forall iw cfg context paramsA bodyA paramsB bodyB paramsF bodyF schemaA separations linked plan
 argsA argsB argumentsA argumentsB argumentsF entries fuelA fuelB fuelF M0 MB0 valuesA valuesB valuesF finalA finalB finalF,
 check_execution_context iw context=Returned tt ->
 same_index_inplace_check paramsA bodyA paramsB bodyB paramsF bodyF separations linked=Some plan ->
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
 exists view,argument_view argsA (sip_positionT plan)=Some view /\
   byte_memory_equiv finalB finalF.
Proof.
 intros iw cfg context paramsA bodyA paramsB bodyB paramsF bodyF schemaA separations linked plan
   argsA argsB argumentsA argumentsB argumentsF entries fuelA fuelB fuelF M0 MB0 valuesA valuesB valuesF finalA finalB finalF
   Context Check Linked IdsA IdsB IdsF AttachA AttachB AttachF ContractA Separated EquivB RunA RunB RunF.
 unfold same_index_inplace_check in Check.
 destruct(same_index_extract paramsA bodyA paramsB bodyB paramsF bodyF linked false)as[found|]eqn:Extract;[|discriminate].
 destruct(same_index_inplace_checkb paramsA paramsB paramsF separations linked found)eqn:Valid;[|discriminate].
 injection Check as Found;subst found.
 destruct(same_index_extract_sound _ _ _ _ _ _ _ _ _ Extract)as[DescA[DescB[DescF[ShapeB[ShapeP ShapeF]]]]].
 apply describe_store_loop_sound in DescA,DescB,DescF.
 unfold same_index_inplace_checkb in Valid;cbv beta zeta in Valid.
 repeat rewrite Bool.andb_true_iff in Valid.
 destruct Valid as [[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[PrimPrefixA PrimPrefixB] PrimA] PrimPre] PrimPost] LoadFreeA] LoadFreeB] LengthF] SigmaParams] RhoParams] RenamedPrefixA] RenamedPrefixB] RenamedA] RenamedPre] RenamedPost] KeepShape] LowerF] UpperF] StepF] InductionF] ViewF] ValueF] LinkIndex] LinkValue] InjectiveA] InjectiveB] LoadFresh] StoredA] ValueA] OutputB] OutputValue] LowerA] UpperA] StepA] LinkLo] LinkHi] LinkSt] RankT] LinkT] PosT] PosTB] PosU] SepLoadsA] SepLoadsB] InplaceB].
 apply renamed_primitivesb_sound in RenamedPrefixA,RenamedPrefixB,RenamedA,RenamedPre,RenamedPost.
 apply nat_list_eqb_spec in LoadFreeA,LoadFreeB,SigmaParams;apply Bool.orb_true_iff in RhoParams.
 apply Nat.eqb_eq in LengthF,LowerF,UpperF,StepF,InductionF,ViewF,ValueF,LinkIndex,LinkValue,InplaceB.
 apply instructions_eqb_sound in KeepShape.
 apply scoped_injectiveb_sound in InjectiveA,InjectiveB.
 apply Bool.negb_true_iff in LoadFresh.
 assert(Fresh:~In(sip_xB plan)(fusion_supportB(map fst paramsB++fusion_result_ids(sl_prefix(sip_B plan)))
   (sip_preB plan)(sip_postB plan)(sl_induction(sip_B plan)))).
 { intro Member;apply memb_complete in Member;rewrite Member in LoadFresh;discriminate. }
 apply memb_sound in StoredA,ValueA,OutputB,OutputValue,LowerA,UpperA,StepA.
 apply option_nat_eqb_sound in PosT,PosTB,PosU.
 set(A:=sip_A plan)in *;set(B:=sip_B plan)in *;set(F:=sip_F plan)in *.
 set(sigma:=rename_of(sip_sigma plan))in *;set(rho:=rename_of(sip_rho plan))in *.
 set(EA0:=argument_environment argumentsA);set(EB0:=argument_environment argumentsB);set(EF0:=argument_environment argumentsF).
 pose proof(attach_length _ _ _ AttachA)as LengthA;pose proof(attach_length _ _ _ AttachB)as LengthB.
 (* parameters *)
 assert(ParamsA:forall id,In id(map fst paramsA) -> EA0 id<>None /\ EA0 id=EF0(sigma id)).
 { intros id Member;apply In_nth_error in Member as[p Position].
   destruct(attach_lookup _ _ _ _ _ IdsA AttachA Position)as[value[Value Env]].
   assert(Bound:p<length(map fst paramsA)) by(apply nth_error_Some;congruence).
   assert(PositionF:nth_error(map fst paramsF)p=Some(sigma id)).
   { rewrite<-(firstn_skipn(length(map fst paramsA))(map fst paramsF)),nth_error_app1 by(rewrite length_firstn;lia).
     rewrite<-SigmaParams,nth_error_map,Position;reflexivity. }
   destruct(attach_lookup _ _ _ _ _ IdsF AttachF PositionF)as[value'[ValueF' EnvF]].
   rewrite nth_error_app1 in ValueF' by lia;rewrite Value in ValueF';injection ValueF' as <-.
   unfold EA0,EF0;rewrite Env,EnvF;split;[discriminate|reflexivity]. }
 assert(ParamsB:forall id,In id(map fst paramsB) -> EB0 id<>None /\ EB0 id=EF0(rho id)).
 { intros id Member;apply In_nth_error in Member as[q Position].
   destruct(attach_lookup _ _ _ _ _ IdsB AttachB Position)as[value[Value Env]].
   assert(Bound:q<length(map fst paramsB)) by(apply nth_error_Some;congruence).
   assert(Slot:nth_error(map fst paramsF)(length(map fst paramsA)+q)=Some(rho id) -> EB0 id<>None /\ EB0 id=EF0(rho id)).
   { intros PositionF;destruct(attach_lookup _ _ _ _ _ IdsF AttachF PositionF)as[value'[ValueF' EnvF]].
     rewrite nth_error_app2 in ValueF' by lia;rewrite LengthA in ValueF'.
     replace(length(map fst paramsA)+q-length(map fst paramsA))with q in ValueF' by lia.
     rewrite Value in ValueF';injection ValueF' as <-.
     unfold EB0,EF0;rewrite Env,EnvF;split;[discriminate|reflexivity]. }
   assert(Skip:forall x,nth_error(skipn(length(map fst paramsA))(map fst paramsF))q=Some x ->
     nth_error(map fst paramsF)(length(map fst paramsA)+q)=Some x).
   { intros x E;rewrite<-(firstn_skipn(length(map fst paramsA))(map fst paramsF)),nth_error_app2 by(rewrite length_firstn;lia).
     rewrite length_firstn,Nat.min_l by lia;replace(length(map fst paramsA)+q-length(map fst paramsA))with q by lia;exact E. }
   destruct RhoParams as[Exact|Single];apply nat_list_eqb_spec in Exact||apply nat_list_eqb_spec in Single.
   - apply Slot,Skip;rewrite<-Exact,nth_error_map,Position;reflexivity.
   - destruct(Nat.eq_dec q(sip_positionTB plan))as[->|Other].
     + rewrite PosTB in Position;injection Position as <-.
       assert(Rho:rho(sip_TB plan)=sigma(sl_view A)).
       { assert(L:nth_error(map rho(map fst paramsB))(sip_positionTB plan)=Some(rho(sip_TB plan))) by(rewrite nth_error_map,PosTB;reflexivity).
         rewrite Single,replace_nth_same in L by(rewrite length_skipn;lia);injection L as ->;reflexivity. }
       rewrite Rho.
       destruct(ParamsA(sl_view A)ltac:(eapply nth_error_In;exact PosT))as[_ SameA].
       destruct(attach_lookup _ _ _ _ _ IdsA AttachA PosT)as[valueA[ValA2 EnvA2]].
       rewrite(Linked _ _ LinkT),Value in ValA2;injection ValA2 as <-.
       unfold EB0;rewrite Env;split;[discriminate|];rewrite<-SameA;unfold EA0;rewrite EnvA2;reflexivity.
     + apply Slot,Skip;rewrite<-(replace_nth_other(skipn(length(map fst paramsA))(map fst paramsF))(sip_positionTB plan)q(sigma(sl_view A))Other),<-Single,nth_error_map,Position;reflexivity. }
 (* the intermediate and the output *)
 destruct(attach_lookup _ _ _ _ _ IdsA AttachA PosT)as[bT[ValueT EnvT]].
 destruct(attach_lookup _ _ _ _ _ IdsB AttachB PosTB)as[bT'[ValueTB EnvTB]].
 rewrite<-(Linked _ _ LinkT),ValueT in ValueTB;injection ValueTB as <-.
 unfold rank_one_positionb in RankT.
 destruct(find_iteration_view paramsA(sl_view A))as[[[found width]extent]|]eqn:View;[|discriminate].
 apply Nat.eqb_eq in RankT;subst found.
 destruct(find_iteration_view_sound _ _ _ _ _ View)as[ty[ParamTy Shape]].
 assert(Signature:nth_error(map snd paramsA)(sip_positionT plan)=Some ty) by(rewrite nth_error_map,ParamTy;reflexivity).
 assert(Layout:exists dT,runtime_view_layout bT=Some dT /\ argument_view argsA(sip_positionT plan)=Some dT /\
   view_offset dT=0%Z /\ view_strides dT=[1%Z]).
 { destruct(iteration_view_shape_sound _ _ _ Shape)as[->|[format ->]].
   - destruct(input_contract_rank_one_view _ _ _ _ _ _ _ _ _ _ ContractA Signature ValueT)
       as[view[allocation[->[Arg[_[_[_[_[_[_[Off[_ Str]]]]]]]]]]]].
     exists view;split;[reflexivity|];split;[exact Arg|];split;[exact Off|exact Str].
   - destruct(input_contract_rank_one_floating_view _ _ _ _ _ _ _ _ _ _ _ ContractA Signature ValueT)
       as[view[allocation[->[Arg[_[_[_[_[_[_[Off[_[Str _]]]]]]]]]]]]].
     exists view;split;[reflexivity|];split;[exact Arg|];split;[exact Off|exact Str]. }
 destruct Layout as[dT[LayoutT[ArgT[OffsetT StridesT]]]].
 assert(ValueT':nth_error(argsA++argsB)(sip_positionT plan)=Some bT).
 { rewrite nth_error_app1 by(eapply nth_error_bound;exact ValueT);exact ValueT. }
 assert(LoadsA:loads_outside(sl_body A)EA0(view_allocation dT)(view_allocation dT)).
 { intros view Member;rewrite forallb_forall in SepLoadsA;specialize(SepLoadsA view Member).
   destruct(find_position view(map fst paramsA))as[p|]eqn:Find;[|discriminate].
   apply Bool.andb_true_iff in SepLoadsA as[SepT _];apply find_position_sound in Find.
   destruct(attach_lookup _ _ _ _ _ IdsA AttachA Find)as[value[Value Env]].
   destruct(separatedb_sound _ _ _ _ Separated SepT)as[lv[tv[Lv[Tv Dt]]]].
   assert(ValueP:nth_error(argsA++argsB)p=Some value) by(rewrite nth_error_app1 by(eapply nth_error_bound;exact Value);exact Value).
   rewrite(argument_view_layout _ _ _ ValueP)in Lv.
   rewrite(argument_view_layout _ _ _ ValueT'),LayoutT in Tv;injection Tv as <-.
   exists value,lv;split;[exact Env|];split;[exact Lv|];split;[exact Dt|exact Dt]. }
 assert(LoadsB:loads_outside(sip_preB plan++sip_postB plan)EB0(view_allocation dT)(view_allocation dT)).
 { intros view Member;rewrite forallb_forall in SepLoadsB;specialize(SepLoadsB view Member).
   destruct(find_position view(map fst paramsB))as[q|]eqn:Find;[|discriminate].
   apply Bool.andb_true_iff in SepLoadsB as[SepT _];apply find_position_sound in Find.
   destruct(attach_lookup _ _ _ _ _ IdsB AttachB Find)as[value[Value Env]].
   destruct(separatedb_sound _ _ _ _ Separated SepT)as[lv[tv[Lv[Tv Dt]]]].
   assert(ValueQ:nth_error(argsA++argsB)(length(map fst paramsA)+q)=Some value).
   { rewrite nth_error_app2 by lia;rewrite LengthA.
     replace(length(map fst paramsA)+q-length(map fst paramsA))with q by lia;exact Value. }
   rewrite(argument_view_layout _ _ _ ValueQ)in Lv.
   rewrite(argument_view_layout _ _ _ ValueT'),LayoutT in Tv;injection Tv as <-.
   exists value,lv;split;[exact Env|];split;[exact Lv|];split;[exact Dt|exact Dt]. }
 pose proof(bound_linkb_sound _ _ _ _ _ _ _ _ _ _ _ Linked IdsA IdsB AttachA AttachB LinkLo)as LinkLo'.
 pose proof(bound_linkb_sound _ _ _ _ _ _ _ _ _ _ _ Linked IdsA IdsB AttachA AttachB LinkHi)as LinkHi'.
 pose proof(bound_linkb_sound _ _ _ _ _ _ _ _ _ _ _ Linked IdsA IdsB AttachA AttachB LinkSt)as LinkSt'.
 rewrite DescA in RunA;rewrite DescB,ShapeB in RunB.
 rewrite DescF,ShapeP,ShapeF,KeepShape,LowerF,UpperF,StepF,InductionF,ViewF,ValueF in RunF.
 pose proof(fused_region_inplace iw cfg context Context false sigma rho
   (map fst paramsA++fusion_result_ids(sl_prefix A))(map fst paramsB++fusion_result_ids(sl_prefix B))
   (sl_body A)(sip_preB plan)(sip_postB plan)(sip_FA plan)(sip_FP plan)(sip_FQ plan)
   (sl_view A)(sl_value A)(sl_induction A)(sip_xB plan)(sip_TB plan)(sl_view B)(sl_value B)(sl_induction B)
   PrimA PrimPre PrimPost RenamedA RenamedPre RenamedPost InjectiveA InjectiveB Fresh StoredA ValueA OutputB OutputValue
   LinkIndex LinkValue(sl_prefix A)(sl_prefix B)(sip_PA plan)(sip_PB plan)(map fst paramsA)(map fst paramsB)
   (sl_lower A)(sl_upper A)(sl_step A)(sl_lower B)(sl_upper B)(sl_step B)eq_refl eq_refl
   PrimPrefixA PrimPrefixB LoadFreeA LoadFreeB RenamedPrefixA RenamedPrefixB LowerA UpperA StepA
   EA0 EB0 EF0 fuelA fuelB fuelF M0 MB0 valuesA valuesB valuesF finalA finalB finalF bT dT
   eq_refl InplaceB ParamsA ParamsB LinkLo' LinkHi' LinkSt' EnvT EnvTB LayoutT OffsetT StridesT LoadsA LoadsB EquivB
   RunA RunB RunF)as Result.
 exists dT;split;[exact ArgT|exact Result].
Qed.

(** ** The fourth relation: a body reads its own output view at its own index. *)
Definition load_pairs (instructions:list structured_instruction) :=
 flat_map (fun instruction=>match instruction with LoadInstruction _ view indices=>[(view,indices)] | _=>[] end) instructions.
Lemma load_pairs_member : forall instructions result view indices,
 In (LoadInstruction result view indices) instructions -> In (view,indices) (load_pairs instructions).
Proof.
 intros instructions result view indices Member;unfold load_pairs;apply in_flat_map;exists(LoadInstruction result view indices).
 split;[exact Member|left;reflexivity].
Qed.
Lemma load_view_member : forall instructions result view indices,
 In (LoadInstruction result view indices) instructions -> In view (fusion_load_views instructions).
Proof.
 intros instructions result view indices Member;unfold fusion_load_views;apply in_flat_map.
 exists(LoadInstruction result view indices);split;[exact Member|left;reflexivity].
Qed.
Definition self_loadb self index (pair:nat*list nat) := Nat.eqb (fst pair) self && nat_list_eqb (snd pair) [index].
Lemma self_loadb_sound : forall self index view indices,self_loadb self index (view,indices)=true -> view=self /\ indices=[index].
Proof.
 intros self index view indices H;unfold self_loadb in H;cbn in H;apply Bool.andb_true_iff in H as[V I].
 apply Nat.eqb_eq in V;apply nat_list_eqb_spec in I;auto.
Qed.

Definition same_index_inplace_self_checkb (paramsA paramsB paramsF:list (nat*runtime_type)) separations (linked:nat->nat->bool)
    (plan:same_index_plan) : bool :=
 let A:=sip_A plan in let B:=sip_B plan in let F:=sip_F plan in
 let idsA:=map fst paramsA in let idsB:=map fst paramsB in let idsF:=map fst paramsF in
 let sigma:=rename_of (sip_sigma plan) in let rho:=rename_of (sip_rho plan) in
 let topA:=idsA++fusion_result_ids (sl_prefix A) in let topB:=idsB++fusion_result_ids (sl_prefix B) in
 let suppA:=fusion_supportA topA (sl_body A) (sl_induction A) in
 let suppB:=fusion_supportB topB (sip_preB plan) (sip_postB plan) (sl_induction B) in
 (forallb fusion_primitiveb (sl_prefix A)) &&
 (forallb fusion_primitiveb (sl_prefix B)) &&
 (forallb fusion_primitiveb (sl_body A)) &&
 (forallb fusion_primitiveb (sip_preB plan)) &&
 (forallb fusion_primitiveb (sip_postB plan)) &&
 (nat_list_eqb (fusion_load_views (sl_prefix A)) []) &&
 (nat_list_eqb (fusion_load_views (sl_prefix B)) []) &&
 (Nat.eqb (length idsF) (length idsA+length idsB)) &&
 (nat_list_eqb (map sigma idsA) (firstn (length idsA) idsF)) &&
 (nat_list_eqb (map rho idsB) (skipn (length idsA) idsF) || nat_list_eqb (map rho idsB) (replace_nth (skipn (length idsA) idsF) (sip_positionTB plan) (sigma (sl_view A)))) &&
 (renamed_primitivesb topA sigma (sl_prefix A) (sip_PA plan)) &&
 (renamed_primitivesb topB rho (sl_prefix B) (sip_PB plan)) &&
 (renamed_primitivesb suppA sigma (sl_body A) (sip_FA plan)) &&
 (renamed_primitivesb suppB rho (sip_preB plan) (sip_FP plan)) &&
 (renamed_primitivesb (sip_xB plan::suppB) rho (sip_postB plan) (sip_FQ plan)) &&
 (instructions_eqb (sip_K plan) (keep_store false (sigma (sl_view A)) (sigma (sl_value A)) (sigma (sl_induction A)))) &&
 (Nat.eqb (sl_lower F) (sigma (sl_lower A))) &&
 (Nat.eqb (sl_upper F) (sigma (sl_upper A))) &&
 (Nat.eqb (sl_step F) (sigma (sl_step A))) &&
 (Nat.eqb (sl_induction F) (sigma (sl_induction A))) &&
 (Nat.eqb (sl_view F) (rho (sl_view B))) &&
 (Nat.eqb (sl_value F) (rho (sl_value B))) &&
 (Nat.eqb (rho (sl_induction B)) (sigma (sl_induction A))) &&
 (Nat.eqb (rho (sip_xB plan)) (sigma (sl_value A))) &&
 (scoped_injectiveb suppA sigma) &&
 (scoped_injectiveb (sip_xB plan::suppB) rho) &&
 (negb (memb (sip_xB plan) suppB)) &&
 (memb (sl_view A) topA) &&
 (memb (sl_value A) suppA) &&
 (memb (sl_view B) topB) &&
 (memb (sl_value B) (sip_xB plan::suppB)) &&
 (memb (sl_lower A) topA) &&
 (memb (sl_upper A) topA) &&
 (memb (sl_step A) topA) &&
 (bound_linkb idsA idsB (sl_prefix A) (sl_prefix B) linked (sl_lower A) (sl_lower B)) &&
 (bound_linkb idsA idsB (sl_prefix A) (sl_prefix B) linked (sl_upper A) (sl_upper B)) &&
 (bound_linkb idsA idsB (sl_prefix A) (sl_prefix B) linked (sl_step A) (sl_step B)) &&
 (rank_one_positionb paramsA (sl_view A) (sip_positionT plan)) &&
 (linked (sip_positionT plan) (sip_positionTB plan)) &&
 (option_nat_eqb (nth_error idsA (sip_positionT plan)) (Some (sl_view A))) &&
 (option_nat_eqb (nth_error idsB (sip_positionTB plan)) (Some (sip_TB plan))) &&
 (option_nat_eqb (nth_error idsB (sip_positionU plan)) (Some (sl_view B))) &&
 (forallb (fun pair=>self_loadb (sl_view A) (sl_induction A) pair || match find_position (fst pair) idsA with Some p=>separatedb separations p (sip_positionT plan) && separatedb separations p (length idsA+sip_positionU plan) | None=>false end) (load_pairs (sl_body A))) &&
 (forallb (fun view=>match find_position view idsB with Some q=>separatedb separations (length idsA+q) (sip_positionT plan) && separatedb separations (length idsA+q) (length idsA+sip_positionU plan) | None=>false end) (fusion_load_views (sip_preB plan++sip_postB plan))) &&
 (Nat.eqb (sl_view B) (sip_TB plan)).
(** In place, the producer may read the intermediate at its own index (an in-place producer such as [add_]). *)
Definition same_index_inplace_self_check paramsA bodyA paramsB bodyB paramsF bodyF separations linked : option same_index_plan :=
 match same_index_extract paramsA bodyA paramsB bodyB paramsF bodyF linked false with
 | Some plan=>if same_index_inplace_self_checkb paramsA paramsB paramsF separations linked plan then Some plan else None
 | None=>None end.
Definition same_index_drop_self_checkb (paramsA paramsB paramsF:list (nat*runtime_type)) separations (linked:nat->nat->bool)
    (plan:same_index_plan) : bool :=
 let A:=sip_A plan in let B:=sip_B plan in let F:=sip_F plan in
 let idsA:=map fst paramsA in let idsB:=map fst paramsB in let idsF:=map fst paramsF in
 let sigma:=rename_of (sip_sigma plan) in let rho:=rename_of (sip_rho plan) in
 let topA:=idsA++fusion_result_ids (sl_prefix A) in let topB:=idsB++fusion_result_ids (sl_prefix B) in
 let suppA:=fusion_supportA topA (sl_body A) (sl_induction A) in
 let suppB:=fusion_supportB topB (sip_preB plan) (sip_postB plan) (sl_induction B) in
 (forallb fusion_primitiveb (sl_prefix A)) &&
 (forallb fusion_primitiveb (sl_prefix B)) &&
 (forallb fusion_primitiveb (sl_body A)) &&
 (forallb fusion_primitiveb (sip_preB plan)) &&
 (forallb fusion_primitiveb (sip_postB plan)) &&
 (nat_list_eqb (fusion_load_views (sl_prefix A)) []) &&
 (nat_list_eqb (fusion_load_views (sl_prefix B)) []) &&
 (Nat.eqb (length idsF) (length idsA+length idsB)) &&
 (nat_list_eqb (map sigma idsA) (firstn (length idsA) idsF)) &&
 (nat_list_eqb (map rho idsB) (skipn (length idsA) idsF)) &&
 (renamed_primitivesb topA sigma (sl_prefix A) (sip_PA plan)) &&
 (renamed_primitivesb topB rho (sl_prefix B) (sip_PB plan)) &&
 (renamed_primitivesb suppA sigma (sl_body A) (sip_FA plan)) &&
 (renamed_primitivesb suppB rho (sip_preB plan) (sip_FP plan)) &&
 (renamed_primitivesb (sip_xB plan::suppB) rho (sip_postB plan) (sip_FQ plan)) &&
 (instructions_eqb (sip_K plan) (keep_store false (sigma (sl_view A)) (sigma (sl_value A)) (sigma (sl_induction A)))) &&
 (Nat.eqb (sl_lower F) (sigma (sl_lower A))) &&
 (Nat.eqb (sl_upper F) (sigma (sl_upper A))) &&
 (Nat.eqb (sl_step F) (sigma (sl_step A))) &&
 (Nat.eqb (sl_induction F) (sigma (sl_induction A))) &&
 (Nat.eqb (sl_view F) (rho (sl_view B))) &&
 (Nat.eqb (sl_value F) (rho (sl_value B))) &&
 (Nat.eqb (rho (sl_induction B)) (sigma (sl_induction A))) &&
 (Nat.eqb (rho (sip_xB plan)) (sigma (sl_value A))) &&
 (scoped_injectiveb suppA sigma) &&
 (scoped_injectiveb (sip_xB plan::suppB) rho) &&
 (negb (memb (sip_xB plan) suppB)) &&
 (memb (sl_view A) topA) &&
 (memb (sl_value A) suppA) &&
 (memb (sl_view B) topB) &&
 (memb (sl_value B) (sip_xB plan::suppB)) &&
 (memb (sl_lower A) topA) &&
 (memb (sl_upper A) topA) &&
 (memb (sl_step A) topA) &&
 (bound_linkb idsA idsB (sl_prefix A) (sl_prefix B) linked (sl_lower A) (sl_lower B)) &&
 (bound_linkb idsA idsB (sl_prefix A) (sl_prefix B) linked (sl_upper A) (sl_upper B)) &&
 (bound_linkb idsA idsB (sl_prefix A) (sl_prefix B) linked (sl_step A) (sl_step B)) &&
 (rank_one_positionb paramsA (sl_view A) (sip_positionT plan)) &&
 (linked (sip_positionT plan) (sip_positionTB plan)) &&
 (option_nat_eqb (nth_error idsA (sip_positionT plan)) (Some (sl_view A))) &&
 (option_nat_eqb (nth_error idsB (sip_positionTB plan)) (Some (sip_TB plan))) &&
 (option_nat_eqb (nth_error idsB (sip_positionU plan)) (Some (sl_view B))) &&
 (separatedb separations (sip_positionT plan) (length idsA+sip_positionU plan)) &&
 (forallb (fun pair=>self_loadb (sl_view A) (sl_induction A) pair || match find_position (fst pair) idsA with Some p=>separatedb separations p (sip_positionT plan) && separatedb separations p (length idsA+sip_positionU plan) | None=>false end) (load_pairs (sl_body A))) &&
 (forallb (fun pair=>self_loadb (sl_view B) (sl_induction B) pair || match find_position (fst pair) idsB with Some q=>separatedb separations (length idsA+q) (sip_positionT plan) && separatedb separations (length idsA+q) (length idsA+sip_positionU plan) | None=>false end) (load_pairs (sip_preB plan++sip_postB plan))) &&
 (rank_one_positionb paramsB (sl_view B) (sip_positionU plan)).
(** Dropping the intermediate, the consumer may read its own output at its own index ([add_] into the residual). *)
Definition same_index_drop_self_check paramsA bodyA paramsB bodyB paramsF bodyF separations linked : option same_index_plan :=
 match same_index_extract paramsA bodyA paramsB bodyB paramsF bodyF linked false with
 | Some plan=>if same_index_drop_self_checkb paramsA paramsB paramsF separations linked plan then Some plan else None
 | None=>None end.

Theorem same_index_kernel_fusion_inplace_self : forall iw cfg context paramsA bodyA paramsB bodyB paramsF bodyF schemaA separations linked plan
 argsA argsB argumentsA argumentsB argumentsF entries fuelA fuelB fuelF M0 MB0 valuesA valuesB valuesF finalA finalB finalF,
 check_execution_context iw context=Returned tt ->
 same_index_inplace_self_check paramsA bodyA paramsB bodyB paramsF bodyF separations linked=Some plan ->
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
 exists view,argument_view argsA (sip_positionT plan)=Some view /\
   byte_memory_equiv finalB finalF.
Proof.
 intros iw cfg context paramsA bodyA paramsB bodyB paramsF bodyF schemaA separations linked plan
   argsA argsB argumentsA argumentsB argumentsF entries fuelA fuelB fuelF M0 MB0 valuesA valuesB valuesF finalA finalB finalF
   Context Check Linked IdsA IdsB IdsF AttachA AttachB AttachF ContractA Separated EquivB RunA RunB RunF.
 unfold same_index_inplace_self_check in Check.
 destruct(same_index_extract paramsA bodyA paramsB bodyB paramsF bodyF linked false)as[found|]eqn:Extract;[|discriminate].
 destruct(same_index_inplace_self_checkb paramsA paramsB paramsF separations linked found)eqn:Valid;[|discriminate].
 injection Check as Found;subst found.
 destruct(same_index_extract_sound _ _ _ _ _ _ _ _ _ Extract)as[DescA[DescB[DescF[ShapeB[ShapeP ShapeF]]]]].
 apply describe_store_loop_sound in DescA,DescB,DescF.
 unfold same_index_inplace_self_checkb in Valid;cbv beta zeta in Valid.
 repeat rewrite Bool.andb_true_iff in Valid.
 destruct Valid as [[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[PrimPrefixA PrimPrefixB] PrimA] PrimPre] PrimPost] LoadFreeA] LoadFreeB] LengthF] SigmaParams] RhoParams] RenamedPrefixA] RenamedPrefixB] RenamedA] RenamedPre] RenamedPost] KeepShape] LowerF] UpperF] StepF] InductionF] ViewF] ValueF] LinkIndex] LinkValue] InjectiveA] InjectiveB] LoadFresh] StoredA] ValueA] OutputB] OutputValue] LowerA] UpperA] StepA] LinkLo] LinkHi] LinkSt] RankT] LinkT] PosT] PosTB] PosU] SepLoadsA] SepLoadsB] InplaceB].
 apply renamed_primitivesb_sound in RenamedPrefixA,RenamedPrefixB,RenamedA,RenamedPre,RenamedPost.
 apply nat_list_eqb_spec in LoadFreeA,LoadFreeB,SigmaParams;apply Bool.orb_true_iff in RhoParams.
 apply Nat.eqb_eq in LengthF,LowerF,UpperF,StepF,InductionF,ViewF,ValueF,LinkIndex,LinkValue,InplaceB.
 apply instructions_eqb_sound in KeepShape.
 apply scoped_injectiveb_sound in InjectiveA,InjectiveB.
 apply Bool.negb_true_iff in LoadFresh.
 assert(Fresh:~In(sip_xB plan)(fusion_supportB(map fst paramsB++fusion_result_ids(sl_prefix(sip_B plan)))
   (sip_preB plan)(sip_postB plan)(sl_induction(sip_B plan)))).
 { intro Member;apply memb_complete in Member;rewrite Member in LoadFresh;discriminate. }
 apply memb_sound in StoredA,ValueA,OutputB,OutputValue,LowerA,UpperA,StepA.
 apply option_nat_eqb_sound in PosT,PosTB,PosU.
 set(A:=sip_A plan)in *;set(B:=sip_B plan)in *;set(F:=sip_F plan)in *.
 set(sigma:=rename_of(sip_sigma plan))in *;set(rho:=rename_of(sip_rho plan))in *.
 set(EA0:=argument_environment argumentsA);set(EB0:=argument_environment argumentsB);set(EF0:=argument_environment argumentsF).
 pose proof(attach_length _ _ _ AttachA)as LengthA;pose proof(attach_length _ _ _ AttachB)as LengthB.
 (* parameters *)
 assert(ParamsA:forall id,In id(map fst paramsA) -> EA0 id<>None /\ EA0 id=EF0(sigma id)).
 { intros id Member;apply In_nth_error in Member as[p Position].
   destruct(attach_lookup _ _ _ _ _ IdsA AttachA Position)as[value[Value Env]].
   assert(Bound:p<length(map fst paramsA)) by(apply nth_error_Some;congruence).
   assert(PositionF:nth_error(map fst paramsF)p=Some(sigma id)).
   { rewrite<-(firstn_skipn(length(map fst paramsA))(map fst paramsF)),nth_error_app1 by(rewrite length_firstn;lia).
     rewrite<-SigmaParams,nth_error_map,Position;reflexivity. }
   destruct(attach_lookup _ _ _ _ _ IdsF AttachF PositionF)as[value'[ValueF' EnvF]].
   rewrite nth_error_app1 in ValueF' by lia;rewrite Value in ValueF';injection ValueF' as <-.
   unfold EA0,EF0;rewrite Env,EnvF;split;[discriminate|reflexivity]. }
 assert(ParamsB:forall id,In id(map fst paramsB) -> EB0 id<>None /\ EB0 id=EF0(rho id)).
 { intros id Member;apply In_nth_error in Member as[q Position].
   destruct(attach_lookup _ _ _ _ _ IdsB AttachB Position)as[value[Value Env]].
   assert(Bound:q<length(map fst paramsB)) by(apply nth_error_Some;congruence).
   assert(Slot:nth_error(map fst paramsF)(length(map fst paramsA)+q)=Some(rho id) -> EB0 id<>None /\ EB0 id=EF0(rho id)).
   { intros PositionF;destruct(attach_lookup _ _ _ _ _ IdsF AttachF PositionF)as[value'[ValueF' EnvF]].
     rewrite nth_error_app2 in ValueF' by lia;rewrite LengthA in ValueF'.
     replace(length(map fst paramsA)+q-length(map fst paramsA))with q in ValueF' by lia.
     rewrite Value in ValueF';injection ValueF' as <-.
     unfold EB0,EF0;rewrite Env,EnvF;split;[discriminate|reflexivity]. }
   assert(Skip:forall x,nth_error(skipn(length(map fst paramsA))(map fst paramsF))q=Some x ->
     nth_error(map fst paramsF)(length(map fst paramsA)+q)=Some x).
   { intros x E;rewrite<-(firstn_skipn(length(map fst paramsA))(map fst paramsF)),nth_error_app2 by(rewrite length_firstn;lia).
     rewrite length_firstn,Nat.min_l by lia;replace(length(map fst paramsA)+q-length(map fst paramsA))with q by lia;exact E. }
   destruct RhoParams as[Exact|Single];apply nat_list_eqb_spec in Exact||apply nat_list_eqb_spec in Single.
   - apply Slot,Skip;rewrite<-Exact,nth_error_map,Position;reflexivity.
   - destruct(Nat.eq_dec q(sip_positionTB plan))as[->|Other].
     + rewrite PosTB in Position;injection Position as <-.
       assert(Rho:rho(sip_TB plan)=sigma(sl_view A)).
       { assert(L:nth_error(map rho(map fst paramsB))(sip_positionTB plan)=Some(rho(sip_TB plan))) by(rewrite nth_error_map,PosTB;reflexivity).
         rewrite Single,replace_nth_same in L by(rewrite length_skipn;lia);injection L as ->;reflexivity. }
       rewrite Rho.
       destruct(ParamsA(sl_view A)ltac:(eapply nth_error_In;exact PosT))as[_ SameA].
       destruct(attach_lookup _ _ _ _ _ IdsA AttachA PosT)as[valueA[ValA2 EnvA2]].
       rewrite(Linked _ _ LinkT),Value in ValA2;injection ValA2 as <-.
       unfold EB0;rewrite Env;split;[discriminate|];rewrite<-SameA;unfold EA0;rewrite EnvA2;reflexivity.
     + apply Slot,Skip;rewrite<-(replace_nth_other(skipn(length(map fst paramsA))(map fst paramsF))(sip_positionTB plan)q(sigma(sl_view A))Other),<-Single,nth_error_map,Position;reflexivity. }
 (* the intermediate and the output *)
 destruct(attach_lookup _ _ _ _ _ IdsA AttachA PosT)as[bT[ValueT EnvT]].
 destruct(attach_lookup _ _ _ _ _ IdsB AttachB PosTB)as[bT'[ValueTB EnvTB]].
 rewrite<-(Linked _ _ LinkT),ValueT in ValueTB;injection ValueTB as <-.
 unfold rank_one_positionb in RankT.
 destruct(find_iteration_view paramsA(sl_view A))as[[[found width]extent]|]eqn:View;[|discriminate].
 apply Nat.eqb_eq in RankT;subst found.
 destruct(find_iteration_view_sound _ _ _ _ _ View)as[ty[ParamTy Shape]].
 assert(Signature:nth_error(map snd paramsA)(sip_positionT plan)=Some ty) by(rewrite nth_error_map,ParamTy;reflexivity).
 assert(Layout:exists dT,runtime_view_layout bT=Some dT /\ argument_view argsA(sip_positionT plan)=Some dT /\
   view_offset dT=0%Z /\ view_strides dT=[1%Z]).
 { destruct(iteration_view_shape_sound _ _ _ Shape)as[->|[format ->]].
   - destruct(input_contract_rank_one_view _ _ _ _ _ _ _ _ _ _ ContractA Signature ValueT)
       as[view[allocation[->[Arg[_[_[_[_[_[_[Off[_ Str]]]]]]]]]]]].
     exists view;split;[reflexivity|];split;[exact Arg|];split;[exact Off|exact Str].
   - destruct(input_contract_rank_one_floating_view _ _ _ _ _ _ _ _ _ _ _ ContractA Signature ValueT)
       as[view[allocation[->[Arg[_[_[_[_[_[_[Off[_[Str _]]]]]]]]]]]]].
     exists view;split;[reflexivity|];split;[exact Arg|];split;[exact Off|exact Str]. }
 destruct Layout as[dT[LayoutT[ArgT[OffsetT StridesT]]]].
 assert(ValueT':nth_error(argsA++argsB)(sip_positionT plan)=Some bT).
 { rewrite nth_error_app1 by(eapply nth_error_bound;exact ValueT);exact ValueT. }
 assert(LoadsA:loads_outside_self true(sl_body A)EA0(view_allocation dT)(view_allocation dT)(sl_view A)(sl_induction A)).
 { intros result view indices Member;pose proof(load_pairs_member _ _ _ _ Member)as Pair.
   rewrite forallb_forall in SepLoadsA;specialize(SepLoadsA _ Pair);cbn[fst snd]in SepLoadsA.
   destruct(self_loadb(sl_view A)(sl_induction A)(view,indices))eqn:Self.
   - apply self_loadb_sound in Self as[-> ->];exists bT,dT;split;[exact EnvT|];split;[exact LayoutT|right;auto].
   - cbn[orb]in SepLoadsA.
   destruct(find_position view(map fst paramsA))as[p|]eqn:Find;[|discriminate].
   apply Bool.andb_true_iff in SepLoadsA as[SepT _];apply find_position_sound in Find.
   destruct(attach_lookup _ _ _ _ _ IdsA AttachA Find)as[value[Value Env]].
   destruct(separatedb_sound _ _ _ _ Separated SepT)as[lv[tv[Lv[Tv Dt]]]].
   assert(ValueP:nth_error(argsA++argsB)p=Some value) by(rewrite nth_error_app1 by(eapply nth_error_bound;exact Value);exact Value).
   rewrite(argument_view_layout _ _ _ ValueP)in Lv.
   rewrite(argument_view_layout _ _ _ ValueT'),LayoutT in Tv;injection Tv as <-.
   exists value,lv;split;[exact Env|];split;[exact Lv|];left;split;[exact Dt|exact Dt]. }
 assert(LoadsB:loads_outside_self false(sip_preB plan++sip_postB plan)EB0(view_allocation dT)(view_allocation dT)(sl_view B)(sl_induction B)).
 { intros result view indices Member;apply load_view_member in Member;rewrite forallb_forall in SepLoadsB;specialize(SepLoadsB view Member).
   destruct(find_position view(map fst paramsB))as[q|]eqn:Find;[|discriminate].
   apply Bool.andb_true_iff in SepLoadsB as[SepT _];apply find_position_sound in Find.
   destruct(attach_lookup _ _ _ _ _ IdsB AttachB Find)as[value[Value Env]].
   destruct(separatedb_sound _ _ _ _ Separated SepT)as[lv[tv[Lv[Tv Dt]]]].
   assert(ValueQ:nth_error(argsA++argsB)(length(map fst paramsA)+q)=Some value).
   { rewrite nth_error_app2 by lia;rewrite LengthA.
     replace(length(map fst paramsA)+q-length(map fst paramsA))with q by lia;exact Value. }
   rewrite(argument_view_layout _ _ _ ValueQ)in Lv.
   rewrite(argument_view_layout _ _ _ ValueT'),LayoutT in Tv;injection Tv as <-.
   exists value,lv;split;[exact Env|];split;[exact Lv|];left;split;[exact Dt|exact Dt]. }
 pose proof(bound_linkb_sound _ _ _ _ _ _ _ _ _ _ _ Linked IdsA IdsB AttachA AttachB LinkLo)as LinkLo'.
 pose proof(bound_linkb_sound _ _ _ _ _ _ _ _ _ _ _ Linked IdsA IdsB AttachA AttachB LinkHi)as LinkHi'.
 pose proof(bound_linkb_sound _ _ _ _ _ _ _ _ _ _ _ Linked IdsA IdsB AttachA AttachB LinkSt)as LinkSt'.
 rewrite DescA in RunA;rewrite DescB,ShapeB in RunB.
 rewrite DescF,ShapeP,ShapeF,KeepShape,LowerF,UpperF,StepF,InductionF,ViewF,ValueF in RunF.
 pose proof(fused_region_inplace_self iw cfg context Context false sigma rho
   (map fst paramsA++fusion_result_ids(sl_prefix A))(map fst paramsB++fusion_result_ids(sl_prefix B))
   (sl_body A)(sip_preB plan)(sip_postB plan)(sip_FA plan)(sip_FP plan)(sip_FQ plan)
   (sl_view A)(sl_value A)(sl_induction A)(sip_xB plan)(sip_TB plan)(sl_view B)(sl_value B)(sl_induction B)
   PrimA PrimPre PrimPost RenamedA RenamedPre RenamedPost InjectiveA InjectiveB Fresh StoredA ValueA OutputB OutputValue
   LinkIndex LinkValue(sl_prefix A)(sl_prefix B)(sip_PA plan)(sip_PB plan)(map fst paramsA)(map fst paramsB)
   (sl_lower A)(sl_upper A)(sl_step A)(sl_lower B)(sl_upper B)(sl_step B)eq_refl eq_refl
   PrimPrefixA PrimPrefixB LoadFreeA LoadFreeB RenamedPrefixA RenamedPrefixB LowerA UpperA StepA
   EA0 EB0 EF0 fuelA fuelB fuelF M0 MB0 valuesA valuesB valuesF finalA finalB finalF bT dT
   eq_refl InplaceB ParamsA ParamsB LinkLo' LinkHi' LinkSt' EnvT EnvTB LayoutT OffsetT StridesT LoadsA LoadsB EquivB
   RunA RunB RunF)as Result.
 exists dT;split;[exact ArgT|exact Result].
Qed.

Theorem same_index_kernel_fusion_drop_self : forall iw cfg context paramsA bodyA paramsB bodyB paramsF bodyF schemaA schemaB entriesB separations linked plan
 argsA argsB argumentsA argumentsB argumentsF entries fuelA fuelB fuelF M0 MB0 valuesA valuesB valuesF finalA finalB finalF,
 check_execution_context iw context=Returned tt ->
 same_index_drop_self_check paramsA bodyA paramsB bodyB paramsF bodyF separations linked=Some plan ->
 (forall p q,linked p q=true -> nth_error argsA p=nth_error argsB q) ->
 NoDup (map fst paramsA) -> NoDup (map fst paramsB) -> NoDup (map fst paramsF) ->
 attach_arguments paramsA argsA=Returned argumentsA -> attach_arguments paramsB argsB=Returned argumentsB ->
 attach_arguments paramsF (argsA++argsB)=Returned argumentsF ->
 input_contract_valid iw cfg (map snd paramsA) schemaA argsA entries ->
 input_contract_valid iw cfg (map snd paramsB) schemaB argsB entriesB ->
 Forall (argument_separation (argsA++argsB)) separations ->
 byte_memory_equiv MB0 finalA ->
 eval_region_in_context fuelA iw cfg context ReturnExit [] bodyA (argument_environment argumentsA) M0=Returned (valuesA,finalA) ->
 eval_region_in_context fuelB iw cfg context ReturnExit [] bodyB (argument_environment argumentsB) MB0=Returned (valuesB,finalB) ->
 eval_region_in_context fuelF iw cfg context ReturnExit [] bodyF (argument_environment argumentsF) M0=Returned (valuesF,finalF) ->
 exists view,argument_view argsA (sip_positionT plan)=Some view /\
   byte_memory_equiv_outside (view_allocation view) finalB finalF.
Proof.
 intros iw cfg context paramsA bodyA paramsB bodyB paramsF bodyF schemaA schemaB entriesB separations linked plan
   argsA argsB argumentsA argumentsB argumentsF entries fuelA fuelB fuelF M0 MB0 valuesA valuesB valuesF finalA finalB finalF
   Context Check Linked IdsA IdsB IdsF AttachA AttachB AttachF ContractA ContractB Separated EquivB RunA RunB RunF.
 unfold same_index_drop_self_check in Check.
 destruct(same_index_extract paramsA bodyA paramsB bodyB paramsF bodyF linked false)as[found|]eqn:Extract;[|discriminate].
 destruct(same_index_drop_self_checkb paramsA paramsB paramsF separations linked found)eqn:Valid;[|discriminate].
 injection Check as Found;subst found.
 destruct(same_index_extract_sound _ _ _ _ _ _ _ _ _ Extract)as[DescA[DescB[DescF[ShapeB[ShapeP ShapeF]]]]].
 apply describe_store_loop_sound in DescA,DescB,DescF.
 unfold same_index_drop_self_checkb in Valid;cbv beta zeta in Valid.
 repeat rewrite Bool.andb_true_iff in Valid.
 destruct Valid as [[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[PrimPrefixA PrimPrefixB] PrimA] PrimPre] PrimPost] LoadFreeA] LoadFreeB] LengthF] SigmaParams] RhoParams] RenamedPrefixA] RenamedPrefixB] RenamedA] RenamedPre] RenamedPost] KeepShape] LowerF] UpperF] StepF] InductionF] ViewF] ValueF] LinkIndex] LinkValue] InjectiveA] InjectiveB] LoadFresh] StoredA] ValueA] OutputB] OutputValue] LowerA] UpperA] StepA] LinkLo] LinkHi] LinkSt] RankT] LinkT] PosT] PosTB] PosU] SepTU] SepLoadsA] SepLoadsB] RankU].
 apply renamed_primitivesb_sound in RenamedPrefixA,RenamedPrefixB,RenamedA,RenamedPre,RenamedPost.
 apply nat_list_eqb_spec in LoadFreeA,LoadFreeB,SigmaParams,RhoParams.
 apply Nat.eqb_eq in LengthF,LowerF,UpperF,StepF,InductionF,ViewF,ValueF,LinkIndex,LinkValue.
 apply instructions_eqb_sound in KeepShape.
 apply scoped_injectiveb_sound in InjectiveA,InjectiveB.
 apply Bool.negb_true_iff in LoadFresh.
 assert(Fresh:~In(sip_xB plan)(fusion_supportB(map fst paramsB++fusion_result_ids(sl_prefix(sip_B plan)))
   (sip_preB plan)(sip_postB plan)(sl_induction(sip_B plan)))).
 { intro Member;apply memb_complete in Member;rewrite Member in LoadFresh;discriminate. }
 apply memb_sound in StoredA,ValueA,OutputB,OutputValue,LowerA,UpperA,StepA.
 apply option_nat_eqb_sound in PosT,PosTB,PosU.
 set(A:=sip_A plan)in *;set(B:=sip_B plan)in *;set(F:=sip_F plan)in *.
 set(sigma:=rename_of(sip_sigma plan))in *;set(rho:=rename_of(sip_rho plan))in *.
 set(EA0:=argument_environment argumentsA);set(EB0:=argument_environment argumentsB);set(EF0:=argument_environment argumentsF).
 pose proof(attach_length _ _ _ AttachA)as LengthA;pose proof(attach_length _ _ _ AttachB)as LengthB.
 (* parameters *)
 assert(ParamsA:forall id,In id(map fst paramsA) -> EA0 id<>None /\ EA0 id=EF0(sigma id)).
 { intros id Member;apply In_nth_error in Member as[p Position].
   destruct(attach_lookup _ _ _ _ _ IdsA AttachA Position)as[value[Value Env]].
   assert(Bound:p<length(map fst paramsA)) by(apply nth_error_Some;congruence).
   assert(PositionF:nth_error(map fst paramsF)p=Some(sigma id)).
   { rewrite<-(firstn_skipn(length(map fst paramsA))(map fst paramsF)),nth_error_app1 by(rewrite length_firstn;lia).
     rewrite<-SigmaParams,nth_error_map,Position;reflexivity. }
   destruct(attach_lookup _ _ _ _ _ IdsF AttachF PositionF)as[value'[ValueF' EnvF]].
   rewrite nth_error_app1 in ValueF' by lia;rewrite Value in ValueF';injection ValueF' as <-.
   unfold EA0,EF0;rewrite Env,EnvF;split;[discriminate|reflexivity]. }
 assert(ParamsB:forall id,In id(map fst paramsB) -> EB0 id<>None /\ EB0 id=EF0(rho id)).
 { intros id Member;apply In_nth_error in Member as[q Position].
   destruct(attach_lookup _ _ _ _ _ IdsB AttachB Position)as[value[Value Env]].
   assert(PositionF:nth_error(map fst paramsF)(length(map fst paramsA)+q)=Some(rho id)).
   { rewrite<-(firstn_skipn(length(map fst paramsA))(map fst paramsF)),nth_error_app2 by(rewrite length_firstn;lia).
     rewrite length_firstn,Nat.min_l by lia;replace(length(map fst paramsA)+q-length(map fst paramsA))with q by lia.
     rewrite<-RhoParams,nth_error_map,Position;reflexivity. }
   destruct(attach_lookup _ _ _ _ _ IdsF AttachF PositionF)as[value'[ValueF' EnvF]].
   rewrite nth_error_app2 in ValueF' by lia;rewrite LengthA in ValueF'.
   replace(length(map fst paramsA)+q-length(map fst paramsA))with q in ValueF' by lia.
   rewrite Value in ValueF';injection ValueF' as <-.
   unfold EB0,EF0;rewrite Env,EnvF;split;[discriminate|reflexivity]. }
 (* the intermediate and the output *)
 destruct(attach_lookup _ _ _ _ _ IdsA AttachA PosT)as[bT[ValueT EnvT]].
 destruct(attach_lookup _ _ _ _ _ IdsB AttachB PosTB)as[bT'[ValueTB EnvTB]].
 rewrite<-(Linked _ _ LinkT),ValueT in ValueTB;injection ValueTB as <-.
 destruct(attach_lookup _ _ _ _ _ IdsB AttachB PosU)as[bU[ValueU EnvU]].
 unfold rank_one_positionb in RankT.
 destruct(find_iteration_view paramsA(sl_view A))as[[[found width]extent]|]eqn:View;[|discriminate].
 apply Nat.eqb_eq in RankT;subst found.
 destruct(find_iteration_view_sound _ _ _ _ _ View)as[ty[ParamTy Shape]].
 assert(Signature:nth_error(map snd paramsA)(sip_positionT plan)=Some ty) by(rewrite nth_error_map,ParamTy;reflexivity).
 assert(Layout:exists dT,runtime_view_layout bT=Some dT /\ argument_view argsA(sip_positionT plan)=Some dT /\
   view_offset dT=0%Z /\ view_strides dT=[1%Z]).
 { destruct(iteration_view_shape_sound _ _ _ Shape)as[->|[format ->]].
   - destruct(input_contract_rank_one_view _ _ _ _ _ _ _ _ _ _ ContractA Signature ValueT)
       as[view[allocation[->[Arg[_[_[_[_[_[_[Off[_ Str]]]]]]]]]]]].
     exists view;split;[reflexivity|];split;[exact Arg|];split;[exact Off|exact Str].
   - destruct(input_contract_rank_one_floating_view _ _ _ _ _ _ _ _ _ _ _ ContractA Signature ValueT)
       as[view[allocation[->[Arg[_[_[_[_[_[_[Off[_[Str _]]]]]]]]]]]]].
     exists view;split;[reflexivity|];split;[exact Arg|];split;[exact Off|exact Str]. }
 destruct Layout as[dT[LayoutT[ArgT[OffsetT StridesT]]]].
 unfold rank_one_positionb in RankU.
 destruct(find_iteration_view paramsB(sl_view B))as[[[foundU widthU]extentU]|]eqn:ViewU;[|discriminate].
 apply Nat.eqb_eq in RankU;subst foundU.
 destruct(find_iteration_view_sound _ _ _ _ _ ViewU)as[tyU[ParamTyU ShapeU]].
 assert(SignatureU:nth_error(map snd paramsB)(sip_positionU plan)=Some tyU) by(rewrite nth_error_map,ParamTyU;reflexivity).
 assert(LayoutU0:exists dU,runtime_view_layout bU=Some dU /\ view_offset dU=0%Z /\ view_strides dU=[1%Z]).
 { destruct(iteration_view_shape_sound _ _ _ ShapeU)as[->|[format ->]].
   - destruct(input_contract_rank_one_view _ _ _ _ _ _ _ _ _ _ ContractB SignatureU ValueU)
       as[view[allocation[->[Arg[_[_[_[_[_[_[Off[_ Str]]]]]]]]]]]].
     exists view;split;[reflexivity|];split;[exact Off|exact Str].
   - destruct(input_contract_rank_one_floating_view _ _ _ _ _ _ _ _ _ _ _ ContractB SignatureU ValueU)
       as[view[allocation[->[Arg[_[_[_[_[_[_[Off[_[Str _]]]]]]]]]]]]].
     exists view;split;[reflexivity|];split;[exact Off|exact Str]. }
 destruct LayoutU0 as[dU[LayoutU[OffsetU0 StridesU]]].
 assert(ValueT':nth_error(argsA++argsB)(sip_positionT plan)=Some bT).
 { rewrite nth_error_app1 by(eapply nth_error_bound;exact ValueT);exact ValueT. }
 assert(ValueU':nth_error(argsA++argsB)(length(map fst paramsA)+sip_positionU plan)=Some bU).
 { rewrite nth_error_app2 by lia;rewrite LengthA.
   replace(length(map fst paramsA)+sip_positionU plan-length(map fst paramsA))with(sip_positionU plan)by lia;exact ValueU. }
 destruct(separatedb_sound _ _ _ _ Separated SepTU)as[left[right[Left[Right DistinctTU]]]].
 rewrite(argument_view_layout _ _ _ ValueT'),LayoutT in Left;injection Left as <-.
 rewrite(argument_view_layout _ _ _ ValueU'),LayoutU in Right;injection Right as <-.
 assert(LoadsA:loads_outside_self true(sl_body A)EA0(view_allocation dT)(view_allocation dU)(sl_view A)(sl_induction A)).
 { intros result view indices Member;pose proof(load_pairs_member _ _ _ _ Member)as Pair.
   rewrite forallb_forall in SepLoadsA;specialize(SepLoadsA _ Pair);cbn[fst snd]in SepLoadsA.
   destruct(self_loadb(sl_view A)(sl_induction A)(view,indices))eqn:Self.
   { apply self_loadb_sound in Self as[-> ->];exists bT,dT;split;[exact EnvT|];split;[exact LayoutT|right;auto]. }
   cbn[orb]in SepLoadsA.
   destruct(find_position view(map fst paramsA))as[p|]eqn:Find;[|discriminate].
   apply Bool.andb_true_iff in SepLoadsA as[SepT SepU];apply find_position_sound in Find.
   destruct(attach_lookup _ _ _ _ _ IdsA AttachA Find)as[value[Value Env]].
   destruct(separatedb_sound _ _ _ _ Separated SepT)as[lv[tv[Lv[Tv Dt]]]].
   destruct(separatedb_sound _ _ _ _ Separated SepU)as[lv'[uv[Lv'[Uv Du]]]].
   rewrite Lv in Lv';injection Lv' as <-.
   assert(ValueP:nth_error(argsA++argsB)p=Some value) by(rewrite nth_error_app1 by(eapply nth_error_bound;exact Value);exact Value).
   rewrite(argument_view_layout _ _ _ ValueP)in Lv.
   rewrite(argument_view_layout _ _ _ ValueT'),LayoutT in Tv;injection Tv as <-.
   rewrite(argument_view_layout _ _ _ ValueU'),LayoutU in Uv;injection Uv as <-.
   exists value,lv;split;[exact Env|];split;[exact Lv|];left;split;[exact Dt|exact Du]. }
 assert(LoadsB:loads_outside_self true(sip_preB plan++sip_postB plan)EB0(view_allocation dT)(view_allocation dU)(sl_view B)(sl_induction B)).
 { intros result view indices Member;pose proof(load_pairs_member _ _ _ _ Member)as Pair.
   rewrite forallb_forall in SepLoadsB;specialize(SepLoadsB _ Pair);cbn[fst snd]in SepLoadsB.
   destruct(self_loadb(sl_view B)(sl_induction B)(view,indices))eqn:Self.
   { apply self_loadb_sound in Self as[-> ->];exists bU,dU;split;[exact EnvU|];split;[exact LayoutU|right;auto]. }
   cbn[orb]in SepLoadsB.
   destruct(find_position view(map fst paramsB))as[q|]eqn:Find;[|discriminate].
   apply Bool.andb_true_iff in SepLoadsB as[SepT SepU];apply find_position_sound in Find.
   destruct(attach_lookup _ _ _ _ _ IdsB AttachB Find)as[value[Value Env]].
   destruct(separatedb_sound _ _ _ _ Separated SepT)as[lv[tv[Lv[Tv Dt]]]].
   destruct(separatedb_sound _ _ _ _ Separated SepU)as[lv'[uv[Lv'[Uv Du]]]].
   rewrite Lv in Lv';injection Lv' as <-.
   assert(ValueQ:nth_error(argsA++argsB)(length(map fst paramsA)+q)=Some value).
   { rewrite nth_error_app2 by lia;rewrite LengthA.
     replace(length(map fst paramsA)+q-length(map fst paramsA))with q by lia;exact Value. }
   rewrite(argument_view_layout _ _ _ ValueQ)in Lv.
   rewrite(argument_view_layout _ _ _ ValueT'),LayoutT in Tv;injection Tv as <-.
   rewrite(argument_view_layout _ _ _ ValueU'),LayoutU in Uv;injection Uv as <-.
   exists value,lv;split;[exact Env|];split;[exact Lv|];left;split;[exact Dt|exact Du]. }
 pose proof(bound_linkb_sound _ _ _ _ _ _ _ _ _ _ _ Linked IdsA IdsB AttachA AttachB LinkLo)as LinkLo'.
 pose proof(bound_linkb_sound _ _ _ _ _ _ _ _ _ _ _ Linked IdsA IdsB AttachA AttachB LinkHi)as LinkHi'.
 pose proof(bound_linkb_sound _ _ _ _ _ _ _ _ _ _ _ Linked IdsA IdsB AttachA AttachB LinkSt)as LinkSt'.
 rewrite DescA in RunA;rewrite DescB,ShapeB in RunB.
 rewrite DescF,ShapeP,ShapeF,KeepShape,LowerF,UpperF,StepF,InductionF,ViewF,ValueF in RunF.
 pose proof(fused_region_drop_self_mode iw cfg context Context false sigma rho
   (map fst paramsA++fusion_result_ids(sl_prefix A))(map fst paramsB++fusion_result_ids(sl_prefix B))
   (sl_body A)(sip_preB plan)(sip_postB plan)(sip_FA plan)(sip_FP plan)(sip_FQ plan)
   (sl_view A)(sl_value A)(sl_induction A)(sip_xB plan)(sip_TB plan)(sl_view B)(sl_value B)(sl_induction B)
   PrimA PrimPre PrimPost RenamedA RenamedPre RenamedPost InjectiveA InjectiveB Fresh StoredA ValueA OutputB OutputValue
   LinkIndex LinkValue(sl_prefix A)(sl_prefix B)(sip_PA plan)(sip_PB plan)(map fst paramsA)(map fst paramsB)
   (sl_lower A)(sl_upper A)(sl_step A)(sl_lower B)(sl_upper B)(sl_step B)eq_refl eq_refl
   PrimPrefixA PrimPrefixB LoadFreeA LoadFreeB RenamedPrefixA RenamedPrefixB LowerA UpperA StepA
   true EA0 EB0 EF0 fuelA fuelB fuelF M0 MB0 valuesA valuesB valuesF finalA finalB finalF bT dT bU dU eq_refl
   ParamsA ParamsB LinkLo' LinkHi' LinkSt' EnvT EnvTB LayoutT OffsetT StridesT EnvU LayoutU OffsetU0 StridesU DistinctTU
   LoadsA LoadsB EquivB RunA RunB RunF)as Result.
 exists dT;split;[exact ArgT|exact Result].
Qed.
