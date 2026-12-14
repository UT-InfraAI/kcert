(** * The decidable same-index fusion check for an output-fold producer (form F1, M2).
    The producer [A] is a row/column nest: a scalar prefix, a row loop whose
    body is a load-free scalar setup and a column loop, and a column body of
    readonly folds and primitives ending in its only store [T[o] := v], where
    [o] is the row-major output index [row * P + column] (checked with the
    affine index facts of [IndexProvenance]) and [P] is the column bound, a
    prefix constant. The consumer [B] is M1's flat loop over [N] elements,
    and [N = R * P] for the row count [R] and [P] fixed by the caller's
    index arguments or prefix constants. The fused kernel [F] has [A]'s
    nest with the column body of M1 ([A]'s body, the kept store, [B]'s body
    without the load of [T]), [B]'s induction renamed to [o]. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ExecutionOutcome RuntimeBinding RuntimeTypes StructuredIR StaticStructured RuntimeMemory.
From Kcert.Spec.machine Require Import ByteMemory Memref MemoryEquivalence KernelArguments LaunchContext FiniteMemory.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses.base Require Import ContractArguments.
From Kcert.Analyses.rewrite Require Import BodyCorrespondence.
From Kcert.Analyses.mapping Require Import SerialElementwiseForm.
From Kcert.Analyses.memory Require Import IndexProvenance.
From Kcert.Analyses.execution Require Import IterationControl IterationFootprints ScopedStructuredRenaming StructuredEquality RegionComparison.
From Kcert.Analyses.samefusion Require Import SameIndexMemory SameIndexTransport SameIndexLoop SameIndexIteration SameIndexForm
  SameIndexFold SameIndexNest.
Import ListNotations.
Open Scope nat_scope.

(** ** Shape. *)
Fixpoint split_row_region region : option (list structured_instruction*(nat*nat*nat*nat*structured_region)) :=
 match region with
 | RegionEnd _ _=>None
 | RegionDo instruction following=>
   match instruction,following with
   | ForInstruction lower upper step induction [] [] [] [] body,RegionEnd YieldExit []=>Some ([],(lower,upper,step,induction,body))
   | _,_=>match split_row_region following with
     | Some (setup,loop)=>Some (instruction::setup,loop) | None=>None end end end.
Theorem split_row_region_sound : forall region setup lower upper step induction body,
 split_row_region region=Some (setup,(lower,upper,step,induction,body)) -> region=row_region setup lower upper step induction body.
Proof.
 induction region as[kind ids|instruction following IH];intros setup lower upper step induction body Split;[discriminate|].
 cbn[split_row_region]in Split.
 assert(Rest:match split_row_region following with Some(setup',loop)=>Some(instruction::setup',loop)|None=>None end=
   Some(setup,(lower,upper,step,induction,body)) -> RegionDo instruction following=row_region setup lower upper step induction body).
 { case_eq(split_row_region following);[intros[setup'[[[[l u]s]i]b]]F|intros F];intros E;[|discriminate].
   injection E as <- <- <- <- <- <-;rewrite(IH _ _ _ _ _ _ F);reflexivity. }
 destruct instruction;try exact(Rest Split).
 destruct arguments,initial,results,types;try exact(Rest Split).
 destruct following as[[] [|id ids]|next rest];try exact(Rest Split).
 injection Split as <- <- <- <- <- <-;reflexivity.
Qed.

Record nest_loop := {
 nl_prefix:list structured_instruction; nl_lower:nat; nl_upper:nat; nl_step:nat; nl_row:nat;
 nl_setup:list structured_instruction; nl_clower:nat; nl_cupper:nat; nl_cstep:nat; nl_column:nat;
 nl_body:list structured_instruction; nl_view:nat; nl_value:nat; nl_index:nat;
}.
Definition describe_nest_loop region : option nest_loop :=
 match describe_serial_elementwise region with
 | Some d=>match split_row_region (elementwise_body d) with
   | Some (setup,(clower,cupper,cstep,column,body))=>match split_store_region body with
     | Some (instructions,view,value,index)=>Some {|nl_prefix:=elementwise_prefix d;nl_lower:=elementwise_lower d;
         nl_upper:=elementwise_upper d;nl_step:=elementwise_step d;nl_row:=elementwise_induction d;nl_setup:=setup;
         nl_clower:=clower;nl_cupper:=cupper;nl_cstep:=cstep;nl_column:=column;nl_body:=instructions;nl_view:=view;
         nl_value:=value;nl_index:=index|}
     | None=>None end
   | None=>None end
 | None=>None end.
Theorem describe_nest_loop_sound : forall region loop,describe_nest_loop region=Some loop ->
 region=flat_region (nl_prefix loop) (nl_lower loop) (nl_upper loop) (nl_step loop) (nl_row loop)
   (row_region (nl_setup loop) (nl_clower loop) (nl_cupper loop) (nl_cstep loop) (nl_column loop)
     (store_region (nl_view loop) (nl_value loop) (nl_index loop) (nl_body loop))).
Proof.
 intros region loop Describe;unfold describe_nest_loop in Describe.
 destruct(describe_serial_elementwise region)as[d|]eqn:E;[|discriminate].
 destruct(split_row_region(elementwise_body d))as[[setup[[[[clower cupper]cstep]column]body]]|]eqn:Row;[|discriminate].
 destruct(split_store_region body)as[[[[instructions view]value]index]|]eqn:Store;[|discriminate].
 injection Describe as <-;cbn.
 rewrite(describe_serial_elementwise_sound _ _ E);unfold described_elementwise_region,iteration_prefix_region,iteration_loop_region,flat_region.
 rewrite(split_row_region_sound _ _ _ _ _ _ _ Row),(split_store_region_sound _ _ _ _ _ Store);reflexivity.
Qed.

(** ** Decidable renaming of fold instructions. *)
Definition renamed_foldb (support:list nat) rename instruction renamed : bool :=
 match instruction with
 | ForInstruction lower upper step induction arguments initial results types body=>
   match yield_prims body,renamed with
   | Some (prims,ids),ForInstruction _ _ _ _ _ _ _ _ body'=>match yield_prims body' with
     | Some (prims',_)=>forallb fusion_primitiveb prims &&
         instructions_eqb [renamed] [ForInstruction (rename lower) (rename upper) (rename step) (rename induction)
           (map rename arguments) (map rename initial) (map rename results) types (yield_region prims' (map rename ids))] &&
         scoped_support_ids support (lower::upper::step::initial++results) &&
         scoped_support_ids (support++induction::arguments++fusion_result_ids prims) ids &&
         renamed_primitivesb (support++induction::arguments++fusion_result_ids prims) rename prims prims'
     | None=>false end
   | _,_=>false end
 | _=>fusion_primitiveb instruction && match certify_scoped_primitive support rename instruction renamed with Some _=>true | None=>false end
 end.
Theorem renamed_foldb_sound : forall support rename instruction renamed,
 renamed_foldb support rename instruction renamed=true -> renamed_fold support rename instruction renamed.
Proof.
 intros support rename instruction renamed Check.
 destruct instruction;cbn[renamed_foldb]in Check;cbn[renamed_fold];
 try(apply Bool.andb_true_iff in Check as[Primitive Certified];
   destruct(certify_scoped_primitive support rename _ renamed)as[[Ids Rename]|];[|discriminate];
   split;[exact Primitive|split;[exact Ids|exact Rename]]).
 destruct(yield_prims body)as[[prims ids]|]eqn:Yield;[|discriminate].
 destruct renamed;try discriminate.
 destruct(yield_prims body0)as[[prims' ids']|]eqn:Yield';[|discriminate].
 repeat rewrite Bool.andb_true_iff in Check;destruct Check as[[[[Primitive Shape]Outer]Ids]Renamed].
 apply instructions_eqb_sound in Shape;injection Shape;intros;subst.
 exists prims,ids,prims';split;[first[exact Yield|reflexivity]|];split;[exact Primitive|];split;[reflexivity|].
 split;[exact(scoped_support_ids_sound _ _ Outer)|];split;[exact(scoped_support_ids_sound _ _ Ids)|].
 exact(renamed_primitivesb_sound _ _ _ _ Renamed).
Qed.
Fixpoint renamed_foldsb support rename (source target:list structured_instruction) : bool :=
 match source,target with
 | [],[]=>true
 | instruction::following,renamed::rest=>renamed_foldb support rename instruction renamed && renamed_foldsb support rename following rest
 | _,_=>false end.
Theorem renamed_foldsb_sound : forall support rename source target,
 renamed_foldsb support rename source target=true -> renamed_folds support rename source target.
Proof.
 intros support rename;induction source as[|i rest IH];intros[|j js]Check;cbn in Check|-*;try discriminate;[exact I|].
 apply Bool.andb_true_iff in Check as[Head Tail];split;[exact(renamed_foldb_sound _ _ _ _ Head)|exact(IH _ Tail)].
Qed.

(** The identities of a fold instruction (its own and those of its body), for the inferred renaming. *)
Definition fold_ids instruction := match instruction with
 | ForInstruction lower upper step induction arguments initial results _ body=>
   lower::upper::step::induction::arguments++initial++results++
   match yield_prims body with Some (prims,ids)=>list_ids prims++ids | None=>[] end
 | _=>instruction_ids instruction end.
Definition fold_list_ids instructions := flat_map fold_ids instructions.

(** ** Values fixed by the caller or by prefix constants. *)
Definition affine_eqb (a b:affine_index) :=
 Z.eqb (affine_row a) (affine_row b) && Z.eqb (affine_column a) (affine_column b) && Z.eqb (affine_constant a) (affine_constant b).
Lemma affine_eqb_sound : forall a b,affine_eqb a b=true -> a=b.
Proof.
 intros[a1 a2 a3][b1 b2 b3]H;unfold affine_eqb in H;cbn in H;repeat rewrite Bool.andb_true_iff in H.
 destruct H as[[A B]C];apply Z.eqb_eq in A,B,C;subst;reflexivity.
Qed.
Definition literal_of facts id : option Z :=
 match affine_lookup facts id with Some e=>if affine_constantb e then Some (affine_constant e) else None | None=>None end.
Lemma literal_of_sound : forall facts id z,literal_of facts id=Some z -> affine_lookup facts id=Some (affine_literal z).
Proof.
 intros facts id z E;unfold literal_of in E;destruct(affine_lookup facts id)as[[r c k]|];[|discriminate].
 unfold affine_constantb in E;cbn in E;destruct(Z.eqb r 0)eqn:R;[|discriminate];destruct(Z.eqb c 0)eqn:C;[|discriminate].
 apply Z.eqb_eq in R,C;subst;injection E as <-;reflexivity.
Qed.
Definition fixed_value (ids:list nat) facts (fixed:nat->option Z) id : option Z :=
 match literal_of facts id with Some z=>Some z | None=>match find_position id ids with Some p=>fixed p | None=>None end end.

(** ** The plan. *)
Record nest_plan := {
 np_A:nest_loop; np_B:store_loop; np_F:nest_loop;
 np_preB:list structured_instruction; np_xB:nat; np_postB:list structured_instruction;
 np_TB:nat; np_positionT:nat; np_positionTB:nat; np_positionU:nat;
 np_PA:list structured_instruction; np_PB:list structured_instruction;
 np_FA:list structured_instruction; np_K:list structured_instruction;
 np_FP:list structured_instruction; np_FQ:list structured_instruction;
 np_sigma:list (nat*nat); np_rho:list (nat*nat);
}.

Definition nest_extract (paramsA:list (nat*runtime_type)) bodyA (paramsB:list (nat*runtime_type)) bodyB
    (paramsF:list (nat*runtime_type)) bodyF (linked:nat->nat->bool) (keep:bool) : option nest_plan :=
 match describe_nest_loop bodyA,describe_store_loop bodyB,describe_nest_loop bodyF with
 | Some A,Some B,Some F=>
   let idsA:=map fst paramsA in let idsB:=map fst paramsB in let idsF:=map fst paramsF in
   match find_position (nl_view A) idsA with
   | Some pT=>match find (fun q=>linked pT q) (seq 0 (length idsB)) with
     | Some qT=>match nth_error idsB qT with
       | Some TB=>match split_first_load TB (sl_induction B) (sl_body B),find_position (sl_view B) idsB with
         | Some (pre,xB,post),Some qU=>
           let PA:=firstn (length (nl_prefix A)) (nl_prefix F) in let PB:=skipn (length (nl_prefix A)) (nl_prefix F) in
           let FA:=firstn (length (nl_body A)) (nl_body F) in let R1:=skipn (length (nl_body A)) (nl_body F) in
           let K:=firstn (if keep then 1 else 0) R1 in let R2:=skipn (if keep then 1 else 0) R1 in
           let FP:=firstn (length pre) R2 in let FQ:=skipn (length pre) R2 in
           let sigma:=combine idsA (firstn (length idsA) idsF)++combine (list_ids (nl_prefix A)) (list_ids PA)++
             combine [nl_lower A;nl_upper A;nl_step A;nl_row A;nl_clower A;nl_cupper A;nl_cstep A;nl_column A]
               [nl_lower F;nl_upper F;nl_step F;nl_row F;nl_clower F;nl_cupper F;nl_cstep F;nl_column F]++
             combine (list_ids (nl_setup A)) (list_ids (nl_setup F))++
             combine (fold_list_ids (nl_body A)) (fold_list_ids FA) in
           let rho:=[(sl_induction B,nl_index F);(xB,rename_of sigma (nl_value A));(sl_view B,nl_view F)]++
             combine idsB (skipn (length idsA) idsF)++combine (list_ids (sl_prefix B)) (list_ids PB)++
             combine (list_ids pre) (list_ids FP)++combine (list_ids post) (list_ids FQ)++
             [(sl_view B,nl_view F);(sl_value B,nl_value F)] in
           Some {|np_A:=A;np_B:=B;np_F:=F;np_preB:=pre;np_xB:=xB;np_postB:=post;np_TB:=TB;
             np_positionT:=pT;np_positionTB:=qT;np_positionU:=qU;np_PA:=PA;np_PB:=PB;
             np_FA:=FA;np_K:=K;np_FP:=FP;np_FQ:=FQ;np_sigma:=sigma;np_rho:=rho|}
         | _,_=>None end
       | None=>None end
     | None=>None end
   | None=>None end
 | _,_,_=>None end.

Theorem nest_extract_sound : forall paramsA bodyA paramsB bodyB paramsF bodyF linked keep plan,
 nest_extract paramsA bodyA paramsB bodyB paramsF bodyF linked keep=Some plan ->
 describe_nest_loop bodyA=Some (np_A plan) /\ describe_store_loop bodyB=Some (np_B plan) /\
 describe_nest_loop bodyF=Some (np_F plan) /\
 sl_body (np_B plan)=np_preB plan++[LoadInstruction (np_xB plan) (np_TB plan) [sl_induction (np_B plan)]]++np_postB plan /\
 nl_prefix (np_F plan)=np_PA plan++np_PB plan /\
 nl_body (np_F plan)=np_FA plan++np_K plan++np_FP plan++np_FQ plan.
Proof.
 intros paramsA bodyA paramsB bodyB paramsF bodyF linked keep plan Extract;unfold nest_extract in Extract.
 destruct(describe_nest_loop bodyA)as[A|];[|discriminate];destruct(describe_store_loop bodyB)as[B|];[|discriminate].
 destruct(describe_nest_loop bodyF)as[F|];[|discriminate].
 destruct(find_position(nl_view A)(map fst paramsA))as[pT|];[|discriminate].
 destruct(find(fun q=>linked pT q)(seq 0(length(map fst paramsB))))as[qT|];[|discriminate].
 destruct(nth_error(map fst paramsB)qT)as[TB|];[|discriminate].
 destruct(split_first_load TB(sl_induction B)(sl_body B))as[[[pre xB]post]|]eqn:Split;[|discriminate].
 destruct(find_position(sl_view B)(map fst paramsB))as[qU|];[|discriminate].
 injection Extract as <-;cbn.
 split;[reflexivity|];split;[reflexivity|];split;[reflexivity|];split;[exact(split_first_load_sound _ _ _ _ _ _ Split)|].
 split;[symmetry;apply firstn_skipn|].
 rewrite firstn_skipn,firstn_skipn;symmetry;apply firstn_skipn.
Qed.

Definition nest_topA0_ids (paramsA:list (nat*runtime_type)) A := map fst paramsA++fusion_result_ids (nl_prefix A).
Definition nest_topR_ids paramsA A := nest_topA0_ids paramsA A++nl_row A::fusion_result_ids (nl_setup A).
Definition nest_topA_ids paramsA A := nest_topR_ids paramsA A++[nl_column A].
Definition nest_facts_of A := affine_prefix_facts [] (nl_prefix A).
Definition nest_index_facts A := affine_prefix_facts ((nl_column A,affine_column_index)::
  affine_prefix_facts ((nl_row A,affine_row_index)::nest_facts_of A) (nl_setup A)) (nl_body A).
Definition literal_isb facts id z := match literal_of facts id with Some found=>Z.eqb found z | None=>false end.
Lemma literal_isb_sound : forall facts id z,literal_isb facts id z=true -> affine_lookup facts id=Some (affine_literal z).
Proof.
 intros facts id z H;unfold literal_isb in H;destruct(literal_of facts id)as[found|]eqn:L;[|discriminate].
 apply Z.eqb_eq in H;subst;exact(literal_of_sound _ _ _ L).
Qed.

(** The row count, the column count and the consumer's count, when all are fixed. *)
Definition nest_counts (paramsA paramsB:list (nat*runtime_type)) (fixedA fixedB:nat->option Z) (plan:nest_plan) :=
 let A:=np_A plan in let B:=np_B plan in
 match fixed_value (map fst paramsA) (nest_facts_of A) fixedA (nl_upper A),literal_of (nest_facts_of A) (nl_cupper A),
   fixed_value (map fst paramsB) (affine_prefix_facts [] (sl_prefix B)) fixedB (sl_upper B) with
 | Some zR,Some zP,Some zB=>Some (zR,zP,zB) | _,_,_=>None end.

Definition nest_mode_checkb (inplace:bool) iw (paramsA paramsB paramsF:list (nat*runtime_type)) separations (linked:nat->nat->bool)
    (fixedA fixedB:nat->option Z) (keep:bool) (plan:nest_plan) : bool :=
 let A:=np_A plan in let B:=np_B plan in let F:=np_F plan in
 let idsA:=map fst paramsA in let idsB:=map fst paramsB in let idsF:=map fst paramsF in
 let sigma:=rename_of (np_sigma plan) in let rho:=rename_of (np_rho plan) in
 let topA0:=nest_topA0_ids paramsA A in let topR:=nest_topR_ids paramsA A in let topA:=nest_topA_ids paramsA A in
 let topB:=idsB++fusion_result_ids (sl_prefix B) in
 let suppA:=topA++fusion_result_ids (nl_body A) in
 let suppB:=fusion_supportB topB (np_preB plan) (np_postB plan) (sl_induction B) in
 let facts0:=nest_facts_of A in let factsB:=affine_prefix_facts [] (sl_prefix B) in
 match nest_counts paramsA paramsB fixedA fixedB plan with
 | None=>false
 | Some (zR,zP,zB)=>
 (Z.leb 0 zR && Z.ltb zR (scalar_half iw Index) && Z.leb 0 zP && Z.ltb zP (scalar_half iw Index) &&
  Z.eqb zB (zR*zP) && Z.ltb zB (scalar_half iw Index) && Z.ltb 1 (scalar_half iw Index)) &&
 (forallb fusion_primitiveb (nl_prefix A)) && (forallb fusion_primitiveb (sl_prefix B)) &&
 (forallb fusion_primitiveb (nl_setup A)) && (forallb fold_instructionb (nl_body A)) &&
 (forallb fusion_primitiveb (np_preB plan)) && (forallb fusion_primitiveb (np_postB plan)) &&
 (nat_list_eqb (fusion_load_views (nl_prefix A)) []) && (nat_list_eqb (fusion_load_views (sl_prefix B)) []) &&
 (nat_list_eqb (fusion_load_views (nl_setup A)) []) &&
 (Nat.eqb (length idsF) (length idsA+length idsB)) &&
 (nat_list_eqb (map sigma idsA) (firstn (length idsA) idsF)) &&
 (nat_list_eqb (map rho idsB) (skipn (length idsA) idsF) || (inplace && nat_list_eqb (map rho idsB) (replace_nth (skipn (length idsA) idsF) (np_positionTB plan) (sigma (nl_view A))))) &&
 (renamed_primitivesb topA0 sigma (nl_prefix A) (np_PA plan)) &&
 (renamed_primitivesb topB rho (sl_prefix B) (np_PB plan)) &&
 (renamed_primitivesb topR sigma (nl_setup A) (nl_setup F)) &&
 (renamed_foldsb suppA sigma (nl_body A) (np_FA plan)) &&
 (renamed_primitivesb suppB rho (np_preB plan) (np_FP plan)) &&
 (renamed_primitivesb (np_xB plan::suppB) rho (np_postB plan) (np_FQ plan)) &&
 (instructions_eqb (np_K plan) (keep_store keep (sigma (nl_view A)) (sigma (nl_value A)) (sigma (nl_index A)))) &&
 (nat_list_eqb [nl_lower F;nl_upper F;nl_step F;nl_row F;nl_clower F;nl_cupper F;nl_cstep F;nl_column F]
   (map sigma [nl_lower A;nl_upper A;nl_step A;nl_row A;nl_clower A;nl_cupper A;nl_cstep A;nl_column A])) &&
 (Nat.eqb (nl_view F) (rho (sl_view B))) && (Nat.eqb (nl_value F) (rho (sl_value B))) &&
 (Nat.eqb (nl_index F) (sigma (nl_index A))) &&
 (Nat.eqb (rho (sl_induction B)) (sigma (nl_index A))) &&
 (Nat.eqb (rho (np_xB plan)) (sigma (nl_value A))) &&
 (scoped_injectiveb (suppA++fold_inner (nl_body A)) sigma) &&
 (scoped_injectiveb (np_xB plan::suppB) rho) &&
 (negb (memb (np_xB plan) suppB)) &&
 (memb (nl_view A) topA) && (memb (nl_value A) suppA) && (memb (nl_index A) suppA) &&
 (memb (sl_view B) topB) && (memb (sl_value B) (np_xB plan::suppB)) &&
 (forallb (fun id=>memb id topA0) [nl_lower A;nl_upper A;nl_step A;nl_clower A;nl_cupper A;nl_cstep A]) &&
 (literal_isb facts0 (nl_lower A) 0 && literal_isb facts0 (nl_step A) 1 && literal_isb facts0 (nl_clower A) 0 &&
  literal_isb facts0 (nl_cstep A) 1 && literal_isb factsB (sl_lower B) 0 && literal_isb factsB (sl_step B) 1) &&
 (match affine_lookup (nest_index_facts A) (nl_index A) with
  | Some e=>affine_eqb e {|affine_row:=zP;affine_column:=1;affine_constant:=0|} | None=>false end) &&
 (rank_one_positionb paramsA (nl_view A) (np_positionT plan)) &&
 (linked (np_positionT plan) (np_positionTB plan)) &&
 (option_nat_eqb (nth_error idsA (np_positionT plan)) (Some (nl_view A))) &&
 (option_nat_eqb (nth_error idsB (np_positionTB plan)) (Some (np_TB plan))) &&
 (option_nat_eqb (nth_error idsB (np_positionU plan)) (Some (sl_view B))) &&
 (if inplace then negb keep && Nat.eqb (np_positionTB plan) (np_positionU plan) else separatedb separations (np_positionT plan) (length idsA+np_positionU plan)) &&
 (forallb (fun view=>match find_position view idsA with Some p=>separatedb separations p (np_positionT plan) && separatedb separations p (length idsA+np_positionU plan) | None=>false end) (fold_load_views (nl_body A))) &&
 (forallb (fun view=>match find_position view idsB with Some q=>separatedb separations (length idsA+q) (np_positionT plan) && separatedb separations (length idsA+q) (length idsA+np_positionU plan) | None=>false end) (fusion_load_views (np_preB plan++np_postB plan)))
 end.
Definition nest_mode_check (inplace:bool) iw paramsA bodyA paramsB bodyB paramsF bodyF separations linked fixedA fixedB keep : option nest_plan :=
 match nest_extract paramsA bodyA paramsB bodyB paramsF bodyF linked keep with
 | Some plan=>if nest_mode_checkb inplace iw paramsA paramsB paramsF separations linked fixedA fixedB keep plan then Some plan else None
 | None=>None end.

Definition nest_checkb := nest_mode_checkb false.
Definition nest_check := nest_mode_check false.

Lemma fixed_value_sound : forall params values arguments facts (fixed:nat->option Z) id z,
 NoDup (map fst params) -> attach_arguments params values=Returned arguments ->
 (forall p z,fixed p=Some z -> nth_error values p=Some (ScalarBinding (Bits Index z))) ->
 fixed_value (map fst params) facts fixed id=Some z -> fixed_bound (argument_environment arguments) facts id z.
Proof.
 intros params values arguments facts fixed id z Ids Attach Fixed Value;unfold fixed_value in Value.
 destruct(literal_of facts id)as[found|]eqn:Lit.
 - injection Value as <-;left;exact(literal_of_sound _ _ _ Lit).
 - destruct(find_position id(map fst params))as[p|]eqn:Find;[|discriminate].
   right;apply find_position_sound in Find.
   destruct(attach_lookup _ _ _ _ _ Ids Attach Find)as[value[V Env]].
   rewrite(Fixed _ _ Value)in V;injection V as <-;exact Env.
Qed.

Theorem nest_mode_kernel_fusion : forall (inplace:bool) iw cfg context paramsA bodyA paramsB bodyB paramsF bodyF schemaA separations linked fixedA fixedB
 keep plan argsA argsB argumentsA argumentsB argumentsF entries fuelA fuelB fuelF M0 MB0 valuesA valuesB valuesF finalA finalB finalF,
 check_execution_context iw context=Returned tt ->
 nest_mode_check inplace iw paramsA bodyA paramsB bodyB paramsF bodyF separations linked fixedA fixedB keep=Some plan ->
 (forall p q,linked p q=true -> nth_error argsA p=nth_error argsB q) ->
 (forall p z,fixedA p=Some z -> nth_error argsA p=Some (ScalarBinding (Bits Index z))) ->
 (forall p z,fixedB p=Some z -> nth_error argsB p=Some (ScalarBinding (Bits Index z))) ->
 NoDup (map fst paramsA) -> NoDup (map fst paramsB) -> NoDup (map fst paramsF) ->
 attach_arguments paramsA argsA=Returned argumentsA -> attach_arguments paramsB argsB=Returned argumentsB ->
 attach_arguments paramsF (argsA++argsB)=Returned argumentsF ->
 input_contract_valid iw cfg (map snd paramsA) schemaA argsA entries ->
 Forall (argument_separation (argsA++argsB)) separations ->
 byte_memory_equiv MB0 finalA ->
 eval_region_in_context fuelA iw cfg context ReturnExit [] bodyA (argument_environment argumentsA) M0=Returned (valuesA,finalA) ->
 eval_region_in_context fuelB iw cfg context ReturnExit [] bodyB (argument_environment argumentsB) MB0=Returned (valuesB,finalB) ->
 eval_region_in_context fuelF iw cfg context ReturnExit [] bodyF (argument_environment argumentsF) M0=Returned (valuesF,finalF) ->
 exists view,argument_view argsA (np_positionT plan)=Some view /\
   (if inplace then byte_memory_equiv finalB finalF else byte_memory_equiv_outside (view_allocation view) finalB finalF /\ (keep=true -> byte_memory_equiv finalB finalF)).
Proof.
 intros inplace iw cfg context paramsA bodyA paramsB bodyB paramsF bodyF schemaA separations linked fixedA fixedB keep plan
   argsA argsB argumentsA argumentsB argumentsF entries fuelA fuelB fuelF M0 MB0 valuesA valuesB valuesF finalA finalB finalF
   Context Check Linked FixedArgsA FixedArgsB IdsA IdsB IdsF AttachA AttachB AttachF ContractA Separated EquivB RunA RunB RunF.
 unfold nest_mode_check in Check.
 destruct(nest_extract paramsA bodyA paramsB bodyB paramsF bodyF linked keep)as[found|]eqn:Extract;[|discriminate].
 destruct(nest_mode_checkb inplace iw paramsA paramsB paramsF separations linked fixedA fixedB keep found)eqn:Valid;[|discriminate].
 injection Check as Found;subst found.
 destruct(nest_extract_sound _ _ _ _ _ _ _ _ _ Extract)as[DescA[DescB[DescF[ShapeB[ShapeP ShapeF]]]]].
 apply describe_nest_loop_sound in DescA,DescF;apply describe_store_loop_sound in DescB.
 unfold nest_mode_checkb in Valid;cbv beta zeta in Valid.
 destruct(nest_counts paramsA paramsB fixedA fixedB plan)as[[[zR zP]zB]|]eqn:Counts;[|discriminate].
 repeat rewrite Bool.andb_true_iff in Valid.
 destruct Valid as [[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[R1 R2] R3] R4] R5] R6] R7] PrimPrefixA] PrimPrefixB] PrimSetup] FoldA] PrimPre] PrimPost] LoadFreeA] LoadFreeB] LoadFreeSetup] LengthF] SigmaParams] RhoParams] RenamedPrefixA] RenamedPrefixB] RenamedSetup] RenamedA] RenamedPre] RenamedPost] KeepShape] SkeletonF] ViewF] ValueF] IndexF] LinkIndex] LinkValue] InjectiveA] InjectiveB] LoadFresh] StoredA] ValueA] IndexA] OutputB] OutputValue] BoundsA] [[[[[L1 L2] L3] L4] L5] L6]] OutIndex] RankT] LinkT] PosT] PosTB] PosU] SepTU] SepLoadsA] SepLoadsB].
 apply Z.leb_le in R1,R3;apply Z.ltb_lt in R2,R4,R6,R7;apply Z.eqb_eq in R5.
 apply renamed_primitivesb_sound in RenamedPrefixA,RenamedPrefixB,RenamedSetup,RenamedPre,RenamedPost.
 apply renamed_foldsb_sound in RenamedA.
 apply nat_list_eqb_spec in LoadFreeA,LoadFreeB,LoadFreeSetup,SigmaParams,SkeletonF.
 apply Nat.eqb_eq in LengthF,ViewF,ValueF,IndexF,LinkIndex,LinkValue.
 apply instructions_eqb_sound in KeepShape.
 apply scoped_injectiveb_sound in InjectiveA,InjectiveB.
 apply Bool.negb_true_iff in LoadFresh.
 apply literal_isb_sound in L1,L2,L3,L4,L5,L6.
 destruct(affine_lookup(nest_index_facts(np_A plan))(nl_index(np_A plan)))as[e|]eqn:OutE;[|discriminate].
 apply affine_eqb_sound in OutIndex;subst e.
 set(A:=np_A plan)in *;set(B:=np_B plan)in *;set(F:=np_F plan)in *.
 set(sigma:=rename_of(np_sigma plan))in *;set(rho:=rename_of(np_rho plan))in *.
 cbn[map]in SkeletonF;injection SkeletonF as E1 E2 E3 E4 E5 E6 E7 E8.
 assert(Fresh:~In(np_xB plan)(fusion_supportB(map fst paramsB++fusion_result_ids(sl_prefix B))
   (np_preB plan)(np_postB plan)(sl_induction B))).
 { intro Member;apply memb_complete in Member;rewrite Member in LoadFresh;discriminate. }
 apply memb_sound in StoredA,ValueA,IndexA,OutputB,OutputValue.
 rewrite forallb_forall in BoundsA.
 assert(BoundsA':Forall(fun id=>In id(nest_topA0_ids paramsA A))[nl_lower A;nl_upper A;nl_step A;nl_clower A;nl_cupper A;nl_cstep A]).
 { apply Forall_forall;intros id M;apply memb_sound;exact(BoundsA id M). }
 apply option_nat_eqb_sound in PosT,PosTB,PosU.
 unfold nest_counts in Counts;fold A B in Counts.
 destruct(fixed_value(map fst paramsA)(nest_facts_of A)fixedA(nl_upper A))as[zR'|]eqn:FA;[|discriminate].
 destruct(literal_of(nest_facts_of A)(nl_cupper A))as[zP'|]eqn:FP;[|discriminate].
 destruct(fixed_value(map fst paramsB)(affine_prefix_facts[](sl_prefix B))fixedB(sl_upper B))as[zB'|]eqn:FB;[|discriminate].
 injection Counts as -> -> ->.
 set(EA0:=argument_environment argumentsA);set(EB0:=argument_environment argumentsB);set(EF0:=argument_environment argumentsF).
 pose proof(attach_length _ _ _ AttachA)as LengthA;pose proof(attach_length _ _ _ AttachB)as LengthB.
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
   apply Bool.orb_true_iff in RhoParams as[Exact|Single];[apply nat_list_eqb_spec in Exact|apply Bool.andb_true_iff in Single as[_ Single];apply nat_list_eqb_spec in Single].
   - apply Slot,Skip;rewrite<-Exact,nth_error_map,Position;reflexivity.
   - destruct(Nat.eq_dec q(np_positionTB plan))as[->|Other].
     + rewrite PosTB in Position;injection Position as <-.
       assert(Rho:rho(np_TB plan)=sigma(nl_view A)).
       { assert(L:nth_error(map rho(map fst paramsB))(np_positionTB plan)=Some(rho(np_TB plan))) by(rewrite nth_error_map,PosTB;reflexivity).
         rewrite Single,replace_nth_same in L by(rewrite length_skipn;lia);injection L as ->;reflexivity. }
       rewrite Rho.
       destruct(ParamsA(nl_view A)ltac:(eapply nth_error_In;exact PosT))as[_ SameA].
       destruct(attach_lookup _ _ _ _ _ IdsA AttachA PosT)as[valueA[ValA2 EnvA2]].
       rewrite(Linked _ _ LinkT),Value in ValA2;injection ValA2 as <-.
       unfold EB0;rewrite Env;split;[discriminate|];rewrite<-SameA;unfold EA0;rewrite EnvA2;reflexivity.
     + apply Slot,Skip;rewrite<-(replace_nth_other(skipn(length(map fst paramsA))(map fst paramsF))(np_positionTB plan)q(sigma(nl_view A))Other),<-Single,nth_error_map,Position;reflexivity. }
 destruct(attach_lookup _ _ _ _ _ IdsA AttachA PosT)as[bT[ValueT EnvT]].
 destruct(attach_lookup _ _ _ _ _ IdsB AttachB PosTB)as[bT'[ValueTB EnvTB]].
 rewrite<-(Linked _ _ LinkT),ValueT in ValueTB;injection ValueTB as <-.
 destruct(attach_lookup _ _ _ _ _ IdsB AttachB PosU)as[bU[ValueU EnvU]].
 unfold rank_one_positionb in RankT.
 destruct(find_iteration_view paramsA(nl_view A))as[[[found width]extent]|]eqn:View;[|discriminate].
 apply Nat.eqb_eq in RankT;subst found.
 destruct(find_iteration_view_sound _ _ _ _ _ View)as[ty[ParamTy Shape]].
 assert(Signature:nth_error(map snd paramsA)(np_positionT plan)=Some ty) by(rewrite nth_error_map,ParamTy;reflexivity).
 assert(Layout:exists dT,runtime_view_layout bT=Some dT /\ argument_view argsA(np_positionT plan)=Some dT /\
   view_offset dT=0%Z /\ view_strides dT=[1%Z]).
 { destruct(iteration_view_shape_sound _ _ _ Shape)as[->|[format ->]].
   - destruct(input_contract_rank_one_view _ _ _ _ _ _ _ _ _ _ ContractA Signature ValueT)
       as[view[allocation[->[Arg[_[_[_[_[_[_[Off[_ Str]]]]]]]]]]]].
     exists view;split;[reflexivity|];split;[exact Arg|];split;[exact Off|exact Str].
   - destruct(input_contract_rank_one_floating_view _ _ _ _ _ _ _ _ _ _ _ ContractA Signature ValueT)
       as[view[allocation[->[Arg[_[_[_[_[_[_[Off[_[Str _]]]]]]]]]]]]].
     exists view;split;[reflexivity|];split;[exact Arg|];split;[exact Off|exact Str]. }
 destruct Layout as[dT[LayoutT[ArgT[OffsetT StridesT]]]].
 assert(ValueT':nth_error(argsA++argsB)(np_positionT plan)=Some bT).
 { rewrite nth_error_app1 by(eapply nth_error_bound;exact ValueT);exact ValueT. }
 assert(ValueU':nth_error(argsA++argsB)(length(map fst paramsA)+np_positionU plan)=Some bU).
 { rewrite nth_error_app2 by lia;rewrite LengthA.
   replace(length(map fst paramsA)+np_positionU plan-length(map fst paramsA))with(np_positionU plan)by lia;exact ValueU. }
 assert(OutLayout:exists right,runtime_view_layout bU=Some right /\
    (if inplace then keep=false /\ bU=bT /\ right=dT else view_allocation dT<>view_allocation right)).
 { destruct inplace.
   - apply Bool.andb_true_iff in SepTU as[Drop Same]. apply Bool.negb_true_iff in Drop.
     apply Nat.eqb_eq in Same. rewrite <-Same, <- (Linked _ _ LinkT),ValueT in ValueU. injection ValueU as <-.
     exists dT;auto.
   - destruct(separatedb_sound _ _ _ _ Separated SepTU)as[left[right[Left[Right DistinctTU]]]].
     rewrite(argument_view_layout _ _ _ ValueT'),LayoutT in Left;injection Left as <-.
     rewrite(argument_view_layout _ _ _ ValueU')in Right. exists right;auto. }
 destruct OutLayout as[right[Right Mode]].
 assert(LoadsA:views_outside(fold_load_views(nl_body A))EA0(view_allocation dT)(view_allocation right)).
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
 assert(LoadsB:loads_outside(np_preB plan++np_postB plan)EB0(view_allocation dT)(view_allocation right)).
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
 pose proof(fixed_value_sound _ _ _ _ _ _ _ IdsA AttachA FixedArgsA FA)as FixedA'.
 pose proof(fixed_value_sound _ _ _ _ _ _ _ IdsB AttachB FixedArgsB FB)as FixedB'.
 pose proof(literal_of_sound _ _ _ FP)as LitHiC.
 rewrite DescA in RunA;rewrite DescB,ShapeB in RunB.
 rewrite DescF,ShapeP,ShapeF,KeepShape,E1,E2,E3,E4,E5,E6,E7,E8,ViewF,ValueF,IndexF in RunF.
 pose proof(nest_fused_region_modes iw cfg context Context keep sigma rho
   (nest_topA_ids paramsA A)(map fst paramsB++fusion_result_ids(sl_prefix B))
   (nl_body A)(np_preB plan)(np_postB plan)(np_FA plan)(np_FP plan)(np_FQ plan)
   (nl_view A)(nl_value A)(nl_index A)(np_xB plan)(np_TB plan)(sl_view B)(sl_value B)(sl_induction B)
   FoldA PrimPre PrimPost RenamedA RenamedPre RenamedPost InjectiveA InjectiveB Fresh StoredA ValueA IndexA OutputB OutputValue
   LinkIndex LinkValue(nl_prefix A)(sl_prefix B)(np_PA plan)(np_PB plan)(nl_setup A)(nl_setup F)(map fst paramsA)(map fst paramsB)
   (nl_lower A)(nl_upper A)(nl_step A)(nl_row A)(nl_clower A)(nl_cupper A)(nl_cstep A)(nl_column A)
   (sl_lower B)(sl_upper B)(sl_step B)zR zP zB eq_refl eq_refl
   PrimPrefixA PrimPrefixB PrimSetup LoadFreeA LoadFreeB LoadFreeSetup RenamedPrefixA RenamedPrefixB RenamedSetup BoundsA'
   L1 L2 L3 L4 LitHiC L5 L6 OutE ltac:(repeat split;lia)
   inplace EA0 EB0 EF0 fuelA fuelB fuelF M0 MB0 valuesA valuesB valuesF finalA finalB finalF bT dT bU right
   ParamsA ParamsB FixedA' FixedB' EnvT EnvTB LayoutT OffsetT StridesT EnvU Right Mode LoadsA LoadsB EquivB
   RunA RunB RunF)as Result.
 exists dT;split;[exact ArgT|exact Result].
Qed.

Theorem nest_kernel_fusion : forall iw cfg context paramsA bodyA paramsB bodyB paramsF bodyF schemaA separations linked fixedA fixedB
 keep plan argsA argsB argumentsA argumentsB argumentsF entries fuelA fuelB fuelF M0 MB0 valuesA valuesB valuesF finalA finalB finalF,
 check_execution_context iw context=Returned tt ->
 nest_check iw paramsA bodyA paramsB bodyB paramsF bodyF separations linked fixedA fixedB keep=Some plan ->
 (forall p q,linked p q=true -> nth_error argsA p=nth_error argsB q) ->
 (forall p z,fixedA p=Some z -> nth_error argsA p=Some (ScalarBinding (Bits Index z))) ->
 (forall p z,fixedB p=Some z -> nth_error argsB p=Some (ScalarBinding (Bits Index z))) ->
 NoDup (map fst paramsA) -> NoDup (map fst paramsB) -> NoDup (map fst paramsF) ->
 attach_arguments paramsA argsA=Returned argumentsA -> attach_arguments paramsB argsB=Returned argumentsB ->
 attach_arguments paramsF (argsA++argsB)=Returned argumentsF ->
 input_contract_valid iw cfg (map snd paramsA) schemaA argsA entries ->
 Forall (argument_separation (argsA++argsB)) separations ->
 byte_memory_equiv MB0 finalA ->
 eval_region_in_context fuelA iw cfg context ReturnExit [] bodyA (argument_environment argumentsA) M0=Returned (valuesA,finalA) ->
 eval_region_in_context fuelB iw cfg context ReturnExit [] bodyB (argument_environment argumentsB) MB0=Returned (valuesB,finalB) ->
 eval_region_in_context fuelF iw cfg context ReturnExit [] bodyF (argument_environment argumentsF) M0=Returned (valuesF,finalF) ->
 exists view,argument_view argsA (np_positionT plan)=Some view /\
   byte_memory_equiv_outside (view_allocation view) finalB finalF /\ (keep=true -> byte_memory_equiv finalB finalF).
Proof. intros; eapply (nest_mode_kernel_fusion false); eassumption. Qed.
