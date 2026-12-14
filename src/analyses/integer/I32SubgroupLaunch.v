(** Complete launch composition. Subgroups share immutable inputs and publish
    disjoint four-byte outputs. The original epilogue interprets exact sum bits. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia Sorting.Permutation.
From Kcert.Spec.machine Require Import I32Subgroup I32SubgroupLaunch ByteMemory MemoryEquivalence.
From Kcert.Analyses.integer Require Import I32SubgroupArithmetic I32SubgroupExecution I32SubgroupRefinement I32SubgroupOwnership.
Import ListNotations.
Open Scope Z_scope.
Lemma subgroup_warp_set_selected:forall warps selected value,subgroup_set_warp warps selected value selected=value.
Proof. intros;unfold subgroup_set_warp;rewrite Nat.eqb_refl;reflexivity. Qed.
Lemma subgroup_warp_set_other:forall warps selected value other,other<>selected ->subgroup_set_warp warps selected value other=warps other.
Proof. intros;unfold subgroup_set_warp;rewrite(proj2(Nat.eqb_neq _ _)H);reflexivity. Qed.
Lemma subgroup_nonpublish_frame:forall term action state next,
 action<>SubgroupPublish ->subgroup_step subgroup_full32 term action state=Some next ->subgroup_published next=subgroup_published state.
Proof.
 intros term action state next NotPublish Step;unfold subgroup_step in Step.
 assert(Config:subgroup_configurationb subgroup_full32=true)by(apply subgroup_configurationb_exact;reflexivity).
 rewrite Config in Step;destruct action.
 - exact(proj1(proj2(proj2(subgroup_local_work_decreases _ _ _ _ Step)))).
 - destruct(_&&_);[injection Step as <-;reflexivity|discriminate].
 - contradiction.
Qed.
Lemma subgroup_publish_values:forall term state next,
 subgroup_step subgroup_full32 term SubgroupPublish state=Some next ->
 subgroup_published state=None /\subgroup_published next=Some(subgroup_accumulator(subgroup_lanes state 0)).
Proof.
 intros term state next Step;unfold subgroup_step in Step.
 assert(Config:subgroup_configurationb subgroup_full32=true)by(apply subgroup_configurationb_exact;reflexivity).
 rewrite Config in Step;destruct(subgroup_published state)eqn:Before;[discriminate|].
 destruct(subgroup_control_at(subgroup_lanes state 0));try discriminate;injection Step as <-;split;reflexivity.
Qed.
Definition subgroup_launch_valid active counts terms state:=
 (forall output,(output<active)%nat ->subgroup_reachable subgroup_full32(terms output)
   (subgroup_initial(subgroup_source_indices(counts output)))(subgroup_warps state output)) /\
 NoDup(map fst(subgroup_write_log state)) /\
 (forall output result,subgroup_published(subgroup_warps state output)=Some result <->In(output,result)(subgroup_write_log state)) /\
 Forall(fun output=>(output<active)%nat)(map fst(subgroup_write_log state)).
Lemma subgroup_launch_initial_valid:forall active counts terms,
 subgroup_launch_valid active counts terms(subgroup_launch_initial(fun output=>subgroup_source_indices(counts output))).
Proof.
 intros;split;[intros;constructor|split;[constructor|split]].
 - intros;cbn;split;[discriminate|contradiction].
 - constructor.
Qed.
Lemma subgroup_launch_nonpublish_valid:forall active counts terms state output action local,
 subgroup_launch_valid active counts terms state ->(output<active)%nat ->
 subgroup_step subgroup_full32(terms output)action(subgroup_warps state output)=Some local ->
 subgroup_published local=subgroup_published(subgroup_warps state output) ->
 subgroup_launch_valid active counts terms
 {|subgroup_warps:=subgroup_set_warp(subgroup_warps state)output local;subgroup_write_log:=subgroup_write_log state|}.
Proof.
 intros active counts terms state output action local[Reach[Distinct[Values Bounds]]]Output Step Published.
 split.
 - intros other Other;cbn[subgroup_warps];destruct(Nat.eq_dec other output)as[->|Different].
   + rewrite subgroup_warp_set_selected;eapply SubgroupAdvance;[apply Reach;exact Output|exact Step].
   + rewrite subgroup_warp_set_other by exact Different;apply Reach;exact Other.
 - split;[exact Distinct|split;[|exact Bounds]].
   intros other result;cbn[subgroup_warps subgroup_write_log];destruct(Nat.eq_dec other output)as[->|Different].
   + rewrite subgroup_warp_set_selected,Published;apply Values.
   + rewrite subgroup_warp_set_other by exact Different;apply Values.
Qed.
Lemma subgroup_launch_publish_valid:forall active counts terms state output local,
 subgroup_launch_valid active counts terms state ->(output<active)%nat ->
 subgroup_step subgroup_full32(terms output)SubgroupPublish(subgroup_warps state output)=Some local ->
 subgroup_launch_valid active counts terms
 {|subgroup_warps:=subgroup_set_warp(subgroup_warps state)output local;
   subgroup_write_log:=(output,subgroup_accumulator(subgroup_lanes(subgroup_warps state output)0))::subgroup_write_log state|}.
Proof.
 intros active counts terms state output local[Reach[Distinct[Values Bounds]]]Output Step.
 destruct(subgroup_publish_values _ _ _ Step)as[Before Published].
 assert(Absent:~In output(map fst(subgroup_write_log state))).
 { intros Member;apply in_map_iff in Member as[[other value][Same Member]];cbn in Same;subst other.
   apply(proj2(Values output value))in Member;rewrite Before in Member;discriminate. }
 split.
 - intros other Other;cbn[subgroup_warps];destruct(Nat.eq_dec other output)as[->|Different].
   + rewrite subgroup_warp_set_selected;eapply SubgroupAdvance;[apply Reach;exact Output|exact Step].
   + rewrite subgroup_warp_set_other by exact Different;apply Reach;exact Other.
 - split;[constructor;assumption|split].
   + intros other result;cbn[subgroup_warps subgroup_write_log];destruct(Nat.eq_dec other output)as[->|Different].
     * rewrite subgroup_warp_set_selected,Published;split.
       -- intros Equal;injection Equal as <-;left;reflexivity.
       -- intros[Equal|Member];[injection Equal as <-;reflexivity|].
          apply(proj2(Values output result))in Member;rewrite Before in Member;discriminate.
     * rewrite subgroup_warp_set_other by exact Different;split.
       -- intros Value;right;apply(proj1(Values other result));exact Value.
       -- intros[Equal|Member];[injection Equal as Equal _;congruence|apply(proj2(Values other result));exact Member].
   + constructor;assumption.
Qed.
Theorem subgroup_launch_step_preserves_valid:forall active counts terms state output action next,
 subgroup_launch_valid active counts terms state ->subgroup_launch_step active terms output action state=Some next ->
 subgroup_launch_valid active counts terms next.
Proof.
 intros active counts terms state output action next Valid Step;unfold subgroup_launch_step in Step.
 destruct(Nat.ltb output active)eqn:Output;[|discriminate];apply Nat.ltb_lt in Output.
 destruct(subgroup_step subgroup_full32(terms output)action(subgroup_warps state output))as[local|]eqn:Local;[|discriminate].
 injection Step as <-;destruct action.
 - eapply subgroup_launch_nonpublish_valid;[exact Valid|exact Output|exact Local|exact(subgroup_nonpublish_frame _ (SubgroupLocal lane) _ _ ltac:(discriminate) Local)].
 - eapply subgroup_launch_nonpublish_valid;[exact Valid|exact Output|exact Local|exact(subgroup_nonpublish_frame _ SubgroupRendezvous _ _ ltac:(discriminate) Local)].
 - eapply subgroup_launch_publish_valid;eassumption.
Qed.
Theorem subgroup_launch_reachable_valid:forall active counts terms state,
 subgroup_launch_reachable active terms(subgroup_launch_initial(fun output=>subgroup_source_indices(counts output)))state ->
 subgroup_launch_valid active counts terms state.
Proof.
 intros active counts terms state Reach;induction Reach;[apply subgroup_launch_initial_valid|eapply subgroup_launch_step_preserves_valid;eassumption].
Qed.
Theorem subgroup_launch_publication_order:forall active counts terms state,
 subgroup_launch_reachable active terms(subgroup_launch_initial(fun output=>subgroup_source_indices(counts output)))state ->
 subgroup_launch_finished active state ->Permutation(map fst(subgroup_write_log state))(seq 0 active).
Proof.
 intros active counts terms state Reach Finished.
 destruct(subgroup_launch_reachable_valid _ _ _ _ Reach)as[Local[Distinct[Values Bounds]]].
 apply NoDup_Permutation;[exact Distinct|apply seq_NoDup|].
 intros output;rewrite in_seq;split.
 - intros Member;rewrite Forall_forall in Bounds;specialize(Bounds output Member);lia.
 - intros[Low High];destruct(Finished output High)as[_[value Published]].
   apply in_map_iff;exists(output,value);split;[reflexivity|apply(proj1(Values _ _));exact Published].
Qed.
Theorem subgroup_launch_each_publication_exact:forall active counts terms state output result initial,
 subgroup_launch_reachable active terms(subgroup_launch_initial(fun output=>subgroup_source_indices(counts output)))state ->
 In(output,result)(subgroup_write_log state) ->
 subgroup_i32_add initial result=subgroup_i32_fold(map(terms output)(seq 0(counts output)))initial.
Proof.
 intros active counts terms state output result initial Reach Member.
 destruct(subgroup_launch_reachable_valid _ _ _ _ Reach)as[Local[Distinct[Values Bounds]]].
 assert(Output:(output<active)%nat).
 { rewrite Forall_forall in Bounds;apply Bounds;apply in_map_iff;exists(output,result);auto. }
 eapply subgroup_published_refines_scalar_fold;[apply Local;exact Output|apply(proj2(Values _ _));exact Member].
Qed.

Lemma subgroup_write_cells_equiv:forall first second offset bytes,
 (forall address,first address=second address) ->forall address,
 write_bytes first offset bytes address=write_bytes second offset bytes address.
Proof. intros first second offset bytes Same address;unfold write_bytes;destruct(_&&_);[reflexivity|apply Same]. Qed.
Lemma subgroup_reference_cells_same_order:forall outputs first second payload,
 (forall address,first address=second address) ->forall address,
 subgroup_reference_cells payload outputs first address=subgroup_reference_cells payload outputs second address.
Proof.
 induction outputs;intros first second payload Same address;[apply Same|cbn[subgroup_reference_cells]].
 apply subgroup_write_cells_equiv;intros;apply IHoutputs;exact Same.
Qed.
Lemma subgroup_reference_writes_commute:forall payload first second cells,
 (forall output,List.length(payload output)=4%nat) ->forall address,
 write_bytes(write_bytes cells(4*Z.of_nat first)(payload first))(4*Z.of_nat second)(payload second)address=
 write_bytes(write_bytes cells(4*Z.of_nat second)(payload second))(4*Z.of_nat first)(payload first)address.
Proof.
 intros payload first second cells Length address;destruct(Nat.eq_dec first second)as[->|Different];[reflexivity|].
 apply write_bytes_commute;rewrite !Length;cbn[Z.of_nat].
 destruct(Nat.lt_trichotomy first second)as[Less|[Equal|Less]];[left|contradiction|right];lia.
Qed.
Theorem subgroup_reference_cells_permutation:forall payload first second,
 (forall output,List.length(payload output)=4%nat) ->Permutation first second ->forall cells address,
 subgroup_reference_cells payload first cells address=subgroup_reference_cells payload second cells address.
Proof.
 intros payload first second Length Perm;induction Perm;intros cells address;cbn[subgroup_reference_cells];[reflexivity| | |].
 - apply subgroup_write_cells_equiv;intros;apply IHPerm.
 - apply subgroup_reference_writes_commute;exact Length.
 - rewrite IHPerm1;apply IHPerm2.
Qed.
Definition subgroup_source_payload (counts:nat->nat) (terms:nat->nat->Z) (initial:nat->Z) (epilogue:nat->Z->list Z) output:=
 epilogue output(subgroup_i32_fold(map(terms output)(seq 0(counts output)))(initial output)).
Lemma subgroup_log_exact_payloads:forall log counts terms initial epilogue,
 Forall(fun entry=>subgroup_i32_add(initial(fst entry))(snd entry)=
   subgroup_i32_fold(map(terms(fst entry))(seq 0(counts(fst entry))))(initial(fst entry)))log ->
 forall cells address,subgroup_log_cells initial epilogue log cells address=
 subgroup_reference_cells(subgroup_source_payload counts terms initial epilogue)(map fst log)cells address.
Proof.
 intros log counts terms initial epilogue Values;induction Values as[|[output result]rest Value Tail IH];intros cells address;[reflexivity|].
 cbn[subgroup_log_cells subgroup_reference_cells map fst snd];cbn[fst snd]in Value.
 unfold subgroup_source_payload at 1;rewrite Value;apply subgroup_write_cells_equiv;intros;apply IH.
Qed.
Theorem subgroup_complete_launch_bytes:forall active counts terms state initial epilogue,
 subgroup_launch_reachable active terms(subgroup_launch_initial(fun output=>subgroup_source_indices(counts output)))state ->
 subgroup_launch_finished active state ->
 (forall output,List.length(subgroup_source_payload counts terms initial epilogue output)=4%nat) ->
 forall cells address,
 subgroup_log_cells initial epilogue(subgroup_write_log state)cells address=
 subgroup_reference_cells(subgroup_source_payload counts terms initial epilogue)(seq 0 active)cells address.
Proof.
 intros active counts terms state initial epilogue Reach Finished Length cells address.
 rewrite(subgroup_log_exact_payloads(subgroup_write_log state)counts terms initial epilogue).
 - apply subgroup_reference_cells_permutation;[exact Length|eapply subgroup_launch_publication_order;eassumption].
 - apply Forall_forall;intros[output result]Member;cbn[fst snd];eapply subgroup_launch_each_publication_exact;eassumption.
Qed.
Lemma subgroup_reference_cells_frame:forall outputs payload cells address,
 (forall output,In output outputs ->address<4*Z.of_nat output \/4*Z.of_nat output+Z.of_nat(List.length(payload output))<=address) ->
 subgroup_reference_cells payload outputs cells address=cells address.
Proof.
 induction outputs;intros payload cells address Apart;[reflexivity|].
 cbn[subgroup_reference_cells];rewrite write_bytes_frame by(apply Apart;left;reflexivity).
 apply IHoutputs;intros output Member;apply Apart;right;exact Member.
Qed.
Theorem subgroup_inactive_and_guard_bytes_preserved:forall active counts terms state initial epilogue,
 subgroup_launch_reachable active terms(subgroup_launch_initial(fun output=>subgroup_source_indices(counts output)))state ->
 subgroup_launch_finished active state ->
 (forall output,List.length(subgroup_source_payload counts terms initial epilogue output)=4%nat) ->
 forall cells address,address<0 \/4*Z.of_nat active<=address ->
 subgroup_log_cells initial epilogue(subgroup_write_log state)cells address=cells address.
Proof.
 intros active counts terms state initial epilogue Reach Finished Length cells address Outside.
 rewrite(subgroup_complete_launch_bytes _ _ _ _ _ _ Reach Finished Length).
 apply subgroup_reference_cells_frame;intros output Member;apply in_seq in Member;rewrite Length;cbn[Z.of_nat].
 destruct Outside;[left|right];lia.
Qed.

Definition subgroup_launch_work active state:=
 fold_right Nat.add 0%nat(map(fun output=>subgroup_work(subgroup_warps state output))(seq 0 active)).
Theorem subgroup_launch_step_work_decreases:forall active terms state output action next,
 subgroup_launch_step active terms output action state=Some next ->
 (subgroup_launch_work active next<subgroup_launch_work active state)%nat.
Proof.
 intros active terms state output action next Step;unfold subgroup_launch_step in Step.
 destruct(Nat.ltb output active)eqn:Output;[|discriminate];apply Nat.ltb_lt in Output.
 destruct(subgroup_step subgroup_full32(terms output)action(subgroup_warps state output))as[local|]eqn:Local;[|discriminate].
 injection Step as <-;unfold subgroup_launch_work.
 eapply subgroup_work_one_changed with(selected:=output).
 - apply in_seq;lia.
 - apply seq_NoDup.
 - intros other Different;cbn[subgroup_warps];rewrite subgroup_warp_set_other by exact Different;reflexivity.
 - cbn[subgroup_warps];rewrite subgroup_warp_set_selected;eapply subgroup_step_work_decreases;exact Local.
Qed.
Lemma subgroup_launch_finishedb_exact:forall active state,
 subgroup_launch_finishedb active state=true <->subgroup_launch_finished active state.
Proof.
 intros active state;unfold subgroup_launch_finishedb,subgroup_launch_finished;rewrite forallb_forall.
 split;intros All output Bound.
 - apply subgroup_finishedb_exact,All;apply in_seq;lia.
 - apply subgroup_finishedb_exact,All;apply in_seq in Bound;lia.
Qed.
Theorem subgroup_launch_valid_progress:forall active counts terms state,
 subgroup_launch_valid active counts terms state ->~subgroup_launch_finished active state ->
 exists output action next,subgroup_launch_step active terms output action state=Some next.
Proof.
 intros active counts terms state Valid Unfinished.
 destruct(existsb(fun output=>negb(subgroup_finishedb(subgroup_warps state output)))(seq 0 active))eqn:Enabled.
 - apply existsb_exists in Enabled as[output[Member NotDone]];apply Bool.negb_true_iff in NotDone;apply in_seq in Member.
   destruct Valid as[Reach _];pose proof(subgroup_reachable_valid _ _ _ _ (Reach output ltac:(lia)))as LocalValid.
   destruct(subgroup_valid_progress _ _ _ LocalValid ltac:(intro Done;apply subgroup_finishedb_exact in Done;congruence))as[action[local Step]].
   exists output,action,{|subgroup_warps:=subgroup_set_warp(subgroup_warps state)output local;
    subgroup_write_log:=match action with
    |SubgroupPublish=>(output,subgroup_accumulator(subgroup_lanes(subgroup_warps state output)0))::subgroup_write_log state
    |_=>subgroup_write_log state end|}.
   unfold subgroup_launch_step;rewrite(proj2(Nat.ltb_lt output active)ltac:(lia)),Step;reflexivity.
 - exfalso;apply Unfinished;intros output Output;apply subgroup_finishedb_exact.
   destruct(subgroup_finishedb(subgroup_warps state output))eqn:Done;[reflexivity|].
   assert(Found:existsb(fun selected=>negb(subgroup_finishedb(subgroup_warps state selected)))(seq 0 active)=true).
   { apply existsb_exists;exists output;split;[apply in_seq;lia|rewrite Done;reflexivity]. } congruence.
Qed.
Theorem subgroup_launch_valid_completes:forall active counts terms state,
 subgroup_launch_valid active counts terms state ->exists actions final,
 subgroup_launch_run active terms actions state=Some final /\subgroup_launch_finished active final.
Proof.
 intros active counts terms state Valid.
 assert(Complete:forall work state,(subgroup_launch_work active state<=work)%nat ->subgroup_launch_valid active counts terms state ->
  exists actions final,subgroup_launch_run active terms actions state=Some final /\subgroup_launch_finished active final).
 { induction work using lt_wf_ind;intros current Budget Invariant.
   destruct(subgroup_launch_finishedb active current)eqn:Done.
   - exists [],current;split;[reflexivity|apply subgroup_launch_finishedb_exact;exact Done].
   - destruct(subgroup_launch_valid_progress _ _ _ _ Invariant
      ltac:(intro Finished;apply subgroup_launch_finishedb_exact in Finished;congruence))as[output[action[next Step]]].
     pose proof(subgroup_launch_step_work_decreases _ _ _ _ _ _ Step)as Less.
     destruct(H (subgroup_launch_work active next)ltac:(lia) next(Nat.le_refl _)
       (subgroup_launch_step_preserves_valid _ _ _ _ _ _ _ Invariant Step))as[actions[final[Run Finished]]].
     exists((output,action)::actions),final;split;[|exact Finished].
     change((match subgroup_launch_step active terms output action current with
       Some middle=>subgroup_launch_run active terms actions middle|None=>None end)=Some final).
     rewrite Step;exact Run. }
 exact(Complete(subgroup_launch_work active state)state(Nat.le_refl _)Valid).
Qed.
Theorem subgroup_launch_every_maximal_execution_finishes:forall active counts terms state,
 subgroup_launch_reachable active terms(subgroup_launch_initial(fun output=>subgroup_source_indices(counts output)))state ->
 (forall output action next,subgroup_launch_step active terms output action state<>Some next) ->subgroup_launch_finished active state.
Proof.
 intros active counts terms state Reach Maximal;destruct(subgroup_launch_finishedb active state)eqn:Finished.
 - apply subgroup_launch_finishedb_exact;exact Finished.
 - exfalso;destruct(subgroup_launch_valid_progress _ _ _ _ (subgroup_launch_reachable_valid _ _ _ _ Reach)
    ltac:(intro Done;apply subgroup_launch_finishedb_exact in Done;congruence))as[output[action[next Step]]].
   exact(Maximal _ _ _ Step).
Qed.

Theorem subgroup_launch_run_reachable:forall actions active terms initial state final,
 subgroup_launch_reachable active terms initial state ->subgroup_launch_run active terms actions state=Some final ->
 subgroup_launch_reachable active terms initial final.
Proof.
 induction actions as[|[output action]following IH];intros active terms initial state final Reach Run.
 - injection Run as <-;exact Reach.
 - cbn[subgroup_launch_run]in Run;destruct(subgroup_launch_step active terms output action state)as[next|]eqn:Step;[|discriminate].
   eapply IH;[eapply SubgroupLaunchAdvance;[exact Reach|exact Step]|exact Run].
Qed.
Theorem subgroup_physical_run_reachable:forall actions active grid terms initial state final,
 subgroup_launch_reachable active terms initial state ->subgroup_physical_run active grid terms actions state=Some final ->
 subgroup_launch_reachable active terms initial final.
Proof.
 induction actions as[|action following IH];intros active grid terms initial state final Reach Run.
 - injection Run as <-;exact Reach.
 - cbn[subgroup_physical_run]in Run.
   destruct(subgroup_physical_step active grid terms action state)as[next|]eqn:Step;[|discriminate].
   unfold subgroup_physical_step in Step;destruct(subgroup_physical_decode grid action)as[[output local]|];[|discriminate].
   eapply IH;[eapply SubgroupLaunchAdvance;[exact Reach|exact Step]|exact Run].
Qed.
Theorem subgroup_physical_implements_launch_run:forall actions active grid terms state final,
 (active<=4*grid)%nat ->subgroup_launch_run active terms actions state=Some final ->
 exists physical,subgroup_physical_run active grid terms physical state=Some final.
Proof.
 induction actions as[|[output action]following IH];intros active grid terms state final Geometry Run.
 - injection Run as <-;exists[];reflexivity.
 - cbn[subgroup_launch_run]in Run;destruct(subgroup_launch_step active terms output action state)as[next|]eqn:Step;[|discriminate].
   destruct(subgroup_physical_action_complete _ _ _ _ _ _ _ Geometry Step)as[physical[Decode Physical]].
   destruct(IH _ _ _ _ _ Geometry Run)as[rest Rest];exists(physical::rest);cbn[subgroup_physical_run];rewrite Physical;exact Rest.
Qed.
Theorem subgroup_physical_valid_completes:forall active grid counts terms state,
 (active<=4*grid)%nat ->subgroup_launch_valid active counts terms state ->exists actions final,
 subgroup_physical_run active grid terms actions state=Some final /\subgroup_launch_finished active final.
Proof.
 intros active grid counts terms state Geometry Valid.
 destruct(subgroup_launch_valid_completes _ _ _ _ Valid)as[actions[final[Run Finished]]].
 destruct(subgroup_physical_implements_launch_run _ _ _ _ _ _ Geometry Run)as[physical RunPhysical];exists physical,final;auto.
Qed.
Theorem subgroup_physical_every_maximal_execution_finishes:forall active grid counts terms state,
 (active<=4*grid)%nat ->
 subgroup_launch_reachable active terms(subgroup_launch_initial(fun output=>subgroup_source_indices(counts output)))state ->
 (forall action next,subgroup_physical_step active grid terms action state<>Some next) ->subgroup_launch_finished active state.
Proof.
 intros active grid counts terms state Geometry Reach Maximal.
 eapply subgroup_launch_every_maximal_execution_finishes;[exact Reach|].
 intros output action next Step;destruct(subgroup_physical_action_complete _ _ _ _ _ _ _ Geometry Step)as[physical[Decode Physical]].
 exact(Maximal _ _ Physical).
Qed.
Theorem subgroup_physical_run_work_bound:forall actions active grid terms state final,
 subgroup_physical_run active grid terms actions state=Some final ->
 (List.length actions+subgroup_launch_work active final<=subgroup_launch_work active state)%nat.
Proof.
 induction actions as[|action following IH];intros active grid terms state final Run.
 - injection Run as <-;cbn;lia.
 - cbn[subgroup_physical_run]in Run.
   destruct(subgroup_physical_step active grid terms action state)as[next|]eqn:Step;[|discriminate].
   unfold subgroup_physical_step in Step;destruct(subgroup_physical_decode grid action)as[[output local]|];[|discriminate].
   pose proof(subgroup_launch_step_work_decreases _ _ _ _ _ _ Step).
   specialize(IH _ _ _ _ _ Run);cbn[List.length];lia.
Qed.
