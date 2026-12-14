(** * The lane-strided fold of one thread
    Lane [l] of an output's warp adds the words [l], [l+32], ... of the output.
    Each iteration repeats the serial iteration of the same word from its own
    accumulator. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics ExecutionOutcome RuntimeTypes RuntimeBinding RuntimeStructured Structured StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory Memref LaunchContext ThreadStep AccessEvents Trace I32Subgroup.
From Kcert.Analyses Require Import phases.PhaseRun phases.SegmentRun phases.SegmentFold prefix.PrefixExecution execution.StridedReductionIteration
  integer.SourceI32Fold integer.NormalizedI32Subgroup integer.SubgroupNativeRecipe integer.SubgroupSourceExecution integer.SubgroupSourceOutput
  warpexchange.CodeTransport.
From Kcert.Forms.warp_exchange Require Import SubgroupBody SubgroupSource SubgroupSteps.
Import ListNotations.
Open Scope Z_scope.

Local Notation index value:=(ScalarBinding (Bits Index value)).
Local Notation i32 value:=(ScalarBinding (Bits (Integer W32) value)).

Lemma wsf_flat : forall region code ids,wsb_flat region=Some (code,ids) -> region=fold_right RegionDo (RegionEnd YieldExit ids) code.
Proof.
  fix IH 1;intros [kind ids|instruction next] code found Flat;cbn [wsb_flat] in Flat.
  - destruct kind;[injection Flat as <- <-;reflexivity|discriminate].
  - destruct (wsb_flat next) as [[rest last]|] eqn:Next;[|discriminate];injection Flat as <- <-;cbn [fold_right];rewrite <-(IH _ _ _ Next);reflexivity.
Qed.
Lemma wsf_types : forall value,0<=value<subgroup_i32_modulus -> runtime_arguments_check Index64 [wsb_i32] [i32 value]=true.
Proof.
  intros value Range;change (runtime_arguments_check Index64 [wsb_i32] [i32 value]) with (true && value_wfb Index64 (Bits (Integer W32) value) && true).
  rewrite (wst_word_wf value Range);reflexivity.
Qed.
Lemma wsf_add_range : forall x y,0<=subgroup_i32_add x y<subgroup_i32_modulus.
Proof. intros;apply Z.mod_pos_bound;reflexivity. Qed.

Section Fold.
Variable syntax:subgroup_source_syntax.
Variable cfg:byte_memory_config.
Variables source_context context:thread_execution_context.
Hypothesis source_checked:check_execution_context Index64 source_context=Returned tt.
Hypothesis checked:check_execution_context Index64 context=Returned tt.
Variables before memory:byte_memory.
Variable forbidden:nat.
Hypothesis agree:forall id,id<>forbidden -> before id=memory id.
Hypothesis global:forall id allocation,memory id=Some allocation -> allocation_domain allocation=GlobalDomain.
Variable views:list nat.
Variables (code:list structured_instruction) (next:nat) (later:list nat).
Hypothesis word_code:wsb_word_code syntax=Some (code,next).
Hypothesis flow:ct_flow views [source_carry syntax] code=Some later.
Hypothesis yielded:In next later.
Hypothesis distinct:NoDup (source_induction syntax::source_carry syntax::flat_map ct_defines code).
Variables parent native:runtime_environment.
Hypothesis related:forall id value,parent id=Some value -> native id=Some value.
Hypothesis readable:ct_views forbidden views native.
Hypothesis open:forall id,In id (source_induction syntax::source_carry syntax::flat_map ct_defines code) -> native id=None.
Variable count:nat.
Variable term:nat->Z.
Hypothesis iterations:forall index,(index<count)%nat -> exists fuel carry,0<=carry<subgroup_i32_modulus /\
  subgroup_source_fold_body syntax fuel cfg source_context parent (Z.of_nat index) [source_i32_binding carry] before=
    Returned ([source_i32_binding (subgroup_i32_add carry (term index))],before).

Lemma wsf_iteration : forall position carry,(position<count)%nat -> 0<=carry<subgroup_i32_modulus -> exists local steps after,
  bind_runtime_values native [source_induction syntax;source_carry syntax] [ScalarBinding (make_bits Index64 Index (Z.of_nat position));i32 carry]=Returned local /\
  segment_run Index64 cfg context YieldExit [wsb_i32] (source_word_region syntax) local memory steps (RegionEnd YieldExit [next]) after memory /\
  lookup_bindings after [next]=Returned [i32 (subgroup_i32_add carry (term position))] /\ ct_reads forbidden steps.
Proof.
  intros position carry Position Carry;destruct (iterations _ Position) as [fuel [origin [Origin Run]]].
  unfold subgroup_source_fold_body in Run;cbn [bind_runtime_values] in Run.
  apply NoDup_cons_iff in distinct as [NewInduction Distinct];apply NoDup_cons_iff in Distinct as [NewCarry Distinct].
  destruct (bind_fresh parent (source_induction syntax) _) as [one|r| |r|r] eqn:One;cbn [bind_execution] in Run;try discriminate.
  destruct (bind_fresh one (source_carry syntax) _) as [first|r| |r|r] eqn:Two;cbn [bind_execution bind_runtime_values] in Run;try discriminate.
  destruct (wst_extends_bind native [] native (source_induction syntax) (ScalarBinding (make_bits Index64 Index (Z.of_nat position)))
    (wst_extends_refl native) (fun x=>x) (open _ (or_introl eq_refl))) as [middle [Middle Extends]].
  destruct (wst_extends_bind native _ middle (source_carry syntax) (i32 carry) Extends
    ltac:(intros [Same|[]];apply NewInduction;left;symmetry;exact Same) (open _ (or_intror (or_introl eq_refl)))) as [second [Second Extends']].
  exists second;cbn [bind_runtime_values];rewrite Middle;cbn [bind_execution];rewrite Second;cbn [bind_execution].
  destruct Extends' as [Outside [Known _]].
  assert (Open:forall id,In id (flat_map ct_defines code) -> second id=None).
  { intros id Member;rewrite Outside;[exact (open _ (or_intror (or_intror Member)))|].
    intros [<-|[<-|[]]];[exact (NewCarry Member)|apply NewInduction;right;exact Member]. }
  assert (Related:ct_related (carry-origin) [source_carry syntax] first second).
  { assert (Same:forall other,first other=if Nat.eqb other (source_carry syntax) then Some (source_i32_binding origin) else
      if Nat.eqb other (source_induction syntax) then Some (ScalarBinding (make_bits Index64 Index (Z.of_nat position))) else parent other).
    { intros other;unfold bind_fresh in One,Two;destruct (parent (source_induction syntax));[discriminate|];injection One as <-.
      cbn beta in Two;destruct (if Nat.eqb (source_carry syntax) (source_induction syntax) then _ else _);[discriminate|];injection Two as <-;reflexivity. }
    constructor.
    - intros id value Found Apart;rewrite Same in Found;destruct (Nat.eqb_spec id (source_carry syntax)) as [->|Other];[destruct Apart;left;reflexivity|].
      destruct (Nat.eqb_spec id (source_induction syntax)) as [->|Different].
      + injection Found as <-;apply Known;right;left;reflexivity.
      + rewrite Outside;[exact (related _ _ Found)|cbn;intuition congruence].
    - intros id [<-|[]];exists (Bits (Integer W32) origin),(Bits (Integer W32) carry);split;[rewrite Same,Nat.eqb_refl;reflexivity|].
      split;[apply Known;left;reflexivity|split;[reflexivity|split;[exact Origin|]]].
      replace (origin+(carry-origin)) with carry by lia;rewrite Z.mod_small by exact Carry;reflexivity. }
  assert (Views:ct_views forbidden views second).
  { intros id Member;destruct (readable id Member) as [binding [Found Apart]];exists binding;split;[rewrite Outside;[exact Found|]|exact Apart].
    cbn [map fst In];intros [<-|[<-|[]]];[rewrite (open _ (or_intror (or_introl eq_refl))) in Found|rewrite (open _ (or_introl eq_refl)) in Found];discriminate. }
  unfold wsb_word_code in word_code;destruct (wsb_flat (source_word_region syntax)) as [[found ids]|] eqn:Flat;[|discriminate].
  destruct ids as [|id [|]];try discriminate;injection word_code as -> ->;apply wsf_flat in Flat;rewrite Flat in Run |- *.
  destruct (region_prefix_returned _ _ _ _ _ _ _ _ _ _ _ _ Run) as [rest [local [state [Prefix Tail]]]].
  destruct (ct_run cfg source_context context before memory forbidden agree checked global (carry-origin) views code fuel YieldExit [wsb_i32]
    _ _ _ _ _ _ _ flow Distinct Open Related Views Prefix) as [-> [steps [after [Code [After [_ [Reads _]]]]]]].
  exists steps,after;split;[reflexivity|split;[exact (Code (RegionEnd YieldExit [next]))|split;[|exact Reads]]].
  destruct (ct_shifted _ _ _ _ After _ yielded) as [a [b [A [B Shift]]]].
  assert (Value:a=Bits (Integer W32) (subgroup_i32_add origin (term position))).
  { destruct rest;cbn [eval_region_in_context] in Tail;rewrite source_checked in Tail;cbn [bind_execution exit_eqb] in Tail;[discriminate|].
    apply source_i32_checked_result in Tail;cbn [lookup_bindings] in Tail;rewrite A in Tail;cbn [bind_execution] in Tail;injection Tail as ->;reflexivity. }
  subst a;destruct Shift as [_ [_ ->]];cbn [lookup_bindings];rewrite B;cbn [bind_execution];do 4 f_equal.
  unfold subgroup_i32_add;change subgroup_i32_modulus with 4294967296;rewrite Zplus_mod_idemp_l;f_equal;lia.
Qed.

Hypothesis count_range:Z.of_nat count+32<scalar_half Index64 Index.
Lemma wsf_loop : forall results rest expected types fuel start carry,(count<=start+fuel*32)%nat -> 0<=carry<subgroup_i32_modulus -> exists steps,
  loop_iterations Index64 cfg context {|resume_exit:=expected;resume_types:=types;resume_results:=results;resume_region:=rest;resume_environment:=native|}
    (source_induction syntax) [source_carry syntax] [wsb_i32] (source_word_region syntax) (Z.of_nat count) 32 (Z.of_nat start) [i32 carry] memory steps
    [i32 (subgroup_i32_fold (map term (strided_runtime_indices fuel start count 32)) carry)] memory /\ ct_reads forbidden steps.
Proof.
  intros results rest expected types;induction fuel as [|fuel IH];intros start carry Budget Carry.
  - exists [];split;[cbn [strided_runtime_indices map subgroup_i32_fold];rewrite Z.mod_small by exact Carry;
      apply LoopExit;[lia|exact (wsf_types _ Carry)]|intros event []].
  - cbn [strided_runtime_indices];destruct (Nat.ltb_spec start count) as [Inside|Done].
    + destruct (wsf_iteration start carry Inside Carry) as [local [steps [after [Bind [Run [Yield Reads]]]]]].
      destruct (IH (start+32)%nat (subgroup_i32_add carry (term start)) ltac:(lia) (wsf_add_range _ _)) as [more [Loop More]].
      exists (steps++None::more);split.
      * eapply LoopIteration;[lia|exact (wsf_types _ Carry)| |exact Bind|exact Run|exact Yield|apply wsf_types,wsf_add_range|].
        -- unfold signed_index_rangeb;apply Bool.andb_true_iff;split;[apply Z.leb_le|apply Z.ltb_lt];
             change (scalar_half Index64 Index) with 9223372036854775808 in *;lia.
        -- replace (Z.of_nat start+32) with (Z.of_nat (start+32)) by lia;exact Loop.
      * intros event Member;rewrite run_events_app in Member;apply in_app_or in Member as [Member|Member];[exact (Reads _ Member)|exact (More _ Member)].
    + exists [];split;[cbn [map subgroup_i32_fold];rewrite Z.mod_small by exact Carry;apply LoopExit;[lia|exact (wsf_types _ Carry)]|intros event []].
Qed.
End Fold.
