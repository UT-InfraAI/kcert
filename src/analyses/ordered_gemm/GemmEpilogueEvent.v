(** One output event of the ordered GEMM source with a general epilogue.

    The epilogue check includes the ordered GEMM check of the projection
    (GemmEpilogueTemplate.v), whose facts give the fold. The column region
    computes the ordered chain, runs the epilogue ([ge_tail_agree]) and stores
    the epilogue's word ([ge_word]) at [cbase + c]. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeTypes RuntimeStructured
 StructuredIR FloatingBits FloatingCompute FloatingValue FloatingOps RuntimeMemory.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding LaunchContext Memref.
From Kcert.Spec.machine Require Import OrderedTileGemm.
From Kcert.Analyses.integer Require Import SubgroupSourceExecution I32SubgroupMemory I32SubgroupEpilogue.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax WarpFoldFoldRun.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate Tf32SourceSteps Tf32SourceFold Tf32SourceIteration Tf32SourceEvent
  Tf32SourcePrefix.
From Kcert.Analyses.ordered_gemm Require Import GemmSourceTemplate GemmSourceIteration GemmSourceFacts GemmSourceEvent
  GemmEpilogueTemplate GemmEpilogueWord GemmEpilogueSource.
Import ListNotations.
Open Scope Z_scope.

Definition ge_dot syntax := nth 0 (wf_results syntax) 0%nat.
Definition ge_initial_scope syntax := {|ges_floats:=[ge_dot syntax];ges_conditions:=[];ges_indices:=[]|}.

Record ge_source_facts f arith syntax ids d epilogue : Prop := {
  gef_gemm:gm_source_facts f arith (ge_projection syntax ids) ids d;
  gef_tail:exists last,wf_tail syntax=epilogue++[last] /\
    tc_erase last=ge_output_index syntax ids (gid_cidx ids);
  gef_scope:exists scope',ge_tail_scope (wf_root syntax) syntax ids (ge_initial_scope syntax) epilogue=Some scope';
  gef_value:ge_tail_value epilogue=Some (wf_value syntax);
  gef_literals:forall id,ge_literalb (wf_root syntax) id=true ->
    id<>wf_row syntax /\ id<>wf_column syntax /\ id<>ge_dot syntax}.

Lemma ge_epilogue_decomposition : forall syntax ids epilogue,ge_epilogue syntax ids=Some epilogue ->
  exists last,wf_tail syntax=epilogue++[last] /\ tc_erase last=ge_output_index syntax ids (gid_cidx ids).
Proof.
  intros syntax ids epilogue E;unfold ge_epilogue in E.
  destruct (rev (wf_tail syntax)) as [|last rest] eqn:Rev;[discriminate|].
  destruct (tc_instructions_equalb _ _) eqn:Equal;[|discriminate].
  apply tc_instructions_equalb_spec in Equal;injection Equal as Erased;injection E as <-.
  exists last;split;[|exact Erased].
  rewrite <-(rev_involutive (wf_tail syntax)),Rev;reflexivity.
Qed.

Theorem ge_source_checkb_sound : forall f arith syntax ids d epilogue,
  ge_epilogue syntax ids=Some epilogue -> ge_source_checkb f arith syntax ids d epilogue=true ->
  ge_source_facts f arith syntax ids d epilogue.
Proof.
  intros f arith syntax ids d epilogue Epilogue Checked;unfold ge_source_checkb in Checked.
  repeat rewrite Bool.andb_true_iff in Checked.
  destruct Checked as [[[[[[Exact Gemm] Nonempty] Scope] Value] Literals] Distinct].
  constructor.
  - exact (gm_source_checkb_sound _ _ _ _ _ Gemm).
  - exact (ge_epilogue_decomposition _ _ _ Epilogue).
  - unfold ge_initial_scope,ge_dot.
    destruct (ge_tail_scope _ _ _ _ _) as [scope'|];[exists scope';reflexivity|discriminate].
  - destruct (ge_tail_value epilogue) as [value|];[apply Nat.eqb_eq in Value;rewrite Value;reflexivity|discriminate].
  - intros id Literal;cbn [forallb] in Literals;repeat rewrite Bool.andb_true_iff in Literals.
    destruct Literals as [Row [Column [Dot _]]].
    repeat split;intros ->;
      [rewrite Literal in Row|rewrite Literal in Column|unfold ge_dot in Literal;rewrite Literal in Dot];discriminate.
Qed.

(** The stored value is a floating result of the epilogue. *)
Lemma ge_tail_scope_floats_mono : forall root syntax ids epilogue scope scope',
  ge_tail_scope root syntax ids scope epilogue=Some scope' -> incl (ges_floats scope) (ges_floats scope').
Proof.
  intros root syntax ids epilogue;induction epilogue as [|instruction rest IH];intros scope scope' Scope.
  - cbn in Scope;injection Scope as <-;apply incl_refl.
  - destruct instruction as [id operation operands|id view indices| | | | | | | | |id operation operands|];
      cbn [ge_tail_scope] in Scope;try discriminate.
    + destruct (tc_instructions_equalb _ _);[|discriminate].
      exact (IH _ _ Scope).
    + destruct indices as [|index [|]];try discriminate;destruct (ge_load_indexb _ _ _);[|discriminate].
      intros x M;apply (IH _ _ Scope);right;exact M.
    + destruct (ge_float_kind operation) as [kind|];[|discriminate].
      destruct (ge_operandsb _ _ _ _);[|discriminate].
      intros x M;apply (IH _ _ Scope);destruct kind;cbn [ge_bind ges_floats];try (right;exact M);exact M.
Qed.
Lemma ge_tail_scope_app : forall root syntax ids pre post scope scope',
  ge_tail_scope root syntax ids scope (pre++post)=Some scope' ->
  exists middle,ge_tail_scope root syntax ids scope pre=Some middle /\ ge_tail_scope root syntax ids middle post=Some scope'.
Proof.
  intros root syntax ids pre;induction pre as [|instruction rest IH];intros post scope scope' Scope.
  - exists scope;split;[reflexivity|exact Scope].
  - destruct instruction as [id operation operands|id view indices| | | | | | | | |id operation operands|];
      cbn [app ge_tail_scope] in Scope|-*;try discriminate.
    + destruct (tc_instructions_equalb _ _);[|discriminate];exact (IH _ _ _ Scope).
    + destruct indices as [|index [|]];try discriminate;destruct (ge_load_indexb _ _ _);[|discriminate].
      exact (IH _ _ _ Scope).
    + destruct (ge_float_kind operation) as [kind|];[|discriminate].
      destruct (ge_operandsb _ _ _ _);[|discriminate];exact (IH _ _ _ Scope).
Qed.
Lemma ge_value_in_scope : forall root syntax ids epilogue scope scope' value,
  ge_tail_scope root syntax ids scope epilogue=Some scope' -> ge_tail_value epilogue=Some value -> In value (ges_floats scope').
Proof.
  intros root syntax ids epilogue scope scope' value Scope Value;unfold ge_tail_value in Value.
  destruct (rev epilogue) as [|last pre] eqn:Rev;[discriminate|].
  assert (Split:epilogue=rev pre++[last]) by (rewrite <-(rev_involutive epilogue),Rev;reflexivity).
  rewrite Split in Scope;destruct (ge_tail_scope_app _ _ _ _ _ _ _ Scope) as [middle [_ Last]].
  destruct last as [id operation operands|id view indices| | | | | | | | |id operation operands|];try discriminate.
  - injection Value as <-;cbn [ge_tail_scope] in Last.
    destruct indices as [|index [|]];try discriminate;destruct (ge_load_indexb _ _ _);[|discriminate].
    injection Last as <-;left;reflexivity.
  - cbn [ge_tail_scope] in Last.
    destruct (ge_float_kind operation) as [kind|] eqn:Kind;[|discriminate].
    destruct (ge_operandsb _ _ _ _);[|discriminate].
    destruct kind;try discriminate;injection Value as <-;injection Last as <-;left;reflexivity.
Qed.

Lemma ge_bind_fresh_unbound : forall env id value next,bind_fresh env id value=Returned next -> env id=None.
Proof. intros env id value next B;unfold bind_fresh in B;destruct (env id);[discriminate|reflexivity]. Qed.

(** The bindings of the root literals at the epilogue's start. *)
Definition ge_root_literals_bound root (env:runtime_environment) :=
  forall id,ge_literalb root id=true -> exists b,env id=Some b /\ ge_root_environment root id=Some b.

Section Event.
Variable f:gm_form.
Variable arith:gt_arithmetic.
Variable syntax:warp_fold_syntax.
Variable ids:gm_ids.
Variable d:gm_dims.
Variable epilogue:list structured_instruction.
Variable cfg:byte_memory_config.
Variable context:thread_execution_context.
Hypothesis Facts:ge_source_facts f arith syntax ids d epilogue.
Hypothesis Context:check_execution_context Index64 context=Returned tt.

Let projection:=ge_projection syntax ids.

(** The fold: the column region binds the ordered chain to [dot] and continues with the tail. *)
Lemma ge_event_fold : forall parent fuel memory after kact abase r pitch bbat n q c aview bview,
  parent (wf_zero syntax)=Some (ScalarBinding (Bits Index 0)) -> parent (wf_one syntax)=Some (ScalarBinding (Bits Index 1)) ->
  parent (wf_count syntax)=Some (ScalarBinding (Bits Index kact)) ->
  parent (gid_columns ids)=Some (ScalarBinding (Bits Index n)) ->
  (gm_at_row f=false -> parent (gid_abase ids)=Some (ScalarBinding (Bits Index abase))) ->
  (gf_at f=true -> parent (gid_pitch ids)=Some (ScalarBinding (Bits Index pitch))) ->
  parent (wf_row syntax)=Some (ScalarBinding (Bits Index r)) ->
  (gf_bt f=true -> parent (gid_bpitch ids)=Some (ScalarBinding (Bits Index q))) ->
  (gf_batched f=true -> parent (gid_bbat ids)=Some (ScalarBinding (Bits Index bbat))) ->
  parent (wf_column syntax)=Some (ScalarBinding (Bits Index c)) ->
  (forall init,wf_initial syntax=[init] -> parent init=Some (FloatingBinding (FloatBits Binary32 0))) ->
  (gm_roundedb arith=true -> tc_word_constants (gm_word_ids (gid_split ids)) parent) ->
  parent (gid_a ids)=Some (FloatingMemrefBinding Binary32 aview) ->
  parent (gid_b ids)=Some (FloatingMemrefBinding Binary32 bview) ->
  0<=kact<scalar_half Index64 Index -> 0<=abase -> 0<=r -> 0<=pitch -> 0<=bbat -> 0<=n -> 0<=q -> 0<=c ->
  gm_a_word f abase r pitch kact<scalar_half Index64 Index -> gm_b_word f bbat n q c kact<scalar_half Index64 Index ->
  eval_region_in_context fuel Index64 cfg context YieldExit [] (wf_column_region syntax) parent memory=Returned ([],after) ->
  exists rest local,tc_keeps parent local /\ parent (ge_dot syntax)=None /\
    local (ge_dot syntax)=Some (tc_word_binding (gm_event_word f arith cfg context memory aview bview kact abase r pitch bbat n q c)) /\
    eval_region_in_context rest Index64 cfg context YieldExit [] (wf_after_fold syntax) local memory=Returned ([],after).
Proof.
  intros parent fuel memory after kact abase r pitch bbat n q c aview bview Hzero Hone Hcount Hn Habase Hpitch Hr
    Hq Hbbat Hc Hinit Hwords Ha Hb K0 A0 R0 P0 BB0 N0 Q0 C0 ABound BBound Run.
  pose proof (gef_gemm _ _ _ _ _ _ Facts) as Gemm.
  assert (Column:wf_column_prefix syntax=[]) by exact (gsf_column _ _ _ _ _ Gemm).
  assert (Body:map tc_erase (wf_body syntax)=gm_body_template f arith syntax ids) by exact (gsf_body _ _ _ _ _ Gemm).
  assert (Yields:wf_yields syntax=[gid_next ids]) by exact (gsf_yields _ _ _ _ _ Gemm).
  assert (Arguments:wf_arguments syntax=[nth 0 (wf_arguments syntax) 0%nat]) by exact (gsf_arguments _ _ _ _ _ Gemm).
  assert (Results:wf_results syntax=[ge_dot syntax]) by exact (gsf_results _ _ _ _ _ Gemm).
  destruct (gsf_initial _ _ _ _ _ Gemm) as [init [Init _]];change (wf_initial syntax=[init]) in Init.
  change (scalar_half Index64 Index) with 9223372036854775808 in *.
  unfold wf_column_region in Run;rewrite Column in Run;cbn [fold_right] in Run.
  destruct (subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ Run) as [f1 [local [state [_ [Fold After]]]]];clear Run.
  unfold wf_fold_instruction in Fold.
  assert (CountRange:0<=kact<scalar_half Index64 Index) by (change (scalar_half Index64 Index) with 9223372036854775808;lia).
  destruct (warp_fold_unit_loop _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ kact _ _ Hzero Hcount Hone CountRange Fold)
    as [values [out [Initial [Typed [Loop Bound]]]]];clear Fold.
  rewrite Init in Initial;cbn [lookup_bindings] in Initial;rewrite (Hinit init Init) in Initial;cbn [bind_execution] in Initial.
  injection Initial as <-.
  rewrite Arguments in Loop.
  set (acc_id:=nth 0 (wf_arguments syntax) 0%nat) in Loop.
  match type of Loop with run_runtime_for _ _ _ ?body _ _ _ _ _=Returned _=>
    assert (BodyHyp:forall index acc returned next,0<=index<kact -> floating_raw_valid Binary32 acc ->
      body index [tc_word_binding acc] memory=Returned (returned,next) ->
      returned=[tc_word_binding (gm_event_step f arith cfg context memory aview bview abase r pitch bbat n q c index acc)]
      /\ next=memory) end.
  { intros index acc returned next IndexRange Valid BodyRun.
    destruct (bind_runtime_values parent [wf_induction syntax;acc_id] [ScalarBinding (make_bits Index64 Index index);
      tc_word_binding acc]) as [env|e| |e|e] eqn:Bind;cbn [bind_execution] in BodyRun;try discriminate.
    destruct (tc_bind_two _ _ _ _ _ _ Bind) as [Ht [Hacc Keep]].
    rewrite tc_index_value in Ht by (change (scalar_half Index64 Index) with 9223372036854775808;lia).
    pose proof (gm_a_word_mono f abase r pitch index kact ltac:(lia) P0) as AI.
    pose proof (gm_b_word_mono f bbat n q c index kact ltac:(lia) N0 Q0) as BI.
    destruct (gm_iteration cfg context ids Context f arith syntax _ env memory _ returned next index acc abase r pitch bbat n q c
      aview bview Body Yields
      (fun E=>tc_word_constants_keep _ _ _ (Hwords E) Keep) Ht Hacc Valid
      (Keep _ _ Hn) (fun E=>Keep _ _ (Habase E)) (fun E=>Keep _ _ (Hpitch E)) (fun _=>Keep _ _ Hr)
      (fun E=>Keep _ _ (Hq E)) (fun E=>Keep _ _ (Hbbat E)) (Keep _ _ Hc) (Keep _ _ Ha) (Keep _ _ Hb)
      ltac:(lia) A0 R0 P0 BB0 N0 Q0 C0 ltac:(change (scalar_half Index64 Index) with 9223372036854775808;lia)
      ltac:(change (scalar_half Index64 Index) with 9223372036854775808;lia) BodyRun) as [Returned Same].
    split;[rewrite Returned;reflexivity|exact Same]. }
  assert (SeedValid:floating_raw_valid Binary32 0) by (unfold floating_raw_valid;cbn;lia).
  destruct (tc_unit_fold (floating_raw_valid Binary32) _ _ _ _ kact
    (gm_event_step f arith cfg context memory aview bview abase r pitch bbat n q c)
    memory 0 0 out state (fun index acc _=>gm_word_step_valid _ _ _ _) BodyHyp SeedValid Loop) as [Out State].
  subst state;rewrite Z.sub_0_r in Out.
  rewrite Results in Bound;subst out.
  cbn [bind_runtime_values] in Bound.
  destruct (bind_fresh parent (ge_dot syntax) _) as [bound|x| |x|x] eqn:BindDot;cbn [bind_execution] in Bound;try discriminate.
  injection Bound as <-.
  exists f1,bound;split;[exact (tc_keeps_fresh _ _ _ _ BindDot)|].
  split;[exact (ge_bind_fresh_unbound _ _ _ _ BindDot)|split;[exact (tc_fresh _ _ _ _ BindDot)|exact After]].
Qed.

(** The epilogue's loads read the parent's views. *)
Definition ge_event_load (parent:runtime_environment) memory : nat->nat->option Z :=
  fun view n=>match parent view with
    | Some (FloatingMemrefBinding Binary32 descriptor)=>Some (tc_load_word cfg context memory descriptor (Z.of_nat n))
    | _=>None end.

Theorem ge_event_store : forall parent fuel memory after kact abase r pitch bbat n q cbase c aview bview oview,
  parent (wf_zero syntax)=Some (ScalarBinding (Bits Index 0)) -> parent (wf_one syntax)=Some (ScalarBinding (Bits Index 1)) ->
  parent (wf_count syntax)=Some (ScalarBinding (Bits Index kact)) ->
  parent (gid_columns ids)=Some (ScalarBinding (Bits Index n)) ->
  (gm_at_row f=false -> parent (gid_abase ids)=Some (ScalarBinding (Bits Index abase))) ->
  (gf_at f=true -> parent (gid_pitch ids)=Some (ScalarBinding (Bits Index pitch))) ->
  parent (wf_row syntax)=Some (ScalarBinding (Bits Index r)) ->
  (gf_bt f=true -> parent (gid_bpitch ids)=Some (ScalarBinding (Bits Index q))) ->
  (gf_batched f=true -> parent (gid_bbat ids)=Some (ScalarBinding (Bits Index bbat))) ->
  parent (gid_cbase ids)=Some (ScalarBinding (Bits Index cbase)) ->
  parent (wf_column syntax)=Some (ScalarBinding (Bits Index c)) ->
  (forall init,wf_initial syntax=[init] -> parent init=Some (FloatingBinding (FloatBits Binary32 0))) ->
  (gm_roundedb arith=true -> tc_word_constants (gm_word_ids (gid_split ids)) parent) ->
  parent (gid_a ids)=Some (FloatingMemrefBinding Binary32 aview) ->
  parent (gid_b ids)=Some (FloatingMemrefBinding Binary32 bview) ->
  parent (wf_view syntax)=Some (FloatingMemrefBinding Binary32 oview) ->
  view_element oview=Store32 -> view_offset oview=0 -> view_strides oview=[1] ->
  ge_root_literals_bound (wf_root syntax) parent ->
  (forall view,In view (ge_tail_views epilogue) -> exists descriptor,parent view=Some (FloatingMemrefBinding Binary32 descriptor)) ->
  0<=kact<scalar_half Index64 Index -> 0<=abase -> 0<=r -> 0<=pitch -> 0<=bbat -> 0<=n -> 0<=q -> 0<=c ->
  cbase=r*n -> r<scalar_half Index64 Index ->
  gm_a_word f abase r pitch kact<scalar_half Index64 Index -> gm_b_word f bbat n q c kact<scalar_half Index64 Index ->
  cbase+c<scalar_half Index64 Index ->
  eval_region_in_context fuel Index64 cfg context YieldExit [] (wf_column_region syntax) parent memory=Returned ([],after) ->
  exists allocation,memory (view_allocation oview)=Some allocation /\
  after=subgroup_output_memory memory (view_allocation oview) allocation
    (write_bytes (allocation_cells allocation) (4*(cbase+c))
      (encode_integer (config_byte_order cfg) Store32
        (ge_word (wf_root syntax) epilogue (ge_dot syntax) (wf_row syntax) (wf_column syntax) (Z.to_nat n)
          (ge_event_load parent memory) (Z.to_nat r) (Z.to_nat c)
          (gm_event_word f arith cfg context memory aview bview kact abase r pitch bbat n q c)))).
Proof.
  intros parent fuel memory after kact abase r pitch bbat n q cbase c aview bview oview Hzero Hone Hcount Hn Habase Hpitch Hr
    Hq Hbbat Hcbase Hc Hinit Hwords Ha Hb Hout Element Offset Strides Literals Views K0 A0 R0 P0 BB0 N0 Q0 C0 CBase RowBound
    ABound BBound OutputBound Run.
  pose proof (gef_gemm _ _ _ _ _ _ Facts) as Gemm.
  assert (IndexIs:wf_index syntax=gid_cidx ids) by exact (gsf_index _ _ _ _ _ Gemm).
  destruct (ge_event_fold parent fuel memory after kact abase r pitch bbat n q c aview bview Hzero Hone Hcount Hn Habase Hpitch Hr
    Hq Hbbat Hc Hinit Hwords Ha Hb K0 A0 R0 P0 BB0 N0 Q0 C0 ABound BBound Run) as [f1 [e1 [K1 [Fresh [Dot After]]]]].
  set (word:=gm_event_word f arith cfg context memory aview bview kact abase r pitch bbat n q c) in *.
  destruct (gef_tail _ _ _ _ _ _ Facts) as [last [Tail Erased]].
  unfold wf_after_fold in After;rewrite Tail,fold_right_app in After;cbn [fold_right] in After.
  destruct (gef_scope _ _ _ _ _ _ Facts) as [scope' Scope].
  set (root:=wf_root syntax) in *.
  set (output:=(Z.to_nat r*Z.to_nat n+Z.to_nat c)%nat).
  set (genv0:=ge_initial root (ge_dot syntax) (wf_row syntax) (wf_column syntax) (Z.to_nat r) (Z.to_nat c) word).
  assert (Small:forall z,0<=z<scalar_half Index64 Index -> ge_index_binding (Z.to_nat z)=ScalarBinding (Bits Index z)).
  { intros z Z;unfold ge_index_binding;rewrite Z2Nat.id,tc_index_value by lia;reflexivity. }
  change (scalar_half Index64 Index) with 9223372036854775808 in *.
  assert (DotRow:ge_dot syntax<>wf_row syntax) by (intros E;rewrite E,Hr in Fresh;discriminate).
  assert (DotColumn:ge_dot syntax<>wf_column syntax) by (intros E;rewrite E,Hc in Fresh;discriminate).
  assert (Agree0:ge_agree root syntax (ge_initial_scope syntax) e1 genv0).
  { intros id S;unfold ge_in_scope,ge_initial_scope in S;cbn [ges_floats ges_conditions ges_indices In] in S.
    unfold genv0,ge_initial,ge_update.
    destruct S as [[E|[]]|[[]|[[]|[E|[E|L]]]]].
    - subst id;rewrite Nat.eqb_refl;exists (tc_word_binding word);split;[exact Dot|reflexivity].
    - subst id;destruct (Nat.eqb_spec (wf_row syntax) (ge_dot syntax)) as [X|_];[congruence|].
      destruct (Nat.eqb_spec (wf_row syntax) (wf_column syntax)) as [RC|_].
      + rewrite RC in Hr;rewrite Hr in Hc;injection Hc as Same;subst c.
        exists (ScalarBinding (Bits Index r));split;[rewrite RC;apply K1,Hr|f_equal;apply Small;lia].
      + rewrite Nat.eqb_refl;exists (ScalarBinding (Bits Index r));split;[apply K1,Hr|f_equal;apply Small;lia].
    - subst id;destruct (Nat.eqb_spec (wf_column syntax) (ge_dot syntax)) as [X|_];[congruence|].
      rewrite Nat.eqb_refl;exists (ScalarBinding (Bits Index c));split;[apply K1,Hc|f_equal;apply Small;lia].
    - destruct (gef_literals _ _ _ _ _ _ Facts id L) as [NR [NC ND]].
      destruct (Nat.eqb_spec id (ge_dot syntax));[contradiction|].
      destruct (Nat.eqb_spec id (wf_column syntax));[contradiction|].
      destruct (Nat.eqb_spec id (wf_row syntax));[contradiction|].
      destruct (Literals id L) as [b [P G]];exists b;split;[apply K1,P|exact G]. }
  assert (Indices0:ge_indices_valid syntax (ge_initial_scope syntax) e1).
  { intros id [[]|[E|E]];subst id;[exists r|exists c];split;try lia;apply K1;assumption. }
  assert (Loads0:ge_loads_valid cfg context memory e1 (ge_event_load parent memory) (ge_tail_views epilogue)).
  { intros view Member;destruct (Views view Member) as [descriptor Known];exists descriptor;split;[apply K1,Known|].
    intros m;unfold ge_event_load;rewrite Known;reflexivity. }
  assert (Output0:ge_output_valid syntax ids e1 output).
  { exists cbase,c;repeat split;try (apply K1;assumption);
      change (scalar_half Index64 Index) with 9223372036854775808;try lia. }
  destruct (ge_tail_agree cfg context root syntax ids (ge_event_load parent memory) output epilogue
    (ge_initial_scope syntax) scope' e1 genv0 f1 memory _ [] after Context Scope Agree0 Indices0 Loads0 Output0 After)
    as [f2 [e2 [genv' [GeRun [K2 [AgreeEnd Remaining]]]]]].
  destruct (AgreeEnd (wf_value syntax)) as [b [Value GValue]].
  { left;exact (ge_value_in_scope _ _ _ _ _ _ _ Scope (gef_value _ _ _ _ _ _ Facts)). }
  (* the output index and the store *)
  destruct (tc_erase_scalar_inv _ _ _ _ Erased) as [o [-> [O Rs]]];cbn in O,Rs.
  destruct (subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ Remaining) as [f3 [e3 [m3 [_ [I Store]]]]].
  destruct (tc_scalar_instruction _ _ _ _ _ _ _ _ _ _ _ Context I) as [vs [v [L [V [B ->]]]]].
  cbn [lookup_scalars] in L;rewrite (K2 _ _ (K1 _ _ Hcbase)),(K2 _ _ (K1 _ _ Hc)) in L;cbn [bind_execution] in L;
    injection L as <-.
  apply (tc_eval_binary _ _ Add) in V;[|exact O|cbn;tauto].
  rewrite Rs,tc_index_value in V by (cbn [tc_binary_value];change (scalar_half Index64 Index) with 9223372036854775808;lia).
  cbn [tc_binary_value] in V;subst v.
  pose proof (tc_fresh _ _ _ _ B) as Hidx;pose proof (tc_keeps_fresh _ _ _ _ B) as K3.
  destruct (subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ Store) as [f4 [e4 [m4 [_ [I4 End]]]]].
  destruct (subgroup_source_empty_end _ _ _ _ _ _ _ _ _ End) as [_ ->].
  unfold wf_store,eval_instruction_in_context in I4;rewrite Context in I4;cbn [bind_execution] in I4.
  unfold lookup_runtime_view in I4;rewrite (K3 _ _ (K2 _ _ (K1 _ _ Hout))) in I4;cbn [bind_execution] in I4.
  unfold lookup_binding in I4;rewrite (K3 _ _ Value) in I4;cbn [bind_execution] in I4.
  rewrite IndexIs in I4;cbn [lookup_scalars] in I4;rewrite Hidx in I4;cbn [bind_execution] in I4.
  destruct b as [sv|mv|fv|fmt mv];cbn [bind_execution] in I4;try discriminate;
  match type of I4 with context[eval_runtime_memref_store ?a ?b ?c ?d ?e ?f ?g]=>
    destruct (eval_runtime_memref_store a b c d e f g) as [written|x| |x|x] eqn:Written end;
    cbn [bind_execution] in I4;try discriminate;
  injection I4 as _ <-;
  destruct (subgroup_fp32_store_effect _ _ _ _ _ _ _ Element Offset Strides Written)
    as [raw [allocation [Binding [Range [Present Final]]]]];try discriminate.
  injection Binding as ->.
  exists allocation;split;[exact Present|rewrite Final].
  unfold ge_word;rewrite (gef_value _ _ _ _ _ _ Facts).
  fold output genv0;rewrite GeRun,GValue;reflexivity.
Qed.

End Event.
