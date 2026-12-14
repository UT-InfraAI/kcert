(** * Source-derived footprints for elementwise writes and readonly rank-one accesses.
    The signature supplies storage and layout. The AST supplies indices and modes.
    Unsupported layouts and instruction forms have no footprint certificate. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics FloatingOps ExecutionOutcome RuntimeBinding StaticTypes StructuredIR RuntimeMemory.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref KernelArguments LaunchContext ThreadStep AccessEvents Trace.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import base.ContractArguments memory.RankOneAccess.
Import ListNotations.
Open Scope Z_scope.

Definition iteration_view_shape ty : option (storage_width*Z) :=
  match ty with
  | MemrefType constraints | FloatingMemrefType _ constraints =>
      match constraint_extents constraints with
      | [Some extent] => if memref_type_eqb constraints
          (rank_one_constraints (constraint_element constraints) extent)
          then Some (constraint_element constraints,extent) else None
      | _=>None end
  | _=>None end.
Theorem iteration_view_shape_sound : forall ty width extent,
  iteration_view_shape ty=Some (width,extent) ->
  ty=MemrefType (rank_one_constraints width extent) \/
  exists format,ty=FloatingMemrefType format (rank_one_constraints width extent).
Proof.
  intros ty width extent H;destruct ty as [scalar|constraints|format|format constraints];cbn in H;try discriminate;
    destruct (constraint_extents constraints) as [|[dimension|] [|other tail]];try discriminate;
    destruct (memref_type_eqb _ _) eqn:E;try discriminate;
    inversion H;subst;apply memref_type_eqb_spec in E.
  - left;f_equal;exact E.
  - right;exists format;f_equal;exact E.
Qed.

Fixpoint find_iteration_view (parameters:list (nat*runtime_type)) id : option (nat*storage_width*Z) :=
  match parameters with
  | []=>None
  | (current,ty)::rest=>if Nat.eqb id current then
      match iteration_view_shape ty with Some (width,extent)=>Some (0%nat,width,extent) | None=>None end
    else match find_iteration_view rest id with
      | Some (position,width,extent)=>Some (S position,width,extent) | None=>None end
  end.
Theorem find_iteration_view_sound : forall parameters id position width extent,
  find_iteration_view parameters id=Some (position,width,extent) ->
  exists ty,nth_error parameters position=Some (id,ty) /\ iteration_view_shape ty=Some (width,extent).
Proof.
  induction parameters as [|[current ty] rest IH];intros id position width extent H;cbn in H;[discriminate|].
  destruct (Nat.eqb id current) eqn:Eid.
  - destruct (iteration_view_shape ty) as [[actual size]|] eqn:Eshape;[|discriminate].
    inversion H;subst;apply Nat.eqb_eq in Eid;subst;exists ty;auto.
  - destruct (find_iteration_view rest id) as [[[index actual] size]|] eqn:Erest;[|discriminate].
    inversion H;subst;destruct (IH _ _ _ _ Erest) as [found [Ety Eshape]];exists found;auto.
Qed.

Record iteration_footprint := {
  iteration_argument:nat;
  iteration_width:storage_width;
  iteration_extent:Z;
  iteration_mode:access_mode;
  iteration_indexed:bool;
}.
Definition direct_iteration_footprint parameters induction view indices mode :=
  match indices with
  | [index]=>if Nat.eqb index induction then
      match find_iteration_view parameters view with
      | Some (position,width,extent)=>Some
          {|iteration_argument:=position;iteration_width:=width;iteration_extent:=extent;iteration_mode:=mode;iteration_indexed:=true|}
      | None=>None end
    else None
  | _=>None end.
Theorem direct_iteration_footprint_sound : forall parameters induction view indices mode footprint,
  direct_iteration_footprint parameters induction view indices mode=Some footprint ->
  indices=[induction] /\ iteration_mode footprint=mode /\
  find_iteration_view parameters view=Some
    (iteration_argument footprint,iteration_width footprint,iteration_extent footprint).
Proof.
  intros parameters induction view [|index [|other tail]] mode footprint H;cbn in H;try discriminate.
  destruct (Nat.eqb index induction) eqn:Eindex;[|discriminate].
  destruct (find_iteration_view parameters view) as [[[position width] extent]|] eqn:Eview;[|discriminate].
  inversion H;subst;apply Nat.eqb_eq in Eindex;subst;auto.
Qed.

(** Direct footprints retain their exact owner index. A readonly footprint may
    use any admitted rank-one index; it supplies provenance, never ownership. *)
Lemma direct_iteration_footprint_indexed : forall parameters induction view indices mode footprint,
  direct_iteration_footprint parameters induction view indices mode=Some footprint ->
  iteration_indexed footprint=true.
Proof.
  intros parameters induction view [|index [|other tail]] mode footprint H;cbn in H;try discriminate.
  destruct (Nat.eqb index induction);[|discriminate].
  destruct (find_iteration_view parameters view) as [[[position width] extent]|];[|discriminate].
  inversion H;reflexivity.
Qed.
Definition readonly_iteration_footprint parameters view (indices:list nat) :=
  match indices,find_iteration_view parameters view with
  | [_],Some (position,width,extent)=>Some
      {|iteration_argument:=position;iteration_width:=width;iteration_extent:=extent;
        iteration_mode:=ReadAccess;iteration_indexed:=false|}
  | _,_=>None end.
Lemma readonly_iteration_footprint_sound : forall parameters view indices footprint,
  readonly_iteration_footprint parameters view indices=Some footprint ->
  iteration_mode footprint=ReadAccess /\ iteration_indexed footprint=false /\
  find_iteration_view parameters view=Some
    (iteration_argument footprint,iteration_width footprint,iteration_extent footprint).
Proof.
  intros parameters view [|index [|other tail]] footprint H;cbn in H;try discriminate.
  destruct (find_iteration_view parameters view) as [[[position width] extent]|];[|discriminate].
  inversion H;subst;auto.
Qed.
Definition load_iteration_footprint parameters induction view indices :=
  match direct_iteration_footprint parameters induction view indices ReadAccess with
  | Some footprint=>Some footprint
  | None=>readonly_iteration_footprint parameters view indices end.

Definition instruction_iteration_footprints parameters induction instruction := match instruction with
  | ScalarInstruction _ _ _ | FloatingInstruction _ _ _=>Some []
  | LoadInstruction _ view indices=>match load_iteration_footprint parameters induction view indices with
      | Some footprint=>Some [footprint] | None=>None end
  | StoreInstruction view _ indices=>match direct_iteration_footprint parameters induction view indices WriteAccess with
      | Some footprint=>Some [footprint] | None=>None end
  | _=>None end.
Fixpoint region_iteration_footprints parameters induction body := match body with
  | RegionEnd YieldExit []=>Some []
  | RegionDo instruction next=>match instruction_iteration_footprints parameters induction instruction,
      region_iteration_footprints parameters induction next with
      | Some head,Some tail=>Some (head++tail) | _,_=>None end
  | _=>None end.
Fixpoint iteration_instruction_in instruction body : Prop := match body with
  | RegionDo head next=>instruction=head \/ iteration_instruction_in instruction next
  | _=>False end.
Theorem region_iteration_footprints_member : forall parameters induction body footprints instruction,
  region_iteration_footprints parameters induction body=Some footprints ->
  iteration_instruction_in instruction body ->
  exists local,instruction_iteration_footprints parameters induction instruction=Some local /\
    (forall footprint,In footprint local -> In footprint footprints).
Proof.
  intros parameters induction body;induction body as [kind values|head next IH];intros footprints instruction H Hin.
  - contradiction.
  - cbn in H,Hin;destruct (instruction_iteration_footprints _ _ head) as [local|] eqn:Ehead;[|discriminate].
    destruct (region_iteration_footprints _ _ next) as [tail|] eqn:Etail;[|discriminate].
    inversion H;subst;destruct Hin as [->|Hin].
    + exists local;split;[exact Ehead|];intros;apply in_or_app;auto.
    + destruct (IH _ _ eq_refl Hin) as [found [Efound Hfound]].
      exists found;split;[exact Efound|];intros;apply in_or_app;right;auto.
Qed.

(** Successful SSA instructions preserve all earlier argument and induction bindings. *)
Definition existing_bindings_preserved (before after:runtime_environment) :=
  forall id value,before id=Some value -> after id=Some value.
Theorem bind_fresh_preserves_existing : forall env id value next,
  bind_fresh env id value=Returned next -> existing_bindings_preserved env next.
Proof.
  intros env id value next H;unfold bind_fresh in H;destruct (env id) eqn:E;[discriminate|].
  inversion H;subst;intros other binding Eother;destruct (Nat.eqb other id) eqn:Eid;[|exact Eother].
  apply Nat.eqb_eq in Eid;subst;congruence.
Qed.
Theorem iteration_instruction_preserves_existing : forall parameters induction instruction footprints iw cfg context fuel run env memory local final,
  instruction_iteration_footprints parameters induction instruction=Some footprints ->
  eval_instruction_in_context iw cfg context fuel run instruction env memory=Returned (local,final) ->
  existing_bindings_preserved env local.
Proof.
  intros parameters induction instruction footprints iw cfg context fuel run env memory local final Hcheck Hrun.
  destruct instruction;cbn [instruction_iteration_footprints] in Hcheck;try discriminate;
    unfold eval_instruction_in_context in Hrun;
    destruct (check_execution_context _ _) as [[]|r| |r|r];cbn in Hrun;try discriminate.
  - destruct (lookup_scalars _ _) as [values|r| |r|r];cbn in Hrun;try discriminate.
    destruct (eval_scalar _ _ _) as [value|r| |r|r];cbn in Hrun;try discriminate.
    destruct (bind_fresh _ _ _) as [next|r| |r|r] eqn:E;cbn in Hrun;try discriminate.
    inversion Hrun;subst;eapply bind_fresh_preserves_existing;exact E.
  - destruct (lookup_runtime_view _ _) as [binding|r| |r|r];cbn in Hrun;try discriminate.
    destruct (lookup_scalars _ _) as [values|r| |r|r];cbn in Hrun;try discriminate.
    destruct (eval_runtime_memref_load _ _ _ _ _ _) as [value|r| |r|r];cbn in Hrun;try discriminate.
    destruct (bind_fresh _ _ _) as [next|r| |r|r] eqn:E;cbn in Hrun;try discriminate.
    inversion Hrun;subst;eapply bind_fresh_preserves_existing;exact E.
  - destruct (lookup_runtime_view _ _) as [binding|r| |r|r];cbn in Hrun;try discriminate.
    destruct (lookup_binding _ _) as [stored|r| |r|r];cbn in Hrun;try discriminate.
    destruct (lookup_scalars _ _) as [values|r| |r|r];cbn in Hrun;try discriminate.
    destruct (eval_runtime_memref_store _ _ _ _ _ _ _) as [next|r| |r|r];cbn in Hrun;try discriminate.
    inversion Hrun;subst;intros id held E;exact E.
  - destruct (lookup_bindings _ _) as [values|r| |r|r];cbn in Hrun;try discriminate.
    destruct (eval_floating_in _ _ _ _) as [value|r| |r|r];cbn in Hrun;try discriminate.
    destruct (bind_fresh _ _ _) as [next|r| |r|r] eqn:E;cbn in Hrun;try discriminate.
    inversion Hrun;subst;eapply bind_fresh_preserves_existing;exact E.
Qed.

Definition iteration_environment (parameters:list (nat*runtime_type)) values induction index (env:runtime_environment) : Prop :=
  (forall position id ty,nth_error parameters position=Some (id,ty) ->
    exists value,nth_error values position=Some value /\ env id=Some value) /\
  env induction=Some (ScalarBinding (Bits Index index)).
Theorem iteration_environment_preserved : forall parameters values induction index env local,
  existing_bindings_preserved env local -> iteration_environment parameters values induction index env ->
  iteration_environment parameters values induction index local.
Proof.
  intros parameters values induction index env local Hframe [Harguments Hindex];split;[|eapply Hframe;exact Hindex].
  intros position id ty E;destruct (Harguments _ _ _ E) as [value [Hv He]];exists value;auto.
Qed.

Theorem attached_iteration_environment : forall parameters values arguments induction index env,
  NoDup (map fst parameters) -> attach_arguments parameters values=Returned arguments ->
  bind_fresh (argument_environment arguments) induction (ScalarBinding (Bits Index index))=Returned env ->
  iteration_environment parameters values induction index env.
Proof.
  intros parameters values arguments induction index env Hids Hattach Hbind.
  destruct (attach_arguments_exact _ _ _ Hattach) as [Hsignature Hvalues].
  assert (Hargument_ids:NoDup (argument_ids arguments)).
  { rewrite <-Hsignature in Hids;unfold argument_signature in Hids;rewrite map_map in Hids;exact Hids. }
  split;[|eapply bind_fresh_lookup;exact Hbind].
  intros position id ty Hparameter;rewrite <-Hsignature in Hparameter;unfold argument_signature in Hparameter.
  rewrite nth_error_map in Hparameter;destruct (nth_error arguments position) as [argument|] eqn:Eargument;[|discriminate].
  inversion Hparameter;subst id ty;exists (argument_binding argument);split.
  - rewrite <-Hvalues,nth_error_map,Eargument;reflexivity.
  - eapply bind_fresh_preserves_existing;[exact Hbind|].
    apply lookup_argument_member;[exact Hargument_ids|eapply nth_error_In;exact Eargument].
Qed.

Theorem iteration_argument_layout : forall iw cfg parameters schema values entries id position width extent env induction index,
  input_contract_valid iw cfg (map snd parameters) schema values entries ->
  find_iteration_view parameters id=Some (position,width,extent) ->
  iteration_environment parameters values induction index env ->
  exists binding view,env id=Some binding /\ runtime_view_layout binding=Some view /\
    argument_view values position=Some view /\ view_element view=width /\
    view_offset view=0 /\ view_extents view=[extent] /\ view_strides view=[1].
Proof.
  intros iw cfg parameters schema values entries id position width extent env induction index Hi Hfind [Henv Hindex].
  destruct (find_iteration_view_sound _ _ _ _ _ Hfind) as [ty [Hty Hshape]].
  destruct (Henv _ _ _ Hty) as [value [Hvalue Hbinding]].
  assert (Hsignature:nth_error (map snd parameters) position=Some ty).
  { rewrite nth_error_map,Hty;reflexivity. }
  destruct (iteration_view_shape_sound _ _ _ Hshape) as [->|[format ->]].
  - destruct (input_contract_rank_one_view _ _ _ _ _ _ _ _ _ _ Hi Hsignature Hvalue)
      as [view [allocation [-> [Hv [Ha [Hl [Hd [Hadmit [Hw [Hs [Ho [He Hstr]]]]]]]]]]]].
    exists (MemrefBinding view),view;repeat split;assumption || reflexivity.
  - destruct (input_contract_rank_one_floating_view _ _ _ _ _ _ _ _ _ _ _ Hi Hsignature Hvalue)
      as [view [allocation [-> [Hv [Ha [Hl [Hd [Hadmit [Hw [Hs [Ho [He [Hstr Htyped]]]]]]]]]]]]].
    exists (FloatingMemrefBinding format view),view;repeat split;assumption || reflexivity.
Qed.

Theorem successful_direct_iteration_offset : forall iw view index offset,
  view_offset view=0 -> view_strides view=[1] ->
  resolve_memref_access iw view [Bits Index index]=Returned offset ->
  offset=Z.of_nat (storage_bytes (view_element view))*index.
Proof.
  intros iw view index offset Ho Hstr H;unfold resolve_memref_access in H;cbn [decode_indices] in H.
  destruct (value_wfb iw (Bits Index index));cbn in H;try discriminate.
  destruct (indices_check _ _);cbn in H;try discriminate.
  destruct (nonnegative_indexb _ _);cbn in H;try discriminate.
  inversion H;subst;unfold memref_byte_offset;rewrite Ho,Hstr;cbn [dot_indices];ring.
Qed.

Definition iteration_event_matches values index footprint event : Prop :=
  exists view,argument_view values (iteration_argument footprint)=Some view /\
    event_allocation event=view_allocation view /\ event_mode event=iteration_mode footprint /\
    event_width event=iteration_width footprint /\
    if iteration_indexed footprint
    then event_offset event=Z.of_nat (storage_bytes (iteration_width footprint))*index
    else iteration_mode footprint=ReadAccess.

Theorem instruction_iteration_event : forall iw cfg parameters schema values entries induction index instruction footprints
    context expected types following env continuation memory event,
  input_contract_valid iw cfg (map snd parameters) schema values entries ->
  instruction_iteration_footprints parameters induction instruction=Some footprints ->
  iteration_environment parameters values induction index env ->
  thread_access iw cfg context (ThreadRunning expected types (RegionDo instruction following) env continuation) memory=Returned (Some event) ->
  exists footprint,In footprint footprints /\ iteration_event_matches values index footprint event.
Proof.
  intros iw cfg parameters schema values entries induction index instruction footprints context expected types following env continuation memory event
    Hi Hcheck Henv Haccess.
  destruct instruction as [result operation operands|result view_id indices|view_id value_id indices|
    result view_id dimension|result source ty|result source offsets sizes steps ty|result operation operands|
    scope phase|condition results result_types yes no|lower upper step local_induction args initial results result_types body|
    result operation operands|name];cbn [thread_access] in Haccess;try discriminate.
  - cbn [instruction_iteration_footprints] in Hcheck;unfold load_iteration_footprint in Hcheck.
    destruct (direct_iteration_footprint _ _ _ _ _) as [footprint|] eqn:Efoot.
    +
    inversion Hcheck;subst;destruct (direct_iteration_footprint_sound _ _ _ _ _ _ Efoot) as [-> [Hmode Hfind]].
    destruct (iteration_argument_layout _ _ _ _ _ _ _ _ _ _ _ _ _ Hi Hfind Henv)
      as [binding [view [Hbinding [Hlayout [Hview [Hwidth [Hoffset [Hextent Hstr]]]]]]]].
    assert (Hlookup:lookup_runtime_view env view_id=Returned binding).
    { unfold lookup_runtime_view;rewrite Hbinding;destruct binding;cbn in Hlayout;try discriminate;reflexivity. }
    rewrite Hlookup in Haccess;cbn in Haccess;rewrite (proj2 Henv) in Haccess;cbn [lookup_scalars bind_execution] in Haccess.
    destruct (traced_runtime_memref_load _ _ _ _ _ _) as [[value actual]|r| |r|r] eqn:Eevent;cbn in Haccess;try discriminate.
    inversion Haccess;subst actual.
    destruct (traced_runtime_load_origin _ _ _ _ _ _ _ _ Eevent) as [layout [container [Elayout [Etrace _]]]].
    rewrite Hlayout in Elayout;inversion Elayout;subst layout.
    destruct (traced_memref_load_faithful _ _ _ _ _ _ _ _ Etrace) as [_ [[Emode _] [_ [Eallocation [Ewidth [_ Eoffset]]]]]].
    assert (Hindexed:iteration_indexed footprint=true) by (eapply direct_iteration_footprint_indexed;exact Efoot).
    exists footprint;split;[left;reflexivity|];unfold iteration_event_matches;exists view;
      rewrite Hindexed;repeat split;try assumption;try congruence.
    rewrite <-Hwidth;eapply successful_direct_iteration_offset;eassumption.
    + destruct (readonly_iteration_footprint _ _ _) as [footprint|] eqn:Eread;[|discriminate].
      inversion Hcheck;subst.
      destruct (readonly_iteration_footprint_sound _ _ _ _ Eread) as [Hmode [Hindexed Hfind]].
      destruct (iteration_argument_layout _ _ _ _ _ _ _ _ _ _ _ _ _ Hi Hfind Henv)
        as [binding [view [Hbinding [Hlayout [Hview [Hwidth [Hoffset [Hextent Hstr]]]]]]]].
      assert (Hlookup:lookup_runtime_view env view_id=Returned binding).
      { unfold lookup_runtime_view;rewrite Hbinding;destruct binding;cbn in Hlayout;try discriminate;reflexivity. }
      rewrite Hlookup in Haccess;cbn in Haccess.
      destruct (lookup_scalars _ _) as [arguments|r| |r|r];cbn in Haccess;try discriminate.
      destruct (traced_runtime_memref_load _ _ _ _ _ _) as [[value actual]|r| |r|r] eqn:Eevent;cbn in Haccess;try discriminate.
      inversion Haccess;subst actual.
      destruct (traced_runtime_load_origin _ _ _ _ _ _ _ _ Eevent) as [layout [container [Elayout [Etrace _]]]].
      rewrite Hlayout in Elayout;inversion Elayout;subst layout.
      destruct (traced_memref_load_faithful _ _ _ _ _ _ _ _ Etrace) as [_ [[Emode _] [_ [Eallocation [Ewidth _]]]]].
      exists footprint;split;[left;reflexivity|];unfold iteration_event_matches;exists view;
        rewrite Hindexed;repeat split;try assumption;congruence.
  - cbn [instruction_iteration_footprints] in Hcheck.
    destruct (direct_iteration_footprint _ _ _ _ _) as [footprint|] eqn:Efoot;[|discriminate].
    inversion Hcheck;subst;destruct (direct_iteration_footprint_sound _ _ _ _ _ _ Efoot) as [-> [Hmode Hfind]].
    destruct (iteration_argument_layout _ _ _ _ _ _ _ _ _ _ _ _ _ Hi Hfind Henv)
      as [binding [view [Hbinding [Hlayout [Hview [Hwidth [Hoffset [Hextent Hstr]]]]]]]].
    assert (Hlookup:lookup_runtime_view env view_id=Returned binding).
    { unfold lookup_runtime_view;rewrite Hbinding;destruct binding;cbn in Hlayout;try discriminate;reflexivity. }
    rewrite Hlookup in Haccess;cbn in Haccess.
    destruct (lookup_binding _ _) as [stored|r| |r|r];cbn in Haccess;try discriminate.
    rewrite (proj2 Henv) in Haccess;cbn [lookup_scalars bind_execution] in Haccess.
    destruct (traced_runtime_memref_store _ _ _ _ _ _ _) as [[next actual]|r| |r|r] eqn:Eevent;cbn in Haccess;try discriminate.
    inversion Haccess;subst actual.
    destruct (traced_runtime_store_origin _ _ _ _ _ _ _ _ _ Eevent) as [layout [container [Elayout [_ Etrace]]]].
    rewrite Hlayout in Elayout;inversion Elayout;subst layout.
    destruct (traced_memref_store_faithful _ _ _ _ _ _ _ _ _ Etrace) as [_ [[Emode _] [_ [Eallocation [Ewidth [_ Eoffset]]]]]].
    assert (Hindexed:iteration_indexed footprint=true) by (eapply direct_iteration_footprint_indexed;exact Efoot).
    exists footprint;split;[left;reflexivity|];unfold iteration_event_matches;exists view;
      rewrite Hindexed;repeat split;try assumption;try congruence.
    rewrite <-Hwidth;eapply successful_direct_iteration_offset;eassumption.
Qed.

Theorem region_iteration_event : forall iw cfg parameters schema values entries induction index body footprints instruction
    context expected types following env continuation memory event,
  input_contract_valid iw cfg (map snd parameters) schema values entries ->
  region_iteration_footprints parameters induction body=Some footprints ->
  iteration_instruction_in instruction body -> iteration_environment parameters values induction index env ->
  thread_access iw cfg context (ThreadRunning expected types (RegionDo instruction following) env continuation) memory=Returned (Some event) ->
  exists footprint,In footprint footprints /\ iteration_event_matches values index footprint event.
Proof.
  intros;destruct (region_iteration_footprints_member _ _ _ _ _ H0 H1) as [local [Hlocal Hin]].
  destruct (instruction_iteration_event _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H Hlocal H2 H3) as [footprint [Hmember Hevent]].
  exists footprint;auto.
Qed.
