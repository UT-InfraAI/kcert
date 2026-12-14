(** * The checked template orders fresh macro identifiers for execution.
    Scalar lane names stay below every macro arithmetic identifier.
    The structural checker supplies the forward execution relation. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import StructuredIR NormalizedVector.
From Kcert.Analyses Require Import base.BoundedEnvironment rewrite.BodyCorrespondence vector.VectorScalarRenaming vector.VectorMacroProjection vector.VectorIndexAliases vector.VectorGroupIndices vector.VectorOperationPlan vector.VectorExpandedLanePlan.
From Kcert.Forms.loop_vectorize Require Import VectorTemplateCheck VectorExpandedForward.
Import ListNotations.

(** A transport whose index is the identifier just below its base is a
    modular packet: its index operations take the five identifiers below the
    base. A direct transport's index is never that identifier. *)
Definition vector_macro_reserve transport :=
  if Nat.eqb (S (normalized_vector_index transport)) (normalized_vector_fresh_base transport) then 5%nat else 0%nat.
Fixpoint vector_macro_orderb cutoff transports := match transports with
  | []=>true
  | transport::following=>Nat.leb (cutoff+vector_macro_reserve transport) (normalized_vector_fresh_base transport) &&
      vector_macro_orderb (normalized_vector_fresh_base transport+6)%nat following end.

Theorem vector_renamed_instruction_bounded : forall bound fresh width local_ids lane instruction renamed,
  (bound<=fresh)%nat -> (lane<width)%nat -> bounded_elementwise_instruction bound instruction ->
  vector_rename_instruction (vector_lane_rename bound fresh lane local_ids) instruction=Some renamed ->
  bounded_elementwise_instruction (fresh+width*bound)%nat renamed.
Proof.
  intros bound fresh width local_ids lane instruction renamed Hfresh Hlane [ids [Eids Hids]] Erename.
  assert (Erenamed:elementwise_instruction_ids renamed=Some (map (vector_lane_rename bound fresh lane local_ids) ids)).
  { destruct instruction;cbn [elementwise_instruction_ids] in Eids;try discriminate;injection Eids as <-;
      cbn [vector_rename_instruction] in Erename;inversion Erename;subst renamed;reflexivity. }
  exists (map (vector_lane_rename bound fresh lane local_ids) ids);split;[exact Erenamed|].
  unfold identities_below;apply Forall_map;eapply Forall_impl;[|exact Hids].
  intros id Hid;eapply vector_lane_name_below_macro;eassumption.
Qed.

Lemma vector_renamed_lanes_bounded : forall bound fresh width local_ids instruction lanes copies,
  (bound<=fresh)%nat -> Forall (fun lane=>(lane<width)%nat) lanes -> bounded_elementwise_instruction bound instruction ->
  vector_renamed_lanes bound fresh local_ids lanes instruction=Some copies ->
  Forall (bounded_elementwise_instruction (fresh+width*bound)%nat) copies.
Proof.
  intros bound fresh width local_ids instruction lanes;induction lanes as [|lane rest IH];intros copies Hfresh Hlanes Hbounded E;
    cbn [vector_renamed_lanes] in E.
  { inversion E;constructor. }
  inversion Hlanes as [|lane' rest' Hlane Hrest];subst lane' rest'.
  destruct (vector_rename_instruction _ instruction) as [head|] eqn:Ehead;[|discriminate].
  destruct (vector_renamed_lanes bound fresh local_ids rest instruction) as [tail|] eqn:Etail;[|discriminate].
  inversion E;subst copies;constructor;[exact (vector_renamed_instruction_bounded bound fresh width local_ids lane instruction head Hfresh Hlane Hbounded Ehead)|exact (IH tail Hfresh Hrest Hbounded eq_refl)].
Qed.

Lemma vector_ordered_lane_steps : forall bound canonical base_index divisors cutoff aliases copies facts expanded erased,
  Forall (bounded_elementwise_instruction bound) copies ->
  vector_ordered_expansion bound canonical base_index divisors cutoff (vector_lane_facts divisors canonical facts copies)
    aliases expanded erased ->
  vector_ordered_expansion bound canonical base_index divisors cutoff facts aliases
    (vector_four_instructions (map (vector_alias_memory_instruction aliases) copies) expanded)
    (vector_four_instructions copies erased).
Proof.
  intros bound canonical base_index divisors cutoff aliases copies;induction copies as [|copy rest IH];intros facts expanded erased Hcopies H;
    [exact H|].
  inversion Hcopies;subst;cbn [vector_four_instructions fold_right map];eapply VectorOrderedStep;[assumption|apply IH;assumption].
Qed.

Lemma vector_packet_expansion_forward : forall size modular divisors bound fresh canonical base_index offset facts aliases transports copies
    prefix last remaining final_facts cutoff,
  (List.length copies<=size)%nat -> (bound<=fresh)%nat -> (fresh+List.length canonical*bound<=cutoff)%nat ->
  (offset+List.length copies<=List.length canonical)%nat ->
  Forall (bounded_elementwise_instruction (fresh+List.length canonical*bound)%nat) copies ->
  vector_macro_orderb cutoff transports=true ->
  vector_packet_expansion modular divisors bound fresh canonical base_index offset facts aliases transports copies=
    Some (prefix,last,remaining,final_facts) ->
  exists next,(cutoff<=next)%nat /\ vector_macro_orderb next remaining=true /\
  (forall expanded erased,vector_ordered_expansion (fresh+List.length canonical*bound)%nat canonical base_index divisors next
      final_facts last expanded erased ->
    vector_ordered_expansion (fresh+List.length canonical*bound)%nat canonical base_index divisors cutoff facts aliases
      (vector_four_instructions prefix expanded) (vector_four_instructions copies erased)).
Proof.
  induction size as [|size IH];intros modular divisors bound fresh canonical base_index offset facts aliases transports copies
    prefix last remaining final_facts cutoff Hsize Hfresh Hcutoff Hwidth Hcopies Horder E.
  - destruct copies;cbn in Hsize;[|lia];cbn in E;inversion E;subst.
    exists cutoff;split;[lia|];split;[exact Horder|intros;assumption].
  - destruct copies as [|zero [|one [|two [|three others]]]];cbn [vector_packet_expansion] in E;try discriminate.
    + inversion E;subst;exists cutoff;split;[lia|];split;[exact Horder|intros;assumption].
    + destruct transports as [|transport ts];[discriminate|].
      cbn [vector_macro_orderb] in Horder;apply Bool.andb_true_iff in Horder as [Hbase Hnext];apply Nat.leb_le in Hbase.
      destruct (vector_packet_plan modular canonical base_index facts offset transport zero one two three)
        as [[[lanes prefix_ops] next_facts]|] eqn:Eplan;[|discriminate].
      destruct (Nat.leb (fresh+List.length canonical*bound+vector_packet_reserve modular) (normalized_vector_fresh_base transport))
        eqn:Hmacro;[|discriminate].
      apply Nat.leb_le in Hmacro.
      destruct (vector_packet_expansion modular divisors bound fresh canonical base_index (offset+4)%nat
        (vector_lane_facts divisors canonical next_facts [zero;one;two;three])
        (vector_macro_index_aliases transport lanes) ts others)
        as [[[[inner middle] left] inner_facts]|] eqn:Einner;[|discriminate].
      inversion E;subst prefix last remaining final_facts.
      inversion Hcopies as [|? ? B0 Hc1];subst;inversion Hc1 as [|? ? B1 Hc2];subst;
        inversion Hc2 as [|? ? B2 Hc3];subst;inversion Hc3 as [|? ? B3 Hothers];subst.
      cbn [List.length] in Hwidth,Hsize.
      assert (Hreserve:(cutoff<=normalized_vector_fresh_base transport)%nat) by (unfold vector_macro_reserve in Hbase;
        destruct (Nat.eqb _ _) in Hbase;lia).
      destruct (IH modular divisors bound fresh canonical base_index (offset+4)%nat _ _ ts others inner middle left inner_facts
        (normalized_vector_fresh_base transport+6)%nat ltac:(lia) Hfresh ltac:(lia) ltac:(lia) Hothers Hnext Einner)
        as [next [Hle [Hremaining Hbuild]]].
      exists next;split;[lia|];split;[exact Hremaining|].
      intros inner_expanded inner_erased Hinner.
      rewrite !vector_four_instructions_app.
      change (vector_four_instructions (zero::one::two::three::others) inner_erased) with
        (vector_four_instructions [zero;one;two;three] (vector_four_instructions others inner_erased)).
      assert (Hrest:vector_ordered_expansion (fresh+List.length canonical*bound)%nat canonical base_index divisors
        (normalized_vector_fresh_base transport+6)%nat next_facts (vector_macro_index_aliases transport lanes)
        (vector_four_instructions (map (vector_alias_memory_instruction (vector_macro_index_aliases transport lanes)) [zero;one;two;three])
          (vector_four_instructions inner inner_expanded))
        (vector_four_instructions [zero;one;two;three] (vector_four_instructions others inner_erased))).
      { apply vector_ordered_lane_steps;[repeat constructor;assumption|].
        apply Hbuild;exact Hinner. }
      destruct modular;unfold vector_packet_plan in Eplan;cbn [vector_packet_reserve] in Hmacro.
      * destruct (vector_modular_lanes facts offset zero one two three) as [[checked divisor]|] eqn:Elanes;[|discriminate].
        destruct (Nat.eqb (S (normalized_vector_index transport)) (normalized_vector_fresh_base transport) && vector_divisor_okb divisor)
          eqn:Echeck;[|discriminate].
        apply Bool.andb_true_iff in Echeck as [Eindex Hok];apply vector_divisor_okb_sound in Hok.
        assert (Ereserve:vector_macro_reserve transport=5%nat) by (unfold vector_macro_reserve;rewrite Eindex;reflexivity).
        rewrite Ereserve in Hbase;apply Nat.eqb_eq in Eindex.
        inversion Eplan;subst checked prefix_ops next_facts.
        destruct (vector_modular_lanes_sound _ _ _ _ _ _ _ _ Elanes) as [Hoffset [H0 [H1 [H2 H3]]]].
        apply VectorOrderedModularIndex;[lia|exact Hoffset|exact Hok|lia|].
        replace (normalized_vector_fresh_base transport-5+5)%nat with (normalized_vector_fresh_base transport) by lia.
        eapply VectorOrderedMacro with (offset:=offset);[|lia|lia|exact Hrest].
        right;exists divisor;split;[|split;[exact Hoffset|repeat split;right;assumption]].
        left;f_equal;f_equal;lia.
      * destruct (Nat.eqb (normalized_vector_index transport) (vector_packet_index base_index canonical offset)) eqn:Eindex;
          [|discriminate].
        inversion Eplan;subst lanes prefix_ops next_facts;cbn [vector_four_instructions fold_right].
        eapply VectorOrderedMacro with (offset:=offset);[|lia|lia|exact Hrest].
        left;split;[apply Nat.eqb_eq;exact Eindex|reflexivity].
Qed.

Theorem vector_build_template_forward : forall body divisors bound fresh local_ids canonical base_index facts aliases transports result cutoff,
  bounded_elementwise_region bound body -> (bound<=fresh)%nat -> (fresh+List.length canonical*bound<=cutoff)%nat ->
  vector_macro_orderb cutoff transports=true ->
  vector_build_template divisors bound fresh local_ids canonical base_index facts aliases transports body=Some result ->
  vector_ordered_expansion (fresh+List.length canonical*bound)%nat canonical base_index divisors cutoff facts aliases
    (vector_template_expanded result) (vector_template_erased result).
Proof.
  induction body as [kind ids|instruction following IH];
    intros divisors bound fresh local_ids canonical base_index facts aliases transports result cutoff Hbounded Hfresh Hcutoff Horder E.
  - destruct kind,ids;cbn [bounded_elementwise_region] in Hbounded;try contradiction.
    cbn [vector_build_template] in E;inversion E;subst result;constructor.
  - cbn [bounded_elementwise_region] in Hbounded;destruct Hbounded as [Hhead Htail].
    cbn [vector_build_template] in E.
    destruct (vector_renamed_lanes bound fresh local_ids (seq 0 (List.length canonical)) instruction) as [copies|] eqn:Ecopies;[|discriminate].
    assert (Hcopies:Forall (bounded_elementwise_instruction (fresh+List.length canonical*bound)%nat) copies).
    { eapply vector_renamed_lanes_bounded;[exact Hfresh| |exact Hhead|exact Ecopies].
      apply Forall_forall;intros lane Hin;apply in_seq in Hin;lia. }
    pose proof (vector_renamed_lanes_length _ _ _ _ _ _ Ecopies) as Hlength;rewrite length_seq in Hlength.
    destruct (vector_memory_expansion divisors bound fresh local_ids canonical base_index facts aliases transports instruction copies)
      as [[[[prefix next_aliases] rest] next_facts]|] eqn:Epackets.
    + destruct (vector_build_template divisors bound fresh local_ids canonical base_index next_facts next_aliases rest following)
        as [tail|] eqn:Etail;[|discriminate].
      inversion E;subst result;cbn [vector_template_expanded vector_template_erased].
      destruct (vector_memory_expansion_cases _ _ _ _ _ _ _ _ _ _ _ _ Epackets) as [modular Emodular].
      destruct (vector_packet_expansion_forward (List.length copies) modular divisors bound fresh canonical base_index 0 facts aliases
        transports copies prefix next_aliases rest next_facts cutoff
        (le_n _) Hfresh Hcutoff ltac:(lia) Hcopies Horder Emodular) as [next [Hle [Hrest Hbuild]]].
      apply Hbuild;eapply IH;[exact Htail|exact Hfresh|lia|exact Hrest|exact Etail].
    + destruct (vector_source_memory_instruction local_ids instruction);[discriminate|].
      destruct (vector_build_template divisors bound fresh local_ids canonical base_index
        (vector_lane_facts divisors canonical facts copies) aliases transports following) as [tail|] eqn:Etail;[|discriminate].
      inversion E;subst result;cbn [vector_template_expanded vector_template_erased].
      apply vector_ordered_lane_steps;[exact Hcopies|].
      eapply IH;[exact Htail|exact Hfresh|exact Hcutoff|exact Horder|exact Etail].
Qed.
