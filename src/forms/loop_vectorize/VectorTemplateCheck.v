(** * Structural checking of the actual decoded group body.
    The checker retains original instructions and fresh lane identifiers.
    Transport descriptors come from the typed normalized candidate.
    A group has [length canonical] lanes and one transport per four lanes.
    A load whose lane indices are checked consecutive remainders can also
    consume transports; the candidate decides whether it does. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import StructuredIR StaticStructured NormalizedVector.
From Kcert.Analyses Require Import rewrite.BodyCorrespondence execution.StructuredEquality vector.VectorScalarRenaming vector.VectorIndexAliases vector.VectorGroupIndices vector.VectorMacroProjection vector.VectorLanePlan vector.VectorOperationPlan vector.VectorExpandedLanePlan.
From Kcert.Spec.machine Require Import VectorTransport.
Import ListNotations.

Record vector_template_result := {
  vector_template_expanded:structured_region;
  vector_template_erased:structured_region;
  vector_template_unused:list normalized_vector_transport
}.
Definition vector_four_instructions instructions following := fold_right RegionDo following instructions.
(** Only direct owner-indexed loads always consume transport descriptors.
    The checked body always lists the induction identity first in local_ids. *)
Definition vector_source_memory_instruction local_ids instruction := match instruction with
  | LoadInstruction _ _ [index]=>match local_ids with
      | induction::_=>Nat.eqb index induction | []=>false end
  | StoreInstruction _ _ _=>true
  | _=>false end.

(** Remainder facts recorded by the renamed lane copies of one instruction. *)
Fixpoint vector_lane_facts divisors canonical (facts:list (nat*nat*Z)) (copies:list structured_instruction) :=
  match copies with
  | []=>facts
  | copy::rest=>vector_lane_facts divisors canonical (vector_extend_facts divisors canonical copy facts) rest end.

Definition vector_memory_index instruction := match instruction with LoadInstruction _ _ [index]=>Some index | _=>None end.
Definition vector_fact_divisor (facts:list (nat*nat*Z)) id lane :=
  match find (fun fact=>Nat.eqb id (fst (fst fact)) && Nat.eqb lane (snd (fst fact))) facts with
  | Some fact=>Some (snd fact) | None=>None end.
Lemma vector_fact_divisor_in : forall facts id lane divisor,
  vector_fact_divisor facts id lane=Some divisor -> In (id,lane,divisor) facts.
Proof.
  intros facts id lane divisor E;unfold vector_fact_divisor in E.
  destruct (find _ facts) as [[[first second] third]|] eqn:Efind;[|discriminate].
  inversion E;subst third;apply find_some in Efind as [Hin Heq];cbn in Heq.
  apply Bool.andb_true_iff in Heq as [Hfirst Hsecond];apply Nat.eqb_eq in Hfirst,Hsecond;subst;exact Hin.
Qed.
Definition vector_fact_presentb (facts:list (nat*nat*Z)) id lane divisor :=
  existsb (fun fact=>Nat.eqb id (fst (fst fact)) && Nat.eqb lane (snd (fst fact)) && Z.eqb divisor (snd fact)) facts.
Lemma vector_fact_presentb_in : forall facts id lane divisor,
  vector_fact_presentb facts id lane divisor=true -> In (id,lane,divisor) facts.
Proof.
  intros facts id lane divisor E;unfold vector_fact_presentb in E;apply existsb_exists in E as [[[first second] third] [Hin Heq]].
  cbn in Heq;rewrite !Bool.andb_true_iff in Heq;destruct Heq as [[Hfirst Hsecond] Hthird].
  apply Nat.eqb_eq in Hfirst,Hsecond;apply Z.eqb_eq in Hthird;subst;exact Hin.
Qed.
Definition vector_modular_lanes facts offset zero one two three : option (lane_four nat*Z) :=
  match vector_memory_index zero,vector_memory_index one,vector_memory_index two,vector_memory_index three with
  | Some i0,Some i1,Some i2,Some i3=>
      match vector_fact_divisor facts i0 offset with
      | Some divisor=>if Nat.eqb (Nat.modulo offset 4) 0 && vector_fact_presentb facts i1 (offset+1) divisor &&
          vector_fact_presentb facts i2 (offset+2) divisor && vector_fact_presentb facts i3 (offset+3) divisor
          then Some ({|lane_zero:=i0;lane_one:=i1;lane_two:=i2;lane_three:=i3|},divisor) else None
      | None=>None end
  | _,_,_,_=>None end.
Lemma vector_modular_lanes_sound : forall facts offset zero one two three lanes divisor,
  vector_modular_lanes facts offset zero one two three=Some (lanes,divisor) ->
  Nat.modulo offset 4=O /\
    In (lane_zero lanes,offset,divisor) facts /\ In (lane_one lanes,(offset+1)%nat,divisor) facts /\
    In (lane_two lanes,(offset+2)%nat,divisor) facts /\ In (lane_three lanes,(offset+3)%nat,divisor) facts.
Proof.
  intros facts offset zero one two three lanes divisor E;unfold vector_modular_lanes in E.
  destruct (vector_memory_index zero) as [i0|];[|discriminate];destruct (vector_memory_index one) as [i1|];[|discriminate].
  destruct (vector_memory_index two) as [i2|];[|discriminate];destruct (vector_memory_index three) as [i3|];[|discriminate].
  destruct (vector_fact_divisor facts i0 offset) as [found|] eqn:Edivisor;[|discriminate].
  destruct (Nat.eqb (Nat.modulo offset 4) 0 && vector_fact_presentb facts i1 (offset+1) found &&
    vector_fact_presentb facts i2 (offset+2) found && vector_fact_presentb facts i3 (offset+3) found) eqn:Echeck;[|discriminate].
  inversion E;subst lanes divisor;rewrite !Bool.andb_true_iff in Echeck;destruct Echeck as [[[Hoffset H1] H2] H3].
  apply Nat.eqb_eq in Hoffset;cbn [lane_zero lane_one lane_two lane_three].
  repeat split;try assumption;try (apply vector_fact_presentb_in;assumption).
  apply vector_fact_divisor_in;exact Edivisor.
Qed.
(** A direct packet uses the group element index or the canonical induction of
    its first lane. A modular packet [p] of transport base [t] first computes
    its index at [t-1] with the five operations at [t-5..t-1], from the
    packet's first element index. It returns the lanes, the index prefix and
    the facts after the prefix. *)
Definition vector_packet_plan (modular:bool) canonical base_index facts offset transport zero one two three :=
  if modular then match vector_modular_lanes facts offset zero one two three with
    | Some (lanes,divisor)=>
        if Nat.eqb (S (normalized_vector_index transport)) (normalized_vector_fresh_base transport) && vector_divisor_okb divisor then
          let base:=(normalized_vector_fresh_base transport-5)%nat in
          Some (lanes,vector_modular_index_prefix base (vector_packet_index base_index canonical offset) (divisor/4),
            ((base+4)%nat,offset,divisor)::facts)
        else None
    | None=>None end
  else if Nat.eqb (normalized_vector_index transport) (vector_packet_index base_index canonical offset)
    then Some (vector_packet_canonical canonical offset,[],facts) else None.
Definition vector_packet_reserve (modular:bool) := if modular then 5%nat else 0%nat.

Lemma vector_four_instructions_app : forall first second following,
  vector_four_instructions (first++second) following=vector_four_instructions first (vector_four_instructions second following).
Proof. intros;apply fold_right_app. Qed.

Lemma vector_packet_plan_template : forall bound fresh local_ids canonical base_index divisors modular facts offset transport
    zero one two three lanes prefix next_facts aliases bodies expanded erased final,
  vector_packet_plan modular canonical base_index facts offset transport zero one two three=Some (lanes,prefix,next_facts) ->
  (offset+4<=List.length canonical)%nat ->
  (fresh+List.length canonical*bound+vector_packet_reserve modular<=normalized_vector_fresh_base transport)%nat ->
  vector_expanded_lane_template bound fresh local_ids canonical base_index divisors next_facts
    (vector_macro_index_aliases transport lanes) bodies expanded erased final ->
  vector_expanded_lane_template bound fresh local_ids canonical base_index divisors facts aliases bodies
    (vector_four_instructions prefix (vector_prefix_region (vector_group_index_prefix transport) expanded)) erased final.
Proof.
  intros bound fresh local_ids canonical base_index divisors [] facts offset transport zero one two three lanes prefix next_facts
    aliases bodies expanded erased final E Hwidth Hreserve Htail;unfold vector_packet_plan in E;cbn [vector_packet_reserve] in Hreserve.
  - destruct (vector_modular_lanes facts offset zero one two three) as [[checked divisor]|] eqn:Elanes;[|discriminate].
    destruct (Nat.eqb (S (normalized_vector_index transport)) (normalized_vector_fresh_base transport) && vector_divisor_okb divisor)
      eqn:Echeck;[|discriminate].
    apply Bool.andb_true_iff in Echeck as [Eindex Hok];apply Nat.eqb_eq in Eindex;apply vector_divisor_okb_sound in Hok.
    inversion E;subst checked prefix next_facts.
    destruct (vector_modular_lanes_sound _ _ _ _ _ _ _ _ Elanes) as [Hoffset [H0 [H1 [H2 H3]]]].
    apply VectorExpandedModularIndex;[exact Hwidth|exact Hoffset|exact Hok|lia|].
    eapply VectorExpandedMacro with (offset:=offset);[|exact Hwidth|lia|exact Htail].
    right;exists divisor;split;[|split;[exact Hoffset|repeat split;right;assumption]].
    left;f_equal;f_equal;lia.
  - destruct (Nat.eqb (normalized_vector_index transport) (vector_packet_index base_index canonical offset)) eqn:Eindex;[|discriminate].
    inversion E;subst lanes prefix next_facts;cbn [vector_four_instructions fold_right].
    eapply VectorExpandedMacro with (offset:=offset);[|exact Hwidth|lia|exact Htail].
    left;split;[apply Nat.eqb_eq;exact Eindex|reflexivity].
Qed.

(** Each four consecutive lane copies of a transported access consume one transport. *)
Fixpoint vector_packet_expansion modular divisors bound fresh (canonical:list nat) base_index offset facts aliases transports
    (instructions:list structured_instruction) {struct instructions} :=
  match instructions with
  | []=>Some ([],aliases,transports,facts)
  | zero::one::two::three::rest=>match transports with
    | transport::others=>
        match vector_packet_plan modular canonical base_index facts offset transport zero one two three with
        | Some (lanes,prefix,next_facts)=>
          if Nat.leb (fresh+List.length canonical*bound+vector_packet_reserve modular) (normalized_vector_fresh_base transport) then
            let packet_aliases:=vector_macro_index_aliases transport lanes in
            match vector_packet_expansion modular divisors bound fresh canonical base_index (offset+4)%nat
              (vector_lane_facts divisors canonical next_facts [zero;one;two;three]) packet_aliases others rest with
            | Some (expanded,last,remaining,final_facts)=>Some (prefix++vector_group_index_prefix transport++
                map (vector_alias_memory_instruction packet_aliases) [zero;one;two;three]++expanded,last,remaining,final_facts)
            | None=>None end
          else None
        | None=>None end
    | []=>None end
  | _=>None end.
(** A non-direct load tries a modular expansion when the next candidate
    transport is a modular one (its index is the identifier just below its
    base) of the same view. If that expansion fails, the load stays scalar. *)
Definition vector_modular_candidate (transports:list normalized_vector_transport) instructions :=
  match transports,instructions with
  | transport::_,LoadInstruction _ view [_]::_=>
      Nat.eqb (S (normalized_vector_index transport)) (normalized_vector_fresh_base transport) &&
      Nat.eqb (normalized_vector_view transport) view
  | _,_=>false end.
Definition vector_memory_expansion divisors bound fresh local_ids canonical base_index facts aliases transports instruction instructions :=
  if vector_source_memory_instruction local_ids instruction then
    vector_packet_expansion false divisors bound fresh canonical base_index 0 facts aliases transports instructions
  else if vector_modular_candidate transports instructions then
    vector_packet_expansion true divisors bound fresh canonical base_index 0 facts aliases transports instructions
  else None.
Lemma vector_memory_expansion_cases : forall divisors bound fresh local_ids canonical base_index facts aliases transports instruction instructions packed,
  vector_memory_expansion divisors bound fresh local_ids canonical base_index facts aliases transports instruction instructions=Some packed ->
  exists modular,vector_packet_expansion modular divisors bound fresh canonical base_index 0 facts aliases transports instructions=Some packed.
Proof.
  intros divisors bound fresh local_ids canonical base_index facts aliases transports instruction instructions packed E.
  unfold vector_memory_expansion in E.
  destruct (vector_source_memory_instruction local_ids instruction);[exists false;exact E|].
  destruct (vector_modular_candidate transports instructions);[exists true;exact E|discriminate].
Qed.
Fixpoint vector_build_template divisors bound fresh local_ids canonical base_index facts aliases transports body := match body with
  | RegionEnd YieldExit []=>Some {|vector_template_expanded:=body;vector_template_erased:=body;vector_template_unused:=transports|}
  | RegionDo instruction following=>
      match vector_renamed_lanes bound fresh local_ids (seq 0 (List.length canonical)) instruction with
      | Some instructions=>
          match vector_memory_expansion divisors bound fresh local_ids canonical base_index facts aliases transports instruction instructions with
          | Some (prefix,next_aliases,rest,next_facts)=>
              match vector_build_template divisors bound fresh local_ids canonical base_index next_facts next_aliases rest following with
              | Some tail=>Some {|vector_template_expanded:=vector_four_instructions prefix (vector_template_expanded tail);
                  vector_template_erased:=vector_four_instructions instructions (vector_template_erased tail);
                  vector_template_unused:=vector_template_unused tail|}
              | None=>None end
          | None=>if vector_source_memory_instruction local_ids instruction then None else
            match vector_build_template divisors bound fresh local_ids canonical base_index
              (vector_lane_facts divisors canonical facts instructions) aliases transports following with
            | Some tail=>Some {|vector_template_expanded:=vector_four_instructions
                (map (vector_alias_memory_instruction aliases) instructions) (vector_template_expanded tail);
                vector_template_erased:=vector_four_instructions instructions (vector_template_erased tail);
                vector_template_unused:=vector_template_unused tail|}
            | None=>None end
          end
      | None=>None end
  | _=>None end.

Definition vector_check_template divisors bound fresh local_ids canonical base_index transports body actual :=
  match vector_build_template divisors bound fresh local_ids canonical base_index [] [] transports body with
  | Some result=>match vector_template_unused result with
    | []=>if structured_region_equalb actual (vector_template_expanded result) then Some result else None
    | _=>None end
  | None=>None end.

Theorem vector_check_template_exact : forall divisors bound fresh local_ids canonical base_index transports body actual result,
  vector_check_template divisors bound fresh local_ids canonical base_index transports body actual=Some result ->
  vector_build_template divisors bound fresh local_ids canonical base_index [] [] transports body=Some result /\
  vector_template_unused result=[] /\ actual=vector_template_expanded result.
Proof.
  intros divisors bound fresh local_ids canonical base_index transports body actual result E;unfold vector_check_template in E.
  destruct (vector_build_template divisors bound fresh local_ids canonical base_index [] [] transports body) as [checked|] eqn:Echecked;[|discriminate].
  destruct (vector_template_unused checked) as [|head rest] eqn:Eunused;[|discriminate].
  destruct (structured_region_equalb actual (vector_template_expanded checked)) eqn:Eactual;[|discriminate].
  inversion E;subst result;split;[reflexivity|];split;[exact Eunused|apply structured_region_equalb_spec;exact Eactual].
Qed.

Lemma vector_template_lane_steps : forall bound fresh local_ids canonical base_index divisors aliases instruction following
    count start facts copies rest expanded erased final,
  bounded_elementwise_instruction bound instruction ->
  (forall result,In result (instruction_result_ids instruction) -> In result local_ids) ->
  (start+count<=List.length canonical)%nat ->
  vector_renamed_lanes bound fresh local_ids (seq start count) instruction=Some copies ->
  vector_expanded_lane_template bound fresh local_ids canonical base_index divisors
    (vector_lane_facts divisors canonical facts copies) aliases
    (repeat following (start+count)++rest) expanded erased final ->
  vector_expanded_lane_template bound fresh local_ids canonical base_index divisors facts aliases
    (repeat following start++repeat (RegionDo instruction following) count++rest)
    (vector_four_instructions (map (vector_alias_memory_instruction aliases) copies) expanded)
    (vector_four_instructions copies erased) final.
Proof.
  intros bound fresh local_ids canonical base_index divisors aliases instruction following count;induction count as [|count IH];
    intros start facts copies rest expanded erased final Hbounded Hlocals Hwidth E Htail.
  - cbn in E;inversion E;subst copies;cbn in Htail|-*;rewrite Nat.add_0_r in Htail;exact Htail.
  - cbn [seq vector_renamed_lanes] in E.
    destruct (vector_rename_instruction (vector_lane_rename bound fresh start local_ids) instruction) as [head|] eqn:Ehead;[|discriminate].
    destruct (vector_renamed_lanes bound fresh local_ids (seq (S start) count) instruction) as [others|] eqn:Eothers;[|discriminate].
    inversion E;subst copies;cbn [repeat app vector_four_instructions fold_right map].
    cbn [vector_lane_facts] in Htail.
    eapply VectorExpandedStep with (lane:=start);
      [apply vector_repeat_nth_error|lia|exact Hbounded|exact Hlocals|exact Ehead|].
    rewrite vector_repeat_replace.
    apply (IH (S start));[exact Hbounded|exact Hlocals|lia|exact Eothers|replace (S start+count)%nat with (start+S count)%nat by lia;exact Htail].
Qed.

Lemma vector_packet_expansion_sound : forall size modular divisors bound fresh local_ids canonical base_index instruction following
    offset count facts aliases transports copies prefix last remaining final_facts rest expanded erased final,
  (List.length copies<=size)%nat ->
  bounded_elementwise_instruction bound instruction ->
  (forall result,In result (instruction_result_ids instruction) -> In result local_ids) ->
  (offset+count<=List.length canonical)%nat ->
  vector_renamed_lanes bound fresh local_ids (seq offset count) instruction=Some copies ->
  vector_packet_expansion modular divisors bound fresh canonical base_index offset facts aliases transports copies=
    Some (prefix,last,remaining,final_facts) ->
  vector_expanded_lane_template bound fresh local_ids canonical base_index divisors final_facts last
    (repeat following (offset+count)++rest) expanded erased final ->
  vector_expanded_lane_template bound fresh local_ids canonical base_index divisors facts aliases
    (repeat following offset++repeat (RegionDo instruction following) count++rest)
    (vector_four_instructions prefix expanded) (vector_four_instructions copies erased) final.
Proof.
  induction size as [|size IH];intros modular divisors bound fresh local_ids canonical base_index instruction following
    offset count facts aliases transports copies prefix last remaining final_facts rest expanded erased final
    Hsize Hbounded Hlocals Hwidth Ecopies E Htail.
  - destruct copies;cbn in Hsize;[|lia].
    pose proof (vector_renamed_lanes_length _ _ _ _ _ _ Ecopies) as Hlength;rewrite length_seq in Hlength;cbn in Hlength;subst count.
    simpl in E;inversion E;subst;cbn;rewrite Nat.add_0_r in Htail;exact Htail.
  - pose proof (vector_renamed_lanes_length _ _ _ _ _ _ Ecopies) as Hlength;rewrite length_seq in Hlength.
    destruct copies as [|zero [|one [|two [|three others]]]];cbn [vector_packet_expansion] in E;try discriminate.
    + cbn in Hlength;subst count;simpl in E;inversion E;subst;cbn;rewrite Nat.add_0_r in Htail;exact Htail.
    + destruct transports as [|transport ts];[discriminate|].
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
      destruct count as [|[|[|[|count]]]];cbn in Hlength;try lia.
      cbn [seq vector_renamed_lanes] in Ecopies.
      destruct (vector_rename_instruction (vector_lane_rename bound fresh offset local_ids) instruction) as [c0|] eqn:E0;[|discriminate].
      destruct (vector_rename_instruction (vector_lane_rename bound fresh (S offset) local_ids) instruction) as [c1|] eqn:E1;[|discriminate].
      destruct (vector_rename_instruction (vector_lane_rename bound fresh (S (S offset)) local_ids) instruction) as [c2|] eqn:E2;[|discriminate].
      destruct (vector_rename_instruction (vector_lane_rename bound fresh (S (S (S offset))) local_ids) instruction) as [c3|] eqn:E3;[|discriminate].
      destruct (vector_renamed_lanes bound fresh local_ids (seq (S (S (S (S offset)))) count) instruction) as [tail|] eqn:Etail;[|discriminate].
      inversion Ecopies;subst zero one two three others.
      pose (packet_aliases:=vector_macro_index_aliases transport lanes).
      rewrite !vector_four_instructions_app.
      change (vector_four_instructions (vector_group_index_prefix transport) ?x) with
        (vector_prefix_region (vector_group_index_prefix transport) x).
      change (vector_four_instructions (c0::c1::c2::c3::tail) erased) with
        (vector_four_instructions [c0;c1;c2;c3] (vector_four_instructions tail erased)).
      eapply vector_packet_plan_template;[exact Eplan|lia|exact Hmacro|].
      assert (Efour:vector_renamed_lanes bound fresh local_ids (seq offset 4) instruction=Some [c0;c1;c2;c3]).
      { cbn [seq vector_renamed_lanes];rewrite E0,E1,E2,E3;reflexivity. }
      replace (repeat (RegionDo instruction following) (S (S (S (S count))))++rest) with
        (repeat (RegionDo instruction following) 4++(repeat (RegionDo instruction following) count++rest)) by reflexivity.
      eapply vector_template_lane_steps with (copies:=[c0;c1;c2;c3]) (aliases:=vector_macro_index_aliases transport lanes) (expanded:=vector_four_instructions inner expanded) (erased:=vector_four_instructions tail erased);[exact Hbounded|exact Hlocals|lia|exact Efour|].
      replace (S (S (S (S offset)))) with (offset+4)%nat in Etail by lia.
      eapply IH;[cbn in Hsize;lia|exact Hbounded|exact Hlocals|lia|exact Etail|exact Einner|].
      replace (offset+4+count)%nat with (offset+S (S (S (S count))))%nat by lia;exact Htail.
Qed.

Theorem vector_build_template_sound : forall body divisors bound fresh local_ids canonical base_index facts aliases transports result,
  bounded_elementwise_region bound body ->
  (forall id,In id (vector_element_result_ids body) -> In id local_ids) ->
  vector_build_template divisors bound fresh local_ids canonical base_index facts aliases transports body=Some result ->
  vector_expanded_lane_template bound fresh local_ids canonical base_index divisors facts aliases
    (repeat body (List.length canonical)) (vector_template_expanded result) (vector_template_erased result)
    (repeat (RegionEnd YieldExit []) (List.length canonical)).
Proof.
  induction body as [kind ids|instruction following IH];
    intros divisors bound fresh local_ids canonical base_index facts aliases transports result Hbounded Hlocals E.
  - destruct kind,ids;cbn [bounded_elementwise_region] in Hbounded;try contradiction.
    cbn [vector_build_template] in E;inversion E;subst result;cbn [vector_template_expanded vector_template_erased].
    constructor;apply Forall_forall;intros body Hin;apply repeat_spec in Hin;exact Hin.
  - cbn [bounded_elementwise_region] in Hbounded;destruct Hbounded as [Hhead Htail].
    assert (Hresults:forall id,In id (instruction_result_ids instruction) -> In id local_ids).
    { intros id Hin;apply Hlocals;cbn [vector_element_result_ids];apply in_or_app;left;exact Hin. }
    assert (Hfollowing:forall id,In id (vector_element_result_ids following) -> In id local_ids).
    { intros id Hin;apply Hlocals;cbn [vector_element_result_ids];apply in_or_app;right;exact Hin. }
    cbn [vector_build_template] in E.
    destruct (vector_renamed_lanes bound fresh local_ids (seq 0 (List.length canonical)) instruction) as [copies|] eqn:Ecopies;[|discriminate].
    destruct (vector_memory_expansion divisors bound fresh local_ids canonical base_index facts aliases transports instruction copies)
      as [[[[prefix next_aliases] rest] next_facts]|] eqn:Epackets.
    + destruct (vector_build_template divisors bound fresh local_ids canonical base_index next_facts next_aliases rest following)
        as [tail|] eqn:Etail;[|discriminate].
      inversion E;subst result;cbn [vector_template_expanded vector_template_erased].
      destruct (vector_memory_expansion_cases _ _ _ _ _ _ _ _ _ _ _ _ Epackets) as [modular Emodular].
      pose proof (vector_packet_expansion_sound (List.length copies) modular divisors bound fresh local_ids canonical base_index
        instruction following 0 (List.length canonical) facts aliases transports copies prefix next_aliases rest next_facts []
        (vector_template_expanded tail) (vector_template_erased tail) (repeat (RegionEnd YieldExit []) (List.length canonical))
        (le_n _) Hhead Hresults (le_n _) Ecopies Emodular) as Hpackets.
      cbn [repeat app Nat.add] in Hpackets;rewrite !app_nil_r in Hpackets;apply Hpackets.
      eapply IH;[exact Htail|exact Hfollowing|exact Etail].
    + destruct (vector_source_memory_instruction local_ids instruction);[discriminate|].
      destruct (vector_build_template divisors bound fresh local_ids canonical base_index
        (vector_lane_facts divisors canonical facts copies) aliases transports following) as [tail|] eqn:Etail;[|discriminate].
      inversion E;subst result;cbn [vector_template_expanded vector_template_erased].
      pose proof (vector_template_lane_steps bound fresh local_ids canonical base_index divisors aliases
        instruction following (List.length canonical) 0 facts copies [] (vector_template_expanded tail) (vector_template_erased tail)
        (repeat (RegionEnd YieldExit []) (List.length canonical)) Hhead Hresults (le_n _) Ecopies) as H.
      cbn [repeat app Nat.add] in H;rewrite !app_nil_r in H;apply H.
      eapply IH;[exact Htail|exact Hfollowing|exact Etail].
Qed.
