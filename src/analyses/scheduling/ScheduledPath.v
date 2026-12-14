(** A finite decoded path selects one checked pure/readonly exchange. *)
From Stdlib Require Import Lists.List Bool.Bool.
From Kcert.Spec.ir Require Import StructuredIR.
From Kcert.Analyses Require Import scheduling.ScheduledControl.
Import ListNotations.
Fixpoint scheduled_rewrite_path(load_only:bool)(path:list nat)(body:structured_region){struct body}:option structured_region:=
 match body with
 |RegionEnd _ _=>None
 |RegionDo instruction following=>match path with
 |[O]=>match following with
   |RegionDo second tail=>if silent_crossing_check instruction second&&
    (if load_only then match second with LoadInstruction _ _ _=>true|_=>false end else true)
    then Some(RegionDo second(RegionDo instruction tail))else None
   |_=>None end
 |O::position::rest=>match instruction with
   |ForInstruction lower upper step induction arguments initial results types inner=>
    match scheduled_rewrite_path load_only(position::rest)inner with
    |Some changed=>Some(RegionDo(ForInstruction lower upper step induction arguments initial results types changed)following)|None=>None end
   |IfInstruction condition results types yes no=>match position with
    |O=>match scheduled_rewrite_path load_only rest yes with Some changed=>Some(RegionDo(IfInstruction condition results types changed no)following)|None=>None end
    |S O=>match scheduled_rewrite_path load_only rest no with Some changed=>Some(RegionDo(IfInstruction condition results types yes changed)following)|None=>None end
    |_=>None end
   |_=>None end
 |S position::rest=>match scheduled_rewrite_path load_only(position::rest)following with Some changed=>Some(RegionDo instruction changed)|None=>None end
 |_=>None end end.
Theorem scheduled_rewrite_path_sound:forall body load_only path changed,
 scheduled_rewrite_path load_only path body=Some changed->scheduled_regions body changed.
Proof.
 fix IH 1;intros body load_only path changed Rewrite;destruct path as[|[|position]rest];[destruct body;discriminate Rewrite| |].
 - destruct rest as[|position rest].
   + destruct body as[kind ids|first following];[discriminate Rewrite|];destruct following as[kind ids|second following];[discriminate Rewrite|].
     cbn[scheduled_rewrite_path]in Rewrite;destruct(_&&_)eqn:Check;[|discriminate Rewrite];inversion Rewrite;subst.
     apply ScheduleSwap;[apply andb_true_iff in Check;exact(proj1 Check)|apply scheduled_regions_refl].
   + destruct body as[kind ids|instruction following];[discriminate Rewrite|];destruct instruction;try discriminate Rewrite.
     * destruct position as[|[|position]];try discriminate Rewrite;cbn[scheduled_rewrite_path]in Rewrite.
       -- destruct(scheduled_rewrite_path _ _ yes)as[inner|]eqn:Inner;[|discriminate Rewrite];inversion Rewrite;subst.
          apply ScheduleDo;[apply ScheduleIf;[eapply IH;exact Inner|apply scheduled_regions_refl]|apply scheduled_regions_refl].
       -- destruct(scheduled_rewrite_path _ _ no)as[inner|]eqn:Inner;[|discriminate Rewrite];inversion Rewrite;subst.
          apply ScheduleDo;[apply ScheduleIf;[apply scheduled_regions_refl|eapply IH;exact Inner]|apply scheduled_regions_refl].
     * cbn[scheduled_rewrite_path]in Rewrite;destruct(scheduled_rewrite_path _ _ body)as[inner|]eqn:Inner;[|discriminate Rewrite];inversion Rewrite;subst.
       apply ScheduleDo;[apply ScheduleFor;eapply IH;exact Inner|apply scheduled_regions_refl].
 - destruct body as[kind ids|instruction following];[discriminate Rewrite|];cbn[scheduled_rewrite_path]in Rewrite.
   destruct(scheduled_rewrite_path _ _ following)as[inner|]eqn:Inner;[|discriminate Rewrite];inversion Rewrite;subst.
   apply ScheduleDo;[apply scheduled_instructions_refl|eapply IH;exact Inner].
Qed.
