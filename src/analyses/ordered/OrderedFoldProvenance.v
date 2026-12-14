(** * Every accepted ordered-fold store has an earlier arithmetic definition.
    The source prefix is explicit: a load/select cannot enter the result set;
    carried origins require the checked seed, readonly body and arithmetic yield.
    Source admission separately supplies SSA freshness and complete execution. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar StructuredIR RuntimeTypes FloatingOps.
From Kcert.Analyses Require Import ordered.OrderedFoldObservation base.ArithmeticObservation memory.IndexProvenance mapping.RectangularAccessPlan.
Import ListNotations.
Open Scope Z_scope.

Definition ordered_value_origin prefix value format :=
  exists before instruction after,prefix=before++instruction::after /\
    ordered_instruction_result before instruction=Some (value,format).
Lemma ordered_value_origin_append : forall prefix suffix value format,
  ordered_value_origin prefix value format -> ordered_value_origin (prefix++suffix) value format.
Proof.
  intros prefix suffix value format [before [instruction [after [E H]]]].
  exists before,instruction,(after++suffix);split;[rewrite E,<-app_assoc;reflexivity|exact H].
Qed.
Lemma ordered_value_origin_new : forall prefix instruction value format,
  ordered_instruction_result prefix instruction=Some (value,format) ->
  ordered_value_origin (prefix++[instruction]) value format.
Proof. intros;exists prefix,instruction,[];auto. Qed.
Lemma arithmetic_value_formatb_member : forall format value results,
  arithmetic_value_formatb format value results=true -> In (value,format) results.
Proof.
  intros format value results H;apply existsb_exists in H as [[id actual] [Hin H]].
  apply Bool.andb_true_iff in H as [I F];apply Nat.eqb_eq in I;
    apply floating_format_eqb_spec in F;subst;exact Hin.
Qed.
Definition ordered_store_site format pitch facts prefix body view :=
  exists before value index following,
    body=fold_right RegionDo (RegionDo (StoreInstruction view value [index]) following) before /\
    ordered_value_origin (prefix++before) value format /\
    affine_lookup (affine_prefix_facts facts before) index=Some (row_major_affine pitch).
Lemma ordered_store_site_next : forall format pitch facts prefix instruction following view,
  ordered_store_site format pitch (affine_instruction_facts facts instruction) (prefix++[instruction]) following view ->
  ordered_store_site format pitch facts prefix (RegionDo instruction following) view.
Proof.
  intros format pitch facts prefix instruction following view [before [value [index [after [E [O A]]]]]].
  exists (instruction::before),value,index,after;split;[cbn;rewrite E;reflexivity|];split.
  - rewrite <-app_assoc in O;exact O.
  - exact A.
Qed.
Lemma ordered_fold_store_views_nonstore : forall instruction format pitch facts prefix results following,
  (forall view value indices,instruction<>StoreInstruction view value indices) ->
  ordered_fold_store_views format pitch facts prefix results (RegionDo instruction following)=
    match ordered_instruction_result prefix instruction with
    | Some result=>ordered_fold_store_views format pitch (affine_instruction_facts facts instruction)
        (prefix++[instruction]) (result::results) following
    | None=>if ordered_instruction_passthroughb instruction then
        ordered_fold_store_views format pitch (affine_instruction_facts facts instruction)
          (prefix++[instruction]) results following else None end.
Proof.
  intros instruction format pitch facts prefix results following H;destruct instruction;try reflexivity.
  exfalso;eapply H;reflexivity.
Qed.
Theorem ordered_fold_store_views_provenance : forall body format pitch facts prefix results views,
  (forall value actual,In (value,actual) results -> ordered_value_origin prefix value actual) ->
  ordered_fold_store_views format pitch facts prefix results body=Some views ->
  forall view,In view views -> ordered_store_site format pitch facts prefix body view.
Proof.
  induction body as [kind ids|instruction following IH];intros format pitch facts prefix results views Origins E view Hin.
  - destruct kind,ids;inversion E;subst;contradiction.
  - assert (Old:forall value actual,In (value,actual) results ->
        ordered_value_origin (prefix++[instruction]) value actual).
    { intros;eapply ordered_value_origin_append;apply Origins;exact H. }
    destruct instruction as [| |stored value indices| | | | | | | | |] eqn:Inst.
    all:try (rewrite ordered_fold_store_views_nonstore in E by (intros;discriminate);
      match type of E with context [ordered_instruction_result ?pre ?inst]=>
        destruct (ordered_instruction_result pre inst) as [[id actual]|] eqn:R;
        [apply ordered_store_site_next;eapply IH;[|exact E|exact Hin];
          intros v f [Pair|Member];[inversion Pair;subst;eapply ordered_value_origin_new;exact R|apply Old;exact Member]
        |destruct (ordered_instruction_passthroughb inst);[|discriminate];
          apply ordered_store_site_next;eapply IH;[exact Old|exact E|exact Hin]] end).
    destruct indices as [|index [|extra rest]];cbn [ordered_fold_store_views] in E;try discriminate.
    destruct (arithmetic_affine_indexb pitch facts index && arithmetic_value_formatb format value results) eqn:H;[|discriminate].
    apply Bool.andb_true_iff in H as [Address Value].
    destruct (ordered_fold_store_views _ _ _ _ _ _) as [tail|] eqn:T;[|discriminate].
    inversion E;subst views;destruct Hin as [<-|Hin].
    + exists [],value,index,following;split;[reflexivity|];split.
      * rewrite app_nil_r;apply Origins;apply arithmetic_value_formatb_member;exact Value.
      * apply arithmetic_affine_indexb_sound;exact Address.
    + apply ordered_store_site_next;eapply IH;[exact Old|exact T|exact Hin].
Qed.

Fixpoint ordered_outer_store_views body := match body with
  | RegionEnd _ _=>[]
  | RegionDo (StoreInstruction view _ _) following=>view::ordered_outer_store_views following
  | RegionDo _ following=>ordered_outer_store_views following end.
Lemma ordered_outer_store_views_nonstore : forall instruction following,
  (forall view value indices,instruction<>StoreInstruction view value indices) ->
  ordered_outer_store_views (RegionDo instruction following)=ordered_outer_store_views following.
Proof. intros;destruct instruction;try reflexivity;exfalso;eapply H;reflexivity. Qed.
Theorem ordered_fold_store_views_complete : forall body format pitch facts prefix results views,
  ordered_fold_store_views format pitch facts prefix results body=Some views ->
  ordered_outer_store_views body=views.
Proof.
  induction body as [kind ids|instruction following IH];intros format pitch facts prefix results views E.
  - destruct kind,ids;inversion E;reflexivity.
  - destruct instruction as [| |stored value indices| | | | | | | | |].
    all:try (rewrite ordered_fold_store_views_nonstore in E by (intros;discriminate);
      rewrite ordered_outer_store_views_nonstore by (intros;discriminate);
      match type of E with context [ordered_instruction_result ?pre ?inst]=>
        destruct (ordered_instruction_result pre inst) as [classified|];
        [eapply IH;exact E|destruct (ordered_instruction_passthroughb inst);[eapply IH;exact E|discriminate]] end).
    destruct indices as [|index [|extra rest]];cbn [ordered_fold_store_views] in E;try discriminate.
    destruct (arithmetic_affine_indexb pitch facts index && arithmetic_value_formatb format value results);[|discriminate].
    destruct (ordered_fold_store_views _ _ _ _ _ _) as [tail|] eqn:T;[|discriminate].
    inversion E;subst;cbn [ordered_outer_store_views];f_equal;eapply IH;exact T.
Qed.
