(** Typed prefixes of a carry vector retain exactly the active lane values. *)
From Stdlib Require Import Lists.List Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeTypes.
From Kcert.Forms.distribute_carries Require Import IndependentCarryProjection.
Import ListNotations.

Lemma carry_nth_error_firstn_below:forall A count lane(values:list A),
 (lane<count)%nat->nth_error(firstn count values)lane=nth_error values lane.
Proof.
 intros A count;induction count as[|count IH];intros[|lane]values Range;try lia;
 destruct values as[|head following];cbn;auto;apply IH;lia.
Qed.
Lemma carry_projection_firstn_below:forall A lane count(values:list A),
 (lane<count)%nat->singleton_carry_projection lane(firstn count values)=singleton_carry_projection lane values.
Proof.
 intros A lane;induction lane as[|lane IH];intros[|count]values Range;try lia;
 destruct values as[|head following];cbn[singleton_carry_projection firstn skipn];auto;
 apply IH;lia.
Qed.
Lemma uniform_runtime_firstn_typed:forall count total iw ty values,
 (count<=total)%nat->runtime_arguments_check iw(repeat ty total)values=true->
 runtime_arguments_check iw(repeat ty count)(firstn count values)=true.
Proof.
 induction count as[|count IH];intros total iw ty values Range Types;[reflexivity|].
 destruct total as[|total];[lia|].
 destruct values as[|head following];cbn[repeat runtime_arguments_check]in Types;[discriminate|].
 apply Bool.andb_true_iff in Types as[Head Tail].
 cbn[repeat firstn runtime_arguments_check];rewrite Head;cbn[andb];eapply(IH total iw ty following);[lia|exact Tail].
Qed.
