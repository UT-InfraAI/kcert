(** Checked source read identities must denote immutable caller inputs. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From Kcert.Analyses.execution Require Import IterationFootprints.
Import ListNotations.
Definition subgroup_parameter_read_views_checkb parameters output views:=forallb(fun id=>
 match find_iteration_view parameters id with Some(position,_,_)=>negb(Nat.eqb position output)|None=>false end)views.
Theorem subgroup_parameter_read_views_checked:forall parameters output views,
 subgroup_parameter_read_views_checkb parameters output views=true ->forall id,In id views ->
 exists position width extent,find_iteration_view parameters id=Some(position,width,extent) /\position<>output.
Proof.
 intros parameters output views Checked id Member;unfold subgroup_parameter_read_views_checkb in Checked.
 rewrite forallb_forall in Checked;specialize(Checked id Member).
 destruct(find_iteration_view parameters id)as[[[position width]extent]|]eqn:Found;[|discriminate].
 apply Bool.negb_true_iff,Nat.eqb_neq in Checked;exists position,width,extent;auto.
Qed.
