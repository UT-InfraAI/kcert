(** Caching changes no injection decision, including repeated source names. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From Kcert.Analyses.execution Require Import ScopedStructuredRenaming.
From Kcert.Forms.distribute_carries Require Import CachedScopedRenaming.
Import ListNotations.
Theorem cached_scoped_injectiveb_complete:forall support rename,
 scoped_renaming_injective(fun id=>In id support)rename->cached_scoped_injectiveb support rename=true.
Proof.
 intros support rename Injective;unfold cached_scoped_injectiveb.
 apply forallb_forall;intros[first mapped_first]First.
 apply in_map_iff in First as[actual_first[SameFirst InsideFirst]];injection SameFirst as <- <-.
 apply forallb_forall;intros[second mapped_second]Second.
 apply in_map_iff in Second as[actual_second[SameSecond InsideSecond]];injection SameSecond as <- <-.
 cbn[fst snd];destruct(Nat.eqb(rename actual_first)(rename actual_second))eqn:Same;[|reflexivity].
 apply Nat.eqb_eq in Same;apply(Injective actual_first actual_second InsideFirst InsideSecond)in Same;subst actual_second.
 rewrite Nat.eqb_refl;reflexivity.
Qed.
Theorem cached_scoped_injection_decision_is_unchanged:forall support rename,
 cached_scoped_injectiveb support rename=scoped_injectiveb support rename.
Proof.
 intros support rename;destruct(cached_scoped_injectiveb support rename)eqn:Cached;
 destruct(scoped_injectiveb support rename)eqn:Original;try reflexivity.
 - pose proof(scoped_injectiveb_complete support rename(cached_scoped_injectiveb_sound support rename Cached));congruence.
 - pose proof(cached_scoped_injectiveb_complete support rename(scoped_injectiveb_sound support rename Original));congruence.
Qed.
