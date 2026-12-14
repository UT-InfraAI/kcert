(** Packet ownership is an analyses-side permutation of the existing
    single-word ownership. The trusted row machine and its control steps
    are unchanged. Lane [lane] owns word [word] at the step-then-packet
    column [P*(G*(word/P)+lane)+word mod P]. *)
From Stdlib Require Import Lists.List Arith.Arith Lia Sorting.Permutation.
From Kcert.Spec.machine Require Import OrderedWarpRow.
Import ListNotations.
Open Scope nat_scope.

Definition wrp_column groups packet lane word :=
 packet*(groups*(word/packet)+lane)+word mod packet.
Definition wrp_owner groups packet column := (column/packet) mod groups.
Definition wrp_word groups packet column := packet*((column/packet)/groups)+column mod packet.
Definition warp_row_packet_owned levels columns packet lane :=
 map(wrp_column(warp_row_width levels)packet lane)(seq 0(columns/warp_row_width levels)).

Section Coordinates.
Variable groups packet:nat.
Hypothesis groups_positive:0<groups.
Hypothesis packet_positive:0<packet.

Lemma wrp_column_quotient:forall lane word,
 wrp_column groups packet lane word/packet=groups*(word/packet)+lane.
Proof.
 intros lane word;unfold wrp_column;symmetry;apply Nat.div_unique with(r:=word mod packet).
 - apply Nat.mod_upper_bound;lia.
 - lia.
Qed.
Lemma wrp_column_remainder:forall lane word,
 wrp_column groups packet lane word mod packet=word mod packet.
Proof.
 intros lane word;unfold wrp_column;symmetry;apply Nat.mod_unique with(q:=groups*(word/packet)+lane).
 - apply Nat.mod_upper_bound;lia.
 - lia.
Qed.
Lemma wrp_owner_column:forall lane word,lane<groups->
 wrp_owner groups packet(wrp_column groups packet lane word)=lane.
Proof.
 intros lane word Lane;unfold wrp_owner;rewrite wrp_column_quotient.
 replace(groups*(word/packet)+lane)with(lane+(word/packet)*groups)by lia.
 rewrite Nat.Div0.mod_add;apply Nat.mod_small;exact Lane.
Qed.
Lemma wrp_word_column:forall lane word,lane<groups->
 wrp_word groups packet(wrp_column groups packet lane word)=word.
Proof.
 intros lane word Lane;unfold wrp_word;rewrite wrp_column_quotient,wrp_column_remainder.
 assert(Quotient:(groups*(word/packet)+lane)/groups=word/packet).
 { symmetry;apply Nat.div_unique with(r:=lane);lia. }
 rewrite Quotient;symmetry;apply Nat.div_mod;lia.
Qed.
Lemma wrp_column_word:forall column,
 wrp_column groups packet(wrp_owner groups packet column)(wrp_word groups packet column)=column.
Proof.
 intros column;unfold wrp_column,wrp_owner,wrp_word.
 pose proof(Nat.mod_upper_bound column packet ltac:(lia))as Remainder.
 assert(Quotient:(packet*(column/packet/groups)+column mod packet)/packet=column/packet/groups).
 { symmetry;apply Nat.div_unique with(r:=column mod packet);lia. }
 assert(Mod:(packet*(column/packet/groups)+column mod packet)mod packet=column mod packet).
 { symmetry;apply Nat.mod_unique with(q:=column/packet/groups);lia. }
 rewrite Quotient,Mod.
 pose proof(Nat.div_mod(column/packet)groups ltac:(lia)).
 pose proof(Nat.div_mod column packet ltac:(lia));nia.
Qed.
Lemma wrp_column_injective:forall lane first second,lane<groups->
 wrp_column groups packet lane first=wrp_column groups packet lane second->first=second.
Proof.
 intros lane first second Lane Equal.
 rewrite <-(wrp_word_column lane first Lane),<-(wrp_word_column lane second Lane).
 now rewrite Equal.
Qed.

Variable columns:nat.
Hypothesis columns_whole:columns mod(groups*packet)=0.
Let steps:=columns/(groups*packet).
Lemma wrp_columns_factor:columns=groups*packet*steps.
Proof. unfold steps;pose proof(Nat.div_mod columns(groups*packet)ltac:(nia));nia. Qed.
Lemma wrp_words_factor:columns/groups=packet*steps.
Proof. symmetry;apply Nat.div_unique with(r:=0);pose proof wrp_columns_factor;nia. Qed.
Lemma wrp_column_bound:forall lane word,lane<groups->word<columns/groups->
 wrp_column groups packet lane word<columns.
Proof.
 intros lane word Lane Word;rewrite wrp_words_factor in Word.
 assert(Quotient:word/packet<steps)by(apply Nat.Div0.div_lt_upper_bound;nia).
 pose proof(Nat.mod_upper_bound word packet ltac:(lia)).
 pose proof wrp_columns_factor;unfold wrp_column;nia.
Qed.
Lemma wrp_word_bound:forall column,column<columns->wrp_word groups packet column<columns/groups.
Proof.
 intros column Column;rewrite wrp_words_factor.
 assert(First:column/packet<groups*steps)
  by(apply Nat.Div0.div_lt_upper_bound;pose proof wrp_columns_factor;nia).
 assert(Second:column/packet/groups<steps)by(apply Nat.Div0.div_lt_upper_bound;nia).
 pose proof(Nat.mod_upper_bound column packet ltac:(lia));unfold wrp_word;nia.
Qed.
End Coordinates.

Section Ownership.
Variable levels columns packet:nat.
Hypothesis packet_positive:0<packet.
Hypothesis columns_whole:columns mod(warp_row_width levels*packet)=0.
Let groups:=warp_row_width levels.
Lemma wrp_groups_positive:0<groups.
Proof. unfold groups,warp_row_width;pose proof(Nat.pow_nonzero 2 levels ltac:(lia));lia. Qed.

Theorem warp_row_packet_owned_bound:forall lane column,lane<groups->
 In column(warp_row_packet_owned levels columns packet lane)->
 column<columns /\wrp_owner groups packet column=lane.
Proof.
 intros lane column Lane Member;unfold warp_row_packet_owned in Member;fold groups in Member.
 apply in_map_iff in Member as[word[<- Inside]];apply in_seq in Inside.
 split;[apply wrp_column_bound|apply wrp_owner_column];try exact wrp_groups_positive;try assumption;lia.
Qed.
Theorem warp_row_packet_owned_nodup:forall lane,lane<groups->
 NoDup(warp_row_packet_owned levels columns packet lane).
Proof.
 intros lane Lane;unfold warp_row_packet_owned;fold groups.
 apply NoDup_map_inv with(f:=wrp_word groups packet).
 rewrite map_map.
 replace(map(fun word=>wrp_word groups packet(wrp_column groups packet lane word))(seq 0(columns/groups)))
  with(seq 0(columns/groups));[apply seq_NoDup|].
 rewrite <-(map_id(seq 0(columns/groups)))at 1.
 apply map_ext;intros word;symmetry;apply wrp_word_column;try exact wrp_groups_positive;assumption.
Qed.
Theorem warp_row_packet_owned_complete:forall column,column<columns->
 In column(warp_row_packet_owned levels columns packet(wrp_owner groups packet column)).
Proof.
 intros column Column;unfold warp_row_packet_owned;fold groups.
 apply in_map_iff;exists(wrp_word groups packet column);split.
 - apply wrp_column_word;[exact wrp_groups_positive|exact packet_positive].
 - apply in_seq;split;[lia|apply wrp_word_bound;try exact wrp_groups_positive;assumption].
Qed.
Theorem warp_row_packet_owned_disjoint:forall first second column,
 first<groups->second<groups->
 In column(warp_row_packet_owned levels columns packet first)->
 In column(warp_row_packet_owned levels columns packet second)->first=second.
Proof.
 intros first second column First Second InFirst InSecond.
 destruct(warp_row_packet_owned_bound _ _ First InFirst)as[_ OwnerFirst].
 destruct(warp_row_packet_owned_bound _ _ Second InSecond)as[_ OwnerSecond];congruence.
Qed.
End Ownership.

Theorem warp_row_packet_owned_one:forall levels columns lane,
 warp_row_packet_owned levels columns 1 lane=warp_row_owned levels columns lane.
Proof.
 intros levels columns lane;unfold warp_row_packet_owned,warp_row_owned.
 apply map_ext;intros word;unfold wrp_column;rewrite Nat.div_1_r,Nat.mod_1_r;lia.
Qed.

(** Re-label the old word slots, retaining their original logical lane.
    Only the observation/publication relation consumes this permutation. *)
Definition wrp_permute groups packet column :=
 wrp_column groups packet(column mod groups)(column/groups).
Definition wrp_unpermute groups packet column :=
 groups*wrp_word groups packet column+wrp_owner groups packet column.

Theorem wrp_column_step_packet:forall groups packet lane step word,0<packet->word<packet->
 wrp_column groups packet lane(step*packet+word)=step*groups*packet+lane*packet+word.
Proof.
 intros groups packet lane step word Packet Word;unfold wrp_column.
 assert(Quotient:(step*packet+word)/packet=step)
  by(symmetry;apply Nat.div_unique with(r:=word);nia).
 assert(Mod:(step*packet+word)mod packet=word)
  by(symmetry;apply Nat.mod_unique with(q:=step);nia).
 rewrite Quotient,Mod;nia.
Qed.
Theorem wrp_permute_one:forall groups column,0<groups->wrp_permute groups 1 column=column.
Proof.
 intros groups column Groups;unfold wrp_permute,wrp_column;rewrite Nat.div_1_r,Nat.mod_1_r.
 pose proof(Nat.div_mod column groups ltac:(lia));nia.
Qed.

Theorem wrp_permute_inverse:forall groups packet column,0<groups->0<packet->
 wrp_unpermute groups packet(wrp_permute groups packet column)=column.
Proof.
 intros groups packet column Groups Packet;unfold wrp_unpermute,wrp_permute.
 pose proof(Nat.mod_upper_bound column groups ltac:(lia))as Lane.
 rewrite(wrp_word_column _ _ Groups Packet _ _ Lane),(wrp_owner_column _ _ Groups Packet _ _ Lane).
 symmetry;apply Nat.div_mod;lia.
Qed.

Theorem wrp_permute_old_column:forall groups packet lane word,0<groups->0<packet->lane<groups->
 wrp_permute groups packet(lane+groups*word)=wrp_column groups packet lane word.
Proof.
 intros groups packet lane word Groups Packet Lane;unfold wrp_permute.
 assert(Quotient:(lane+groups*word)/groups=word)
  by(symmetry;apply Nat.div_unique with(r:=lane);nia).
 assert(Mod:(lane+groups*word)mod groups=lane)
  by(symmetry;apply Nat.mod_unique with(q:=word);nia).
 rewrite Quotient,Mod;reflexivity.
Qed.
Theorem wrp_unpermute_inverse:forall groups packet column,0<groups->0<packet->
 wrp_permute groups packet(wrp_unpermute groups packet column)=column.
Proof.
 intros groups packet column Groups Packet;unfold wrp_unpermute.
 replace(groups*wrp_word groups packet column+wrp_owner groups packet column)
  with(wrp_owner groups packet column+groups*wrp_word groups packet column)by lia.
 rewrite wrp_permute_old_column;try assumption.
 - apply wrp_column_word;assumption.
 - unfold wrp_owner;apply Nat.mod_upper_bound;lia.
Qed.
Theorem wrp_permute_injective:forall groups packet first second,0<groups->0<packet->
 wrp_permute groups packet first=wrp_permute groups packet second->first=second.
Proof.
 intros groups packet first second Groups Packet Equal.
 rewrite <-(wrp_permute_inverse groups packet first Groups Packet),
  <-(wrp_permute_inverse groups packet second Groups Packet);now rewrite Equal.
Qed.
Theorem warp_row_packet_owned_permutation:forall levels columns packet lane,
 0<packet->lane<warp_row_width levels->
 warp_row_packet_owned levels columns packet lane=
 map(wrp_permute(warp_row_width levels)packet)(warp_row_owned levels columns lane).
Proof.
 intros levels columns packet lane Packet Lane.
 unfold warp_row_packet_owned,warp_row_owned;rewrite map_map;apply map_ext;intros word.
 symmetry;apply wrp_permute_old_column;try assumption.
 unfold warp_row_width;pose proof(Nat.pow_nonzero 2 levels ltac:(lia));lia.
Qed.

Section PermutedRows.
Variable groups packet columns:nat.
Hypothesis groups_positive:0<groups.
Hypothesis packet_positive:0<packet.
Hypothesis columns_positive:0<columns.
Hypothesis columns_whole:columns mod(groups*packet)=0.

Lemma wrp_permute_bound:forall column,column<columns->wrp_permute groups packet column<columns.
Proof.
 intros column Column;unfold wrp_permute;apply wrp_column_bound;try assumption.
 - apply Nat.mod_upper_bound;lia.
 - apply Nat.Div0.div_lt_upper_bound.
   pose proof(wrp_columns_factor groups packet groups_positive packet_positive columns columns_whole).
   pose proof(wrp_words_factor groups packet groups_positive packet_positive columns columns_whole);nia.
Qed.
Lemma wrp_unpermute_bound:forall column,column<columns->wrp_unpermute groups packet column<columns.
Proof.
 intros column Column.
 pose proof(wrp_word_bound groups packet groups_positive packet_positive columns columns_whole column Column)as Word.
 assert(Owner:wrp_owner groups packet column<groups)by(unfold wrp_owner;apply Nat.mod_upper_bound;lia).
 pose proof(wrp_columns_factor groups packet groups_positive packet_positive columns columns_whole).
 pose proof(wrp_words_factor groups packet groups_positive packet_positive columns columns_whole).
 unfold wrp_unpermute;nia.
Qed.
Definition wrp_address output:=output/columns*columns+wrp_permute groups packet(output mod columns).
Definition wrp_inverse_address output:=output/columns*columns+wrp_unpermute groups packet(output mod columns).

Lemma wrp_address_at:forall row column,column<columns->
 wrp_address(row*columns+column)=row*columns+wrp_permute groups packet column.
Proof.
 intros row column Column;unfold wrp_address.
 assert(Quotient:(row*columns+column)/columns=row)
  by(symmetry;apply Nat.div_unique with(r:=column);nia).
 assert(Mod:(row*columns+column)mod columns=column)
  by(symmetry;apply Nat.mod_unique with(q:=row);nia).
 rewrite Quotient,Mod;reflexivity.
Qed.

Lemma wrp_address_row:forall output,wrp_address output/columns=output/columns.
Proof.
 intros output;unfold wrp_address;symmetry;apply Nat.div_unique with(r:=wrp_permute groups packet(output mod columns)).
 - apply wrp_permute_bound,Nat.mod_upper_bound;lia.
 - nia.
Qed.
Lemma wrp_address_column:forall output,wrp_address output mod columns=wrp_permute groups packet(output mod columns).
Proof.
 intros output;unfold wrp_address;symmetry;apply Nat.mod_unique with(q:=output/columns).
 - apply wrp_permute_bound,Nat.mod_upper_bound;lia.
 - nia.
Qed.
Lemma wrp_inverse_address_row:forall output,wrp_inverse_address output/columns=output/columns.
Proof.
 intros output;unfold wrp_inverse_address;symmetry;apply Nat.div_unique with(r:=wrp_unpermute groups packet(output mod columns)).
 - apply wrp_unpermute_bound,Nat.mod_upper_bound;lia.
 - nia.
Qed.
Lemma wrp_inverse_address_column:forall output,
 wrp_inverse_address output mod columns=wrp_unpermute groups packet(output mod columns).
Proof.
 intros output;unfold wrp_inverse_address;symmetry;apply Nat.mod_unique with(q:=output/columns).
 - apply wrp_unpermute_bound,Nat.mod_upper_bound;lia.
 - nia.
Qed.
Lemma wrp_address_inverse:forall output,wrp_inverse_address(wrp_address output)=output.
Proof.
 intros output;unfold wrp_inverse_address;rewrite wrp_address_row,wrp_address_column,
  wrp_permute_inverse by assumption.
 pose proof(Nat.div_mod output columns ltac:(lia));nia.
Qed.
Lemma wrp_inverse_address_inverse:forall output,wrp_address(wrp_inverse_address output)=output.
Proof.
 intros output;unfold wrp_address;rewrite wrp_inverse_address_row,wrp_inverse_address_column,
  wrp_unpermute_inverse by assumption.
 pose proof(Nat.div_mod output columns ltac:(lia));nia.
Qed.
Lemma wrp_address_injective:forall first second,wrp_address first=wrp_address second->first=second.
Proof.
 intros first second Equal;rewrite <-(wrp_address_inverse first),<-(wrp_address_inverse second);now rewrite Equal.
Qed.
Lemma wrp_address_bound:forall active output,output<active*columns->wrp_address output<active*columns.
Proof.
 intros active output Output;unfold wrp_address.
 assert(Row:output/columns<active)by(apply Nat.Div0.div_lt_upper_bound;nia).
 pose proof(wrp_permute_bound(output mod columns)(Nat.mod_upper_bound output columns ltac:(lia)));nia.
Qed.
Lemma wrp_inverse_address_bound:forall active output,
 output<active*columns->wrp_inverse_address output<active*columns.
Proof.
 intros active output Output;unfold wrp_inverse_address.
 assert(Row:output/columns<active)by(apply Nat.Div0.div_lt_upper_bound;nia).
 pose proof(wrp_unpermute_bound(output mod columns)(Nat.mod_upper_bound output columns ltac:(lia)));nia.
Qed.
Theorem wrp_address_range_permutation:forall active,
 Permutation(map wrp_address(seq 0(active*columns)))(seq 0(active*columns)).
Proof.
 intros active;apply NoDup_Permutation.
 - apply NoDup_map_inv with(f:=wrp_inverse_address);rewrite map_map.
   replace(map(fun output=>wrp_inverse_address(wrp_address output))(seq 0(active*columns)))
    with(seq 0(active*columns));[apply seq_NoDup|].
   rewrite <-(map_id(seq 0(active*columns)))at 1;apply map_ext;intros output;symmetry;apply wrp_address_inverse.
 - apply seq_NoDup.
 - intros output;split.
   + intros Member;apply in_map_iff in Member as[original[<- Inside]].
     apply in_seq in Inside;apply in_seq;split;[lia|apply wrp_address_bound;lia].
   + intros Member;apply in_seq in Member;apply in_map_iff;exists(wrp_inverse_address output);split.
     * apply wrp_inverse_address_inverse.
     * apply in_seq;split;[lia|apply wrp_inverse_address_bound;lia].
Qed.
End PermutedRows.
