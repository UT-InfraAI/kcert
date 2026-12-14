(** * Consecutive lane ownership for grouped one-dimensional launches.
    These laws describe arithmetic only. They do not construct an admitted
    vector candidate or assert vector-memory atomicity. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Analyses Require Import affine.GridStride.
Open Scope Z_scope.

Definition group_base width group := width * group.
Definition group_lane_index width group lane := group_base width group + lane.
Definition full_group_count width count := count / width.
Definition group_tail_start width count := group_base width (full_group_count width count).
Definition group_count width count :=
  full_group_count width count + if count mod width =? 0 then 0 else 1.
Definition grouped_iteration width stride owner round lane index : Prop :=
  grid_stride_iteration stride owner round (index / width) /\
  0 <= lane < width /\ index = group_lane_index width (owner + round * stride) lane.

Theorem group_lane_quotient : forall width group lane,
  0 < width -> 0 <= lane < width ->
  group_lane_index width group lane / width = group.
Proof.
  intros width group lane Hw Hlane;unfold group_lane_index,group_base.
  rewrite Z.mul_comm,Z.div_add_l by lia;rewrite Z.div_small by lia;lia.
Qed.

Theorem group_lane_remainder : forall width group lane,
  0 < width -> 0 <= lane < width ->
  group_lane_index width group lane mod width = lane.
Proof.
  intros width group lane Hw Hlane;unfold group_lane_index,group_base.
  rewrite Z.mul_comm,Z.add_comm,Z.mod_add by lia;apply Z.mod_small;exact Hlane.
Qed.

Theorem group_lane_unique : forall width first_group first_lane second_group second_lane,
  0 < width -> 0 <= first_lane < width -> 0 <= second_lane < width ->
  group_lane_index width first_group first_lane = group_lane_index width second_group second_lane ->
  first_group=second_group /\ first_lane=second_lane.
Proof.
  intros width first_group first_lane second_group second_lane Hw Hfirst Hsecond E.
  pose proof (group_lane_quotient width first_group first_lane Hw Hfirst) as Ef.
  pose proof (group_lane_quotient width second_group second_lane Hw Hsecond) as Es.
  rewrite E,Es in Ef;subst;unfold group_lane_index,group_base in E;split;[reflexivity|lia].
Qed.

Theorem grouped_iteration_coverage : forall width stride index,
  0 < width -> 0 < stride -> 0 <= index ->
  grouped_iteration width stride ((index / width) mod stride)
    ((index / width) / stride) (index mod width) index.
Proof.
  intros width stride index Hw Hstride Hi;unfold grouped_iteration.
  split;[apply grid_stride_iteration_coverage;[exact Hstride|apply Z.div_pos;lia]|].
  split;[apply Z.mod_pos_bound;exact Hw|].
  unfold group_lane_index,group_base.
  pose proof (Z.div_mod index width ltac:(lia)) as Ei.
  pose proof (Z.div_mod (index / width) stride ltac:(lia)) as Eg;nia.
Qed.

Theorem grouped_iteration_unique : forall width stride owner1 round1 lane1 owner2 round2 lane2 index,
  0 < width -> 0 < stride ->
  grouped_iteration width stride owner1 round1 lane1 index ->
  grouped_iteration width stride owner2 round2 lane2 index ->
  owner1=owner2 /\ round1=round2 /\ lane1=lane2.
Proof.
  intros width stride owner1 round1 lane1 owner2 round2 lane2 index Hw Hstride
    [Hfirst [Hlane1 Efirst]] [Hsecond [Hlane2 Esecond]].
  destruct (grid_stride_iteration_unique _ _ _ _ _ _ Hstride Hfirst Hsecond) as [-> ->].
  unfold group_lane_index,group_base in Efirst,Esecond;repeat split;lia.
Qed.

Theorem grouped_distinct_owners : forall width stride owner1 round1 lane1 index1 owner2 round2 lane2 index2,
  0 < width -> 0 < stride ->
  grouped_iteration width stride owner1 round1 lane1 index1 ->
  grouped_iteration width stride owner2 round2 lane2 index2 ->
  owner1<>owner2 -> index1<>index2.
Proof.
  intros width stride owner1 round1 lane1 index1 owner2 round2 lane2 index2 Hw Hstride Hfirst Hsecond Hneq E.
  subst index2;destruct (grouped_iteration_unique _ _ _ _ _ _ _ _ _ Hw Hstride Hfirst Hsecond);contradiction.
Qed.

Theorem grouped_physical_coverage : forall width grid block index,
  0 < width -> 0 < grid -> 0 < block -> 0 <= index ->
  exists block_id thread_id round lane,
    0 <= block_id < grid /\ 0 <= thread_id < block /\ 0 <= round /\ 0 <= lane < width /\
    index = group_lane_index width
      (grid_stride_start block block_id thread_id + round * grid_stride grid block) lane.
Proof.
  intros width grid block index Hw Hg Hb Hi.
  destruct (grid_stride_physical_coverage grid block (index / width) Hg Hb (Z.div_pos index width ltac:(lia) ltac:(lia)))
    as [bid [tid [round [Hbid [Htid [Hround Egroup]]]]]].
  exists bid,tid,round,(index mod width);split;[exact Hbid|];split;[exact Htid|];split;[exact Hround|].
  split;[apply Z.mod_pos_bound;exact Hw|].
  unfold group_lane_index,group_base;pose proof (Z.div_mod index width ltac:(lia));nia.
Qed.

Theorem grouped_physical_unique : forall width grid block b1 t1 r1 l1 b2 t2 r2 l2 index,
  0 < width -> 0 < grid -> 0 < block ->
  0 <= b1 < grid -> 0 <= t1 < block -> 0 <= r1 -> 0 <= l1 < width ->
  0 <= b2 < grid -> 0 <= t2 < block -> 0 <= r2 -> 0 <= l2 < width ->
  index=group_lane_index width (grid_stride_start block b1 t1+r1*grid_stride grid block) l1 ->
  index=group_lane_index width (grid_stride_start block b2 t2+r2*grid_stride grid block) l2 ->
  b1=b2 /\ t1=t2 /\ r1=r2 /\ l1=l2.
Proof.
  intros width grid block b1 t1 r1 l1 b2 t2 r2 l2 index Hw Hg Hb Hb1 Ht1 Hr1 Hl1 Hb2 Ht2 Hr2 Hl2 E1 E2.
  destruct (group_lane_unique width
    (grid_stride_start block b1 t1+r1*grid_stride grid block) l1
    (grid_stride_start block b2 t2+r2*grid_stride grid block) l2
    Hw Hl1 Hl2 ltac:(congruence)) as [Egroup Elane].
  destruct (grid_stride_physical_unique grid block b1 t1 r1 b2 t2 r2
    (grid_stride_start block b1 t1+r1*grid_stride grid block) Hg Hb Hb1 Ht1 Hr1 Hb2 Ht2 Hr2 eq_refl Egroup)
    as [Eb [Et Er]];auto.
Qed.

Theorem full_group_count_bounds : forall width count,
  0 < width -> 0 <= count -> 0 <= full_group_count width count <= count.
Proof.
  intros width count Hw Hcount;unfold full_group_count.
  split;[apply Z.div_pos;lia|].
  pose proof (Z.div_mod count width ltac:(lia));pose proof (Z.mod_pos_bound count width Hw).
  assert (0<=count/width) by (apply Z.div_pos;lia);nia.
Qed.

Theorem group_tail_decomposition : forall width count,
  0 < width -> 0 <= count ->
  0 <= group_tail_start width count <= count /\
  count=group_tail_start width count+count mod width /\
  0 <= count-group_tail_start width count < width.
Proof.
  intros width count Hw Hcount;unfold group_tail_start,group_base,full_group_count.
  pose proof (Z.div_mod count width ltac:(lia));pose proof (Z.mod_pos_bound count width Hw).
  assert (0<=count/width) by (apply Z.div_pos;lia);repeat split;nia.
Qed.

Theorem full_group_lanes_in_bounds : forall width count group lane,
  0 < width -> 0 <= count -> 0 <= group < full_group_count width count -> 0 <= lane < width ->
  0 <= group_lane_index width group lane < group_tail_start width count /\
  group_lane_index width group lane < count.
Proof.
  intros width count group lane Hw Hcount Hgroup Hlane.
  pose proof (group_tail_decomposition _ _ Hw Hcount) as [[Hstart Hend] Hrest].
  unfold group_lane_index,group_tail_start,group_base in *;split;[split|];nia.
Qed.

Theorem full_groups_and_tail_cover : forall width count index,
  0 < width -> 0 <= count -> 0 <= index < count ->
  (0 <= index / width < full_group_count width count /\
    index=group_lane_index width (index / width) (index mod width)) \/
  (group_tail_start width count <= index < count).
Proof.
  intros width count index Hw Hcount Hindex.
  destruct (Z_lt_ge_dec index (group_tail_start width count)) as [Hfull|Htail];[left|right;lia].
  split.
  - split;[apply Z.div_pos;lia|].
    apply Z.div_lt_upper_bound;[lia|];unfold group_tail_start,group_base in Hfull;nia.
  - unfold group_lane_index,group_base;pose proof (Z.div_mod index width ltac:(lia));nia.
Qed.

Theorem full_groups_and_tail_disjoint : forall width count group lane index,
  0 < width -> 0 <= count -> 0 <= group < full_group_count width count -> 0 <= lane < width ->
  group_tail_start width count <= index -> group_lane_index width group lane<>index.
Proof.
  intros;pose proof (full_group_lanes_in_bounds _ _ _ _ H H0 H1 H2) as [[Hlower Hupper] Hcount];lia.
Qed.

Theorem group_count_bounds : forall width count,
  0 < width -> 0 <= count -> 0 <= group_count width count <= count.
Proof.
  intros width count Hw Hcount;unfold group_count,full_group_count.
  pose proof (Z.div_mod count width ltac:(lia));pose proof (Z.mod_pos_bound count width Hw).
  assert (0<=count/width) by (apply Z.div_pos;lia).
  destruct (count mod width =? 0) eqn:E;[apply Z.eqb_eq in E|apply Z.eqb_neq in E];nia.
Qed.

Theorem group_count_zero : forall width,0 < width -> group_count width 0=0.
Proof. intros;unfold group_count,full_group_count;rewrite Z.div_0_l,Z.mod_0_l by lia;reflexivity. Qed.

Theorem group_count_covers : forall width count index,
  0 < width -> 0 <= count -> 0 <= index < count -> 0 <= index / width < group_count width count.
Proof.
  intros width count index Hw Hcount Hindex;unfold group_count,full_group_count.
  assert (Hquot:0<=index/width) by (apply Z.div_pos;lia).
  pose proof (Z.div_mod count width ltac:(lia)) as Ec.
  pose proof (Z.div_mod index width ltac:(lia)) as Ei.
  pose proof (Z.mod_pos_bound count width Hw) as Hc.
  pose proof (Z.mod_pos_bound index width Hw) as Hi.
  destruct (count mod width =? 0) eqn:E;[apply Z.eqb_eq in E|apply Z.eqb_neq in E];split;nia.
Qed.

(** Bounds use division and remainders, without evaluating [count+width-1]. *)
Theorem group_index_arithmetic_safe : forall width count maximum group lane,
  0 < width -> 0 <= count < maximum ->
  0 <= group < full_group_count width count -> 0 <= lane < width ->
  0 <= group_base width group < maximum /\
  0 <= group_lane_index width group lane < maximum.
Proof.
  intros width count maximum group lane Hw Hcount Hgroup Hlane.
  pose proof (full_group_lanes_in_bounds width count group lane Hw ltac:(lia) Hgroup Hlane) as [[Hlo Hhi] Hcountlane].
  unfold group_lane_index,group_base in *;split;split;nia.
Qed.

Definition group_address_aligned base element_bytes width := (base mod (element_bytes*width)=?0).

Theorem group_alignment_guard_sound : forall base element_bytes width group,
  0 < element_bytes -> 0 < width -> group_address_aligned base element_bytes width=true ->
  (base+element_bytes*group_base width group) mod (element_bytes*width)=0.
Proof.
  intros base element_bytes width group Hb Hw Hguard;unfold group_address_aligned in Hguard;apply Z.eqb_eq in Hguard.
  unfold group_base;replace (base+element_bytes*(width*group)) with (base+group*(element_bytes*width)) by ring.
  rewrite Z.mod_add by nia;exact Hguard.
Qed.

Theorem group_alignment_guard_exact : forall base,
  group_address_aligned base 4 4=true <-> base mod 16=0.
Proof. intros;unfold group_address_aligned;cbn;apply Z.eqb_eq. Qed.

Theorem group_alignment_scalar_valid_fallback : forall residue,
  (residue=4 \/ residue=8 \/ residue=12) ->
  residue mod 4=0 /\ group_address_aligned residue 4 4=false.
Proof. intros residue H;destruct H as [E|[E|E]];subst residue;split;reflexivity. Qed.

Theorem group_alignment_multiple_views : forall bases,
  List.forallb (fun base=>group_address_aligned base 4 4) bases=true ->
  forall base,List.In base bases -> base mod 16=0.
Proof.
  intros bases H base Hin;apply List.forallb_forall with (x:=base) in H;[apply group_alignment_guard_exact;exact H|exact Hin].
Qed.
