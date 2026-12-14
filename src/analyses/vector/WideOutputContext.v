(** Valid machine contexts for the joint physical/logical layout. *)
From Stdlib Require Import ZArith.ZArith Lia.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import LaunchContext.
From Kcert.Analyses Require Import vector.WideOutputLayout vector.WideOutputLaunch.
Open Scope Z_scope.
Definition wide_virtual_context columns groups members original physical member :=
 let pairs:=columns * groups / members in
 {|context_launch:=original;
 context_block_coordinates:={|dim_x:=wide_source_block columns groups members pairs
 (dim_x (context_block_coordinates physical)) (dim_x (context_thread_coordinates physical)) member;dim_y:=0;dim_z:=0|};
 context_thread_coordinates:={|dim_x:=wide_source_thread columns members pairs
 (dim_x (context_thread_coordinates physical)) member;dim_y:=0;dim_z:=0|}|}.
Definition wide_physical_context columns groups members original source :=
 {|context_launch:=wide_output_launch columns groups members original;
 context_block_coordinates:={|dim_x:=dim_x (context_block_coordinates source) / groups;dim_y:=0;dim_z:=0|};
 context_thread_coordinates:={|dim_x:=wide_physical_thread columns groups members (columns * groups / members)
 (dim_x (context_block_coordinates source)) (dim_x (context_thread_coordinates source));dim_y:=0;dim_z:=0|}|}.
Definition wide_context_member columns groups members source :=
 wide_member columns groups members (dim_x (context_block_coordinates source)) (dim_x (context_thread_coordinates source)).

Theorem wide_virtual_context_valid : forall limits columns groups members original physical member,
 checked_wide_output_launch limits columns groups members original ->
 context_launch physical=wide_output_launch columns groups members original ->
 launch_context_valid limits physical -> 0 <= member < members ->
 launch_context_valid limits (wide_virtual_context columns groups members original physical member).
Proof.
 intros limits columns groups members original physical member Checked Shape [_ [_ [Block Thread]]] Member.
 destruct (wide_output_launch_facts _ _ _ _ _ Checked) as [Limits [Old [Counts [GY [GZ [BY [BZ New]]]]]]].
 destruct (wide_counts_facts _ _ _ _ _ Counts)
 as [Columns [Groups [Members [Blocks [Workers [Pairs [BlockCount [ThreadCount MemberCount]]]]]]]].
 rewrite Shape in Block,Thread.
 destruct Block as [BlockX _];destruct Thread as [ThreadX _].
 cbn[wide_output_launch launch_grid launch_block dim_x] in BlockX,ThreadX.
 destruct (wide_source_coordinates_range columns groups members (columns * groups / members)
 (dim_x (launch_block original) / columns) (dim_x (launch_grid original) / groups)
 (dim_x (context_block_coordinates physical)) (dim_x (context_thread_coordinates physical)) member
 Columns Groups Members Pairs MemberCount BlockX ThreadX Member) as [SourceBlock SourceThread].
 unfold launch_context_valid;cbn[wide_virtual_context context_launch context_block_coordinates context_thread_coordinates].
 split;[exact Limits|];split;[exact Old|];split;unfold coordinates_in_bounds;cbn[dim_x dim_y dim_z];rewrite ?GY,?GZ,?BY,?BZ;repeat split;lia.
Qed.

Theorem wide_physical_context_valid : forall limits columns groups members original source,
 checked_wide_output_launch limits columns groups members original ->
 context_launch source=original -> launch_context_valid limits source ->
 launch_context_valid limits (wide_physical_context columns groups members original source) /\
 0 <= wide_context_member columns groups members source < members.
Proof.
 intros limits columns groups members original source Checked Shape [_ [_ [Block Thread]]].
 destruct (wide_output_launch_facts _ _ _ _ _ Checked) as [Limits [Old [Counts [GY [GZ [BY [BZ New]]]]]]].
 destruct (wide_counts_facts _ _ _ _ _ Counts)
 as [Columns [Groups [Members [Blocks [Workers [Pairs [BlockCount [ThreadCount MemberCount]]]]]]]].
 rewrite Shape in Block,Thread;destruct Block as [BlockX _];destruct Thread as [ThreadX _].
 destruct (wide_physical_coordinates_range columns groups members (columns * groups / members)
 (dim_x (launch_block original) / columns) (dim_x (launch_grid original) / groups)
 (dim_x (context_block_coordinates source)) (dim_x (context_thread_coordinates source))
 Columns Groups Members Pairs MemberCount ltac:(nia) ltac:(nia)) as [PhysicalBlock [PhysicalThread Member]].
 split;[|exact Member].
 unfold launch_context_valid;cbn[wide_physical_context context_launch].
 split;[exact Limits|];split;[exact New|];split;unfold coordinates_in_bounds;
 cbn[wide_physical_context context_block_coordinates context_thread_coordinates wide_output_launch launch_grid launch_block dim_x dim_y dim_z];repeat split;lia.
Qed.

Theorem wide_virtual_physical_context : forall limits columns groups members original source,
 checked_wide_output_launch limits columns groups members original ->
 context_launch source=original -> launch_context_valid limits source ->
 wide_virtual_context columns groups members original
 (wide_physical_context columns groups members original source)
 (wide_context_member columns groups members source)=source.
Proof.
 intros limits columns groups members original [shape [bx block_y bz] [tx ty tz]] Checked Shape [_ [_ [Block Thread]]].
 cbn in Shape;subst shape.
 destruct (wide_output_launch_facts _ _ _ _ _ Checked) as [Limits [Old [Counts [GY [GZ [BY [BZ New]]]]]]].
 destruct (wide_counts_facts _ _ _ _ _ Counts)
 as [Columns [Groups [Members [Blocks [Workers [Pairs [BlockCount [ThreadCount MemberCount]]]]]]]].
 unfold coordinates_in_bounds in Block,Thread;cbn in Block,Thread;rewrite GY,GZ in Block;rewrite BY,BZ in Thread.
 assert (block_y=0 /\ bz=0 /\ ty=0 /\ tz=0) as [Y [Z [TY TZ]]] by lia;subst block_y bz ty tz.
 destruct (wide_source_physical_inverse columns groups members (columns * groups / members) bx tx
 Columns Groups Members Pairs MemberCount) as [BlockInverse ThreadInverse].
 unfold wide_virtual_context,wide_physical_context,wide_context_member;cbn;rewrite BlockInverse,ThreadInverse;reflexivity.
Qed.

Theorem wide_physical_virtual_context : forall limits columns groups members original physical member,
 checked_wide_output_launch limits columns groups members original ->
 context_launch physical=wide_output_launch columns groups members original ->
 launch_context_valid limits physical -> 0 <= member < members ->
 wide_physical_context columns groups members original
 (wide_virtual_context columns groups members original physical member)=physical /\
 wide_context_member columns groups members
 (wide_virtual_context columns groups members original physical member)=member.
Proof.
 intros limits columns groups members original [shape [bx block_y bz] [tx ty tz]] member Checked Shape [_ [_ [Block Thread]]] Member.
 cbn in Shape;subst shape.
 destruct (wide_output_launch_facts _ _ _ _ _ Checked) as [Limits [Old [Counts [GY [GZ [BY [BZ New]]]]]]].
 destruct (wide_counts_facts _ _ _ _ _ Counts)
 as [Columns [Groups [Members [Blocks [Workers [Pairs [BlockCount [ThreadCount MemberCount]]]]]]]].
 unfold coordinates_in_bounds in Block,Thread;cbn[wide_output_launch launch_grid launch_block dim_y dim_z] in Block,Thread.
 cbn in Block,Thread.
 assert (block_y=0 /\ bz=0 /\ ty=0 /\ tz=0) as [Y [Z [TY TZ]]] by lia;subst block_y bz ty tz.
 destruct (wide_physical_source_inverse columns groups members (columns * groups / members) bx tx member
 Columns Groups Members Pairs MemberCount Member) as [BlockInverse [ThreadInverse MemberInverse]].
 unfold wide_physical_context,wide_virtual_context,wide_context_member;cbn;rewrite BlockInverse,ThreadInverse,MemberInverse;split;reflexivity.
Qed.

Theorem wide_virtual_context_injective : forall limits columns groups members original first first_member second second_member,
 checked_wide_output_launch limits columns groups members original ->
 context_launch first=wide_output_launch columns groups members original ->
 context_launch second=wide_output_launch columns groups members original ->
 launch_context_valid limits first -> launch_context_valid limits second ->
 0 <= first_member < members -> 0 <= second_member < members ->
 wide_virtual_context columns groups members original first first_member=
 wide_virtual_context columns groups members original second second_member ->
 first=second /\ first_member=second_member.
Proof.
 intros limits columns groups members original first first_member second second_member
 Checked FirstShape SecondShape FirstValid SecondValid FirstMember SecondMember Equal.
 destruct (wide_physical_virtual_context _ _ _ _ _ _ _ Checked FirstShape FirstValid FirstMember) as [A B].
 destruct (wide_physical_virtual_context _ _ _ _ _ _ _ Checked SecondShape SecondValid SecondMember) as [C D].
 rewrite Equal in A,B;split;congruence.
Qed.

Theorem wide_valid_context_coverage : forall limits columns groups members original source,
 checked_wide_output_launch limits columns groups members original ->
 context_launch source=original -> launch_context_valid limits source ->
 exists physical member,
 context_launch physical=wide_output_launch columns groups members original /\
 launch_context_valid limits physical /\ 0 <= member < members /\
 wide_virtual_context columns groups members original physical member=source.
Proof.
 intros limits columns groups members original source Checked Shape Valid.
 exists (wide_physical_context columns groups members original source),
 (wide_context_member columns groups members source).
 destruct (wide_physical_context_valid _ _ _ _ _ _ Checked Shape Valid) as [Physical Member].
 split;[reflexivity|];split;[exact Physical|];split;[exact Member|].
 eapply wide_virtual_physical_context;eassumption.
Qed.
