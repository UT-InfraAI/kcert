(** * [loop.map_group_pipeline] (#1639 part B): decoder and redirection checker.
    Input: a checked serial stage in the keep-mode output form of [fuse.same_group]
    ([describe_group_keep_fused], SameGroupKeepForm.v):
<<
    prefix; for r < R { setup; for d < D { X; for k in [KA*d, KA*d+KA) { A }; for j in [KB*d, KB*d+KB) { B } } }
>>
    One group is a pair [(r, d)]; the kernel runs one block per group (design 6.1.c, STATUS.md):
    copy the staged input slice [z[CRz*r + CDz*d + t], t < SZz] into workgroup memory, barrier, phase A
    (every store of a kept intermediate [T_i[y] := x] stays in global memory and is duplicated into the
    workgroup copy, [WT_i[y - (CRi*r + CDi*d)] := x]), barrier, phase B (loads of [z] and [T_i] read the
    workgroup copies). The cooperative copy of [T_i] after phase A instead of the duplicated stores was
    measured +0.034..0.041 ms on A100 (STATUS resume agent 10 (b)) and is not used.
    This file decodes the form, infers each staged view's slice [(CR, CD, SZ)] from the slice facts
    of its loads (and of phase A's [T_i] stores) ([gr_collect], [gr_infer]), builds the redirected phase bodies
    ([gr_redirect]: every staged load [res := v[idx]] becomes [t := arith.subi idx base_v; res := wv[t]], every
    duplicated store [v[idx] := x] becomes [v[idx] := x; t := arith.subi idx base_v; wv[t] := x]) and checks them
    with [gr_regionb] (GroupRedirect.v), so [gr_region_effect] applies to both phases
    ([group_pipeline_check_sound]). *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ExecutionOutcome RuntimeBinding RuntimeTypes StructuredIR.
From Kcert.Analyses.memory Require Import IndexProvenance.
From Kcert.Analyses.samefusion Require Import SameIndexForm SameIndexNestForm SameGroupRegion SameGroupSlice
  SameIndexNest SameGroupUnroll SameGroupKeepNest SameGroupKeepForm.
From Kcert.Analyses.groupmap Require Import GroupRedirect.
Import ListNotations.
Open Scope Z_scope.

(** ** Identifier and view collectors. *)
Fixpoint gp_region_ids (body:structured_region) : list nat :=
  match body with
  | RegionEnd _ ids => ids
  | RegionDo instruction following =>
      (match instruction with
       | ScalarInstruction res _ ops | FloatingInstruction res _ ops | GpuIdentityInstruction res _ ops => res :: ops
       | LoadInstruction res v idx => res :: v :: idx
       | StoreInstruction v x idx => v :: x :: idx
       | DimInstruction a b c => [a; b; c]
       | CastInstruction a b _ | SubViewInstruction a b _ _ _ _ => [a; b]
       | BarrierInstruction _ ops => ops
       | IfInstruction c res _ yes no => c :: res ++ gp_region_ids yes ++ gp_region_ids no
       | ForInstruction lo hi st i args init res _ nested =>
           lo :: hi :: st :: i :: args ++ init ++ res ++ gp_region_ids nested
       | UnsupportedInstruction _ => [] end) ++ gp_region_ids following
  end.

Fixpoint gp_load_views (body:structured_region) : list nat :=
  match body with
  | RegionEnd _ _ => []
  | RegionDo instruction following =>
      (match instruction with
       | LoadInstruction _ v _ => [v]
       | IfInstruction _ _ _ yes no => gp_load_views yes ++ gp_load_views no
       | ForInstruction _ _ _ _ _ _ _ _ nested => gp_load_views nested
       | _ => [] end) ++ gp_load_views following
  end.

Fixpoint gp_store_views (body:structured_region) : list nat :=
  match body with
  | RegionEnd _ _ => []
  | RegionDo instruction following =>
      (match instruction with
       | StoreInstruction v _ _ => [v]
       | IfInstruction _ _ _ yes no => gp_store_views yes ++ gp_store_views no
       | ForInstruction _ _ _ _ _ _ _ _ nested => gp_store_views nested
       | _ => [] end) ++ gp_store_views following
  end.

Fixpoint gp_dedup (l:list nat) : list nat :=
  match l with [] => [] | x :: rest => if memb x rest then gp_dedup rest else x :: gp_dedup rest end.

Definition gp_max_id (l:list nat) : nat := fold_right Nat.max 0%nat l.

(** ** Slice inference. The fact evolution mirrors [gr_regionb]. *)
Section Infer.
Variables (iw:index_width) (Rm Dm:Z).

Fixpoint gr_collect (v:nat) facts (body:structured_region) {struct body} : list (option sk_fact) :=
  match body with
  | RegionEnd _ _ => []
  | RegionDo instruction following =>
      (match instruction with
       | LoadInstruction _ w [idx] => if Nat.eqb w v then [sk_lookup facts idx] else []
       | LoadInstruction _ w _ => if Nat.eqb w v then [None] else []
       | ForInstruction lo hi _ i _ _ _ _ nested => gr_collect v (sk_loop_facts iw Rm Dm facts lo hi i) nested
       | IfInstruction _ _ _ yes no => gr_collect v facts yes ++ gr_collect v facts no
       | _ => [] end) ++ gr_collect v (sk_step iw Rm Dm facts instruction) following
  end.
Fixpoint gr_collect_stores (v:nat) facts (body:structured_region) {struct body} : list (option sk_fact) :=
  match body with
  | RegionEnd _ _ => []
  | RegionDo instruction following =>
      (match instruction with
       | StoreInstruction w _ [idx] => if Nat.eqb w v then [sk_lookup facts idx] else []
       | StoreInstruction w _ _ => if Nat.eqb w v then [None] else []
       | ForInstruction lo hi _ i _ _ _ _ nested => gr_collect_stores v (sk_loop_facts iw Rm Dm facts lo hi i) nested
       | IfInstruction _ _ _ yes no => gr_collect_stores v facts yes ++ gr_collect_stores v facts no
       | _ => [] end) ++ gr_collect_stores v (sk_step iw Rm Dm facts instruction) following
  end.
End Infer.

(** All loads have facts with the same coefficients and offsets [>= 0]: the slice is [(CR, CD, max hi + 1)]. *)
Definition gr_infer (fs:list (option sk_fact)) : option (Z * Z * Z) :=
  match fs with
  | Some f :: _ =>
      if forallb (fun o => match o with
                           | Some g => (sk_r g =? sk_r f) && (sk_d g =? sk_d f) && (0 <=? sk_lo g)
                           | None => false end) fs
      then Some (sk_r f, sk_d f,
                 fold_right (fun o m => match o with Some g => Z.max (sk_hi g + 1) m | None => m end) 0 fs)
      else None
  | _ => None
  end.

(** ** The redirection builder. Fresh temporaries are numbered from [next]. *)
Fixpoint gr_redirect (find dfind:nat -> option gr_entry) (next:nat) (body:structured_region) {struct body}
    : structured_region * nat :=
  match body with
  | RegionEnd kind ids => (RegionEnd kind ids, next)
  | RegionDo instruction following =>
      match instruction with
      | LoadInstruction res v [idx] =>
          match find v with
          | Some e =>
              let '(following', n) := gr_redirect find dfind (S next) following in
              (RegionDo (ScalarInstruction next gr_sub_op [idx; ge_base e])
                 (RegionDo (LoadInstruction res (ge_wview e) [next]) following'), n)
          | None => let '(following', n) := gr_redirect find dfind next following in (RegionDo instruction following', n)
          end
      | StoreInstruction v x [idx] =>
          match dfind v with
          | Some e =>
              let '(following', n) := gr_redirect find dfind (S next) following in
              (RegionDo instruction (RegionDo (ScalarInstruction next gr_sub_op [idx; ge_base e])
                 (RegionDo (StoreInstruction (ge_wview e) x [next]) following')), n)
          | None => let '(following', n) := gr_redirect find dfind next following in (RegionDo instruction following', n)
          end
      | ForInstruction lo hi st i args init res types nested =>
          let '(nested', n1) := gr_redirect find dfind next nested in
          let '(following', n2) := gr_redirect find dfind n1 following in
          (RegionDo (ForInstruction lo hi st i args init res types nested') following', n2)
      | IfInstruction c res types yes no =>
          let '(yes', n1) := gr_redirect find dfind next yes in
          let '(no', n2) := gr_redirect find dfind n1 no in
          let '(following', n3) := gr_redirect find dfind n2 following in
          (RegionDo (IfInstruction c res types yes' no') following', n3)
      | _ => let '(following', n) := gr_redirect find dfind next following in (RegionDo instruction following', n)
      end
  end.

(** ** The plan. *)
Record group_pipeline_plan := {
  gpp_F : group_keep_fused;
  gpp_z : nat;                       (* staged input view *)
  gpp_ts : list nat;                 (* kept intermediates (stored by phase A) *)
  gpp_outs : list nat;               (* views stored by phase B *)
  gpp_D : Z; gpp_KA : Z; gpp_KB : Z;
  gpp_entriesA : list gr_entry;      (* [z] *)
  gpp_dupsA : list gr_entry;         (* every [T_i] loaded in phase B: phase A duplicates its stores *)
  gpp_entriesB : list gr_entry;      (* [z] and every [T_i] loaded in phase B *)
  gpp_factsA : sk_facts; gpp_factsB : sk_facts;
  gpp_scope : list nat;
  gpp_bodyA : structured_region;     (* redirected phase A body *)
  gpp_bodyB : structured_region;     (* redirected phase B body *)
  gpp_tmp : nat;                     (* first temporary of the redirected bodies *)
  gpp_next : nat;                    (* first identifier free after both bodies *)
}.

Definition gp_words_limit : Z := 12288.  (* 48 KiB of 4-byte words *)

Definition gp_entry_rangeb iw Rm Dm (e:gr_entry) : bool :=
  (0 <=? ge_cr e) && (0 <=? ge_cd e) && (0 <? ge_sz e) &&
  (ge_cr e * Rm + ge_cd e * Dm + ge_sz e <=? scalar_half iw Index).

(** Workgroup and base identifiers for the [i]-th staged view, above every source identifier. *)
Definition gp_entry_of (fresh:nat) (i:nat) (v:nat) (slice:Z*Z*Z) : gr_entry :=
  let '(cr, cd, sz) := slice in
  {| ge_view := v; ge_wview := (fresh + 2 * i)%nat; ge_base := (fresh + 2 * i + 1)%nat;
     ge_cr := cr; ge_cd := cd; ge_sz := sz |}.

Definition gp_row_facts iw Rm Dm (F:group_keep_fused) : sk_facts :=
  sk_of_affine iw Rm Dm
    (affine_prefix_facts ((gkf_row F, affine_row_index) :: affine_prefix_facts [] (gkf_prefix F)) (gkf_setup F)).

(** A kept intermediate loaded in phase B: its slice covers phase A's stores and phase B's loads. *)
Fixpoint gp_infer_all iw Rm Dm factsA bodyA factsB bodyB (views:list nat) : option (list (nat * (Z*Z*Z))) :=
  match views with
  | [] => Some []
  | v :: rest =>
      match gr_collect iw Rm Dm v factsB bodyB, gp_infer_all iw Rm Dm factsA bodyA factsB bodyB rest with
      | [], Some tail => Some tail
      | fs, Some tail =>
          match gr_infer (gr_collect_stores iw Rm Dm v factsA bodyA ++ fs) with
          | Some s => Some ((v, s) :: tail) | None => None end
      | _, None => None end
  end.

Fixpoint gp_number (fresh:nat) (i:nat) (l:list (nat * (Z*Z*Z))) : list gr_entry :=
  match l with
  | [] => []
  | (v, s) :: rest => gp_entry_of fresh i v s :: gp_number fresh (S i) rest
  end.

(** [params]: stage parameters; [zpos]: position of the staged input among them; [Rm]: row bound
    (the fixed row count or the contract upper bound of the row slot). *)
Definition group_pipeline_extract iw (params:list (nat*runtime_type)) (body:structured_region) (zpos:nat) (Rm:Z)
    : option group_pipeline_plan :=
  match describe_group_keep_fused body, nth_error (map fst params) zpos with
  | Some F, Some z =>
      let factsP := affine_prefix_facts [] (gkf_prefix F) in
      let factsX := affine_prefix_facts [(gkf_d F, affine_row_index)] (gkf_X F) in
      match literal_of factsP (gkf_dupper F), affine_lookup factsX (gkf_lo1 F), affine_lookup factsX (gkf_lo2 F) with
      | Some zD, Some e1, Some e2 =>
          let KA := affine_row e1 in let KB := affine_row e2 in
          let rowF := gp_row_facts iw Rm zD F in
          let factsA := (gkf_i1 F, {| sk_r := 0; sk_d := KA; sk_lo := 0; sk_hi := KA - 1 |}) :: rowF in
          let factsB := (gkf_i2 F, {| sk_r := 0; sk_d := KB; sk_lo := 0; sk_hi := KB - 1 |}) :: rowF in
          let ts := gp_dedup (gp_store_views (gkf_body1 F)) in
          let outs := gp_dedup (gp_store_views (gkf_body2 F)) in
          let scope := gp_dedup (gp_region_ids body ++ map fst params) in
          let fresh := S (gp_max_id scope) in
          match gr_infer (gr_collect iw Rm zD z factsA (gkf_body1 F) ++ gr_collect iw Rm zD z factsB (gkf_body2 F)),
                gp_infer_all iw Rm zD factsA (gkf_body1 F) factsB (gkf_body2 F) ts with
          | Some zs, Some tslices =>
              let ez := gp_entry_of fresh 0 z zs in
              let ets := gp_number fresh 1 tslices in
              let tmp := (fresh + 2 * S (length ets))%nat in
              let '(bodyA, n1) := gr_redirect (gr_find [ez]) (gr_find ets) tmp (gkf_body1 F) in
              let '(bodyB, n2) := gr_redirect (gr_find (ez :: ets)) (fun _ => None) n1 (gkf_body2 F) in
              Some {| gpp_F := F; gpp_z := z; gpp_ts := ts; gpp_outs := outs; gpp_D := zD; gpp_KA := KA; gpp_KB := KB;
                      gpp_entriesA := [ez]; gpp_dupsA := ets; gpp_entriesB := ez :: ets; gpp_factsA := factsA; gpp_factsB := factsB;
                      gpp_scope := scope; gpp_bodyA := bodyA; gpp_bodyB := bodyB; gpp_tmp := tmp; gpp_next := n2 |}
          | _, _ => None end
      | _, _, _ => None end
  | _, _ => None end.

(** Views a phase may load directly: loaded by the phase's source body, neither staged nor stored anywhere in the
    stage. (Restricted to the body's own load views, so [GroupRedirect]'s [LoadViews] binds only actual views.) *)
Definition gp_lvA (plan:group_pipeline_plan) v :=
  memb v (gp_load_views (gkf_body1 (gpp_F plan))) && negb (memb v (gpp_z plan :: gpp_ts plan ++ gpp_outs plan)).
Definition gp_svA (plan:group_pipeline_plan) v := memb v (gpp_ts plan).
Definition gp_lvB (plan:group_pipeline_plan) v :=
  memb v (gp_load_views (gkf_body2 (gpp_F plan))) && negb (memb v (gpp_z plan :: gpp_ts plan ++ gpp_outs plan)).
Definition gp_svB (plan:group_pipeline_plan) v := memb v (gpp_outs plan).

(** ** SK coverage. Every kept intermediate [T] duplicated in phase A is stored exactly once per column, at the
    top level of the phase A body, at the index [CR*r + k] (exact affine fact over the row [r] and the column [k]),
    with [CD = KA] and [SZ <= KA]: column [k] in [[KA*d, KA*d + KA)] writes offset [k - KA*d], so after phase A
    every offset [t < SZ] of the workgroup copy holds the word stored at [T[CR*r + KA*d + t]]
    (GroupPairing.v [dup_cover], [dup_store_pair]). *)
Definition gp_prepend (l:list structured_instruction) (rest:structured_region) := fold_right RegionDo rest l.

Fixpoint gp_split_store (v:nat) (body:structured_region) {struct body}
    : option (list structured_instruction * (nat * nat * structured_region)) :=
  match body with
  | RegionEnd _ _ => None
  | RegionDo instruction following =>
      match match instruction with
            | StoreInstruction w x [idx] => if Nat.eqb w v then Some (x, idx) else None
            | _ => None end with
      | Some (x, idx) => Some ([], (x, idx, following))
      | None => match gp_split_store v following with
                | Some (pre, s) => Some (instruction :: pre, s)
                | None => None end
      end
  end.

Lemma gp_split_store_sound : forall v body pre x idx rest,
  gp_split_store v body = Some (pre, (x, idx, rest)) ->
  body = gp_prepend pre (RegionDo (StoreInstruction v x [idx]) rest).
Proof.
  intros v body; induction body as [kind ids|instruction following IH]; intros pre x idx rest E;
  cbn [gp_split_store] in E; [discriminate|].
  destruct (match instruction with
            | StoreInstruction w x [idx] => if Nat.eqb w v then Some (x, idx) else None
            | _ => None end) as [[x0 i0]|] eqn:Here.
  - injection E as <- <- <- <-.
    destruct instruction; try discriminate Here.
    destruct indices as [|i [|i' l]]; try discriminate Here.
    destruct (Nat.eqb view v) eqn:Ev; [|discriminate Here].
    apply Nat.eqb_eq in Ev; injection Here as <- <-; subst; reflexivity.
  - destruct (gp_split_store v following) as [[pre' s]|] eqn:Rest; [|discriminate].
    injection E as <- ->; cbn [gp_prepend fold_right]; f_equal; exact (IH _ _ _ _ eq_refl).
Qed.

Lemma gp_store_views_prepend : forall pre R,
  gp_store_views (gp_prepend pre R) = gp_store_views (gp_prepend pre (RegionEnd YieldExit [])) ++ gp_store_views R.
Proof.
  induction pre as [|i pre IH]; intros R; [reflexivity|].
  cbn [gp_prepend fold_right gp_store_views]; fold (gp_prepend pre R); fold (gp_prepend pre (RegionEnd YieldExit [])).
  rewrite IH, app_assoc; reflexivity.
Qed.

Definition gp_col_facts (F:group_keep_fused) : affine_facts :=
  (gkf_i1 F, affine_column_index) ::
  affine_prefix_facts ((gkf_row F, affine_row_index) :: affine_prefix_facts [] (gkf_prefix F)) (gkf_setup F).

Definition gp_coverb (plan:group_pipeline_plan) (e:gr_entry) : bool :=
  let F := gpp_F plan in
  (ge_cd e =? gpp_KA plan) && (ge_sz e <=? gpp_KA plan) &&
  Nat.eqb (count_occ Nat.eq_dec (gp_store_views (gkf_body1 F)) (ge_view e)) 1 &&
  match gp_split_store (ge_view e) (gkf_body1 F) with
  | Some (pre, (_, idx, _)) =>
      match affine_lookup (affine_prefix_facts (gp_col_facts F) pre) idx with
      | Some a => (affine_row a =? ge_cr e) && (affine_column a =? 1) && (affine_constant a =? 0)
      | None => false end
  | None => false end.

Definition gp_covered (plan:group_pipeline_plan) (e:gr_entry) : Prop :=
  let F := gpp_F plan in
  ge_cd e = gpp_KA plan /\ ge_sz e <= gpp_KA plan /\
  exists pre x idx rest,
    gkf_body1 F = gp_prepend pre (RegionDo (StoreInstruction (ge_view e) x [idx]) rest) /\
    affine_lookup (affine_prefix_facts (gp_col_facts F) pre) idx =
      Some {| affine_row := ge_cr e; affine_column := 1; affine_constant := 0 |} /\
    ~ In (ge_view e) (gp_store_views (gp_prepend pre (RegionEnd YieldExit []))) /\
    ~ In (ge_view e) (gp_store_views rest).

Lemma gp_coverb_sound : forall plan e, gp_coverb plan e = true -> gp_covered plan e.
Proof.
  intros plan e C; unfold gp_coverb in C.
  apply andb_true_iff in C as [C M]; apply andb_true_iff in C as [C Cnt]; apply andb_true_iff in C as [Cd Sz].
  apply Z.eqb_eq in Cd; apply Z.leb_le in Sz; apply Nat.eqb_eq in Cnt.
  destruct (gp_split_store (ge_view e) (gkf_body1 (gpp_F plan))) as [[pre [[x idx] rest]]|] eqn:Sp; [|discriminate].
  destruct (affine_lookup _ idx) as [a|] eqn:La; [|discriminate].
  apply andb_true_iff in M as [M Ec]; apply andb_true_iff in M as [Er Ecol].
  apply Z.eqb_eq in Er, Ecol, Ec.
  pose proof (gp_split_store_sound _ _ _ _ _ _ Sp) as Body.
  split; [exact Cd|split; [exact Sz|]].
  exists pre, x, idx, rest; split; [exact Body|split].
  { rewrite La; destruct a as [ar ac ak]; cbn in Er, Ecol, Ec; subst; reflexivity. }
  rewrite Body, gp_store_views_prepend in Cnt; cbn [gp_store_views app] in Cnt.
  rewrite count_occ_app in Cnt; cbn [count_occ] in Cnt.
  destruct (Nat.eq_dec (ge_view e) (ge_view e)) as [_|N]; [|contradiction].
  split; intro In; apply (count_occ_In Nat.eq_dec) in In; clear - Cnt In; lia.
Qed.

Definition group_pipeline_checkb iw (Rm:Z) (padw:Z) (plan:group_pipeline_plan) : bool :=
  let F := gpp_F plan in let Dm := gpp_D plan in
  let factsX := affine_prefix_facts [(gkf_d F, affine_row_index)] (gkf_X F) in
  let factsP := affine_prefix_facts [] (gkf_prefix F) in
  let words := fold_right (fun e s => ge_sz e + s) 0 (gpp_entriesB plan) +
               (match gpp_entriesB plan with ez :: _ => if 0 <? padw then ge_sz ez / padw else 0 | [] => 0 end) in
  (0 <=? Rm) && (0 <? gpp_KA plan) && (0 <? gpp_KB plan) && (0 <? Dm) && (0 <=? padw) &&
  gf_affineb factsX (gkf_lo1 F) (gpp_KA plan) 0 0 && gf_affineb factsX (gkf_hi1 F) (gpp_KA plan) 0 (gpp_KA plan) &&
  literal_isb factsX (gkf_one1 F) 1 &&
  gf_affineb factsX (gkf_lo2 F) (gpp_KB plan) 0 0 && gf_affineb factsX (gkf_hi2 F) (gpp_KB plan) 0 (gpp_KB plan) &&
  literal_isb factsX (gkf_one2 F) 1 &&
  literal_isb factsP (gkf_dlower F) 0 && literal_isb factsP (gkf_dstep F) 1 &&
  literal_isb factsP (gkf_lower F) 0 && literal_isb factsP (gkf_step F) 1 &&
  sk_wfb iw Rm Dm {| sk_r := 0; sk_d := gpp_KA plan; sk_lo := 0; sk_hi := gpp_KA plan - 1 |} &&
  sk_wfb iw Rm Dm {| sk_r := 0; sk_d := gpp_KB plan; sk_lo := 0; sk_hi := gpp_KB plan - 1 |} &&
  (* the staged input is never stored; phase A loads no kept intermediate; phase B stores none *)
  negb (memb (gpp_z plan) (gpp_ts plan ++ gpp_outs plan)) &&
  forallb (fun t => negb (memb t (gp_load_views (gkf_body1 F)))) (gpp_ts plan) &&
  forallb (fun t => negb (memb t (gpp_outs plan))) (gpp_ts plan) &&
  forallb (gp_entry_rangeb iw Rm Dm) (gpp_entriesB plan) &&
  (words <=? gp_words_limit) &&
  gr_regionb iw (gpp_scope plan) (fun x => x) (gp_lvA plan) (gp_svA plan) (gpp_entriesA plan) (gpp_dupsA plan) Rm Dm
    (gpp_factsA plan) (gkf_body1 F) (gpp_bodyA plan) &&
  gr_regionb iw (gpp_scope plan) (fun x => x) (gp_lvB plan) (gp_svB plan) (gpp_entriesB plan) [] Rm Dm
    (gpp_factsB plan) (gkf_body2 F) (gpp_bodyB plan) &&
  forallb (gp_coverb plan) (gpp_dupsA plan).

Definition group_pipeline_check iw params body zpos Rm padw : option group_pipeline_plan :=
  match group_pipeline_extract iw params body zpos Rm with
  | Some plan => if group_pipeline_checkb iw Rm padw plan then Some plan else None
  | None => None end.

(** ** Soundness of the check: the decoded shape and both redirection relations. *)
Theorem group_pipeline_check_sound : forall iw params body zpos Rm padw plan,
  group_pipeline_check iw params body zpos Rm padw = Some plan ->
  let F := gpp_F plan in
  body = nest_region (gkf_prefix F) (gkf_lower F) (gkf_upper F) (gkf_step F) (gkf_row F) (gkf_setup F)
    (gkf_dlower F) (gkf_dupper F) (gkf_dstep F) (gkf_d F)
    (two_loop_region (gkf_X F) (gkf_lo1 F) (gkf_hi1 F) (gkf_one1 F) (gkf_i1 F) (gkf_body1 F)
       (gkf_lo2 F) (gkf_hi2 F) (gkf_one2 F) (gkf_i2 F) (gkf_body2 F)) /\
  gpp_entriesA plan = firstn 1 (gpp_entriesB plan) /\ gpp_dupsA plan = skipn 1 (gpp_entriesB plan) /\
  Forall (fun e => 0 <= ge_cr e /\ 0 <= ge_cd e /\ 0 < ge_sz e /\
                   ge_cr e * Rm + ge_cd e * gpp_D plan + ge_sz e <= scalar_half iw Index) (gpp_entriesB plan) /\
  0 <= Rm /\ 0 < gpp_D plan /\ 0 < gpp_KA plan /\ 0 < gpp_KB plan /\
  gr_regionb iw (gpp_scope plan) (fun x => x) (gp_lvA plan) (gp_svA plan) (gpp_entriesA plan) (gpp_dupsA plan) Rm
    (gpp_D plan) (gpp_factsA plan) (gkf_body1 F) (gpp_bodyA plan) = true /\
  gr_regionb iw (gpp_scope plan) (fun x => x) (gp_lvB plan) (gp_svB plan) (gpp_entriesB plan) [] Rm (gpp_D plan)
    (gpp_factsB plan) (gkf_body2 F) (gpp_bodyB plan) = true /\
  Forall (gp_covered plan) (gpp_dupsA plan).
Proof.
  intros iw params body zpos Rm padw plan Check; unfold group_pipeline_check in Check.
  destruct (group_pipeline_extract iw params body zpos Rm) as [p|] eqn:Ex; [|discriminate].
  destruct (group_pipeline_checkb iw Rm padw p) eqn:Cb; [|discriminate]; injection Check as <-.
  assert (Shape : describe_group_keep_fused body = Some (gpp_F p) /\ gpp_entriesA p = firstn 1 (gpp_entriesB p) /\
    gpp_dupsA p = skipn 1 (gpp_entriesB p)).
  { unfold group_pipeline_extract in Ex.
    destruct (describe_group_keep_fused body) as [F|]; [|discriminate].
    destruct (nth_error (map fst params) zpos) as [z|]; [|discriminate].
    destruct (literal_of _ (gkf_dupper F)) as [zD|]; [|discriminate].
    destruct (affine_lookup _ (gkf_lo1 F)) as [e1|]; [|discriminate].
    destruct (affine_lookup _ (gkf_lo2 F)) as [e2|]; [|discriminate].
    destruct (gr_infer _) as [zs|]; [|discriminate].
    destruct (gp_infer_all _ _ _ _ _ _) as [ts|]; [|discriminate].
    destruct (gr_redirect _ _ _ (gkf_body1 F)) as [bA n1].
    destruct (gr_redirect _ _ n1 (gkf_body2 F)) as [bB n2].
    injection Ex as <-; split; [reflexivity|split; reflexivity]. }
  destruct Shape as [Desc [EA ED]].
  unfold group_pipeline_checkb in Cb.
  apply andb_true_iff in Cb as [Cb Cov].
  assert (Cov' : Forall (gp_covered p) (gpp_dupsA p)).
  { apply Forall_forall; intros e In; rewrite forallb_forall in Cov; exact (gp_coverb_sound _ _ (Cov e In)). }
  apply andb_true_iff in Cb as [Cb RB]; apply andb_true_iff in Cb as [Cb RA].
  apply andb_true_iff in Cb as [Cb _]; apply andb_true_iff in Cb as [Cb Ranges].
  do 16 (apply andb_true_iff in Cb as [Cb _]).
  apply andb_true_iff in Cb as [Cb D0]; apply andb_true_iff in Cb as [Cb KB0]; apply andb_true_iff in Cb as [R0 KA0].
  apply Z.leb_le in R0; apply Z.ltb_lt in KA0, KB0, D0.
  split; [exact (describe_group_keep_fused_sound _ _ Desc)|].
  split; [exact EA|]; split; [exact ED|].
  split.
  { apply Forall_forall; intros e In; rewrite forallb_forall in Ranges; specialize (Ranges e In).
    unfold gp_entry_rangeb in Ranges; repeat rewrite andb_true_iff in Ranges.
    destruct Ranges as [[[A B] C] E]; apply Z.leb_le in A, B, E; apply Z.ltb_lt in C; lia. }
  repeat (split; [assumption|]); exact Cov'.
Qed.
