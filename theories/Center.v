From Algebra Require Import GroupStructure GroupFacts Subgroup.

Section Center.

  Context (grp : Group).

  Local Notation G := (carrier grp).
  Local Notation e := (identity grp).
  Local Notation i := (inverse grp).

  Local Infix "<+>" := (op grp)
    (at level 50, left associativity).

  Local Notation assoc := (group_assoc grp).
  Local Notation id_r := (group_id_r grp).
  Local Notation id_l := (GroupFacts.id_l grp).
  Local Notation left_inv := (GroupFacts.left_inv grp).
  Local Notation cancel_r := (GroupFacts.cancel_r grp).
  Local Notation subgroup := (Subgroup.subgroup grp).
  
  Definition center (z : G) : Prop :=
  forall a : G, z <+> a = a <+> z.

	Lemma center_id : center e.
	Proof.
		unfold center.
		intros.
		rewrite id_l.
		rewrite id_r.
		reflexivity.
	Qed.

	Lemma center_closed :
		forall x y, center x -> center y -> center (x <+> y).
	Proof.
		unfold center.
		intros.
		rewrite <- !assoc.
		rewrite <- (H a).
		rewrite (assoc x a y).
		rewrite <- (H0 a).
		rewrite <- !assoc.
		reflexivity.
	Qed.

	Lemma center_inv :
		forall x, center x -> center (i x).
	Proof.
		unfold center.
		intros.
		apply (cancel_r (i x <+> a) (a <+> i x) x).
		rewrite (assoc a (i x) x).
		rewrite left_inv.
		rewrite (assoc (i x) a x).
		rewrite <- H.
		rewrite <- (assoc (i x) x a).
		rewrite left_inv.
		apply center_id. (* We know e \in Z(G) ==> ae=ea*)
	Qed.

	Lemma center_is_subgroup : subgroup center.
	Proof.
		unfold subgroup.
		split.
		(* id.*)
		exact center_id.
		split.
		(* closure under <+>.*)
		exact center_closed.
		(* closure under inv.*)
		exact center_inv.
	Qed.
End Center.