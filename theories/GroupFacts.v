From Algebra Require Import GroupStructure.

Section GroupFacts.

  Context (grp : Group).

  Local Notation G := (carrier grp).
  Local Notation e := (identity grp).
  Local Notation i := (inverse grp).

  Local Infix "<+>" := (op grp)
  (at level 50, left associativity).

  Local Notation assoc := (group_assoc grp).
  Local Notation id_r := (group_id_r grp).
  Local Notation inv_r := (group_inv_r grp).

	(* See if this worked *)
	Lemma unique_id : forall a, a <+> a = a -> a = e.
	Proof.
		intros.
		assert (a <+> (i a) = a <+> (i a)).
		trivial.
		rewrite <- H in H0 at 1.
		rewrite assoc in H0.
		rewrite inv_r in H0.
		rewrite id_r in H0.
		exact H0.
	Qed.

End GroupFacts.
Check (unique_id integer_group).