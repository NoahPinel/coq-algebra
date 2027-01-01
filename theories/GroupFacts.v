From Algebra Require Import GroupStructure.
Require Import Setoid.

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


  (* The identity [e] is unique. *)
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

  (*
     intros a.
     rewrite <- (inv_r a) at 1.
     Gives us i a <+> a = a <+> i a
   *)

  (* [i a] is the left-inverse of [a]. *)
  Lemma left_inv :
    forall a, i a <+> a = e.
  Proof.
    intros a.
    apply unique_id.
    rewrite <- assoc.
    rewrite (assoc (i a) a (i a)).
    rewrite inv_r.
    rewrite id_r.
    reflexivity.
  Qed.

  Lemma id_l :
    forall a, e <+> a = a.
  Proof.
    intros a.
    rewrite <- (inv_r a).
    rewrite assoc.
    rewrite left_inv.
    rewrite id_r.
    reflexivity.
  Qed.

  Lemma cancel_r :
    forall a b x, a <+> x = b <+> x -> a = b.
  Proof.
    intros a b x H.
    apply (f_equal (fun y => y <+> i x)) in H.
    rewrite assoc in H.
    rewrite inv_r in H.
    rewrite id_r in H.
    rewrite assoc in H.
    rewrite inv_r in H.
    rewrite id_r in H.
    exact H.
  Qed.

  Lemma cancel_l :
    forall a b x, x <+> a = x <+> b -> a = b.
  Proof.
    intros.
    apply (f_equal (fun y => i x <+> y)) in H.
    rewrite <- !assoc in H.
    rewrite left_inv in H.
    rewrite id_l in H.
    rewrite id_l in H.
    exact H.
  Qed.

  Lemma e_uniq_l :
    forall a p, p <+> a = a -> p = e.
  Proof.
    intros.
    apply (f_equal (fun y => y <+> i a)) in H.
    rewrite inv_r in H.
    rewrite assoc in H.
    rewrite inv_r in H.
    rewrite id_r in H.
    exact H.
  Qed.

  Lemma inv_uniq_l :
    forall a b, a <+> b = e -> a = i b.
  Proof.
    intros.
    apply (cancel_r a (i b) b).
    rewrite left_inv.
    exact H.
  Qed.

  Lemma e_uniq_r :
    forall a p, a <+> p = a -> p = e.
  Proof.
    intros.
    apply (cancel_l p e a).
    rewrite id_r.
    exact H.
  Qed.

  Lemma inv_uniq_r :
    forall a b, a <+> b = e -> b = i a.
  Proof.
    intros.
    apply (cancel_l b (i a) a).
    rewrite inv_r.
    exact H.
  Qed.

  Lemma inv_distr :
    forall a b, i (a <+> b) = i b <+> i a.
  Proof.
    intros.
    symmetry.
    apply (inv_uniq_l (i b <+> i a) (a <+> b)).
    rewrite <- assoc.
    rewrite (assoc (i b) (i a) a).
    rewrite left_inv.
    rewrite id_r.
    rewrite left_inv.
    reflexivity.
  Qed.

  Lemma double_inv :
    forall a, i (i a) = a.
  Proof.
    intros.
    symmetry.
    apply (inv_uniq_l a (i a)).
    apply inv_r.
  Qed.

  Lemma id_inv : i e = e.
  Proof.
    intros.
    symmetry.
    apply (inv_uniq_r e e).
    apply id_l.
  Qed.

  Lemma id_comm :
    forall a : G, a <+> e = e <+> a.
  Proof.
    intros.
    rewrite id_r.
    rewrite id_l.
    reflexivity.
  Qed.

  Lemma comm_inv_r : 
    forall a b,
    a <+> b = b <+> a ->
    a <+> i b = i b <+> a.
  Proof.
    intros.
    apply (cancel_r (a <+> i b) (i b <+> a) b).
    rewrite assoc.
    rewrite left_inv.
    rewrite assoc.
    rewrite H.
    rewrite <- assoc.
    rewrite left_inv.
    rewrite id_comm.
    reflexivity.
  Qed.

  Lemma comm_inv_l : 
    forall a b,
    a <+> b = b <+> a ->
    i a <+> b = b <+> i a.
  Proof.
    intros.
    symmetry.
    apply comm_inv_r.
    symmetry.
    exact H.
  Qed.
End GroupFacts.