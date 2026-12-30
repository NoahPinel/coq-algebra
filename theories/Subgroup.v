From Algebra Require Import Group.

Definition subgroup (H : G -> Prop) :
  Prop := (* H a subset of G *)
  H e /\ (* H needs to contain the id. *)
  (forall x y, H x -> H y -> H (x <+> y)) /\ (* H needs to be closed under <+> *)
  (forall x, H x -> H (i x)). (* H needs to be closed under inv. *)

Lemma subgroup_test :
  forall H : G -> Prop,
  (exists x : G, H x) ->
  (forall x y, H x -> H y -> H (x <+> i y)) ->
  subgroup H.
Proof.
  intros.
  unfold subgroup.
  assert (He : H e).
  {
    destruct H0 as [x h1].
    rewrite <- (inv_r x).
    exact (H1 x x h1 h1).
  }

  assert (Hinv : forall x : G, H x -> H (i x)).
  {
    intros.
    rewrite <- (id_l (i x)).
    exact (H1 e x He H2).
  }

  split.
  exact He.
  split.
  intros.
  rewrite <- (double_inv y).
  exact (H1 x (i y) H2 (Hinv y H3)).
  exact Hinv.
Qed.
