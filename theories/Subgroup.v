From Algebra Require Import GroupStructure GroupFacts.
Section Subgroups.

  Context (grp : Group).

  Local Notation G := (carrier grp).
  Local Notation e := (identity grp).
  Local Notation i := (inverse grp).

  Local Infix "<+>" := (op grp)
    (at level 50, left associativity).

  (* Group axiom rw since i need to pass term type *)
  Local Notation assoc := (group_assoc grp).
  Local Notation id_r := (group_id_r grp).
  Local Notation inv_r := (group_inv_r grp).

  (* Derived group properties *)
  Local Notation id_l := (GroupFacts.id_l grp).
  Local Notation double_inv := (GroupFacts.double_inv grp).
  Local Notation cancel_r := (GroupFacts.cancel_r grp).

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

  Definition intersection (H K : G -> Prop) : G -> Prop :=
    fun x => H x /\ K x.

  (* H,K \leq G\implies H\cap K\leq G *)
  Lemma subgroup_intersection : 
  forall H K : G -> Prop,
    subgroup H ->
    subgroup K ->
    subgroup (intersection H K).
  Proof.
    intros.
    unfold subgroup in *.
    destruct H0 as [He [Hclosed Hinv]].
    destruct H1 as [Ke [Kclosed Kinv]].
    
    unfold intersection.
    split.
    split.
    exact He.
    exact Ke.
    
    split.
    intros.
    destruct H0 as [Hx Kx].
    destruct H1 as [Hy Ky].
    split.
    exact (Hclosed x y Hx Hy).
    exact (Kclosed x y Kx Ky).
    
    intros.  
    destruct H0 as [Hx Kx].
    split.
    exact (Hinv x Hx).
    exact (Kinv x Kx).
  Qed.
    
  Definition centralizer (a : G) : G -> Prop :=
    fun x => x <+> a = a <+> x.

  Lemma centralizer_subgroup : forall a : G,
    subgroup (centralizer a).
  Proof.
    intros.
    apply (subgroup_test (centralizer a)).
    
    exists e.
    unfold centralizer.
    rewrite id_l.
    rewrite id_r.
    reflexivity.
    
    intros.
    unfold centralizer in *.
    rewrite <- (assoc a x (i y)).
    rewrite <- H.
    
    assert (Hy_inv : i y <+> a = a <+> i y).
    {
      apply (cancel_r (i y <+> a) (a <+> i y) y).
      rewrite (assoc (i y) a y). 
      rewrite <- H0.
      rewrite <- assoc.
      rewrite left_inv.
      rewrite assoc.
      rewrite left_inv.
      rewrite id_comm.
      reflexivity.
    }
    
    rewrite (assoc x (i y) a).
    rewrite Hy_inv.
    rewrite <- assoc.
    reflexivity.
  Qed.
    
End Subgroups.

(* Subgroup: \Prod_{g:Group} (carrier(g) --> Prop) --> Prop. *)
Check subgroup.