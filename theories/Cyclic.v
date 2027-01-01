From Algebra Require Import GroupStructure GroupFacts Subgroup Power.

Section CyclicGroups.

  Context (grp : Group).

  Local Notation G := (carrier grp).
  Local Notation i := (inverse grp).

  Local Infix "<+>" := (op grp)
    (at level 50, left associativity).

  Local Notation subgroup := (Subgroup.subgroup grp).
  Local Notation power := (Power.power grp).
  Local Notation power_comm := (Power.power_comm grp).
  Local Notation comm_inv_r := (GroupFacts.comm_inv_r grp).
  Local Notation comm_inv_l := (GroupFacts.comm_inv_l grp).

  Definition signed_power (a x : G) : Prop :=
    exists n : nat, x = power a n \/ x = i (power a n).

  (*

    \forall a\in G,
    \forall m,n\in\mathbb Z,

    a^m a^n = a^n a^m.

    With this we can get that every cyclic is abelian !
  *)

  Lemma signed_power_comm :
    forall a x y,
    signed_power a x ->
    signed_power a y ->
    x <+> y = y <+> x.
  Proof.
    intros.
    unfold signed_power in H, H0.
    destruct H as [m Hm].
    destruct H0 as [n Hn].
    destruct Hm as [Hpos | Hneg].
    destruct Hn as [Hypos | Hyneg].
    rewrite Hpos.
    rewrite Hypos.
    exact (power_comm a m n).

    rewrite Hpos.
    rewrite Hyneg.
    apply comm_inv_r.
    apply power_comm.

    destruct Hn as [Hypos | Hyneg].
    rewrite Hneg.
    rewrite Hypos.
    apply comm_inv_l.
    apply power_comm.

    rewrite Hneg.
    rewrite Hyneg.
    apply comm_inv_l.
    apply comm_inv_r.
    apply power_comm.
  Qed.

  Definition cyclic (H : G -> Prop) : Prop :=
    subgroup H /\
    (exists a : G,
    forall x : G, H x <-> signed_power a x).

  Definition abelian (H : G -> Prop) : Prop :=
    subgroup H /\
    (forall x y : G,
    H x -> H y -> x <+> y = y <+> x).

  Theorem cyclic_abelian :
    forall H : G -> Prop,
    cyclic H -> abelian H.
  Proof.
    intros.
    unfold cyclic in H0.
    unfold abelian.

    destruct H0 as [Hsub Hgen].
    destruct Hgen as [a Ha].
    split.
    exact Hsub.

    intros.
    apply (signed_power_comm a x y).
    (* exact (proj1 (Ha x) H0). cleaner but i want to understand coq *)
    destruct (Ha x) as [Hfor Hback].
    apply Hfor.
    exact H0.

    destruct (Ha y) as [Hfor Hback].
    apply Hfor.
    exact H1.
  Qed.

End CyclicGroups.

Check cyclic_abelian.
Print Assumptions cyclic_abelian.
Check (cyclic_abelian integer_group).