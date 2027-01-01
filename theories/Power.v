From Algebra Require Import GroupStructure GroupFacts.
Require Import ZArith.

Lemma nat_add_zero_r :
forall m : nat,
m + 0 = m.
Proof.
  intros m.
  induction m as [| m IH].
  simpl.
  reflexivity.
  simpl.
  rewrite IH.
  reflexivity.
Qed.

Lemma nat_add_succ_r :
forall m n : nat,
m + S n = S (m + n).
Proof.
  intros m n.
  induction m as [| m IH].
  simpl.
  reflexivity.
  simpl.
  rewrite IH.
  reflexivity.
Qed.

Lemma nat_add_comm :
forall m n : nat,
m + n = n + m.
Proof.
  intros.
  induction n as [| n IH].
  rewrite nat_add_zero_r.
  simpl.
  reflexivity.
  rewrite nat_add_succ_r.
  simpl.
  rewrite IH.
  reflexivity.
Qed.

Lemma nat_mul_zero_r :
forall m : nat,
m * 0 = 0.
Proof.
  intros.
  induction m as [| n IH].
  simpl.
  reflexivity.

  simpl.
  rewrite IH.
  reflexivity.
Qed.

Lemma nat_add_assoc :
forall a b c : nat,
(a + b) + c = a + (b + c).
Proof.
  intros.
  induction a as [| a IH].
  simpl.
  reflexivity.

  simpl.
  rewrite IH.
  reflexivity.
Qed.

Lemma nat_mul_succ_r :
forall m n : nat,
m * S n = m * n + m.
Proof.
  intros.
  induction m as [| m IH].
  simpl.
  reflexivity.

  simpl.
  rewrite IH.
  rewrite nat_add_succ_r.
  rewrite nat_add_assoc.
  reflexivity.
Qed.

(* Now need a section for my power stuff *)
Section Powers.

  Context (grp : Group).

  Local Notation G := (carrier grp).
  Local Notation e := (identity grp).
  Local Notation i := (inverse grp).

  Local Infix "<+>" := (op grp)
    (at level 50, left associativity).

  Local Notation assoc := (group_assoc grp).
  Local Notation id_r := (group_id_r grp).
  Local Notation id_l := (GroupFacts.id_l grp).
  Local Notation id_comm := (GroupFacts.id_comm grp).
  Local Notation id_inv := (GroupFacts.id_inv grp).
  Local Notation inv_distr := (GroupFacts.inv_distr grp).

  (*
    Group exponentiation over the natural numbers.
    a^0     = e
    a^(n+1) = a^n <+> a
  *)

  Fixpoint power (a : G) (n : nat) : G :=
    match n with
    | O => e
    | S k => power a k <+> a
    end.

  Lemma power_add :
  forall a m n,
  power a m <+> power a n = power a (m + n).
  Proof.
    intros.
    induction n as [| n IH].
    simpl.
    rewrite id_r.
    rewrite nat_add_zero_r.
    reflexivity.

    simpl.
    rewrite <- assoc.
    rewrite IH.
    rewrite nat_add_succ_r.
    simpl.
    reflexivity.
  Qed.

  Lemma power_comm :
  forall a m n,
  power a m <+> power a n =
  power a n <+> power a m.
  Proof.
    intros.
    rewrite !power_add.
    rewrite (nat_add_comm m n).
    reflexivity.
  Qed.

  Lemma power_base_comm :
  forall a n,
  a <+> power a n = power a n <+> a.
	Proof.
    intros.
    generalize (power_comm a 1 n).
    simpl.
    rewrite !id_l.
    intros H.
    exact H.
  Qed.

  Lemma power_inv :
  forall a n,
  i (power a n) = power (i a) n.
  Proof.
    intros.
    induction n as [| n IH].
    simpl.
    rewrite id_inv.
    reflexivity.

    simpl.
    rewrite inv_distr.
    rewrite IH.
    apply power_base_comm.
  Qed.

  Lemma power_mul :
  forall a m n,
  power (power a m) n = power a (m * n).
  Proof.
    intros.
    induction n as [| n IH].
    simpl.
    rewrite nat_mul_zero_r.
    simpl.
    reflexivity.

    simpl.
    rewrite IH.
    rewrite power_add.
    rewrite nat_mul_succ_r.
    reflexivity.
  Qed.
End Powers.
Check power.
(*

Compute (power integer_group 3%Z 4).
Compute (power integer_group 5%Z 0).
Compute (power integer_group 5%Z 3).
Compute (power integer_group (-2)%Z 4).

Cool now I can work with arb grps : Group !.
Check (power_add integer_group 3%Z 2 4).

*)