From Algebra Require Import Group Subgroup Power.

Definition signed_power (a x : G) : Prop :=
  exists n : nat, x = power a n \/ x = i (power a n).

Lemma signed_power_comm : 
  forall a x y,
  signed_power a x ->
  signed_power a y ->
  x <+> y = y <+> x.
Proof.
  (* TODO *)
Admitted.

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
  (* TODO *)
Admitted.
