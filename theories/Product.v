From Algebra Require Import GroupStructure.

Definition direct_product (G H : Group) : Group.
Proof.
  refine 
  {|
    carrier := (carrier G * carrier H)%type;

    op := fun a b =>
      (op G (fst a) (fst b),
       op H (snd a) (snd b));

    identity := (identity G, identity H);

    inverse := fun a =>
      (inverse G (fst a), inverse H (snd a))
  |}.
  
  simpl.
  intros.
  rewrite group_assoc.
  rewrite group_assoc.
  reflexivity.
  
  intros.
  simpl.
  rewrite group_id_r.
  rewrite group_id_r.
  destruct a as [a1 a2].
  simpl.
  reflexivity.
  
  intros.
  simpl.
  rewrite group_inv_r.
  rewrite group_inv_r.
  reflexivity.
Defined.