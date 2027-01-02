From Algebra Require Import GroupStructure.

Definition isomorphic (G H : Group) : Prop :=
  exists (phi : carrier G -> carrier H)
         (psi : carrier H -> carrier G),
  (forall x y, phi (op G x y) = op H (phi x) (phi y)) /\
  (forall x, psi (phi x) = x) /\
  (forall y, phi (psi y) = y).