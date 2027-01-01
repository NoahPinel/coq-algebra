From Algebra Require Import GroupStructure GroupFacts Subgroup Power Cyclic.
Require Import ZArith.


Definition trivial_group : Group.
Proof.
  refine 
  {|
    carrier := unit;
    op := fun a b => tt;
    identity := tt;
    inverse := fun a => tt
  |}.
  
  intros.
  reflexivity.
  
  destruct a.
  reflexivity.
  
  intros.
  reflexivity.
Defined.

(* The additive group of integers. *)
Definition Z_add : Group.
Proof.
  refine 
  {|
    carrier := Z;
    op := Z.add;
    identity := 0%Z;
    inverse := Z.opp
  |}.

  intros.
  symmetry.
  apply Z.add_assoc.

  intros.
  apply Z.add_0_r.

  intros.
  apply Z.add_opp_diag_r.
Defined.

Definition Z2_add : Group.
Proof.
  refine 
  {|
    carrier := bool;
    op := xorb;
    identity := false;
    inverse := fun a => a
  |}.
  
  intros.
  destruct a, b, c;
  reflexivity.
  
  intros.
  destruct a.
  reflexivity.
  reflexivity.
  
  intros.
  destruct a.
  reflexivity.
  reflexivity.
Defined.

Lemma Z2_is_cyc :
	cyclic Z2_add (fun x : carrier Z2_add => True).
	Proof.
	unfold cyclic.
	split.
	
	unfold subgroup.
	split.
	exact I.
	
	split.
	intros.
	exact I.
	
	intros.
	exact H.
	
	exists true.
	intros.
	split.
	
	intros.
	unfold signed_power.
	destruct x.
	
	exists 1.
	left.
	reflexivity.
	
	exists 0.
	left.
	reflexivity.
	
	intros.
	exact I.
Qed.

Corollary Z2_is_abelian :
	abelian Z2_add (fun x : carrier Z2_add => True).
	Proof.
	apply cyclic_abelian.
	apply Z2_is_cyc.
Qed.




