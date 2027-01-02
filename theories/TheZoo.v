(*
	My goal with this is to just play around with actual concrete groups, and see what i can remember from
	my alg courses, not really any structure too it !
*)

From Algebra Require Import GroupStructure GroupFacts Subgroup Power Cyclic Product Morphisms.
Require Import ZArith.
Require Import Bool.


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

Definition Klein_4 : Group.
Proof.
	refine
	{|
		carrier := (bool * bool)%type; (* ig i could use int a dep type, idk, Z2 \iso Bool, xor is z... *)
		op := fun a b => (xorb (fst a) (fst b),
											xorb (snd a) (snd b));
		identity := (false, false);
		inverse := fun a => a
	|}.
	intros.
	simpl.
	rewrite !xorb_assoc.
	reflexivity.
	
	intros.
	rewrite xorb_false_r.
	simpl.
	rewrite xorb_false_r.
	destruct a as [a1 a2].
	reflexivity.
	
	intros.
	rewrite xorb_nilpotent.
	rewrite xorb_nilpotent.
	reflexivity.
Defined.

(* V_4 \iso Z_2 x Z_2 *)
Lemma Klein_4_iso_Z2_Z2 :
  isomorphic Klein_4 (direct_product Z2_add Z2_add).
Proof.
  unfold isomorphic.
  exists (fun x => x).
  exists (fun y => y).
  split.
  intros. (* not needed below, but makes it way more clear...*)
  destruct x as [x1 x2].
  destruct y as [y1 y2].
  change ( (xorb x1 y1, xorb x2 y2) = (op Z2_add x1 y1, op Z2_add x2 y2)).
  simpl.
  reflexivity.
  
  split.
  intros.
  reflexivity.
  reflexivity.
Qed.

Lemma Klein_4_is_abelian :
	abelian Klein_4 (fun x : carrier Klein_4 => True).
Proof.
	unfold abelian.
	split.
	unfold subgroup.
	split.
	exact I.
	
	split.
	intros.
	exact H.
	
	split.
	intros.
	
	simpl.
	rewrite xorb_comm.
	rewrite (xorb_comm (snd y) (snd x)).
	reflexivity.
Qed.

Lemma Klein_4_pow_two :
	forall g : carrier Klein_4,
	power Klein_4 g 2 = identity Klein_4.
Proof.
	intros.
	simpl.
	rewrite xorb_nilpotent.
	rewrite xorb_nilpotent.
	reflexivity.
Qed.
	
Lemma Klein_4_power_cases :
  forall (a : carrier Klein_4) (n : nat),
  power Klein_4 a n = identity Klein_4 \/
	power Klein_4 a n = a.
Proof.
  intros a n.
  induction n as [| n IH].
  left.
  simpl.
  reflexivity.
  
  destruct IH as [He | Ha].
  right.
  simpl.
	rewrite He.
	change (op Klein_4 (identity Klein_4) a = a).
	apply (id_l Klein_4 a).
	
	left.
	simpl power.
	rewrite Ha.
	change (op Klein_4 a (inverse Klein_4 a) = identity Klein_4).
	apply group_inv_r.
Qed.

Lemma Klein_4_signed_power_cases :
  forall a x : carrier Klein_4,
  signed_power Klein_4 a x ->
  x = identity Klein_4 \/ x = a.
Proof.
  intros a x H.
  unfold signed_power in H.
  destruct H as [n Hn].
  destruct Hn as [Hpos | Hneg].
  
  rewrite Hpos.
  apply Klein_4_power_cases.
  
  change (x = power Klein_4 a n) in Hneg.
  rewrite Hneg.
  apply Klein_4_power_cases.
Qed.

Lemma Klein_4_not_cyclic :
  ~ cyclic Klein_4 (fun x : carrier Klein_4 => True).
Proof.
  intros Hcyc.
  unfold cyclic in Hcyc.
  destruct Hcyc as [Hsub Hgen].
  destruct Hgen as [a Ha].
  
  assert (Hb : signed_power Klein_4 a (true, false)).
	{
		destruct (Ha (true, false)) as [Hfor Hback].
		apply Hfor.
		exact I.
	}
	
	assert (Hc : signed_power Klein_4 a (false, true)).
	{
		destruct (Ha (false, true)) as [Hfor Hback].
		apply Hfor.
		exact I.
	}
	apply Klein_4_signed_power_cases in Hb.
	destruct Hb as [Hbe | Hba].
	discriminate Hbe.
	
	apply Klein_4_signed_power_cases in Hc.
	destruct Hc as [Hce | Hca].
	discriminate Hce.
	rewrite <- Hba in Hca. (* contradition...*)
	discriminate Hca.
Qed.

(*
	Klein_4 is abelian, since we built an iso. between it and Z_2 x Z_2
	mais,
	Klein_4 is not cyclic, see above.
	
	This shows thatt the converse of cyc ==> abelian is false !.
	
	We can use this as a directt counter example if we want.
*)

Theorem abelian_not_implies_cyclic :
  ~ (forall (grp : Group) (H : carrier grp -> Prop),
  abelian grp H -> cyclic grp H).
Proof.
  intros Hconverse.
  assert (Hcyc : cyclic Klein_4
  			 (fun x : carrier Klein_4 => True)).
  {
  	apply Hconverse.
  	exact Klein_4_is_abelian.
  }
  
  exact (Klein_4_not_cyclic Hcyc).
Qed.