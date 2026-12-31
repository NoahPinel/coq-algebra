(* 
It will be nice to be able to actually work with concrete groups,
so its time to port over all my stuff from the og setup...
*)
Require Import ZArith.

Record Group : Type := 
{
	carrier : Set;

  op : carrier -> carrier -> carrier;
  identity : carrier;
  inverse : carrier -> carrier;

  group_assoc : 
  forall a b c,
  op (op a b) c = op a (op b c);

  group_id_r :
  forall a,
	op a identity = a;

  group_inv_r : 
  forall a,
  op a (inverse a) = identity
}.

(* Zmodn : Group *)
Definition integer_group : Group.
Proof.
	refine {|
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

Compute (identity integer_group).
Compute (op integer_group 2%Z 73%Z).
Compute (inverse integer_group 3%Z).