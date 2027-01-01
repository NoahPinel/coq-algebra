(* 
  It will be nice to be able to actually work with concrete groups,
  so its time to port over all my stuff from the og setup...
*)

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
