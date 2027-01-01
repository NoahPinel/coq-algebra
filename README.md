Formalizing some simple algebra stuff !

Log:

2)

Groups are now encoded as dependent records, allowing us to reason over arbitrary inhabitants of the `Group` type.

```math
g : \mathsf{Group},
\qquad
\mathsf{carrier}(g) : \mathsf{Set},
\qquad
\mathsf{op}_g :
\mathsf{carrier}(g) \to \mathsf{carrier}(g) \to \mathsf{carrier}(g)
```

All my existing theorems I wrote are now generalized over this type through dependent products, allowing specialization via dependent function application.

```math
t : \prod_{g:\mathsf{Group}}P(g),
\qquad
g_0 : \mathsf{Group}
\quad\Longrightarrow\quad
t(g_0) : P(g_0)
```

For example, our theorem that every cyclic group is abelian now has the following type.

```math
\mathsf{cyclic\_abelian} :
\prod_{g:\mathsf{Group}}
\prod_{H:\mathsf{carrier}(g)\to\mathsf{Prop}}
\mathsf{Cyclic}(g,H)\to\mathsf{Abelian}(g,H)
```

We can construct a concrete inhabitant of `Group`, such as the additive group of integers.

```math
g_{\mathbb{Z}} :=
(\mathbb{Z},+,0,-,p_{\mathrm{assoc}},p_{\mathrm{id}},p_{\mathrm{inv}})
:\mathsf{Group}
```

The general theorem can then be specialized to this concrete group without reconstructing its proof.

```math
\mathsf{cyclic\_abelian}(g_{\mathbb{Z}}) :
\prod_{H:\mathbb{Z}\to\mathsf{Prop}}
\mathsf{Cyclic}(g_{\mathbb{Z}},H)
\to
\mathsf{Abelian}(g_{\mathbb{Z}},H)
```

So, this is cool b/c the code now sits in a really nice spot to allow me to build towards some more interesting results ! 

The structure of this code I hhad before was so shitty that it did not allow for this, but now were good !

1)

Proved up to cyc implies abelian !

However, I realized that if I want to formalize more substantial results, I'll run into some limitations with my current implementation. Defining a group homomorphism, for example, would be a pain in the ass when working with globally declared group parameters and axioms.

So, I need to refactor. I'm going to parameterize my existing group theory over a dependent record, allowing the same theorems to be instantiated for arbitrary groups.

**TL;DR:**

```math
\mathsf{Group} :=
\sum_{G:\mathsf{Set}}
\sum_{f:G\to G\to G}
\sum_{e:G}
\sum_{i:G\to G}
\mathsf{GroupLaws}(G,f,e,i)
```

Here, `GroupLaws` encodes associativity, right identity, and right inverse. All subsequent group properties are derived from these three axioms.



0) Finished the last few proofs I left hanging from a few years ago, all in Group.v now
