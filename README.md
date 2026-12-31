Formalizing some simple algebra stuff !

Where it sits now:

Proved up to cyc implies abelian ! But I realized if I want to formalize further I will run into some problems, for example, defining a morphism would be a pain with how I have this set up currently...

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
