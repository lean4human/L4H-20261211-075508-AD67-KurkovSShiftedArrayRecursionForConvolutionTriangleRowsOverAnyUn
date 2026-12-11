# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Kurkov's shifted-array recursion for convolution-triangle rows over any unital semiring

## Original statement

    Let $K$ be a unital semiring (multiplication possibly noncommutative), $x,z$ central indeterminates, and $a_1,a_2,\ldots\in K$. Put $A(z)=\sum_{j\ge1}a_jz^j$, $T(n,r)=[z^n]A(z)^r$ (with $A^0=1$), $P_n(x)=\sum_{r=0}^nT(n,r)x^r$, and $B_k(z)=\sum_{j\ge0}a_{k+j}z^j$. Define $R(n,k)\in K[x]$ for $n,k\ge1$ by $R(1,k)=a_k$ and $R(n,k)=R(n-1,k+1)+xR(n-1,1)a_k$ for $n>1$ (the factor $a_k$ on the right). Then for all $n,k\ge1$: (i) $R(n,k)=\sum_{r=0}^{n-1}x^r[z^{n-1}]A(z)^rB_k(z)$; (ii) $P_n(x)=xR(n,1)$.

## Source or original work

    The cited manuscript, version 2.

## Definitions and assumptions

    None beyond $K$ being a unital semiring and $n,k\ge1$.
