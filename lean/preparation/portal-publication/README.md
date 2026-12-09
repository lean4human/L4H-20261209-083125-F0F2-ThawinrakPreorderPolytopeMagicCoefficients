# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Thawinrak Problem 6.4 on combinatorial interpretations of preorder polytope magic coefficients

## Original statement

    For an arbitrary preorder $\tau$ on $[n]$, write $\operatorname{Ehr}(Q_\tau,t)=\sum_{i=0}^n c_i t^i(1+t)^{n-i}$. Find a direct, natural combinatorial interpretation of the nonnegative integers $n!c_i$ for all $0\le i\le n$. For instance, find a natural statistic on a subset of the $\tau$-parking words $W_\tau$ whose value-$i$ fibre has size $n!c_i$. This is the first request in Problem 6.4.

## Source or original work

    Warut Thawinrak. Preorder-Filter Polytopes: Lattice-Point Enumeration, Magic Positivity, and Beyond. arXiv:2612.13314v1 (8 December 2026). DOI 10.48550/arXiv.2612.13314. §6, Problem 6.4, first request for the preorder polytope Qτ, printed and PDF p. 25. Equation (2) defines the preorder polytope on p. 2. The paragraph preceding Theorem 2 defines the parking words on p. 3.

## Definitions and assumptions

    Write $U(x)=\{y:x\preceq_\tau y\}$, $\Delta^0_I=\operatorname{conv}(\{0\}\cup\{e_j:j\in I\})$ and $Q_\tau=\sum_{x\in[n]}\Delta^0_{U(x)}$. A word $\sigma\in[n]^n$ lies in $W_\tau$ when $\#\{r:\sigma_r\in I\}\ge |I|$ for every order ideal $I$ of $\tau$.
    
    The Lean target states the counting identity for the following labelled-block interpretation. Choose block names $H\subseteq[n]$ and positive integers $k_x$ for $x\in H$. For every $A\subseteq H$ require $\sum_{x\in A}k_x\le |\{y\notin H:\exists x\in A,\ x\preceq_\tau y\}|$. Partition the $n$ labels into named blocks of sizes $k_x+1$ and an ordered list of the remaining labels. In each block set aside the smallest label, distinguish one of the other labels, and permute those still left in the block. Give each cycle $C$ a mark in $\{0,\ldots,|C|\}$. The statistic is $|H|$ plus the sum of the marks. The target asserts that the number with statistic $i$ is $n!c_i$, expressed as a magic-basis identity at every integral dilation.
