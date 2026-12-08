# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Egge’s Conjecture 10.17, equation (41), on Fibonacci counts of Fishburn permutations avoiding 321, 1423 and 3124

## Original statement

    A permutation $\pi=\pi_1\cdots\pi_n$ of $\{1,\ldots,n\}$ is Fishburn if there are no indices $1\le i<i+1<j\le n$ satisfying $\pi_i=\pi_j+1<\pi_{i+1}$. It avoids a classical pattern if no subsequence has the same length and relative order as that pattern. Write $F_n(321,1423,3124)$ for the set of length-$n$ Fishburn permutations avoiding all three patterns.
    
    Define the Fibonacci numbers by $F_0=F_1=1$ and $F_m=F_{m-1}+F_{m-2}$ for $m\ge 2$. Egge conjectured that for every integer $n\ge 4$,
    
    $$
    \lvert F_n(321,1423,3124)\rvert=F_n+2.
    $$

## Source or original work

    Eric S. Egge. Pattern-Avoiding Fishburn Permutations and Ascent Sequences. arXiv:2208.01484v1 (2022). DOI 10.48550/arXiv.2208.01484. §10, Conjecture 10.17, equation (41), p. 39. §1, pp. 1 and 3, defines Fishburn permutations and classical pattern avoidance. §1, p. 4, gives the Fibonacci indexing.

## Definitions and assumptions

    The length $n$ is a natural number with $n\ge 4$. The permutation uses every integer in $\{1,\ldots,n\}$ exactly once. The Fishburn condition and avoidance of the classical patterns $321$, $1423$ and $3124$ are all required. The Fibonacci indexing starts with $F_0=F_1=1$.
