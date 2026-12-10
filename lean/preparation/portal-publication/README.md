# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Mathar’s third-order recurrence conjecture for OEIS A394578

## Original statement

    For each integer $n\ge 0$, let $p_n\in\mathbb{Q}[x]$ be the unique polynomial of degree at most $n$ with $p_n(1)=0$ and $p_n(k)=1$ for every integer $k$ with $2\le k\le n+1$. Define
    $$
    a(n)=\frac{4^n}{2}\,p_n\!\left(n+\frac12\right).
    $$
    Prove that for every integer $n\ge 3$,
    $$
    n\,a(n) + 2(-2n+1)\,a(n-1) + 16(-n+3)\,a(n-2) + 32(2n-7)\,a(n-3) = 0.
    $$

## Source or original work

    The On-Line Encyclopedia of Integer Sequences, entry A394578, revision 36. R. J. Mathar proposed the recurrence in the second comment on June 30, 2026. The entry credits Clark Kimberling for the sequence on June 20, 2026.

## Definitions and assumptions

    The sequence is indexed from zero. The source leaves the starting index implicit. Three is the first index at which all four terms of the displayed recurrence are defined.
