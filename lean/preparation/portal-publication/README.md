# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Gupta’s Miura-ori Residual Degree Bound (Conjecture 8.3)

## Original statement

    For integers $d,a,b$ with $d\ge 5$, $1\le a\le b$, and $a+b=d$, let $R_{a,b}(m,n)$ count the normalized integer height functions on the $m\times n$ grid with exactly $a$ strict local minima and $b$ strict local maxima for which no one boundary side contains all the minima.
    
    Show that for every such split there is a single polynomial $P_{a,b}(X,Y)\in\mathbb{Q}[X,Y]$ of total degree at most $d-3$ such that
    $$
    P_{a,b}(m,n)=R_{a,b}(m,n)\qquad\text{for all integers }m,n\ge 2d-1.
    $$

## Source or original work

    Chakshu Gupta, One construction for the Miura-ori flip-graph degree sequence, arXiv:2607.05567v3, 26 August 2026. DOI 10.48550/arXiv.2607.05567. §8, Conjecture 8.3 (Degree bound), p. 14. The evaluation region is given by Lemma 8.2, pp. 13–14. See §3, p. 3, for height functions, Theorem 4.6, p. 7, for their bijection with configurations, and Lemma 7.3, pp. 12–13, for the remainder.

## Definitions and assumptions

    The grid has cells $(i,j)$ with $1\le i\le m$ and $1\le j\le n$. Two cells are adjacent when they differ by one in a single coordinate and agree in the other. A normalized integer height function $h$ satisfies $h(1,1)=0$ and $|h(u)-h(v)|=1$ on every edge. At a strict local minimum $v$ every existing neighbor has height $h(v)+1$. At a strict local maximum $v$ every existing neighbor has height $h(v)-1$.
    
    The four sides are the rows $i=1$, $i=m$ and the columns $j=1$, $j=n$. A corner belongs to both incident sides. Count each distinct normalized function once.
