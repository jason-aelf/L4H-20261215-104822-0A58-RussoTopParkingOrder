# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    A closed formula for top-level parking in Russo’s extremal Heap construction

## Original statement

    Prove that the following direct formula gives the parked item in every round. Round zero represents the initial block. The ordered parking list consists of the subsequent terms.
    
    At size two use the following values.
    
    $$F_2(0)=2,\qquad F_2(1)=1.$$
    
    For sizes congruent to zero modulo four use the following formula. The two paired runs are empty at size four.
    
    $$
    \begin{gathered}
    n=4J+4,\quad J\in\mathbb N,\qquad F_n(0)=n,\\
    F_n(2j-1)=n-1-4j,\qquad F_n(2j)=4j+2 \quad (1\le j\le J),\\
    F_n(2J+2j+1)=n-3-4j,\qquad F_n(2J+2j+2)=4j+4 \quad (0\le j<J),\\
    (F_n(4J+1), F_n(4J+2), F_n(4J+3))=(1,n-1,2).
    \end{gathered}
    $$
    
    For sizes congruent to two modulo four and at least six use the following formula. All indices in the paired runs range over integers.
    
    $$
    \begin{gathered}
    n=4a+2,\quad a\in\mathbb N,\quad a\ge1,\qquad
    q_j=\begin{cases}
    n-1 & j=0,\\
    2j & 1\le j\le a,\\
    2(j-a)-1 & a+1\le j\le 2a+1,
    \end{cases}\\[3pt]
    R_0=n-1,\qquad R_{2a+1}=2,\\
    (R_{2t+1},R_{2t+2})=(q_{2t+3},\,n+1-q_{2t+3})\quad (0\le t<a),\\
    (R_{2a+2+2t},R_{2a+3+2t})=(q_{2t+2},\,n+1-q_{2t+2})\quad (0\le t<a),\\
    r=\begin{cases}
    a & a\equiv 0\pmod 2,\\
    3a+2 & a\equiv 1\pmod 2,
    \end{cases}
    \qquad F_n(i)=R_{(i+r)\bmod n}\quad (0\le i<n).
    \end{gathered}
    $$
    
    For every allowed size, prove the pointwise equality, the return to the initial label, and coverage of all items.
    
    $$
    F_n(i)=Z_n^i(n)\quad (0\le i<n),\qquad
    Z_n^n(n)=n,\qquad
    \{F_n(i)\mid 0\le i<n\}=[n].
    $$

## Source or original work

    Luís M. S. Russo, Heap-type permutation generation with a prescribed final arrangement, arXiv:2611.22780v1 (2026). §10, Limitations and open questions, item 2, first clause, p. 20.

## Definitions and assumptions

    Use the paper’s one-based labels for positions and initial items. A parked item stays at the top position throughout its recursive block. The initial block parks the top label itself.
    
    At sizes at least four, the levels below the penultimate level use the cyclic schedule. Corollary Eight and Theorem Eighteen, part b, give the net state of the actual penultimate call as below. A cycle sends each listed point to its successor and fixes unlisted points. Composition is from right to left. At size two use the swap shared by the cyclic and classic variants.
    
    $$
    \begin{gathered}
    n\in\mathbb N,\quad n\ge 2,\quad n\equiv 0\pmod 2,\quad [n]=\{1,\ldots,n\},\\
    A=(1\,2\,\cdots\,n-2),\qquad
    W=(n-1,E_n),\qquad U=A^{n-1}\circ W,\\
    E_n=
    \begin{cases}
    (1,\ldots,n-2) & n\equiv 0\pmod 4,\\
    (1,\ldots,m,2m,2m-1,\ldots,m+1),\quad m=(n-2)/2 & n\equiv 2\pmod 4,
    \end{cases}\\
    T_n(x)=
    \begin{cases}
    n-1 & n\equiv 0\pmod 4,\ x=1,\\
    n & n\equiv 0\pmod 4,\ x=2,\\
    n+1-x & \text{otherwise},
    \end{cases}
    \qquad
    Z_n=U^{-n}\circ T_n\ (n\ge4),\qquad Z_2=(1\,2).
    \end{gathered}
    $$
