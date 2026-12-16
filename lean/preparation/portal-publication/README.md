# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Erdős–Lovász Tihany conjecture

## Original statement

    Is it always possible to partition the vertex set of $G$ into $S \subseteq V(G)$ and its complement $V(G)\setminus S$ so that the following inequalities hold for the induced subgraphs?
    
    $$\chi(G[S]) \ge a,\qquad \chi(G[V(G)\setminus S]) \ge b$$

## Source or original work

    László Lovász proposed the conjecture. Paul Erdős reported it in “Problems,” Theory of Graphs, Proceedings of the Tihany Colloquium (1968), printed page 361, Problem 2.

## Definitions and assumptions

    Let $G$ be a finite simple graph of chromatic number $\chi(G)=k$. Assume that $G$ contains no complete subgraph $K_k$ on $k$ vertices. Let $a$ and $b$ be arbitrary positive integers with $a>1$, $b>1$, and $a+b=k+1$.

## Source attribution

Authors: László Lovász

Location: Theory of Graphs, Proceedings of the Tihany Colloquium (1968), printed p. 361, Problem 2, the paragraph beginning “Lovász in trying to prove this made the following conjecture.”

László Lovász proposed the general conjecture and Paul Erdős reported it in print. The standard name is the Erdős–Lovász Tihany conjecture. Brown and Jung obtained the case with both requested bounds equal to three. Balogh, Kostochka, Prince, and Stiebitz proved the result for quasi-line graphs and for graphs of independence number two. Song proved it under additional restrictions on induced cycles. Longbrake and Tariq proved additional cases with a clique of the smaller requested order, and established additional claw-free cases with smaller bound three.

Previous manuscript commit: `01e195d1c06196c96a53b0a67361ad223d75ae1c`

## 中文题名

埃尔德什–洛瓦兹蒂豪尼猜想

## 中文题面

能否总把图 $G$ 的顶点集划分为 $S \subseteq V(G)$ 及其补集 $V(G)\setminus S$，使两个诱导子图的染色数满足以下不等式？

$$\chi(G[S]) \ge a,\qquad \chi(G[V(G)\setminus S]) \ge b$$

## 中文假设

设 $G$ 为有限简单图，染色数满足 $\chi(G)=k$，且不含由 $k$ 个顶点组成的完全子图 $K_k$。任取正整数 $a$ 和 $b$，满足 $a>1$、$b>1$ 且 $a+b=k+1$。
