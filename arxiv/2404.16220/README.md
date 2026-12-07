# Formalization of `arXiv:2404.16220v1`: Bent Concatenations Outside the Completed Maiorana–McFarland Class

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record statement discrepancies found while formalizing compiled source text (`main.tex`, lines `1..827`, `arXiv:2404.16220v1`).

### Section 4.1, Corollary 15 (`main.tex:514-521`)

#### Compiled Statement

In `main.tex` (lines 514–517), Corollary 15 states:

> Let $n$ be an even integer. Let $\pi$ be a permutation such that $g = x \cdot \pi(y)$ has only one $(n/2)$-dimensional $\mathcal{M}$-subspace. Let $A$ be an invertible matrix on $\mathbb{F}_2^n$ such that $I + A$ is also an invertible matrix on $\mathbb{F}_2^n$. Let $h = g \circ A$. Then, the function $f = g \Vert h \Vert g \Vert (h+1)$ is a bent function outside $\mathcal{M}^\#$.

#### Discrepancy Analysis

The proof sketch (lines 519–520) deduces from the uniqueness of the $(n/2)$-dimensional $\mathcal{M}$-subspace of $g$ that $g$ and $h = g \circ A$ cannot share an $(n/2)$-dimensional $\mathcal{M}$-subspace. However, invertibility of both $A$ and $I + A$ does not prevent $A$ from stabilizing the unique $(n/2)$-dimensional $\mathcal{M}$-subspace $V_0 = \mathbb{F}_2^{n/2} \times \{0_{n/2}\}$ setwise. Whenever $A(V_0) = V_0$, the subspace $V_0$ is an $(n/2)$-dimensional $\mathcal{M}$-subspace of both $g$ and $h = g \circ A$, so by Theorem 10 (`inCompletedMM_concat4_ghg_succ_iff`), the concatenation $f = g \Vert h \Vert g \Vert (h+1)$ lies **inside** $\mathcal{M}^\#$.

#### Explicit Counterexample (`cor_r_ind_counterexample`)

In `Papers/arxiv_2404_16220/DesignGH.lean`, `cor_r_ind_counterexample` exhibits a concrete $6$-variable counterexample satisfying all hypotheses of the corollary:
- $n = 6$ ($m = 3$, even);
- $\pi$ from `exists_perm_mm_unique_isMSubspace (m := 3)`, yielding the Maiorana–McFarland bent function $q(x, y) = x \cdot \pi(y)$ on $\mathbb{F}_2^6$ with unique $3$-dimensional $\mathcal{M}$-subspace $V_0 = \{w \in \mathbb{F}_2^6 \mid w_3 = w_4 = w_5 = 0\}$;
- $A = \mathrm{diag}(C, C) \in \mathbb{F}_2^{6 \times 6}$ (`blockDiagC`), where $C$ is the $3 \times 3$ companion matrix of the irreducible polynomial $t^3 + t + 1 \in \mathbb{F}_2[t]$ (satisfying $C^3 + C + I = 0$).

Both $A$ and $I + A$ are invertible (`IsUnit A.det`, `IsUnit (1 + A).det`, and bijective `.mulVec`), yet $A(V_0) = V_0$, so $q \Vert (q \circ A) \Vert q \Vert (q \circ A + 1)$ is bent and satisfies `InCompletedMM`.

#### Adjusted formulation (`not_inCompletedMM_concat4_ghg_succ_of_unique_msubspace_map_ne`)

In `Papers/arxiv_2404_16220/DesignGH.lean`, `not_inCompletedMM_concat4_ghg_succ_of_unique_msubspace_map_ne` replaces the hypothesis that $I + A$ is invertible with the exact subspace non-invariance condition $A(V) \neq V$ (where $V$ is the unique $(n/2)$-dimensional $\mathcal{M}$-subspace of $g$), proving:
$$\neg \mathrm{InCompletedMM}(g \Vert h \Vert g \Vert (h + 1)) \iff A(V) \neq V.$$

## Source & Attribution

- **Title**: *When does a bent concatenation not belong to the completed Maiorana-McFarland class?*
- **Author(s)**: Sadmir Kudin, Enes Pasalic, Alexandr Polujan, Fengrong Zhang
- **Copyright**: Copyright © 2024 Sadmir Kudin, Enes Pasalic, Alexandr Polujan, Fengrong Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.16220 (`arXiv:2404.16220v1`); arXiv cs.IT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All compiled results and proofs in `main.tex` (lines `1..827`, up to `\end{document}`; uncompiled commentary and post-`\end{document}` appendix drafts excluded) are formalized in Lean 4 inside `namespace Papers.arxiv_2404_16220` with zero `sorry`s strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Two external background existence results cited in the paper are proved directly from first principles under standard Lean axioms rather than axiomatized or taken as hypotheses:
1. Existence of bent functions $q(x, y) = x \cdot \pi(y)$ on $\mathbb{F}_2^{2m}$ ($m \ge 3$) admitting a unique $m$-dimensional $\mathcal{M}$-subspace (`UniqueMSubspace.lean`, proved via the trace-inverse permutation on $\mathbb{F}_{2^m}$).
2. Existence of a $10$-variable cubic bent function outside $\mathcal{M}^\#$ (`KorsakovaAndCubic.lean`, proved via four-concatenation of direct sums of $4$-variable quadratic bent functions).

Corollary 15 in Section 4.1 does not hold as stated because invertibility of $A$ and $I + A$ does not prevent $A$ from stabilizing the unique $(n/2)$-dimensional $\mathcal{M}$-subspace of $g$; an explicit $6$-variable counterexample (`cor_r_ind_counterexample`) and sharp repaired equivalence (`not_inCompletedMM_concat4_ghg_succ_of_unique_msubspace_map_ne`) are documented in `## Formalization Notes`. Theorem 14 (`finrank_isMSubspace_concat4_ghg_succ_lt`) is formalized in a strictly generalized form omitting two redundant assumptions (`k < n / 2 - 1` and the $\Lambda$-derivative condition).

## Module Map

- `Papers/arxiv_2404_16220.lean` — Top-level entry point re-exporting all submodules.
- `Papers/arxiv_2404_16220/Preliminaries.lean` — First-, second-, and higher-order Boolean derivatives, algebraic normal form and algebraic degree (`algDeg`), Walsh–Hadamard transform (`walshTransform`), bent functions (`IsBent`), and Walsh–Hadamard duals (`bentDual`), bridged to `PaperLib` Boolean-function libraries.
- `Papers/arxiv_2404_16220/MaioranaMcFarland.lean` — Extended-affine equivalence (`IsEAEquiv`), Maiorana–McFarland class (`IsMaioranaMcFarland`), completed Maiorana–McFarland class (`InCompletedMM`), and two-/four-function concatenations (`concat2`, `concat4`).
- `Papers/arxiv_2404_16220/Dillon.lean` — $\mathcal{M}$-subspaces (`IsMSubspace`), upper bound $\dim V \le n / 2$, Dillon's characterization of $\mathcal{M}^\#$, and linear-algebraic subspace placement tools.
- `Papers/arxiv_2404_16220/TwoConcatenation.lean` — Section 2: second-order derivatives and complete classification of $(k+1)$-dimensional $\mathcal{M}$-subspaces of $f_1 \Vert f_2$, $\mathcal{M}^\#$-exclusion criteria, and analysis of semi-bent pairs $x \cdot \pi_i(y) + h_i(y)$.
- `Papers/arxiv_2404_16220/FourConcatenation.lean` — Section 3: second-order derivatives and five-case classification of $(k+2)$-dimensional $\mathcal{M}$-subspaces of $f_1 \Vert f_2 \Vert f_3 \Vert f_4$, and necessary and sufficient conditions for lying outside $\mathcal{M}^\#$.
- `Papers/arxiv_2404_16220/UniqueMSubspace.lean` — Explicit proof under standard Lean axioms of the $2m$-variable Maiorana–McFarland bent family ($m \ge 3$) with a unique $m$-dimensional $\mathcal{M}$-subspace.
- `Papers/arxiv_2404_16220/DesignGH.lean` — Section 4.1: dual bent condition for $4$-concatenations, $\mathcal{M}^\#$-characterization of $g \Vert h \Vert g \Vert (h+1)$, Remark 11 on Open Problem 9, explicit outside-$\mathcal{M}^\#$ design, $\mathcal{M}$-subspace dimension bound `< k + 1`, and the Corollary 15 counterexample and adjusted formulation.
- `Papers/arxiv_2404_16220/AffineTransform.lean` — Section 4.1 & Section 4.3: bent extensions preserving the $(x, 0, 0)$ slice, strict cardinality inequality for bent functions outside $\mathcal{M}^\#$, affine-transformation theorem (`theo_affinetransform`), and joint non-vacuity witness.
- `Papers/arxiv_2404_16220/KorsakovaAndCubic.lean` — Section 4.2: Korsakova's secondary bent constructions and $\mathcal{M}^\#$-equivalence (Proposition 17), explicit $10$-variable cubic bent function outside $\mathcal{M}^\#$, and existence of cubic bent functions outside $\mathcal{M}^\#$ for all even $n \ge 10$.
