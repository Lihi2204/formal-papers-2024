# A Combinatorial Proof of Cramer's Rule (`arXiv:2408.10282`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of Doron Zeilberger, *"A combinatorial proof of Cramer's Rule"*, `arXiv:2408.10282` (submitted `2024-08-18`, `main.tex`).

## Formalization Notes

None; see `## Formalization Notes`.

## Source & Attribution

- **Title**: *A combinatorial proof of Cramer's Rule*
- **Author(s)**: Doron Zeilberger (Department of Mathematics, Rutgers University)
- **Copyright**: Copyright © 2024 Doron Zeilberger (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.10282 (`arXiv:2408.10282v2`, submitted `2024-08-18`, `main.tex`); arXiv `math.CO` (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2408_10282.lean`, `Papers/arxiv_2408_10282/Defs.lean`, `Papers/arxiv_2408_10282/CramerProof.lean`) and companion documentation (`README.md`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original author or copyright holder is implied.

## Mathematical Scope

Every definition, intermediate fact, sign-reversing involution, and theorem in `main.tex` is proved in **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry` declarations and zero external megatheorem axioms:

- **Permutation weights & partition (`Defs.lean`)**: Signed permutation weights $w_0(\pi)$ and $w_j(\pi)$ over any commutative ring $R$, total weight sums $X_j = w_j(S_n)$, the solution candidate $x_j = X_j / X_0$, the marked permutation space $F_n = \mathrm{Fin}\ n \times S_n$ of cardinality $n \cdot n!$, the row-weighted functional $W_i([j, \pi]) = a_{i, j} w_j(\pi)$, the disjoint partition $F_n = G_{n, i} \sqcup B_{n, i}$ into $i$-good guys and $i$-bad guys, and exact identifications with Mathlib's `Matrix.det` and `Matrix.cramer`.
- **Good-guy identity, involution cancellation & Cramer's Rule (`CramerProof.lean`)**:
  - **Fact 1 ($W_i(G_{n, i}) = b_i X_0$)**: Proved via the bijection $[j, \pi] \leftrightarrow \pi$ between $G_{n, i}$ and $S_n$.
  - **Fact 2 ($W_i(B_{n, i}) = 0$)**: Proved via Zeilberger's fixed-point-free involution $T_i([j, \pi]) = [\pi^{-1}(i), \pi \circ (j \; \pi^{-1}(i))]$, including an explicit proof that $\mathrm{inv}(\pi) - \mathrm{inv}(\sigma)$ is odd and that $W_i(p) + W_i(T_i(p)) = 0$.
  - **Theorem (Cramer)**: The cleared identity $\sum_{j} a_{i, j} X_j = b_i X_0$ (`cramer_cleared`) is proved unconditionally over any commutative ring $R$; the divided form $\sum_{j} a_{i, j} (X_j / X_0) = b_i$ (`cramer_rule`) is proved over any field $F$ under the denominator nonvanishing assumption $X_0 \neq 0$ (and over any commutative ring when $X_0$ is a unit via `cramer_rule_of_isUnit`). In addition, for $n^2 + n$ commuting indeterminates $a_{i, j}, b_i$ in the rational function field `FractionRing (MvPolynomial (CramerSymbol n) ℤ)`, nonvanishing of $X_0$ is proved unconditionally (`detWeightSum_symbMatrix_ne_zero`), giving the assumption-free symbolic theorem `cramer_rule_symbols` as well as a combinatorial derivation of `Matrix.mulVec_cramer` (`mulVec_cramer_combinatorial`).

## Section-to-Module Mapping

| Source section (`main.tex`) | Lean module(s) | Key declarations |
|:--- |:--- |:--- |
| Definitions ($S_n$, $\mathrm{inv}(\pi)$, $w_0$, $w_j$) | `Defs.lean`, `CramerProof.lean` | `weightZero`, `weightCol`, `weight`, `zeilberger_perm_51423_invCount` |
| Theorem (Cramer) ($X_j$, $x_j = X_j / X_0$, $(C_i)$) | `Defs.lean`, `CramerProof.lean` | `detWeightSum`, `colWeightSum`, `weightSum`, `cramerSol`, `cramer_rule`, `cramer_rule_of_isUnit`, `CramerSymbol`, `symbMatrix`, `symbVec`, `detWeightSum_symbMatrix_ne_zero`, `cramer_rule_symbols`, `detWeightSum_eq_det`, `colWeightSum_eq_cramer`, `mulVec_cramer_combinatorial` |
| Combinatorial Proof: $(C'_i)$, $F_n$, $W_i$, $G_{n, i}$, $B_{n, i}$ | `Defs.lean`, `CramerProof.lean` | `cramer_cleared`, `cramer_cleared_weightSum`, `card_markedPerm`, `pairWeight`, `sum_pairWeight_univ`, `goodGuys`, `badGuys`, `disjoint_goodGuys_badGuys`, `goodGuys_union_badGuys`, `card_goodGuys`, `card_badGuys`, `sum_pairWeight_eq_goodGuys_add_badGuys` |
| Fact 1 ($W_i(G_{n, i}) = b_i X_0$) | `CramerProof.lean` | `pairWeight_of_mem_goodGuys`, `sum_pairWeight_goodGuys` |
| Fact 2 ($W_i(B_{n, i}) = 0$) & involution $T_i$ | `CramerProof.lean` | `badGuyInvolution`, `badGuyInvolution_involutive`, `badGuyInvolution_mem_badGuys`, `badGuyInvolution_ne_self_of_mem_badGuys`, `neg_one_pow_invCount_badGuyInvolution`, `odd_natAbs_sub_invCount_badGuyInvolution`, `pairWeight_add_badGuyInvolution`, `sum_pairWeight_badGuys` |
| Concrete $2 \times 2$ and $3 \times 3$ witnesses | `CramerProof.lean` | `cramer_witness_fin_two`, `cramer_witness_fin_three` |
