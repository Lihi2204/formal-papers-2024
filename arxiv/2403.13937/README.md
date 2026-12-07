# *k*-Non-Crossing Trees and Edge Statistics Modulo *k*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Helmut Prodinger, *"k-non-crossing trees and edge statistics modulo k"*, `arXiv:2403.13937v1` (submitted 2024-03-20).

## Formalization Notes

Source: Helmut Prodinger, *"k-non-crossing trees and edge statistics modulo k"*, `arXiv:2403.13937v1` (`main.tex`).

### 1. Section 1, Unnumbered Display (`main.tex`, lines 238–240): Sign in First Binomial Upper Index

- **Compiled source statement (`main.tex:238–240`)**: Extracting the coefficient of $z^n \ell^j r^{n-1-j}$ in the bivariate generating function $F(z, \ell, r)$ of rooted non-crossing trees on $n$ vertices with $j$ left edges and $n - 1 - j$ right edges, line 239 writes
  $$[z^n \ell^j r^{n-1-j}] F = [v^{n-2} \ell^j r^{n-2-j}] \frac{1}{n - 1} \frac{1}{(1 - \ell v)^{n - 1} (1 - r v)^{n + 1}},$$
  and line 240 prints the closed form
  $$\frac{1}{n - 1} \binom{n - 2 - j}{j} \binom{2n - 2 - j}{n - 2 - j}.$$
- **Note**: By the negative binomial expansion $[\ell^j v^j] (1 - \ell v)^{-(n - 1)} = \binom{(n - 1) + j - 1}{j} = \binom{n - 2 + j}{j}$, the upper index of the first binomial factor is $n - 2 + j$ rather than $n - 2 - j$. Note that Section 3 (`main.tex:508`) states the general $k$-non-crossing tree formula $\frac{1}{n - 1} \binom{n - 2 + a_1}{a_1} \cdots \binom{n - 2 + a_{k-1}}{a_{k-1}} \binom{n - 1 + a_k}{a_k - 1}$, whose specialization to $k = 2$, $a_1 = j$, $a_2 = n - 1 - j$ gives the intended factor $\binom{n - 2 + j}{j}$.
- **Genuine-carrier counterexamples**:
  - At $n = 5, j = 2$ (where both arguments of $\binom{n - 2 - j}{j} = \binom{1}{2}$ are strictly positive integers), there are $15$ rooted non-crossing trees on $5$ vertices with $2$ left edges and $2$ right edges (`noncrossingTree_five_two_card`), whereas $\frac{1}{5 - 1} \binom{5 - 2 - 2}{2} \binom{10 - 2 - 2}{5 - 2 - 2} = \frac{1}{4} \binom{1}{2} \binom{6}{1} = 0 \ne 15$ (`noncrossingTree_sub_two_sub_counterexample_five` in `Papers/arxiv_2403_13937/NoncrossingEnum.lean`).
  - At $n = 3, j = 1$, there is $1$ rooted non-crossing tree on $3$ vertices with $1$ left edge and $1$ right edge (`noncrossingTree_three_one_card`, `card_kNoncrossingTree_two_three_one`), whereas $\frac{1}{3 - 1} \binom{3 - 2 - 1}{1} \binom{6 - 2 - 1}{3 - 2 - 1} = 0 \ne 1$ (`noncrossingTree_sub_two_sub_counterexample_three` in `Papers/arxiv_2403_13937/NoncrossingEnum.lean` and `sub_two_sub_choose_counterexample` in `Papers/arxiv_2403_13937/Enumeration.lean`).
- **Amended theorems**: Formalized for $2 \le n$ and $j \le n - 2$ as
  $$\frac{1}{n - 1} \binom{n - 2 + j}{j} \binom{2n - 2 - j}{n - 2 - j}$$
  in `mul_card_noncrossingTree_edgeProfile`, `card_noncrossingTree_edgeProfile_eq`, and `card_noncrossingTree_leftEdgeCount` (`Papers/arxiv_2403_13937/NoncrossingEnum.lean`), as well as `mul_card_kNoncrossingTree_two` and `card_kNoncrossingTree_two` (`Papers/arxiv_2403_13937/Enumeration.lean`).

### 2. Section 3, Unnumbered Display (`main.tex`, line 491): Power of $z$ and Slot Product in the General-$k$ Butterfly Relation

- **Compiled source statement (`main.tex:491–493`)**: Introducing the general $k$-variable butterfly generating function $B(z; r_1, \dots, r_k)$ alongside $T = \frac{z}{1 - r_k B}$, line 491 writes
  $$B = \frac{T^k}{z} = \frac{z}{(1 - r_1 B) \dots (1 - r_k B)}.$$
- **Note**: While the second expression $B = \frac{z}{\prod_{i=1}^k (1 - r_i B)}$ (used in all subsequent derivations in Section 3) is exact, the intermediate shorthand $\frac{T^k}{z}$ carries over the denominator $z^1$ from the $k = 2$ identity $B = \frac{T^2}{z}$ (`main.tex:219`) instead of $z^{k-1}$, and writes $T^k$ in place of the product $\prod_{i=1}^k T_i$ over the $k$ root-edge slots $T_i = \frac{z}{1 - r_i B}$. Merging $k$ rooted trees at a shared butterfly root identifies $k$ root vertices into a single node (removing $k - 1$ powers of $z$), so the uniform specialization satisfies $B = \frac{T^k}{z^{k-1}}$ ($T^k = z^{k-1} B$), and the multivariate identity is $B = \frac{\prod_{i=1}^k T_i}{z^{k-1}}$ ($z^{k-1} B = \prod_{i=1}^k T_i$).
- **Genuine-carrier counterexamples**:
  - In the uniform specialization (`ℤ⟦X⟧`), for every $k \ge 3$ we have $T^k \ne z B$ (`treeSeriesUniform_pow_ne_X_mul_butterflySeriesUniform` in `Papers/arxiv_2403_13937/ButterflySeries.lean`); in particular at $k = 3$, $[z^2](T^3) = 0 \ne 1 = [z^2](z B)$ (`treeSeriesUniform_three_pow_ne_X_mul`, and multivariately `X_mul_butterflySeries_ne_prod_treeSeriesAt`).
  - Even at $k = 2$ in the multivariate ring `(MvPolynomial (Fin 2) ℤ)⟦X⟧`, squaring $T = T_2 = \frac{z}{1 - r_2 B}$ differs from $z B = T_1 T_2$ at $[z^3]$ (`2 r_2` vs `r_1 + r_2`), verified by `treeSeries_two_sq_ne_X_mul_butterflySeries` in `Papers/arxiv_2403_13937/ButterflySeries.lean`.
- **Amended theorems**: Formalized for $k \ge 1$ as $z^{k-1} B = \prod_{i=1}^k T_i$ in `X_pow_sub_one_mul_butterflySeries_eq_prod_treeSeriesAt` and as $T^k = z^{k-1} B$ in `treeSeriesUniform_pow_eq_X_pow_mul_butterflySeriesUniform` (`Papers/arxiv_2403_13937/ButterflySeries.lean`).

## Source & Attribution

- **Title**: *k-non-crossing trees and edge statistics modulo k*
- **Author(s)**: Helmut Prodinger
- **Copyright**: Copyright © 2024 Helmut Prodinger (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.13937 (`arXiv:2403.13937v1`); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, bijection, generating-function identity, Lagrange–Bürmann coefficient extraction, closed-form enumeration formula, and figure example from Sections 1–3 of `arXiv:2403.13937v1` is formalized inside `namespace Papers.arxiv_2403_13937` and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external axiomatized pillars or conditional hypotheses. Two typographical display discrepancies in `main.tex` (the sign in the first binomial upper index on line 240 and the $z^{k-1}$ / slot-product shorthand in $B = T^k / z$ on line 491) are documented with compiling genuine-carrier counterexamples and repaired in `## Formalization Notes`.

## Module Map

- [`Defs.lean`](Papers/arxiv_2403_13937/Defs.lean): Canonical combinatorial carriers — rooted circle-chord non-crossing trees (`NoncrossingTree n` built on `SimpleGraph (Fin n)` and `SimpleGraph.IsTree`), ordered plane `k`-butterflies (`KButterfly k`) and `k`-non-crossing trees (`KNoncrossingTree k`), and `-t`-bounded `k`-Dyck paths (`BoundedKDyckPath k t`) with down-step landing height residues modulo `k` (`kDyckResidue`, `BoundedKDyckPath.downCountMod`) and the specialization `BoundedKDyckPath.equivDyckWord` to Mathlib's `DyckWord`.
- [`ButterflySeries.lean`](Papers/arxiv_2403_13937/ButterflySeries.lean): Multivariate formal power series (`butterflySeries`, `treeSeriesAt`, `shiftedTreeSeriesAt`, `treeSeries`) over `MvPolynomial (Fin k) ℤ` and uniform specializations (`butterflySeriesUniform`, `treeSeriesUniform`) over `ℤ`, proving the butterfly functional equations $T_s (1 - r_s B) = z$, $B \prod_{i=1}^k (1 - r_i B) = z$, $z^{k-1} B = \prod_{i=1}^k T_i$, and identification with `PowerSeries.lagrangeSeries`.
- [`ContourWalk.lean`](Papers/arxiv_2403_13937/ContourWalk.lean): Contour walk map (`contourWalkButterfly`, `contourWalkTree`) with $k - 1$ separator up-steps per node and inverse prime-block decomposition yielding the bijection `contourWalkEquiv : KNoncrossingTree k ≃ BoundedKDyckPath k 0`.
- [`DyckTreeBijection.lean`](Papers/arxiv_2403_13937/DyckTreeBijection.lean): Top-down cyclic subtree rotation (`rotateButterfly`, `rotateTree`, `rotateTreeEquiv`) and the statistic-preserving bijection `rotatedWalkEquiv : KNoncrossingTree k ≃ BoundedKDyckPath k 0` matching edge-type counts to down-step landing height residues modulo `k`, together with worked examples from Figures 3, 4, and 6 (`fig3Tree`, `figBrownPath`, `figThreeDyckPath`).
- [`BoundedDyckDecomp.lean`](Papers/arxiv_2403_13937/BoundedDyckDecomp.lean): Last-negative-prefix decomposition (`boundedDyckStepEquiv`, `boundedDyckEquiv`) of `k`-Dyck paths bounded below by $y = -t$ ($0 \le t < k$) into $t + 1$ non-negative `k`-Dyck paths with cyclically shifted down-step residues, cyclic slot relabeling (`relabelButterfly`, `relabelTreeEquiv`), and the Figure 7 witness (`figBlahPath`).
- [`NoncrossingSubtree.lean`](Papers/arxiv_2403_13937/NoncrossingSubtree.lean): Discrete Jordan walk-intersection lemma on `NoncrossingTree n`, subtree interval convexity, and forward decomposition (`toButterfly`, `toKNoncrossingTree`) preserving node counts and left/right edge counts.
- [`NoncrossingTreeEquiv.lean`](Papers/arxiv_2403_13937/NoncrossingTreeEquiv.lean): In-order layout inverse (`ofKNoncrossingTree`), canonical equivalence `noncrossingTreeEquivKNoncrossingTree : NoncrossingTree n ≃ { t : KNoncrossingTree 2 // t.numNodes = n }`, composite Section 2 equivalence `noncrossingTreeEquivDyck : NoncrossingTree (N + 1) ≃ { p : BoundedKDyckPath 2 0 // p.numDown = N }`, and the 10-vertex witness (`fig1Tree`) from Figures 1 and 2.
- [`Enumeration.lean`](Papers/arxiv_2403_13937/Enumeration.lean): Composite $(t + 1)$-tree bijection (`boundedDyckTreesEquiv`), logarithmic product derivative of geometric series (`derivative_prod_geomVarSeries`), Lagrange–Bürmann series extraction (`nsmul_coeff_succ_shiftedBoundedDyckSeries`), and the closed-form Heuberger–Selkirk–Wagner enumeration (`mul_card_boundedKDyckPath`, `card_boundedKDyckPath`, `card_kNoncrossingTree`, `card_kNoncrossingTree_two`) for $0 \le t < k$ and $N = n - t - 1 \ge 1$:
  $$\frac{\sum_{j=0}^{t} a_{k - j}}{N(N + 1)} \prod_{h=1}^{k-t-1} \binom{N - 1 + a_h}{a_h} \prod_{\ell=k-t}^{k} \binom{N + a_\ell}{a_\ell}.$$
- [`NoncrossingEnum.lean`](Papers/arxiv_2403_13937/NoncrossingEnum.lean): Closed-form bivariate and left-edge enumeration directly on `NoncrossingTree n` (`mul_card_noncrossingTree_edgeProfile`, `card_noncrossingTree_edgeProfile_eq`, `card_noncrossingTree_leftEdgeCount`), non-vacuity verification on the 10-vertex profile (`card_fig1Tree_profile = 40040`), and genuine-carrier counterexamples for `## Formalization Notes`.
