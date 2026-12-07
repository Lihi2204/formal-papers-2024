# $A_\alpha$-Energy of Graphs Formed by Some Unary Operations (`arXiv:2404.03905v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record the nine mathematical statements in Najiya V K and Chithra A V, *"$A_\alpha$-energy of graphs formed by some unary operations"* (`arXiv:2404.03905v1`, `unary.tex`) that fail as printed under the paper's standing hypotheses, together with the amended statements proved under standard Lean axioms and compiling counterexamples in `Papers.arxiv_2404_03905`.

### 1. Section 1, Existential vs. Universal $A_\alpha$-Borderenergeticity (`unary.tex:125`)

- **Source statement**: After defining "$G$ is $A_\alpha$-borderenergetic if $\varepsilon_\alpha(G) = \varepsilon_\alpha(K_n)$, for some $\alpha \in [0, 1)$", the text states: "Borderenergetic graphs are not $A_\alpha$-borderenergetic, but regular borderenergetic graphs are $A_\alpha$-borderenergetic for every value of $\alpha$."
- **Note**: Because the definition is existential ($\exists \alpha \in [0, 1)$) and $\varepsilon_0(G) = \varepsilon(G)$ while $\varepsilon_0(K_n) = \varepsilon(K_n)$, every classical borderenergetic graph satisfies the existential definition at $\alpha = 0$. What fails for general non-regular borderenergetic graphs is equality $\varepsilon_\alpha(G) = \varepsilon_\alpha(K_n)$ at positive $\alpha$ (and hence universal-$\alpha$ borderenergeticity).
- **Amended formalization (`Observations.lean`)**: `isConvexAdjBorderenergeticAt_zero_of_isBorderenergetic` and `isConvexAdjBorderenergetic_of_isBorderenergetic` prove that every borderenergetic graph is $A_\alpha$-borderenergetic at $\alpha = 0$; `IsRegularOfDegree.isConvexAdjBorderenergeticForAll_of_isBorderenergetic` proves regular borderenergetic graphs satisfy `IsConvexAdjBorderenergeticForAll`.
- **Counterexample (`BoundaryExamples.lean`)**: `isBorderenergetic_not_convexAdjBorderenergeticAt_witness` (and `exists_connected_borderenergetic_not_convexAdjBorderenergeticAt`) constructs the connected non-regular $8$-vertex graph $K_2 \nabla (K_3 \oplus K_3)$, proves it is borderenergetic ($\varepsilon = 14$), and proves $\varepsilon_{1/2}(K_2 \nabla (K_3 \oplus K_3)) = 19/4 + \sqrt{13} \ne 7 = \varepsilon_{1/2}(K_8)$.

### 2. Section 2, Lemma 2.1(3) (`unary.tex:640`)

- **Source statement**: For a block matrix $M = \begin{pmatrix} P & Q \\ R & S \end{pmatrix}$, "If $P$ and $R$ commute, then $\det(M) = \det(PS - QR)$."
- **Note**: Block Gaussian elimination over a commutative ring yields $\det(M) = \det(PS - RQ)$ when $PR = RP$ (matching the order in $\det(P)\det(S - RP^{-1}Q)$). When $QR \ne RQ$, $\det(PS - QR)$ can differ from $\det(M)$.
- **Counterexample (`BlockSpectralTools.lean`)**: `exists_det_fromBlocks_commute_left_ne_mul_sub` constructs explicit $2 \times 2$ real matrices with $PR = RP$ where $\det(M) = 2$ and $\det(PS - QR) = 10$ ($2 \ne 10$).
- **Amended formalization (`BlockSpectralTools.lean`)**: `det_fromBlocks_of_commute_left` proves $\det(M) = \det(PS - RQ)$ when `Commute P R`.

### 3. Section 3.1, Middle Graph $A_\alpha$-Energy (`unary.tex:698–702`)

- **Source statement**: $\varepsilon_\alpha(M(G)) = p(1-\alpha)(r-2) + \sum_{i=1}^p |x_1 - 2\alpha r| + \sum_{i=1}^p |x_2 - 2\alpha r|$.
- **Note**: For an $r$-regular graph on $p$ vertices and $q = pr/2$ edges, $M(G)$ has $p + q = p(r+2)/2$ vertices and $q_M = pr(r+1)/2$ edges, so the mean $A_\alpha$-eigenvalue shift is $\frac{2\alpha q_M}{p + q} = \frac{2\alpha r(r+1)}{r+2}$, not $2\alpha r$, and the constant eigenvalue $2\alpha r - 2(1-\alpha)$ of multiplicity $q - p$ contributes $(q - p)|2\alpha r - 2(1-\alpha) - \frac{2\alpha r(r+1)}{r+2}|$ rather than $p(1-\alpha)(r-2)$.
- **Counterexample (`BoundaryExamples.lean`)**: `convexAdjEnergy_middleGraph_cycleGraph_four_half_ne_unshifted` shows on connected $2$-regular $C_4$ at $\alpha = 1/2$ that $\varepsilon_{1/2}(M(C_4)) = 1 + 2\sqrt{2} + 2\sqrt{3}$, whereas the $2\alpha r$-shifted formula evaluates to $2 + 2\sqrt{2} + 2\sqrt{3}$.
- **Amended formalization (`Spectrum.lean`)**: `convexAdjEnergy_middleGraph` proves the exact identity with shift $2\alpha r(r+1)/(r+2)$ and exact constant-eigenvalue contribution $(q - p)|2\alpha r - 2(1-\alpha) - 2\alpha r(r+1)/(r+2)|$.

### 4. Section 3.2, Central Graph $A_\alpha$-Spectrum, Energy, and Example $C(K_p)$ (`unary.tex:739–767`)

- **Source statements**:
  1. In the third family of the $A_\alpha$-spectrum (`unary.tex:745`), the inner radicand writes $4\big((1-\alpha)\lambda_i + \alpha^2(1 + r - 4p) + \alpha(1 - r) + r\big)$.
  2. In the $A_\alpha$-energy corollary (`unary.tex:752`), the mean shift is written $\frac{2\alpha(p - 1r)}{r + 2}$.
  3. In the $C(K_p)$ example (`unary.tex:763–765`), the second family writes $\alpha \pm \frac{\sqrt{\alpha^2(p+1)^2 + 8(p-1)(1-2\alpha)}}{2}$ and the third family (multiplicity $p - 1$) writes $\frac{\alpha(p-1)}{2} \pm \frac{\sqrt{\alpha^2(p-1)^2 + 4(3\alpha^2 p + \alpha(3-p) + p - 2)}}{2}$.
- **Discrepancies**:
  1. Expanding the characteristic polynomial factor $\lambda^2 + ((1-\alpha)\lambda_i - (2+p)\alpha + 1)\lambda - (1-\alpha^2)\lambda_i + (2p-r)\alpha^2 - 2\alpha(1-r) - r$ from Proposition 3.2 (`unary.tex:735`) gives inner discriminant term $4\big((1-\alpha)\lambda_i + \alpha^2(1 + r - p) + \alpha(1 - 2r) + r\big)$, not $4\big((1-\alpha)\lambda_i + \alpha^2(1 + r - 4p) + \alpha(1 - r) + r\big)$.
  2. Since $C(G)$ has $p + q = p(r+2)/2$ vertices and $q_C = \binom{p}{2} + q = \frac{p(p+r-1)}{2}$ edges, the mean $A_\alpha$-eigenvalue is $\frac{2\alpha q_C}{p+q} = \frac{2\alpha(p+r-1)}{r+2}$, not $\frac{2\alpha(p-r)}{r+2}$.
  3. Substituting $\lambda_1 = p - 1$, $r = p - 1$, and $\lambda_i = -1$ ($i = 2, \dots, p$) into the corrected central-graph spectrum gives multiplicity-$1$ midpoint $\frac{\alpha(p+1)}{2}$ (with radicand $\alpha^2(p+1)^2 + 8(p-1)(1-2\alpha)$) and multiplicity-$(p-1)$ midpoint $\frac{\alpha(p+1)}{2}$ with radicand $\alpha^2(p-1)^2 + 4(p-2)(1-2\alpha)$. Thus the printed third family has both the wrong midpoint ($\frac{\alpha(p-1)}{2}$ instead of $\frac{\alpha(p+1)}{2}$) and the wrong inner discriminant term ($4(3\alpha^2 p + \alpha(3-p) + p - 2)$ instead of $4(p-2)(1-2\alpha)$; at $p = 3, \alpha = 1/4$, the source radicand evaluates to $26/4 = 13/2$ vs. true $9/4$), while the second family has the wrong midpoint ($\alpha$ instead of $\frac{\alpha(p+1)}{2}$). On $K_3$ ($p = 3$) at $\alpha = 1/4$, the true spectrum sums to $3$ while the printed $C(K_3)$ formula sums to $3/2$.
- **Counterexamples (`BoundaryExamples.lean`)**:
  - `convexAdjSpectrum_centralGraph_cycleGraph_four_tenth_ne` ($C_4$, $\alpha = 1/10$).
  - `convexAdjEnergy_centralGraph_cycleGraph_four_half_ne` ($C_4$, $\alpha = 1/2$: true energy $\sqrt{5} + 2\sqrt{2} + 1$ vs. $2\alpha(p-r)/(r+2)$ shift giving $\sqrt{5} + 2\sqrt{2} + 2$).
  - `convexAdjSpectrum_centralGraph_top_three_quarter_ne` ($K_3$, $\alpha = 1/4$: true trace $3$ vs. printed $C(K_3)$ sum $3/2$).
- **Amended formalization (`Spectrum.lean`)**: `convexAdjSpectrum_centralGraph`, `convexAdjEnergy_centralGraph`, and `convexAdjSpectrum_centralGraph_top`.

### 5. Section 3.3, $m$-Splitting Graph Spectrum and Energy (`unary.tex:799–813`)

- **Source statements**: The $m$-splitting spectrum corollary (`unary.tex:805`) writes $(\alpha r(m+2))^2$ inside the square root, and the $A_\alpha$-energy corollary (`unary.tex:812`) both retains $(\alpha r(m+2))^2$ and omits the contribution of the eigenvalue $\alpha r$ of multiplicity $p(m-1)$ when $m \ge 2$.
- **Note**: Expanding $(\lambda - \alpha r)(\lambda - \alpha(m+1)r) - (1-\alpha)(\lambda - \alpha r)\lambda_i - m(1-\alpha)^2\lambda_i^2$ gives midpoint $(\alpha r(m+2) + (1-\alpha)\lambda_i)/2$ and discriminant $(\alpha m r)^2 + (1+4m)(1-\alpha)^2\lambda_i^2 + 2\alpha m r(1-\alpha)\lambda_i$ (changing $(\alpha r(m+2))^2$ to $(\alpha m r)^2$ removes the extraneous $4\alpha^2 r^2(m+1)$). In addition, $\mathrm{Spl}_m(G)$ has $p(m+1)$ vertices and $(2m+1)q = \frac{p r(2m+1)}{2}$ edges, so its mean shift is $\frac{\alpha r(2m+1)}{m+1}$ and each of the $p(m-1)$ eigenvalues $\alpha r$ contributes $|\alpha r - \frac{\alpha r(2m+1)}{m+1}| = \frac{\alpha m r}{m+1}$ for $\alpha \ge 0$, adding $(m-1)p\frac{\alpha m r}{m+1}$ to the energy while the quadratic pairs straddle the mean and sum to the square roots with $(\alpha m r)^2$.
- **Counterexamples (`BoundaryExamples.lean`)**:
  - `convexAdjSpectrum_multiSplittingGraph_cycleGraph_four_one_half_ne` ($C_4$, $m=1$, $\alpha=1/2$).
  - `convexAdjEnergy_multiSplittingGraph_cycleGraph_four_one_half_ne` ($C_4$, $m=1$, $\alpha=1/2$: true energy $4 + 2\sqrt{2}$ vs. $(\alpha r(m+2))^2$ giving $10 + 2\sqrt{3}$).
  - `convexAdjEnergy_multiSplittingGraph_cycleGraph_four_two_half_gt_sum` ($C_4$, $m=2$, $\alpha=1/2$: true energy $29/3 + \sqrt{17}$ strictly exceeds the quadratic-only sum $7 + \sqrt{17}$).
- **Amended formalization (`Spectrum.lean`)**: `convexAdjSpectrum_multiSplittingGraph`, `convexAdjEnergy_multiSplittingGraph`, `convexAdjEnergy_multiSplittingGraph_one`, and `convexAdjEnergy_splittingGraph`.

### 6. Section 3.4, Closed Splitting Graph $A_\alpha$-Energy (`unary.tex:863–866`)

- **Source statement**: $\varepsilon_\alpha(\Lambda(G)) = \frac{1}{2}\sum_{i=1}^p |(\lambda_{\alpha_i} - 2\alpha \pm \sqrt{\cdots})|$, where $\lambda_{\alpha_i} = \alpha r + (1-\alpha)\lambda_i$.
- **Note**: $\Lambda(G)$ has $2p$ vertices and $q_\Lambda = p + \frac{3}{2}pr = \frac{p(3r+2)}{2}$ edges, so its mean $A_\alpha$-eigenvalue is $\frac{\alpha(3r+2)}{2}$. Meanwhile, the quadratic midpoint in the spectrum of $\Lambda(G)$ is $\alpha(1+r) + \frac{\lambda_{\alpha_i}}{2} = \frac{1}{2}(\alpha(3r+2) + (1-\alpha)\lambda_i)$. Subtracting the mean cancels the entire $\alpha$-shift, leaving $\frac{1}{2}((1-\alpha)\lambda_i \pm \sqrt{\Delta_i})$ rather than $\frac{1}{2}(\lambda_{\alpha_i} - 2\alpha \pm \sqrt{\Delta_i}) = \frac{1}{2}(\alpha(r-2) + (1-\alpha)\lambda_i \pm \sqrt{\Delta_i})$ (which agrees only at $r = 2$ or $\alpha = 0$).
- **Counterexample (`BoundaryExamples.lean`)**: `convexAdjEnergy_closedSplittingGraph_top_four_fifth_ne` ($K_4$, $r = 3$, $\alpha = 1/5$: true energy $(\sqrt{1249} + 12)/5$ vs. $\lambda_{\alpha_i} - 2\alpha$ giving $(\sqrt{1249} + 9)/5$).
- **Amended formalization (`SecondarySpectrum.lean`)**: `convexAdjEnergy_closedSplittingGraph`.

### 7. Section 3 Remark, Iterated Line Graph Energy (`unary.tex:994`)

- **Source statement**: $\varepsilon_\alpha(L^{k+1}(G)) = 2p(r - 2)\prod_{i=1}^{k-1} (2^i r - 2^{i+1} + 2)$.
- **Discrepancies**:
  1. For $\alpha \in [0, 1)$, the $(1 - \alpha)$ factor from regularity is missing.
  2. Each line-graph step $j \mapsto L(G_j)$ maps degree $r_j$ to $2r_j - 2$ and vertex count $p_j$ to $p_j r_j / 2$, so at index $k \ge 1$ the product runs from $i = 0$ to $k - 1$: $\varepsilon_\alpha(L^{k+1}(G)) = (1-\alpha)\cdot 2p(r-2)\prod_{i=0}^{k-1}(2^i r - 2^{i+1} + 2)$. Starting the product at $i = 1$ drops the $i = 0$ factor $(r - 2 + 2) = r$.
  3. The hypothesis $3 \le r$ (ensuring $2 - r_k \le 0$ when evaluating absolute values) is omitted: when $r = 2$, $r - 2 = 0$, whereas $L^2(C_4) \cong C_4$ has $\varepsilon(L^2(C_4)) = 4 \ne 0$.
- **Counterexamples (`BoundaryExamples.lean`)**: `convexAdjEnergy_iteratedLineGraph_top_four_two_half_ne` ($K_4$, $r = 3$, $k = 1$, $\alpha = 1/2$: $\varepsilon_{1/2}(L^2(K_4)) = 12$ and $\varepsilon(L^2(K_4)) = 24$ vs. $2 \cdot 4 \cdot 1 = 8$) and `energy_iteratedLineGraph_cycleGraph_four_two_ne_zero` ($C_4$, $r = 2$: $\varepsilon(L^2(C_4)) = 4 \ne 0$).
- **Amended formalization (`SecondarySpectrum.lean`)**: `energy_iteratedLineGraph_succ` and `convexAdjEnergy_iteratedLineGraph_succ`.

### 8. Section 4, Observation 1: Regularity Required for $D_2(G)$ and $D(G)$ (`unary.tex:1006`)

- **Source statement**: "For all values of $\alpha$, $D_2(G)$ and $D(G)$ are $A_\alpha$-equienergetic."
- **Note**: This holds for every $\alpha$ when $G$ is $r$-regular (`areConvexAdjEquienergeticAt_doubleShadowGraph_bipartiteDoubleCover` in `Observations.lean`), and at $\alpha = 0$ for all graphs, but fails for $\alpha \ne 0$ when $G$ is non-regular because the vertex degrees of $D_2(G)$ and $D(G)$ enter the diagonal of $A_\alpha$.
- **Counterexample (`BoundaryExamples.lean`)**: `not_areConvexAdjEquienergeticAt_pathGraph_three_half` shows on the connected non-regular path graph $P_3$ at $\alpha = 1/2$ that $\varepsilon_{1/2}(D_2(P_3)) = 14/3 \ne 10/3 = \varepsilon_{1/2}(D(P_3))$.

### 9. Section 4, Observation 6 & Table 1 `Spl` Rows: Threshold for $A_\alpha$-Hyperenergeticity (`unary.tex:1011–1045`)

- **Source statement**: "For $\alpha \ge 0.3$ $Spl(G)$ is hyperenergetic."
- **Note**: All four `Spl` rows in Table 1 (`Spl(C_4)`, `Spl(C_5)`, `Spl(C_6)`, and `Spl(K_{3,3})` at `unary.tex:1023, 1031, 1039, 1045`) were computed using the Section 3.3 discriminant error $(\alpha r(m+2))^2 = (3\alpha r)^2$ instead of $(\alpha m r)^2 = (\alpha r)^2$. With the true formula $\varepsilon_\alpha(\mathrm{Spl}(G)) = \sum_{i=1}^p \sqrt{(\alpha r)^2 + 5(1-\alpha)^2\lambda_i^2 + 2\alpha r(1-\alpha)\lambda_i}$, $\varepsilon_\alpha(\mathrm{Spl}(C_4)) < \varepsilon_\alpha(K_8)$ holds at both $\alpha = 0.3$ and $\alpha = 0.5$ ($\varepsilon_{1/2}(\mathrm{Spl}(C_4)) = 4 + 2\sqrt{2} < 7 = \varepsilon_{1/2}(K_8)$).
- **Counterexamples (`BoundaryExamples.lean`)**: `not_convexAdjHyperenergeticAt_splittingGraph_cycleFour_threeTenths` ($\alpha = 3/10$) and `not_isConvexAdjHyperenergeticAt_splittingGraph_cycleGraph_four_half` ($\alpha = 1/2$).
- **Amended formalization (`Observations.lean`)**: `isConvexAdjHyperenergeticAt_splittingGraph_of_ge_threshold` establishes a general high-$\alpha$ threshold theorem for every $r$-regular graph ($r \ge 1$, $p \ge 2$), and `isConvexAdjHyperenergeticAt_splittingGraph_cycleGraph_four` establishes the sufficient interval $\alpha \in [3/5, 1)$ for $\mathrm{Spl}(C_4)$ (which fails at $\alpha = 1/2$, with the crossing near $\alpha \approx 0.5153$).

## Source & Attribution

- **Title**: *$A_\alpha$-energy of graphs formed by some unary operations*
- **Author(s)**: Najiya V K, Chithra A V
- **Copyright**: Copyright © 2024 Najiya V K, Chithra A V (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.03905 (`arXiv:2404.03905`, pinned to `arXiv:2404.03905v1`); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory formalizes the mathematical definitions, lemmas, propositions, corollaries, examples, and structural observations from Najiya V K and Chithra A V, *"$A_\alpha$-energy of graphs formed by some unary operations"* (`arXiv:2404.03905v1`, `unary.tex`, lines 1–1102), entirely inside `namespace Papers.arxiv_2404_03905`.

Every theorem and proof compiles under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero external axioms and zero `sorry`s, building directly on canonical `Mathlib` and `PaperLib` carriers (`SimpleGraph`, `SimpleGraph.convexAdjMatrix`, `SimpleGraph.convexAdjCharpoly`, `SimpleGraph.convexAdjSpectrum`, `SimpleGraph.energy`, `SimpleGraph.IsBorderenergetic`, `SimpleGraph.IsHyperenergetic`, `SimpleGraph.splittingGraph`, `SimpleGraph.multiSplittingGraph`, `SimpleGraph.shadowGraph`, `SimpleGraph.doubleShadowGraph`, `SimpleGraph.lineGraph`, `SimpleGraph.bipartiteDoubleCover`, `completeBipartiteGraph`).

## Module Map

| Module | Summary |
| --- | --- |
| [`UnaryOps.lean`](Papers/arxiv_2404_03905/UnaryOps.lean) | Nikiforov's $A_\alpha$-energy, regular and complete-graph $A_\alpha$-energy identities, and the nine unary operations ($M(G)$, $C(G)$, $\mathrm{Spl}_m(G)$, $\Lambda(G)$, $D_m(G)$, $D_2[G]$, $\mathrm{Ebd}(G)$, $L^k(G)$, $D^m(G)$) with degree, edge-count, and block-matrix expansions |
| [`BlockSpectralTools.lean`](Papers/arxiv_2404_03905/BlockSpectralTools.lean) | Division-free Schur/Sylvester block determinant lemmas, Lemma 2.1(3) counterexample, Hermitian polynomial matrix diagonalization, regular spectral bounds ($|\lambda_i| \le r$), incidence/line-graph characteristic polynomial identities, and quadratic root-sum reductions |
| [`Spectrum.lean`](Papers/arxiv_2404_03905/Spectrum.lean) | $A_\alpha$-equienergetic, $A_\alpha$-borderenergetic, and $A_\alpha$-hyperenergetic predicates (Section 1) and exact $A_\alpha$-characteristic polynomials, spectra, and energies for $M(G)$, $C(G)$ (including $C(K_p)$), and $\mathrm{Spl}_m(G)$ |
| [`SecondarySpectrum.lean`](Papers/arxiv_2404_03905/SecondarySpectrum.lean) | Exact $A_\alpha$-characteristic polynomials, spectra, and energies for $\Lambda(G)$, $D_2[G]$, $\mathrm{Ebd}(G)$, $D_m(G)$, $L^{k+1}(G)$, bipartite double cover $D(G)$, and $D^m(G)$ |
| [`Observations.lean`](Papers/arxiv_2404_03905/Observations.lean) | Borderenergetic comparison theorems, $2p$-vertex spectral counts, exact spectra and energies of $K_{p,p}$, $K_{3,3}$, $C_4$, $C_5$, and $C_6$, Observations 1–5, positive high-$\alpha$ threshold and sufficient $[3/5, 1)$ interval theorems for Observation 6, and exact closed-form expressions for all 27 Table 1 benchmark curves (3 complete-graph baselines and 24 unary-operation rows) |
| [`BoundaryExamples.lean`](Papers/arxiv_2404_03905/BoundaryExamples.lean) | Connected finite-graph witnesses (non-regular borderenergetic $K_2 \nabla (K_3 \oplus K_3)$, non-regular $P_3$, and regular graphs $C_4, K_3, K_4$) witnessing boundary conditions and algebraic discrepancies in `## Formalization Notes` |

## Scope

- **Scope note on Table 1**: `Observations.lean` proves exact closed-form symbolic $A_\alpha$-energy formulas for every family and row in Table 1 (`K_8`, `K_{10}`, `K_{12}`, and `Spl`, `Λ`, `D_2[·]`, `Ebd`, `D_2`, `D` applied to `C_4`, `C_5`, `C_6`, and `K_{3,3}`), rather than floating-point 4-decimal MATLAB table printouts.
- **Discrepancies in the source text**: Nine mathematical typos and missing regularity/degree/threshold hypotheses in `arXiv:2404.03905v1` are documented with compiling counterexamples and amended statements in `## Formalization Notes`.
