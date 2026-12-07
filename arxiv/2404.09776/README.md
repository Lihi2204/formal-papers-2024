# A cut-and-project perspective for linearized Bregman iterations (`arXiv:2404.09776`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Yu-Hong Dai, Kangkang Deng, and Hui Zhang, *"A cut-and-project perspective for linearized Bregman iterations"* (`arXiv:2404.09776`; *IMA Journal of Numerical Analysis*, DOI `https://doi.org/10.1093/imanum/drag022`), derived from `N-LBreI.tex`.

All definitions and theorems live inside `namespace Papers.arxiv_2404_09776` on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers, and every proof is verified **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero extra axioms. Five compiled statement discrepancies in `N-LBreI.tex` are accompanied by compiling genuine-carrier counterexamples and adjusted formulations in `## Formalization Notes`.

### Scope Boundary
- **Formalized**: All compiled mathematical definitions, algorithms, intermediate lemmas, propositions, theorems, corollaries, and projection/noise identities across Sections 1–4 and the theoretical formulations of Section 5 (equations (5.1)–(5.2), the split-feasibility and $\ell_2$/$\ell_\infty$ noise-projection formulations at `N-LBreI.tex:974–1028`, and the non-optimality counterexample described at `N-LBreI.tex:675, 1007`).
- **Out of theorem scope**: Section 5 empirical benchmark plots (Figures `least`, `least1`, `least-l2-1`, `least-l2-2`, `least-linf`), the heuristic dynamic Barzilai–Borwein-like step-size formula (`N-LBreI.tex:897`), and comparison runs of the primal-dual baseline (`N-LBreI.tex:900–916`) are numerical illustrations without theoretical theorem claims. The uncompiled commented-out $\ell_1$-noise subsection (`N-LBreI.tex:1041–1059`) is outside the compiled paper.
- **Minor notation notes (statements unaffected)**: At `N-LBreI.tex:579`, the proof of Theorem 4.1 writes the constant $\mu / (2 L^2)$ in both step-size regimes, whereas for constant step size $c \in (0, 2\mu/L)$ the exact coefficient from (3.19) is $c/L - c^2/(2\mu) > 0$; at `N-LBreI.tex:603`, $\mathcal{A}$ is a notation typo for $\mathcal{R}(A)$; at `N-LBreI.tex:1025`, $\|y - b\|_\infty$ omits the superscript $\sigma$ on $b^\sigma$ used at `N-LBreI.tex:994` and in the $\ell_\infty$ noise-projection formula.

## Formalization Notes

This document records verified mathematical discrepancies between compiled statements in `N-LBreI.tex` (`arXiv:2404.09776`) and the corresponding inequalities under the paper's standing assumptions. Each discrepancy is accompanied by a compiling genuine-carrier counterexample and its adjusted formulation in `namespace Papers.arxiv_2404_09776` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Dual Solution Interval in Theorem 3.1

- **Compiled source**: `N-LBreI.tex:424–425` (Theorem 3.1), `N-LBreI.tex:440–444` (3.15), and `N-LBreI.tex:465`.
- **Note**: The theorem asserts that any exact dual solution $\hat{t}_k$ to (3.10) lies in $(0, \mu / L]$ and that $(0, \mu / L]$ is the set of dual solutions. In (3.15) (L440), the proof applies $(1/\mu)$-Lipschitz continuity of $\nabla\omega^*$ (Lemma 2.1) in the lower-bound direction $\langle u - v, \nabla\omega^*(u) - \nabla\omega^*(v)\rangle \ge \frac{1}{\mu}\|u - v\|^2$; however, $(1/\mu)$-Lipschitz continuity of $\nabla\omega^*$ (equivalently $(1/\mu)$-cocoercivity) implies the reverse upper bound $\|\nabla\omega^*(u) - \nabla\omega^*(v)\| \le \frac{1}{\mu}\|u - v\|$, yielding $\hat{t}_k \ge \mu / L$ instead. Consequently, any dual solution satisfies $\hat{t}_k \in [\mu / L, \infty)$, and the second part (3.13) holds for $\tilde{t}_k \in (0, \mu / L]$ only at the boundary $\tilde{t}_k = \mu / L$. In Lemma 3.1 (`N-LBreI.tex:518–534`), (3.18) still holds for every exact dual solution by directly evaluating the dual objective at $t = \mu / L$.
- **Lean counterexample**: `Papers.arxiv_2404_09776.exists_dualSol_not_mem_Ioc_div` (`Papers/arxiv_2404_09776/HalfspaceProjection.lean`), taking $\omega(u) = \frac{1}{2}u^2 + \frac{1}{4}u^4$ ($\mu = 1$ sharp), $f(u) = \frac{1}{2}u^2$ ($L = 1$ sharp), $x = 1$, $x^* = 2$, and $\nabla f(1) = 1 \neq 0$, whose unique dual solution is $\hat{t} = 2 \notin (0, 1]$.
- **Formalization**: `div_le_of_isDualSol` and `theo_projection` (`Papers/arxiv_2404_09776/HalfspaceProjection.lean`) prove $\hat{t}_k \in \mathrm{Ici}\,(\mu / L)$.

### 2. Missing Square on $\nu$ in Theorem 4.3, (4.11)

- **Compiled source**: `N-LBreI.tex:685–687` (Theorem 4.3, (4.11)).
- **Note**: In the definition of $h(\tau)$, line 687 prints $h(\tau) = \frac{\tau(2\mu - L\tau)\mu}{4\nu\cdot c(x_0)}$ with $\nu$ instead of $\nu^2$ in the denominator, whereas lines 738 and 753 of the proof correctly derive the factor $\nu^{-2}$, i.e., $h(\tau) = \frac{\tau(2\mu - L\tau)\mu}{4\nu^2\cdot c(x_0)}$.
- **Lean counterexample**: `Papers.arxiv_2404_09776.exists_sublinear_smooth_erratum_counterexample` (`Papers/arxiv_2404_09776/RatesAndLinear.lean`), taking $\omega(u) = 5u^2$ ($\mu = \nu = 10$), $f(u) = \frac{1}{2}u^2$ ($L = 1$), $t_k = 1 \in (0, 20)$, $x_0 = 1$, $x_0^* = 10$, where $c(x_0) = 5$ and $f(x_1) - \bar{f} = 81/200 > 20/59$ (the bound produced by $4\nu c(x_0)$).
- **Formalization**: `quadSublinearRate`, `thrate_sublinear_smooth`, and `thrate` (`Papers/arxiv_2404_09776/RatesAndLinear.lean`) use the corrected denominator $4\nu^2 c(x_0)$.

### 3. Missing Exponent in $\omega(x) = \lambda\|x\|_1 + \frac{1}{2}\|x\|_2$

- **Compiled source**: `N-LBreI.tex:641` (Corollary 4.1) and `N-LBreI.tex:667` (Section 4.2).
- **Note**: Both lines print $\omega(x) = \lambda\|x\|_1 + \frac{1}{2}\|x\|_2$ without squaring $\|x\|_2$ (unlike (1.1) at L103, (1.2) at L122, L313, L495, Lemma 4.2 at L828, and Section 5). Without the square, $\omega_0$ is positively homogeneous of degree $1$, is not strongly convex for any $\mu > 0$, has $\omega_0^*(x^*) = +\infty$ outside a compact box, and no longer satisfies $\omega^*(x^*) = \frac{1}{2}\|\mathcal{S}_\lambda(x^*)\|^2$ (`N-LBreI.tex:658`).
- **Lean counterexample**: `Papers.arxiv_2404_09776.exists_l1HalfNorm_erratum_counterexample` (`Papers/arxiv_2404_09776/ErrataCounterexamples.lean`), showing on `EuclideanSpace ℝ (Fin 1)` that $\omega_0(x) = |x_0| + \frac{1}{2}\|x\|_2$ fails `StrongConvexOn Set.univ μ ω₀` for all $\mu > 0$ and satisfies $\omega_0^*(2) = \top \neq \frac{1}{2}\|\mathcal{S}_1(2)\|^2 = \frac{1}{2}$.
- **Formalization**: `l1HalfSqNorm`, `strongConvexOn_l1HalfSqNorm`, `fenchelConj_l1HalfSqNorm`, and `coro001` (`Papers/arxiv_2404_09776/SparseL1Setup.lean`) use $\omega(x) = \lambda\|x\|_1 + \frac{1}{2}\|x\|_2^2$.

### 4. `min` Instead of `max` in Componentwise Soft Shrinkage

- **Compiled source**: `N-LBreI.tex:110` (Section 1) and `N-LBreI.tex:648` (Corollary 4.1).
- **Note**: Both lines write $\mathcal{S}_\lambda(x) = \min(|x| - \lambda, 0)\mathrm{sign}(x)$ instead of $\max(|x| - \lambda, 0)\mathrm{sign}(x)$. The $\min$ expression vanishes for $|x| \ge \lambda$ and reverses sign inside $(-\lambda, \lambda) \setminus \{0\}$, contradicting $\nabla\omega^*(x^*) = \mathcal{S}_\lambda(x^*)$ (`N-LBreI.tex:658`).
- **Lean counterexample**: `Papers.arxiv_2404_09776.exists_softThreshold_min_erratum_counterexample` (`Papers/arxiv_2404_09776/ErrataCounterexamples.lean`), showing at $\lambda = 1$ that $s_{\mathrm{bad}}(2) = 0 \neq 1 = \mathcal{S}_1(2) = (\omega_1^*)'(2)$ and $s_{\mathrm{bad}}(1/2) = -1/2 \neq 0 = \mathcal{S}_1(1/2)$ for $\omega_1(x) = |x| + \frac{1}{2}x^2$.
- **Formalization**: `SparseL1Setup.lean` and `SparseL1LinearRate.lean` use `EuclideanSpace.softThreshold` (`max(|u| - \lambda, 0) sign(u)`).

### 5. Range Restriction in Corollary 4.2 and (4.23)

- **Compiled source**: `N-LBreI.tex:836–862` (Corollary 4.2), referencing (4.23) (`N-LBreI.tex:775–780`).
- **Note**: Corollary 4.2 states unconditionally that $f(x) = \frac{1}{2}\|Ax - b\|^2$ satisfies the global Bregman distance growth condition (4.23) with constant $\frac{\eta}{2\tau L^2}$ (quantified over all $(x, x^*)$ with $x^* \in \partial\omega(x)$). However, the proof (`N-LBreI.tex:847–860`) invokes Lemma 4.2, which requires $x^* \in \partial\omega(x) \cap \mathcal{R}(A^T)$. Along trajectories of (4.6) initialized at $x_0^* = 0 \in \mathcal{R}(A^T)$, every iterate satisfies $x_k^* \in \mathcal{R}(A^T)$, so linear convergence ((4.31)) holds (and moreover the assumption $A^T b \neq 0$ is unnecessary because $A^T A x = A^T b$ is always consistent). Outside $\mathcal{R}(A^T)$, unrestricted (4.23) can fail even when $A \neq 0$ and $A^T b \neq 0$.
- **Lean counterexample**: `Papers.arxiv_2404_09776.exists_coro002_unrestricted_bregmanGrowth_counterexample` (`Papers/arxiv_2404_09776/ErrataCounterexamples.lean`), taking $A(x_0, x_1) = x_0 + 10 x_1$, $b = 20$ ($A \neq 0$, $A^T b \neq 0$), $\lambda = 10$, $L = \eta = 101$, $\tau = 21/20200$: all hypotheses of Lemma 4.2 and Corollary 4.2 hold alongside `HasBregmanGrowthOn ω f (Set.range A.adjoint) (η / (2 * τ * L ^ 2))`, yet `HasBregmanGrowth ω f (η / (2 * τ * L ^ 2))` fails at $x = (10, 0)$, $x^* = (20, -10) \in \partial\omega(x)$.
- **Formalization**: `HasBregmanGrowthOn` and `linconv_of_hasBregmanGrowthOn` (`RatesAndLinear.lean`), together with `hasBregmanGrowthOn_leastSquaresObj_range_adjoint`, `coro002_general`, and `coro002` (`SparseL1LinearRate.lean`), state and prove the range-restricted Bregman growth condition and linear convergence along every (4.6) trajectory.

## Source & Attribution

- **Title**: *A cut-and-project perspective for linearized Bregman iterations*
- **Author(s)**: Yu-Hong Dai, Kangkang Deng, Hui Zhang
- **Copyright**: Copyright © 2024 Yu-Hong Dai, Kangkang Deng, Hui Zhang (`arXiv:2404.09776` preprint; published 2026 in *IMA Journal of Numerical Analysis*, retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.09776 (`arXiv:2404.09776v1`); DOI: https://doi.org/10.1093/imanum/drag022; IMA Journal of Numerical Analysis
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

| Module | Mathematical Content |
|:--- |:--- |
| `Papers/arxiv_2404_09776.lean` | Root umbrella re-exporting all 9 submodules |
| `Papers/arxiv_2404_09776/ConvexBregman.lean` | Sec. 2 convex analysis, Fenchel conjugate smoothness (Lemma 2.1), Bregman distance (Lemma 2.2), and Bregman projection (Definition 2.6, Lemma 2.3) |
| `Papers/arxiv_2404_09776/HalfspaceProjection.lean` | Sec. 3.1–3.2 bilevel problem ((3.3)), cutting halfspaces, primal–dual KKT system ((3.5)–(3.11)), Theorem 3.1, and dual-step counterexample |
| `Papers/arxiv_2404_09776/AlgorithmDescent.lean` | Sec. 3.3 Algorithm 1, exact dual step trajectories, and basic descent Lemma 3.1 ((3.18), (3.19)) |
| `Papers/arxiv_2404_09776/Convergence.lean` | Sec. 4.1–4.2 subgradient stability (Lemma 4.1), feasible convergence (Theorem 4.1), and outer-optimal convergence (Theorem 4.2) |
| `Papers/arxiv_2404_09776/RatesAndLinear.lean` | Sec. 4.3 sublinear and linear rates (Theorem 4.3, (4.23), (4.24), Theorem 4.4) and (4.11) counterexample |
| `Papers/arxiv_2404_09776/SparseL1Setup.lean` | Elastic-net regularization, soft-thresholding conjugate gradient, least-squares bilevel problem ((1.1), (1.2)), Corollary 4.1, and concrete witness |
| `Papers/arxiv_2404_09776/SplitFeasibility.lean` | Single- and multi-set split feasibility ((1.3) and split-feasibility formulations), $\ell_2$/$\ell_\infty$ projections (Section 5.2), and surjective non-optimality counterexample |
| `Papers/arxiv_2404_09776/SparseL1LinearRate.lean` | Bregman error bound (Lemma 4.2), least-squares quadratic growth, repaired Corollary 4.2, and elastic-net split feasibility (4.9) |
| `Papers/arxiv_2404_09776/ErrataCounterexamples.lean` | Explicit genuine-carrier counterexamples for unsquared $\omega_0$, `min` shrinkage, and unrestricted `HasBregmanGrowth` in Corollary 4.2 |

## Source-to-Lean Correspondence

All declarations below reside in `namespace Papers.arxiv_2404_09776`.

### Section 2: Preliminaries (`N-LBreI.tex:172–286`)
- **Convexity, strong convexity, strict convexity** (Definition 2.1, L180–193): canonical `Mathlib` `ConvexOn`, `StrongConvexOn`, `StrictConvexOn`.
- **Subdifferential & subgradient inequality (2.1)** (L195–205): `bregmanSubdiff`, `strongConvexOn_add_inner_add_half_le_of_mem_subdiff`.
- **Fenchel conjugate** (L208–211): `fenchelConj`.
- **Gradient Lipschitz continuity** (Definition 2.4, L214–219): `IsGradientLipschitz`.
- **Conjugate smoothness and Fenchel–Young reciprocity (Lemma 2.1)** (L223–230): `isGradientLipschitz_fenchelConj_of_strongConvexOn`, `fenchelYoung_tfae_of_strongConvexOn`, `eq_gradient_fenchelConj_of_mem_bregmanSubdiff`, `mem_bregmanSubdiff_gradient_fenchelConj`.
- **Bregman distance (2.2) and Lemma 2.2 ((2.3)–(2.5))** (L235–267): `bregmanDist`, `bregmanDist_three_point`, `bregmanDist_eq_dual`, `bregmanDist_ge_half_mul_norm_sq`.
- **Bregman projection (Definition 2.6, (2.7)) and Lemma 2.3 ((2.8), (2.9))** (L270–286): `IsBregmanProj`, `AdmissibleSubgrad`, `existsUnique_bregmanProj`, `bregmanProj`, `isBregmanProj_iff_exists_variational`, `isBregmanProj_iff_exists_bregman_descent`.

### Section 3: The Proposed Algorithmic Framework (`N-LBreI.tex:288–535`)
- **Bilevel problem (3.1)–(3.3)** (L289–313): `optSet`, `optVal`, `IsBilevelSol`, `existsUnique_bilevelSol`, `bilevelSol`.
- **Baillon–Haddad & cutting halfspaces (3.4)** (L321–352): `cuttingHalfSpace`, `dualBeta`, `baillon_haddad_of_isGradientLipschitz`, `optSet_subset_cuttingHalfSpace`, `notMem_cuttingHalfSpace_self`.
- **Primal–dual reformulation (3.5)–(3.10) and KKT (3.11)** (L348–419): `dualObj`, `IsDualSol`, `IsKKTSol`, `weak_duality_cuttingHalfSpace`, `exists_dualMin_Ioi`, `strong_duality_of_isDualSol`, `isBregmanProj_and_isDualSol_iff_isKKTSol`.
- **Theorem 3.1 ((3.12), (3.13))** (L420–466): `div_le_of_isDualSol`, `bregmanProj_cuttingHalfSpace_eq_of_isDualSol`, `eq_bregmanProj_cuttingHalfSpace_of_mem_hyperplane`, `theo_projection`; dual-range counterexample `exists_dualSol_not_mem_Ioc_div` (see `## Formalization Notes`).
- **Algorithm 1 ((3.17))** (L476–493): `IsCutProjectSeq`, `IsExactDualStepSeq`, `bregmanProj_eq_succ_of_isDualSol`, `bregmanProj_eq_succ_of_isExactDualStepSeq`, `exactDualStepSeq`, `exists_isCutProjectSeq_exactDualStep`.
- **Basic descent Lemma 3.1 ((3.18), (3.19))** (L498–535): `bregmanDist_succ_le_of_isDualSol_or_eq`, `bregmanDist_succ_le_of_step_mem_Ioc`, `lembasic`, `antitone_bregmanDist_of_mem_optSet`.

### Section 4: Convergence Analysis (`N-LBreI.tex:537–865`)
- **Lemma 4.1** (L539–561): `exists_norm_le_bregmanSubdiff_of_tendsto`, `lemmon_eq`, `lemmon`, `lemmon_of_isCutProjectSeq`.
- **Theorem 4.1** (L563–581): `convinner_of_descent`, `convinner`.
- **Theorem 4.2 ((4.3)–(4.5))** (L585–635): `apply_eq_of_mem_optSet`, `mainth1_comp`, `mainth1`.
- **Elastic-net / Basis Pursuit & Corollary 4.1 ((1.1), (1.2), (4.6), (4.7))** (L102–126, L636–659): `l1HalfSqNorm`, `strongConvexOn_l1HalfSqNorm`, `gradient_fenchelConj_l1HalfSqNorm`, `fenchelConj_l1HalfSqNorm`, `leastSquaresInner`, `leastSquaresObj`, `IsLBreISeq`, `isLBreISeq_iff_isCutProjectSeq`, `dualObj_leastSquaresObj_norm_comp_adjoint_eq`, `exists_isLBreISeq_exactDualStep`, `coro001`, `bilevelSol_leastSquaresObj_of_mem_range`, `exists_nontrivial_coro001_witness`; counterexamples `exists_l1HalfNorm_erratum_counterexample` and `exists_softThreshold_min_erratum_counterexample` (see `## Formalization Notes`).
- **Split feasibility theory & (4.9) ((1.3), (4.8), (4.9))** (L127–131, L313, L661–676): `halfSqInfDist`, `splitFeasSingleObj`, `splitFeasSumObj`, `optSet_splitFeasSumObj_eq_iInter`, `convinner_splitFeasSingleObj`, `thrate_splitFeasSingleObj`, `IsSplitFeasLBreISeq`, `convinner_splitFeasLBreISeq`, `thrate_splitFeasLBreISeq`, plus surjective non-optimality counterexamples `exists_surjective_splitFeas_not_tendsto_bilevelSol` and `exists_surjective_splitFeasLBreISeq_not_tendsto_bilevelSol`.
- **Sublinear & monotonicity rates Theorem 4.3 ((4.10), (4.11))** (L678–768): `infBregmanDist`, `quadSublinearRate`, `thrate_antitone`, `thrate_sublinear`, `thrate_sublinear_smooth`, `thrate`; denominator counterexample `exists_sublinear_smooth_erratum_counterexample` (see `## Formalization Notes`).
- **Growth definitions (4.23), (4.24) & Theorem 4.4 ((4.25))** (L775–823): `HasBregmanGrowth`, `HasBregmanGrowthOn`, `HasQuadraticGrowth`, `hasQuadraticGrowth_of_hasBregmanGrowth`, `pl_ineq_of_hasQuadraticGrowth`, `linconv_of_trajectory_bregmanGrowth`, `linconv_of_hasBregmanGrowthOn`, `mainth01`, `tendsto_infDist_optSet_of_hasBregmanGrowth`.
- **Lemma 4.2 ((4.30)) & repaired Corollary 4.2 ((4.31)–(4.33))** (L827–865): `lemmore1`, `exists_hasQuadraticGrowth_leastSquaresObj`, `hasBregmanGrowthOn_leastSquaresObj_range_adjoint`, `coro002_general`, `coro002`; counterexample `exists_coro002_unrestricted_bregmanGrowth_counterexample` (see `## Formalization Notes`).

### Section 5: Theoretical Formulations and Noise Projections (`N-LBreI.tex:866–1040`)
- **Split feasibility noise projections (Section 5.2, L974–1028)**: `sub_metricProj_closedBall_eq`, `splitFeasL2NoiseResidual`, `sub_metricProj_linfBall_eq`, `splitFeasLInfNoiseResidual`.

## Verification

Every module compiles cleanly and is verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
