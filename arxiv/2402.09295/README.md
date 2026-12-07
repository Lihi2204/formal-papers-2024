# Analysis of an Adaptive Safeguarded Newton-Anderson Algorithm of Depth One with Applications to Fluid Problems (`arXiv:2402.09295`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory in Matt Dallas, Sara Pollock, and Leo G. Rebholz, *Analysis of an Adaptive Safeguarded Newton-Anderson Algorithm of Depth One with Applications to Fluid Problems* (`arXiv:2402.09295`, compiled source `DaPoRe24_ACSE.tex`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record mathematical statement discrepancies identified while formalizing Matt Dallas, Sara Pollock, and Leo G. Rebholz, *Analysis of an Adaptive Safeguarded Newton-Anderson Algorithm of Depth One with Applications to Fluid Problems* (`arXiv:2402.09295`, compiled source `DaPoRe24_ACSE.tex`).

### 1. Proposition 2.1 (`prop:localquad`, Equation `eq:quadbound`, `DaPoRe24_ACSE.tex:497-547`)

- **Statement in source**: For $f \in C^3$, $\dim N = 1$, $\hat{D}$ nonsingular, and arbitrary $x_k, x_{k-1} \in \hat{W}$ such that $x_{k+1} = (x_k + w_{k+1})^\alpha$ is well-defined, $P_N w_{k+1} \ne P_N w_k$, and $|1 - \gamma_{k+1}|\|P_N e_k\| \ne |\gamma_{k+1}|\|P_N e_{k-1}\| \ne 0$, for sufficiently small $\hat{\sigma} > 0$ and $\hat{\rho} > 0$ there exists $C = C(\hat{\sigma}, \hat{\rho})$ with
  $$\|P_N e_{k+1}\| \le C \max\{|1 - \hat{\gamma}|, |\hat{\gamma}|\} \max\{\|e_k\|^2, \|e_{k-1}\|^2\}.$$
- **Note**: In the proof (`DaPoRe24_ACSE.tex:531-532`), the step
  $$\|P_R w_{k+1} - \hat{\gamma} P_R(w_{k+1} - w_k)\| \le c \max\{|1 - \hat{\gamma}|, |\hat{\gamma}|\} \max\{\|e_k\|^2, \|e_{k-1}\|^2\}$$
  treats $P_R w_j$ as $O(\|e_j\|^2)$ for arbitrary $x_j \in \hat{W}$. However, $w_j = (x_{j-1} + w_j - x^*) - e_{j-1}$, so $P_R w_{k+1} = P_R(x_k + w_{k+1} - x^*) - P_R e_k$. While $\|P_R(x_k + w_{k+1} - x^*)\| = O(\|e_k\|^2)$, for a general point $x_k \in \hat{W}$ the range error $P_R e_k$ only satisfies $\|P_R e_k\| < \hat{\sigma}\|P_N e_k\| = O(\|e_k\|)$, not $O(\|e_k\|^2)$. In addition, bounding the remainder term in $P_N e_{k+1}$ in terms of $\|(1 - \gamma_{k+1}) P_N e_k + \gamma_{k+1} P_N e_{k-1}\|$ requires a uniform lower bound on the non-cancellation ratio rather than merely $|1 - \gamma_{k+1}|\|P_N e_k\| \ne |\gamma_{k+1}|\|P_N e_{k-1}\|$.
- **Compiling counterexample**: `Papers.arxiv_2402_09295.proposition_localquad_counterexample` in `Papers/arxiv-2402.09295/PropositionLocalQuad.lean`. On $E = \mathbb{R}^2$ (`EuclideanSpace ℝ (Fin 2)`) with $f(x, y) = (x^2 + xy, y)$ and $x^* = (0, 0)$ (so $f \in C^\infty$, $f(x^*) = 0$, $N = \mathbb{R} \times \{0\}$, $R = \{0\} \times \mathbb{R} \perp N$, $\dim N = 1$, and $\hat{D}(1, 0) = 2 I_N$ is invertible), for every $\hat{\rho} > 0$, $\hat{\sigma} > 0$, and $C > 0$, setting $c_\sigma = \min\{\hat{\sigma}/2, 1/10\}$, $p_1 = (2 + c_\sigma)^{-1}$, $x_1 = (\varepsilon, c_\sigma\varepsilon) \in \hat{W}$, and $x_0 = (2(p_1 + c_\sigma^2(2 + c_\sigma))\varepsilon, 0) \in \hat{W}$ with sufficiently small $\varepsilon > 0$ satisfies $P_N w_2 \ne P_N w_1$, $|1 - \gamma|\|P_N e_1\| \ne |\gamma|\|P_N e_0\|$, and the non-cancellation bound with constant $M_0 = 10$, yet $\gamma = 0$ and $\|P_N e_2\| = (1 - p_1)\varepsilon > \frac{1}{2}\varepsilon$, whereas $C \max\{|1 - \hat{\gamma}|, |\hat{\gamma}|\} \max\{\|e_1\|^2, \|e_0\|^2\} = O(\varepsilon^2)$.
- **Formalized repairs**:
  - `Papers.arxiv_2402_09295.proposition_localquad_sharp` retains the exact linear and ratio range contributions $\|P_R e_j\| + \|P_R e_j\|^2 / \|P_N e_j\|$ ($j \in \{k, k-1\}$) for arbitrary points $x_k, x_{k-1} \in \hat{W}$.
  - `Papers.arxiv_2402_09295.proposition_localquad_of_range_sq` recovers the quadratic bound (`eq:quadbound`) verbatim under the quadratic range-component bound $\|P_R e_j\| \le M_R \|e_j\|^2$ ($j \in \{k, k-1\}$), which is satisfied automatically along Newton and safeguarded Newton-Anderson trajectories inside $\hat{W}$ (`singular_newton_step_expansion`, `theorem_convergence_chap3`).

### 2. Theorem 3.1 (`thm:convergence-chap3`, `DaPoRe24_ACSE.tex:720-738`)

- **Quantifier order for $\hat{\sigma}$ and $\hat{\rho}$ (`DaPoRe24_ACSE.tex:724-725`)**: The theorem states "If $x_0$ is chosen so that $\sigma_0 < \hat{\sigma}$ and $\|e_0\| < \hat{\rho}$, for sufficiently small $\hat{\sigma}$ and $\hat{\rho}$..." without specifying that $\hat{\rho}$ must be chosen depending on $\hat{\sigma}$. On $f(x_1, x_2) = (x_1^2, x_2 + x_1^3)$ at $x^* = (0, 0)$ starting from $x_0 = (\delta, 0)$ (so $\sigma_0 = 0 < \hat{\sigma}$), a single Newton step gives $x_1 = (\delta/2, \delta^3/2)$ with $\sigma_1 = \delta^2$, which leaves $\hat{W}$ whenever $\hat{\sigma} < \delta^2$. In `Papers.arxiv_2402_09295.theorem_convergence_chap3` (`Papers/arxiv-2402.09295/SingularConvergence.lean`), $\sigma_0 > 0$ is chosen first and $\rho_0 > 0$ is chosen as a function of $\hat{\sigma} \in (0, \sigma_0]$ (specifically $\hat{\rho} \le \hat{\sigma} / (K_\sigma + 1)$).
- **Cone inclusion $W_{k+1} \subset W_0$ (`DaPoRe24_ACSE.tex:727`)**: The theorem writes $W_{k+1} \subset W_0$ for all $k \ge 0$, where $W_k = B_{\|e_k\|}(x^*) \cap \{x : \|P_R(x - x^*)\| < \sigma_k \|P_N(x - x^*)\|\}$ and $\sigma_k = \|P_R e_k\| / \|P_N e_k\|$. When $x_0 - x^* \in N \setminus \{0\}$ (so $\sigma_0 = 0$) and $P_R e_1 \ne 0$ (so $\sigma_1 > 0$), $W_0 = \emptyset$ whereas $W_1 \ne \emptyset$ (and more generally $W_{k+1} \subset W_0$ requires $\sigma_{k+1} \le \sigma_0$). In `theorem_convergence_chap3`, we prove $\|e_{k+1}\| < \|e_0\|$, $\sigma_{k+1} \le K_\sigma \|e_0\| < \hat{\sigma}$, and $W_{k+1} \subset \hat{W}$ unconditionally for all $k \ge 0$, while `Papers.arxiv_2402_09295.iterCone_subset_iterCone_zero` proves $W_{k+1} \subset W_0$ whenever $\|e_{k+1}\| < \|e_0\|$ and $\sigma_{k+1} \le \sigma_0$ (in particular, whenever $\sigma_0 > 0$ and $\|e_0\| \le \sigma_0 / K_\sigma$).

### 3. Lemma 3.1 (`lem:gammabound`, Equation `eq:gammabound2`, `DaPoRe24_ACSE.tex:776-826`)

- **Boundary branch $\gamma_{k+1} = 0$ or $\gamma_{k+1} \ge 1$ (`DaPoRe24_ACSE.tex:790-793`)**: Lemma 3.1 states equality $|\lambda_{k+1}\gamma_{k+1}| = \beta_{k+1} / (1 + \mathrm{sign}(\gamma_{k+1})\beta_{k+1})$ whenever $\lambda_{k+1} < 1$. However, when $\gamma_{k+1} = 0$ or $\gamma_{k+1} \ge 1$, Algorithm 6 sets $\lambda_{k+1} = 0 < 1$, giving $|\lambda_{k+1}\gamma_{k+1}| = 0 < \beta_{k+1} / (1 + \mathrm{sign}(\gamma_{k+1})\beta_{k+1})$ whenever $\beta_{k+1} > 0$, so equality fails in that branch and only $\le$ holds unconditionally. In `SafeguardAlgebra.lean` and `NonsingularCase.lean`, `lemma_gamma_bound_of_lt_one` and `lemma_gammabound_lt_one_eq` include the hypothesis $\gamma_{k+1} \ne 0 \land \gamma_{k+1} < 1$ for equality, while `lemma_gammabound_lt_one`, `lemma_gamma_bound_le`, and `lemma_gammabound_unified` prove the unconditional $\le$ bound for all $\gamma_{k+1} \in \mathbb{R}$.

## Source & Attribution

- **Title**: *Analysis of an Adaptive Safeguarded Newton-Anderson Algorithm of Depth One with Applications to Fluid Problems*
- **Author(s)**: Matt Dallas, Sara Pollock, Leo G. Rebholz
- **Copyright**: Copyright © 2024 Matt Dallas, Sara Pollock, Leo G. Rebholz (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.09295 (`arXiv:2402.09295v2`); arXiv math.NA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized content**: Every compiled algorithm (Algorithms 1–7), equation, adaptive safeguarding criterion (Criteria 3.1), lemma (Lemma 3.1), proposition (Proposition 2.1), theorem (Theorems 3.1 and 3.2), and corollary (Corollary 3.1) in Sections 1–3 (`DaPoRe24_ACSE.tex:116-895`), together with concrete non-vacuity witnesses on `EuclideanSpace ℝ (Fin 2)` for both the nonsingular and singular convergence regimes.
- **Axomatics**: Proved completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero extra axioms.
- **Experimental section**: Section 4 (`DaPoRe24_ACSE.tex:896-1540`) consists exclusively of GNU Octave finite-element numerical experiments on Navier–Stokes channel flow and Rayleigh–Bénard convection and contains no formal mathematical theorem statements.
- **Statement discrepancies**: Two subtle statement issues in Proposition 2.1 and Theorem 3.1 are documented with a compiling counterexample and adjusted formulations in `## Formalization Notes`.

## Source Correspondence

| Source Item (`DaPoRe24_ACSE.tex`) | Lean Declaration(s) (`Papers.arxiv_2402_09295`) | Module |
|:--- |:--- |:--- |
| Algorithm 1 (`alg:newt`, L153–163) | `newtonStep`, `newtonNext`, `IsNewtonSeq` | `Defs.lean` |
| Algorithm 2 (`alg:na1`, L250–261) | `na1Gamma`, `na1Step`, `IsNA1Seq` | `Defs.lean` |
| Algorithm 3 (`alg:nam`, L264–279) | `naDepthDiffSum`, `naDepthStepDiffSum`, `IsNADepthMinimizer`, `IsNADepthSeq`, `isNADepthSeq_one_iff_isNA1Seq` | `Defs.lean`, `SafeguardAlgebra.lean` |
| Equation (`eq:opgain`, L394–396) | `optGain`, `dampedOptGain`, `optGain_na1Gamma_le_one`, `dampedOptGain_le_one_of_mem_Icc` | `Defs.lean`, `SafeguardAlgebra.lean` |
| Algorithm 4 (`alg:gsg-og`, L404–416) | `gammaSafeguardFactor`, `gammaSafeguardStep`, `abs_gammaSafeguardFactor_mul_le` | `Defs.lean`, `SafeguardAlgebra.lean` |
| Algorithm 5 (`alg:gsgna`, L418–437) | `IsGammaNASeq` | `Defs.lean` |
| Singular setup & 2-regularity (L374–391, L458–496) | `nullSubspace`, `rangeSubspace`, `nullProj`, `rangeProj`, `singularCone`, `twoRegularOp`, `twoRegularNullOp`, `singular_jacobian_invertible`, `singular_newton_step_expansion` | `Defs.lean`, `SingularDecomposition.lean`, `SingularJacobian.lean`, `SingularExpansion.lean` |
| Proposition 2.1 (`prop:localquad`, `eq:quadbound`, L497–547) | `proposition_localquad_sharp`, `proposition_localquad_of_range_sq`, `proposition_localquad_counterexample` | `PropositionLocalQuad.lean` |
| Criteria 3.1 (`criteria`, L615–625) | `SatisfiesAdaptiveCriteria`, `adaptiveTol_satisfiesAdaptiveCriteria` | `Defs.lean`, `SafeguardAlgebra.lean` |
| Algorithm 6 (`alg:adapgsg`, L657–670) | `stepNormRatio`, `adaptiveTol`, `adaptiveBeta`, `adaptiveGammaSafeguardFactor`, `adaptiveGammaSafeguardStep` | `Defs.lean` |
| Algorithm 7 (`alg:adapgsgna`, L672–694) | `IsAdaptiveGammaNASeq` | `Defs.lean` |
| Theorem 3.1 (`thm:convergence-chap3`, `range-bd-main-chap3`, `null-rate-of-convergence-main-chap3`, L720–738) | `theorem_convergence_chap3`, `iterCone_subset_iterCone_zero`, `exists_singular_convergence_witness` | `SingularStepEstimates.lean`, `SingularConvergence.lean` |
| Lemma 3.1 (`lem:gammabound`, `eq:gammabound1`, `eq:gammabound2`, L776–826) | `lemma_gamma_bound_of_eq_one`, `lemma_gamma_bound_of_lt_one`, `lemma_gammabound_eq_one`, `lemma_gammabound_lt_one_eq`, `lemma_gammabound_unified` | `SafeguardAlgebra.lean`, `NonsingularCase.lean` |
| Theorem 3.2 (`thm:nonsing-case`, L832–867) | `theorem_nonsing_case`, `theorem_nonsing_case_unified` | `NonsingularCase.lean` |
| Corollary 3.1 (`cor:localquad`, L873–894) | `corollary_localquad`, `exists_nonsingular_localquad_witness` | `NonsingularCase.lean` |

## Module Map

- `Papers/arxiv-2402.09295.lean`: root module re-exporting all nine sub-modules.
- `Papers/arxiv-2402.09295/Defs.lean`: iteration predicates, safeguarding maps, optimization gains, Criteria 3.1, orthogonal subspace projections, cones $\hat{W}$ and $W_k$, and the 2-regularity operator $\hat{D}$.
- `Papers/arxiv-2402.09295/SafeguardAlgebra.lean`: unified safeguarding bounds, Lemma 3.1, depth-$1$ equivalence between `NA(m)` and `NA(1)`, optimization gain bounds, and verification of Criteria 3.1.
- `Papers/arxiv-2402.09295/NonsingularCase.lean`: local nonsingular Newton bounds, Lemma 3.1, Theorem 3.2, Corollary 3.1, and a concrete non-vacuity witness on $\mathbb{R}^2$.
- `Papers/arxiv-2402.09295/SingularDecomposition.lean`: orthogonal decomposition $E = N \oplus R$, right inverse $A_R^{-1} P_R$, and invertibility and operator-norm bounds for $\hat{D}(x)$.
- `Papers/arxiv-2402.09295/SingularJacobian.lean`: block-diagonal singular preconditioner and invertibility of $f'(x)$ on $\hat{W}$.
- `Papers/arxiv-2402.09295/SingularExpansion.lean`: mixed second-order operator $T(x)$ and asymptotic expansion of $w(x)$ and $x + w(x) - x^*$ on $\hat{W}$.
- `Papers/arxiv-2402.09295/PropositionLocalQuad.lean`: Proposition 2.1 counterexample on $f(x, y) = (x^2 + xy, y)$, sharp general estimate, and quadratic bound under $\|P_R e_j\| = O(\|e_j\|^2)$.
- `Papers/arxiv-2402.09295/SingularStepEstimates.lean`: one-dimensional null-space orientation estimates and two-step cone-invariance, range-decay, and null-space contraction bounds.
- `Papers/arxiv-2402.09295/SingularConvergence.lean`: Theorem 3.1 and a concrete non-vacuity witness on $\mathbb{R}^2$.
