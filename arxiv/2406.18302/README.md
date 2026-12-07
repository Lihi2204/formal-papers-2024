# Rank of the Derivative of the Projection to Symmetrized Polydisc (`arXiv:2406.18302v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Tran Duc Anh**, *"Rank of the derivative of the projection to symmetrized polydisc"* (`arXiv:2406.18302v1`, `math.CV`, 2024).

## Formalization Notes

The notes below record four minor local formula discrepancies encountered while formalizing Tran Duc Anh, *"Rank of the derivative of the projection to symmetrized polydisc"* (`arXiv:2406.18302v1`, `main.tex`). None of these discrepancies affect Theorem 2.2.1 (`thm:main_result`) or Section 3; each is local to an intermediate calculation and repairs cleanly. All counterexamples below are proved on `spectralBall n` in [`MainResult.lean`](Papers/arxiv_2406_18302/MainResult.lean) inside `Papers.arxiv_2406_18302.ErrataCounterexamples`.

### 1. Complementary Index in the Derivative of $P_{[\varphi(\zeta)]}$ (`main.tex`, line 171)

- **Source statement** (`arXiv:2406.18302v1`, Section 2.3, line 171):
  $$P^{(k)}_{[\varphi(\zeta)]}(\lambda) = k!\,\sigma_k(\lambda I - \Phi(\zeta)).$$
- **Observation**: Because $\det(t I + A) = \sum_{j=0}^n \sigma_j(A)\,t^{n-j}$ (`det_add_smul_one_eq_sum_sigmaCoeff`), expanding $P_{[\pi(M)]}(t) = \det((t - \lambda) I + (\lambda I - M))$ around $t = \lambda$ pairs $(t - \lambda)^k$ with the complementary elementary symmetric invariant $\sigma_{n-k}(\lambda I - M)$ rather than $\sigma_k(\lambda I - M)$:
  $$P^{(k)}_{[\varphi(\zeta)]}(\lambda) = k!\,\sigma_{n-k}(\lambda I - \Phi(\zeta)) \qquad (0 \le k \le n).$$
  The subsequent order-$(n - k)$ principal-minor count for $d^\lambda_{m_\lambda - k}$ in `eq:Trao` uses order $n - k$ and therefore remains unchanged.
- **Counterexample and formalization**: `ErrataCounterexamples.erratum_line171_counterexample` (`n = 2`, $B = 0 \in \Omega_2$, $\lambda = 0$, $k = 0$, giving $P^{(0)}_{[\pi(B)]}(0) = 0 \neq 1 = 0!\,\sigma_0(0 \cdot I - B)$); repaired in `iteratedDeriv_eval_polyOfVector_symmetrizationMap` ([`JordanEstimate.lean`](Papers/arxiv_2406_18302/JordanEstimate.lean)).

### 2. Leading Monomial Term in $P_{[\varphi(\zeta)]}^{(k)}(\lambda)$ (`main.tex`, line 187)

- **Source statement** (`arXiv:2406.18302v1`, Section 2.4.1, line 187): for $v(t) = (-t^{n-1}, t^{n-2}, \dots, (-1)^n) \in \mathbb{C}^n$,
  $$P^{(k)}_{[\varphi(\zeta)]}(\lambda) = v^{(k)}(\lambda) \cdot \varphi(\zeta).$$
- **Observation**: Since $P_{[w]}(t) = t^n + \sum_{j=1}^n (-1)^j w_j t^{n-j}$ includes the monic leading term $t^n$ (corresponding to the $j = 0$ convention $\varphi_0(\zeta) = 1$), differentiating $k$ times at $t = \lambda$ gives
  $$P^{(k)}_{[\varphi(\zeta)]}(\lambda) = \left.\frac{d^k}{dt^k}(t^n)\right|_{t=\lambda} + v^{(k)}(\lambda) \cdot \varphi(\zeta).$$
  Because $\left.\frac{d^k}{dt^k}(t^n)\right|_{t=\lambda}$ is independent of $\zeta$, differentiating with respect to $\zeta$ annihilates it, so the ensuing identity $\frac{d}{d\zeta} P^{(k)}_{[\varphi(\zeta)]}(\lambda) = v^{(k)}(\lambda) \cdot \varphi'(\zeta)$ and `eq:nullspace` hold verbatim.
- **Counterexample and formalization**: `ErrataCounterexamples.erratum_line187_counterexample` (`n = 2`, $B = \frac{1}{2} I_2 \in \Omega_2$, $\lambda = \frac{1}{2}$, $k = 0$, giving $P^{(0)}_{[\pi(B)]}(1/2) = 0 \neq -1/4 = v(1/2) \cdot \pi(B)$); repaired in `eval_polyOfVector_eq_pow_add_dotProduct` and `iteratedDeriv_eval_polyOfVector` ([`ConfluentVandermonde.lean`](Papers/arxiv_2406_18302/ConfluentVandermonde.lean)).

### 3. Multiplicity Exponents in the Confluent Vandermonde Determinant (`main.tex`, lines 203 & 205)

- **Source statements** (`arXiv:2406.18302v1`, Section 2.4.1, lines 203 and 205):
  $$[v(\lambda_1), v'(\lambda_1), v(\lambda_3), \dots, v(\lambda_n)] = \pm \prod_{\substack{i < j \\ i, j \neq 3}} (\lambda_j - \lambda_i),$$
  $$[v(\lambda_1), v'(\lambda_1), \dots, v^{(k)}(\lambda_1), v(\lambda_2), \dots, v(\lambda_{n-k})] = \pm 1!\,2!\cdots k! \prod_{i < j} (\lambda_j - \lambda_i).$$
- **Observation**: In line 203, letting $\lambda_2 \to \lambda_1$ removes the index $2$ (rather than $3$) and merges $(\lambda_j - \lambda_1)(\lambda_j - \lambda_2)$ into $(\lambda_j - \lambda_1)^2$ for every $j \ge 3$. More generally, in line 205 (after reindexing the remaining nodes as $\lambda_2, \dots, \lambda_{n-k}$), coalescing $k + 1$ nodes into $\lambda_1$ raises each cross-difference $(\lambda_j - \lambda_1)$ ($2 \le j \le n - k$) to the power $k + 1$, and for general block multiplicities $r_1, \dots, r_q$ with $\sum_{p=1}^q r_p = n$, each factor $(\lambda_b - \lambda_a)$ ($a < b$) appears with exponent $r_a r_b$. Since $\lambda_a \neq \lambda_b$ for $a \neq b$, nonvanishing of the determinant and linear independence of $\{v^{(k)}(\lambda)\}$ hold unchanged.
- **Counterexample and formalization**: `ErrataCounterexamples.erratum_line203_counterexample` (`n = 4`, $B = \mathrm{diag}(0, 0, 1/2, 1/4) \in \Omega_4$) and `ErrataCounterexamples.erratum_line205_counterexample` (`n = 3`, $B = \mathrm{diag}(0, 0, 1/2) \in \Omega_3$, $k = 1$, where $\det[v(0), v'(0), v(1/2)] = -1/4$ whereas $\pm 1!\,(1/2 - 0) = \pm 1/2$); repaired in `det_confluentDerivVecMatrix` and `det_confluentDerivVecMatrix_single_mult` ([`ConfluentVandermonde.lean`](Papers/arxiv_2406_18302/ConfluentVandermonde.lean)).

### 4. Non-Pivot Coefficients in $\sigma_k(B + \zeta H)$ (`main.tex`, line 226)

- **Source statement** (`arXiv:2406.18302v1`, Section 2.4.2, line 226):
  *"Then $\sigma_k(B + \zeta H)$ is a linear polynomial of $h_m, h_{m-1}, \dots, h_{m-k+1}$ (with nonzero coefficients on these variables) for $1 \le k \le m$."*
- **Observation**: Writing $P_A(t) = \prod_{u=1}^{l-1} P_{C_u}(t)$ (monic of degree $n - m$), one has
  $$\sigma_k(B + \zeta H) = \sigma_k(B) + \zeta \sum_{r = m - k}^{m - 1} (-1)^k \,[t^{n-k}]\!\left(P_A(t)\,t^r\right) h_{r+1}.$$
  At the pivot $r = m - k$ (corresponding to $h_{m - k + 1}$), $P_A(t)\,t^{m-k}$ is monic of degree $n - k$, so the coefficient of $h_{m - k + 1}$ is $(-1)^k \zeta \neq 0$ (`coeff_charpoly_mul_X_pow_sub_eq_one`). However, for strictly larger indices $r > m - k$ (corresponding to $h_m, \dots, h_{m - k + 2}$), $[t^{n-k}](P_A(t)\,t^r) = [t^{n - k - r}] P_A(t)$ equals a lower-degree coefficient of $P_A(t)$, which vanishes whenever that coefficient of $P_A(t)$ is zero (for instance when $P_A(t) = t^{n-m}$). Because the echelon-form linear independence argument in lines 228–229 only requires the vanishings for $r < m - k$ together with a nonzero coefficient on the pivot $h_{m - k + 1}$, the rank lower bound $\mathrm{rank}(\pi'(B)) \ge m$ holds unchanged.
- **Counterexample and formalization**: `ErrataCounterexamples.erratum_line226_counterexample` ($n = 3$, $B = \mathrm{diag}(C_1, C_2) \in \Omega_3$ in Rational Canonical Form with invariant factors $t \mid t^2$, $m = 2$, $k = 2$, and $h = (0, 1)$, giving $\sigma_2(B + \zeta H) = 0$ for all $\zeta \in \mathbb{C}$); repaired in `sigmaCoeff_add_smul_blockPerturb_eq_sum_ge`, `sigmaCoeff_rationalFormMatrix_add_smul_eq_sum_ge`, and `coeff_charpoly_mul_X_pow_sub_eq_one` ([`RationalLowerBound.lean`](Papers/arxiv_2406_18302/RationalLowerBound.lean)).

## Source & Attribution

- **Title**: *Rank of the derivative of the projection to symmetrized polydisc*
- **Author(s)**: Tran Duc Anh
- **Copyright**: Copyright © 2024 Tran Duc Anh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.18302 (`arXiv:2406.18302v1`); arXiv math.CV (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, intermediate lemma, proposition, theorem, and counterexample from the compiled source (`main.tex`, `arXiv:2406.18302v1`) is formalized inside `namespace Papers.arxiv_2406_18302` and proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external `megatheorem` axioms and no open-conjecture or unrefereed-preprint hypotheses.

Minor local index/exponent/coefficient discrepancies in four intermediate formulas of `arXiv:2406.18302v1` (lines 171, 187, 203/205, and 226) do not affect the truth of Theorem 2.2.1; their amended forms and explicit counterexamples on `spectralBall n` are documented in `## Formalization Notes`.

## Mathematical Summary & Main Declarations

Let $\Omega_n = \{M \in \mathbb{C}^{n \times n} : r(M) < 1\}$ be the spectral unit ball and $\pi \colon \mathbb{C}^{n \times n} \to \mathbb{C}^n$, $\pi(M) = (\sigma_1(M), \dots, \sigma_n(M))$, be the symmetrization map onto the symmetrized polydisc $\mathbb{G}_n = \pi(\Omega_n)$, where $\det(t I - M) = \sum_{j=0}^n (-1)^j \sigma_j(M) t^{n-j}$.

| Source item (`main.tex`) | Lean declaration(s) (`namespace Papers.arxiv_2406_18302`) | Description |
|:--- |:--- |:--- |
| Section 1 (lines 113–117) | `sigmaCoeff`, `symmetrizationMap`, `spectralBall`, `symmetrizedPolydisc`, `isOpen_spectralBall`, `contDiff_symmetrizationMap` | Principal-minor symmetrization invariants, characteristic-polynomial/Vieta bridges, openness of $\Omega_n$, and smoothness of $\pi$. |
| Definition 2.1.1 (line 132) | `polyOfVector`, `polyOfVector_symmetrizationMap`, `eval_polyOfVector_symmetrizationMap` | Polynomial $P_{[v]}(t) = t^n + \sum_{j=1}^n (-1)^j v_j t^{n-j}$ and $P_{[\pi(M)]}(t) = \det(t I - M)$. |
| Definition 2.1.2 (line 135) | `HasLocalLifting` | Local holomorphic lifting problem from $\mathbb{G}_n$ to $\Omega_n$. |
| Theorem 2.2.1 (line 142) | `finrank_range_fderivWithin_symmetrizationMap_spectralBall`, `rank_fderivWithin_symmetrizationMap_spectralBall`, `finrank_range_fderiv_symmetrizationMap_eq_natDegree_minpoly`, `finrank_range_fderivWithin_symmetrizationMap_eq_natDegree_of_isMinimalPoly` | Main theorem: $\mathrm{rank}(\pi'(B)) = \deg(\mathrm{minpoly}_{\mathbb{C}}(B))$ for every $B \in \Omega_n$ (and every $B \in \mathbb{C}^{n \times n}$). |
| Definition 2.2.2 (line 148) | `IsMinimalPolyOfPaper`, `isMinimalPolyOfPaper_minpoly`, `monic_and_isMinimalPolyOfPaper_iff` | Equivalence between smallest-positive-degree annihilating polynomials and `minpoly ℂ B` (`n > 0`). |
| Section 2.3 (lines 155–173) | `groupedJordanMatrix`, `exists_sorted_jordan_form`, `F0Lambda`, `dLambda`, `iteratedDeriv_eval_polyOfVector_symmetrizationMap`, `thomasTrao_estimate_of_holomorphic`, `thomasTrao_estimate_of_isSimilar` | Sorted eigenvalue-grouped Jordan normal form and the Thomas–Trao $O(\zeta^{d_{m_\lambda - k}^\lambda})$ asymptotic estimate (`eq:Trao`). |
| Section 2.4 (line 177) | `minpoly_eq_prod_X_sub_pow_maxBlock`, `natDegree_minpoly_eq_sum_maxBlock` | Minimal-polynomial degree formula $m = \sum_{\lambda \in \mathrm{Sp}(B)} s_\lambda$. |
| Section 2.4.1 (lines 181–208) | `derivVec`, `dotProduct_iteratedDeriv_derivVec_fderiv_eq_zero`, `tendsto_factorial_smul_dividedDiffVec_derivVec_pinned`, `det_confluentDerivVecMatrix`, `linearIndependent_iteratedDeriv_derivVec`, `finrank_range_fderiv_symmetrizationMap_le` | Homogeneous linear equations (`eq:nullspace`), Hermite–Genocchi confluent Vandermonde determinant, and upper bound $\mathrm{rank}(\pi'(B)) \le m$. |
| Section 2.4.2 (lines 210–229) | `rationalFormMatrix`, `exists_rational_canonical_form`, `rationalPerturbMatrix`, `sigmaCoeff_rationalFormMatrix_add_smul_eq_sum_ge`, `linearIndependent_fderiv_symmetrizationMap_rationalPerturbMatrix_single`, `natDegree_minpoly_le_finrank_range_fderiv_symmetrizationMap` | Full Rational Canonical Form, last-row companion block perturbations, echelon derivative vectors, and lower bound $m \le \mathrm{rank}(\pi'(B))$. |
| Section 3 (line 230) | `surjective_fderivWithin_symmetrizationMap_iff_isCyclicEnd`, `hasLocalLifting_of_isCyclicEnd`, `hasLocalLifting_of_surjective_fderivWithin` | Characterization of regular points of $\pi$ on $\Omega_n$ as cyclic matrices (`Module.End.IsCyclicEnd`) and existence of local holomorphic lifts at regular points. |

## Module Layout

- [`Papers/arxiv_2406_18302.lean`](Papers/arxiv_2406_18302/) — Umbrella module re-exporting all six modules.
- [`Papers/arxiv_2406_18302/Defs.lean`](Papers/arxiv_2406_18302/Defs.lean) — Symmetrization map, spectral ball, local lifting predicate, minimal-polynomial bridge, openness, smoothness, and similarity invariance.
- [`Papers/arxiv_2406_18302/ConfluentVandermonde.lean`](Papers/arxiv_2406_18302/ConfluentVandermonde.lean) — Divided differences, Hermite–Genocchi complex multivariable limits, confluent Vandermonde determinants, and linear independence of $\{v^{(k)}(\lambda)\}$.
- [`Papers/arxiv_2406_18302/SortedJordanForm.lean`](Papers/arxiv_2406_18302/SortedJordanForm.lean) — Eigenvalue-grouped Jordan normal form with sorted block sizes and minimal-polynomial degree identity.
- [`Papers/arxiv_2406_18302/JordanEstimate.lean`](Papers/arxiv_2406_18302/JordanEstimate.lean) — Principal-submatrix zero-column counting, Thomas–Trao $O(\zeta^{d_{m_\lambda - k}^\lambda})$ estimate, and upper bound $\mathrm{rank}(\pi'(B)) \le m$.
- [`Papers/arxiv_2406_18302/RationalLowerBound.lean`](Papers/arxiv_2406_18302/RationalLowerBound.lean) — Companion splitting, Rational Canonical Form, last-row perturbations, echelon derivative vectors, and lower bound $m \le \mathrm{rank}(\pi'(B))$.
- [`Papers/arxiv_2406_18302/MainResult.lean`](Papers/arxiv_2406_18302/MainResult.lean) — Main theorem (`thm:main_result`), cyclic regular points and local lifting, non-degenerate intended-domain witness on `spectralBall 4`, and formalization notes counterexamples.
