# Functional Delsarte-Goethals-Seidel-Kabatianskii-Levenshtein-Pfender Bound (`arXiv:2411.05047v1`)

Lean 4 formalization of K. Mahesh Krishna, *Functional Delsarte-Goethals-Seidel-Kabatianskii-Levenshtein-Pfender Bound* (`arXiv:2411.05047v1`), isolated inside `namespace Papers.arxiv_2411_05047`.

## Formalization Notes

The notes below record two minor hypothesis omissions in the motivating examples of Section 2 of K. Mahesh Krishna, *Functional Delsarte-Goethals-Seidel-Kabatianskii-Levenshtein-Pfender Bound* (`arXiv:2411.05047v1`, `CODES.tex`), together with the minimal adjustments and machine-checked counterexamples formalized under standard Lean axioms in `Papers/arxiv_2411_05047/FunctionalCode.lean`.

1. **Angular threshold sign condition in the Auerbach-system example (`CODES.tex`, Section 2, lines 229–238, following Definition `\label{BK}`, `arXiv:2411.05047v1`)**:
   - **Source statement**: For an Auerbach system $(\{f_j\}_{j=1}^d, \{\tau_j\}_{j=1}^d)$ in a $d$-dimensional real Banach space $\mathcal{X}$ satisfying $\|f_j\| = 1$, $\|\tau_j\| = 1$, $f_j(\tau_j) = 1$, and $f_j(\tau_k) = 0$ ($j \neq k$), the example concludes that $(\{f_j\}_{j=1}^d, \{\tau_j\}_{j=1}^d)$ is a $(d, \theta)$-functional code in $\mathcal{X}$ "for any $\theta$".
   - **Discrepancy and formalization**: When $d \ge 2$, off-diagonal index pairs $j \neq k$ exist and have $f_j(\tau_k) = 0$, so condition (iv) of Definition `\label{BK}` ($f_j(\tau_k) \le \cos\theta$ for $j \neq k$) holds if and only if $0 \le \cos\theta$ (in particular, it fails for $\theta \in (\pi / 2, 3\pi / 2) \subseteq [0, 2\pi)$). The positive result is formalized with `(hcos : 0 ≤ Real.cos θ)` in `Papers.arxiv_2411_05047.isFunctionalCode_of_isAuerbachSystem` and `Papers.arxiv_2411_05047.admitsFunctionalCode_finrank_of_finiteDimensional`, and the counterexample at $d = 2$, $\theta = \pi \in [0, 2\pi)$ (`\cos\pi = -1 < 0`) on `EuclideanSpace ℝ (Fin 2)` is formalized in `Papers.arxiv_2411_05047.not_isFunctionalCode_auerbach_pi`.

2. **Diagonal pairing condition in the normalized Banach-space pair example (`CODES.tex`, Section 2, lines 254–265, preceding Proposition `\label{R}`, `arXiv:2411.05047v1`)**:
   - **Source statement**: For $\{f_j\}_{j=1}^n \subseteq \mathcal{X}^*$ and $\{\tau_j\}_{j=1}^n \subseteq \mathcal{X}$ in a $d$-dimensional real Banach space $\mathcal{X}$ satisfying (i) $\|f_j\| = 1$, (ii) $\|\tau_j\| = 1$, and $\max_{1 \le j, k \le n, j \neq k} f_j(\tau_k) \le \cos\theta$ (citing J. A. Chávez-Domínguez, D. Freeman, and K. Kornelson, *Frame potential for finite-dimensional Banach spaces*, Linear Algebra Appl. 578 (2019), 1–26, for normalized Banach frames), the example concludes that $(\{f_j\}_{j=1}^n, \{\tau_j\}_{j=1}^n)$ is an $(n, \theta)$-functional code in $\mathcal{X}$.
   - **Discrepancy and formalization**: Condition (iii) of Definition `\label{BK}` ($f_j(\tau_j) = 1$ for all $1 \le j \le n$) is omitted from the hypotheses, and unit-norm normalization of frames in $\mathcal{X}^*$ and $\mathcal{X}$ does not by itself force $f_j(\tau_j) = 1$ (for instance, negating the dual functionals preserves $\|f_j\| = 1$ and the frame bounds while flipping $f_j(\tau_j)$ to $-1$). The positive result is formalized with `(hdiag : ∀ j : Fin n, f j (τ j) = 1)` in `Papers.arxiv_2411_05047.isFunctionalCode_of_binormalized` and `Papers.arxiv_2411_05047.isFunctionalCode_of_binormalized_sup'`, and the counterexample at $d = 2$, $n = 2$, $\theta = \pi / 2$ using the standard orthonormal basis on `EuclideanSpace ℝ (Fin 2)` and its negated dual basis is formalized in `Papers.arxiv_2411_05047.not_isFunctionalCode_without_diagonal_one`.

## Source & Attribution

- **Title**: *Functional Delsarte-Goethals-Seidel-Kabatianskii-Levenshtein-Pfender Bound*
- **Author(s)**: K. Mahesh Krishna
- **Copyright**: Copyright © 2025 K. Mahesh Krishna (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.05047 (`arXiv:2411.05047v1`); arXiv math.FA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All compiled definitions, examples, propositions, and theorems of `CODES.tex` (`arXiv:2411.05047v1`, latest arXiv version) are formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorem axioms or unproved assumptions.

Formalization notes on indexing and generality:
- Because Lean's `ℕ` includes `0` whereas finite families $\{f_j\}_{j=1}^n$ in the preprint range over $1 \le j \le n$, the unnormalized quotient inequality `(n : ℝ) ≤ (φ 1 + c) / c` carries `(hn : 1 ≤ n)` (certified necessary at `n = 0` by `not_pfender_bound_zero`), while both the quadratic inequality `c * (n : ℝ) ^ 2 ≤ (n : ℝ) * (φ 1 + c)` and the normalized reciprocal bound `(n : ℝ) ≤ 1 / c` (under `φ 1 + c ≤ 1`) hold for all `n : ℕ`.
- In Section 1, the normalized spherical Gegenbauer weight orthogonality requires dimension parameter at least `2`, and the display formula in Theorem `\label{DGS}` writes $G_k^{(n)}$ alongside ambient dimension $d$; `MetricCode.lean` exports both the ambient-dimension bound (`2 ≤ d`, `delsarte_lp_bound_euclidean`) and the code-cardinality index bound (`2 ≤ n`, `delsarte_lp_bound_card_index`).
- Metric codes, functional codes, Riesz uniqueness, and the Functional DGSKLP bounds are stated at natural generality on arbitrary pointed metric spaces `(M, m₀)`, real normed spaces `X`, and real Hilbert spaces `H` (specializing directly to `EuclideanSpace ℝ (Fin d)`).
- Two omitted hypotheses in the Section 2 examples (`0 ≤ Real.cos θ` for Auerbach systems and `f j (τ j) = 1` for normalized Banach-space pairs) are documented with compiling counterexamples in `## Formalization Notes`.

## Module Structure & Source Correspondence

| Source item (`CODES.tex`) | Lean module | Main declarations |
|:--- |:--- |:--- |
| Section 1, Spherical code definition & Problem `\label{SCP}` | `Papers/arxiv_2411_05047/MetricCode.lean` | `IsEuclideanSphericalCode`, `euclideanSphericalCodeMax`, `euclideanKissingNumber`, `euclideanKissingNumber_zero`, `euclideanKissingNumber_one` |
| Section 1, Gegenbauer recurrence, orthogonality, Theorem `\label{DGS}` & Theorem `\label{PFENDERT}` | `Papers/arxiv_2411_05047/MetricCode.lean` | `sphericalGegenbauer_recurrence`, `sphericalGegenbauer_recurrence_eval`, `sphericalGegenbauer_orthogonality`, `delsarte_lp_bound_euclidean`, `delsarte_lp_bound_card_index`, `pfender_spherical_bound`, `pfender_spherical_bound_inv` |
| Section 2, Definition `\label{MC}` (metric / nonlinear / Lipschitz codes & nonlinear kissing number) | `Papers/arxiv_2411_05047/MetricCode.lean` | `IsMetricCode`, `AdmitsMetricCode`, `metricCodeMax`, `nonlinearKissingNumber`, `isMetricCode_realWitness`, `nonlinearKissingNumber_real_eq_two` |
| Section 2, Definition `\label{BK}` (functional codes & functional kissing number) | `Papers/arxiv_2411_05047/FunctionalCode.lean` | `IsFunctionalCode`, `IsFunctionalCode.isMetricCode`, `AdmitsFunctionalCode`, `functionalCodeMax`, `functionalKissingNumber` |
| Section 2, Examples (Auerbach systems, equiangular lines, orthonormal bases, unit vectors, bi-normalized pairs) | `Papers/arxiv_2411_05047/FunctionalCode.lean` | `isFunctionalCode_of_isAuerbachSystem`, `admitsFunctionalCode_finrank_of_finiteDimensional`, `not_isFunctionalCode_auerbach_pi`, `isSphericalCode_of_equiangular`, `isFunctionalCode_of_equiangular`, `isSphericalCode_of_orthonormalBasis`, `isFunctionalCode_of_orthonormalBasis`, `isFunctionalCode_of_unit_vectors_sup'`, `isFunctionalCode_of_binormalized_sup'`, `not_isFunctionalCode_without_diagonal_one` |
| Section 2, Proposition `\label{R}` (Riesz representation equivalence in Hilbert spaces and `ℝ^d`) | `Papers/arxiv_2411_05047/FunctionalCode.lean` | `IsFunctionalCode.eq_toDual`, `isFunctionalCode_iff_toDual_and_isSphericalCode`, `isFunctionalCode_euclidean_iff`, `admitsFunctionalCode_euclidean_iff`, `functionalCodeMax_euclidean_eq`, `functionalKissingNumber_euclidean_eq` |
| Section 2, Theorem `\label{FDGSP}` & discrete-image theorem (pointed metric spaces) | `Papers/arxiv_2411_05047/PfenderBound.lean` | `IsMetricCode.pfender_quad_bound`, `IsMetricCode.pfender_bound`, `IsMetricCode.pfender_bound_inv`, `IsMetricCode.pfender_bound_real`, `IsMetricCode.pfender_bound_inv_real`, `metricCodePairings`, `metricCodeOffDiagPairings`, `IsMetricCode.pfender_bound_discrete`, `IsMetricCode.pfender_bound_inv_discrete` |
| Section 2, Banach-space functional bounds & non-Hilbert `ℓ^∞(Fin d)` tightness | `Papers/arxiv_2411_05047/BanachPfender.lean` | `IsFunctionalCode.pfender_bound`, `IsFunctionalCode.pfender_bound_inv`, `IsFunctionalCode.pfender_bound_discrete`, `pfender_euclidean_from_functional`, `linfty_not_parallelogram`, `isFunctionalCode_linftyCross`, `linftyCross_pfender_sharp` |
