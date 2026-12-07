# Bounds for Exponential Sums With Random Multiplicative Coefficients (`arXiv:2401.16256`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Seth Hardy, *Bounds for Exponential Sums With Random
Multiplicative Coefficients* (`arXiv:2401.16256`, DOI: `10.1093/imrn/rnae234`, *International
Mathematics Research Notices*), proved entirely under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with no additional axioms or open-conjecture hypotheses.

## Main Results

All declarations live in `namespace Papers.arxiv_2401_16256` and are exported through
`Papers/arxiv_2401_16256.lean`.

| Paper Result (`main.tex`) | Lean Declaration |
|:--- |:--- |
| Theorem 1 (`\label{T:lb}`, Steinhaus constant $4/29$) | `Papers.arxiv_2401_16256.theorem_lower_bound_steinhaus` |
| Theorem 1 (`\label{T:lb}`, Rademacher constant $4\sqrt{6}/(29\pi)$) | `Papers.arxiv_2401_16256.theorem_lower_bound_rademacher` |
| Theorem 1 (`\label{T:lb}`, combined statement) | `Papers.arxiv_2401_16256.theorem_lower_bound` |
| Theorem 2 (`\label{T:ub}`, rough upper bound) | `Papers.arxiv_2401_16256.theorem_upper_bound_unit_const`, `theorem_upper_bound` |
| Proposition 1 (`\label{p:mainprop}`, conditional variance bound) | `Papers.arxiv_2401_16256.proposition_cond_var_bound` |
| Lemma 1 (`\label{L:Expectation}`, Harper's $2k$-th moment bound) | `Papers.arxiv_2401_16256.lemma_expectation`, `lemma_expectation_steinhaus`, `lemma_expectation_rademacher` |
| Lemma 2 (`\label{l:novariation}`, unshifted progression bound) | `Papers.arxiv_2401_16256.lemma_no_variation` |
| Lemma 3 (`\label{l:variation}`, shifted progression bound) | `Papers.arxiv_2401_16256.lemma_variation` |
| Exponential Sum Result 1 (`\label{es}`, Davenport Ch. 25) | `Papers.arxiv_2401_16256.exponential_sum_result_one`, `vonMangoldt_expSum_bound_int` |
| Exponential Sum Result 2 (`\label{es2}`, reciprocal phase) | `Papers.arxiv_2401_16256.exponential_sum_result_two` |
| Normal Approximation Result | `Papers.arxiv_2401_16256.normal_approximation_result` |
| Normal Comparison Result | `Papers.arxiv_2401_16256.normal_comparison_result` |
| Bernstein discretization | `Papers.arxiv_2401_16256.bernstein_trigPoly_deriv_le`, `maxRandomTrigPoly_le_two_mul_sup'_dirichletGrid`, `maxRoughTrigPoly_le_two_mul_sup'_dirichletGrid` |
| Intended-domain non-vacuity witnesses (`Nat.Primes → ℂ`) | `Papers.arxiv_2401_16256.exists_steinhaus_lower_bound_witness`, `exists_rademacher_lower_bound_witness`, `exists_steinhaus_upper_bound_witness` |

## Module Structure

### Paper Modules (`Papers/arxiv_2401_16256/`)

- `Papers/arxiv_2401_16256.lean`: umbrella export of all paper modules.
- `Papers/arxiv_2401_16256/Defs.lean`: definitions of normalized random trigonometric polynomials
  $P_N(\theta)$, $N^{0.8}$-rough trigonometric polynomials, conditional variance functionals over
  the Dirichlet discretization grid $\mathcal{D}(N)$, unshifted and shifted progression sums, and
  paper-level statements of Exponential Sum Results 1–2 and Normal Approximation/Comparison Results.
- `Papers/arxiv_2401_16256/LowerBound/FrequencySet.lean`: Bertrand-postulate rational frequency set
  $\mathcal{A}$ and minor-arc von Mangoldt / prime exponential sum estimates.
- `Papers/arxiv_2401_16256/LowerBound/VarianceCovariance.lean`: uniform conditional variance lower
  bounds ($1/13$ Steinhaus, $6/(13\pi^2)$ Rademacher) and $o(1)$ off-diagonal covariance bounds.
- `Papers/arxiv_2401_16256/LowerBound/SmoothSplit.lean`: Lemma 1, smooth/rough split at $N^{6/7}$,
  and high-probability construction of the filtered frequency subset $\tilde{\mathcal{A}}$.
- `Papers/arxiv_2401_16256/LowerBound/LindebergError.lean`: high-probability $o(1)$ bounds for the
  cubic and fourth-moment Lindeberg error terms.
- `Papers/arxiv_2401_16256/LowerBound/Main.lean`: Gaussian conditioning, affine normalization,
  Theorem 1 for Steinhaus and Rademacher random multiplicative functions, and non-vacuity witnesses.
- `Papers/arxiv_2401_16256/UpperBound/BrunTitchmarshReduction.lean`: prime-interval sub-partition,
  Brun–Titchmarsh reduction to unshifted and shifted variance sums, and conditional $2k$-th moment
  tail bound for `maxRoughTrigPoly`.
- `Papers/arxiv_2401_16256/UpperBound/NoVariation.lean`: dyadic Ramanujan-sum and Vaughan–Wooley
  quadruple-sum proof of Lemma 2.
- `Papers/arxiv_2401_16256/UpperBound/ShiftedQuadruple.lean`: geometric and reciprocal-phase
  exponential sum estimates and shifted Vaughan–Wooley quadruple-sum bounds.
- `Papers/arxiv_2401_16256/UpperBound/Variation.lean`: three-regime dyadic proof of Lemma 3.
- `Papers/arxiv_2401_16256/UpperBound/Main.lean`: Bernstein derivative and net discretization
  bounds, Proposition 1, Theorem 2, and non-vacuity witness.

### Supporting Reusable Library Modules (`PaperLib/`)

- `PaperLib/NumberTheory/RandomMultiplicative/Basic.lean`: Steinhaus and Rademacher random
  multiplicative functions, infinite-product existence, orthogonality, prime-cutoff independence,
  and even prime-sum moment bounds.
- `PaperLib/NumberTheory/RandomMultiplicative/MomentBound.lean`: divisor-tuple bounds, complex
  Bonami hypercontractivity, and Harper's fractional $2k$-th moment inequality.
- `PaperLib/NumberTheory/ArithmeticFunction/VaughanWooleyFactor.lean`: Vaughan–Wooley
  factorization and divisor-gcd quadruple sum bounds.
- `PaperLib/NumberTheory/ExponentialSum/ReciprocalPhase.lean`: van der Corput second-derivative
  bound for reciprocal-phase exponential sums $\sum e(\theta/(n+1))$.
- `PaperLib/NumberTheory/Sieve/IntervalBrunTitchmarsh.lean`: interval Brun–Titchmarsh prime
  counting bounds in arithmetic progressions.
- `PaperLib/Probability/Concentration/NormalApproximation.lean`: Lindeberg–Chatterjee
  multivariate normal approximation for maxima of real parts of independent complex linear
  combinations.
- `PaperLib/Probability/GaussianTail/NormalComparison.lean`: equicorrelated Gaussian comparison
  upper bound for maxima of weakly correlated unit-variance Gaussian vectors.

## Formalization Notes

See `## Formalization Notes` (`None.`).

## Source & Attribution

- **Title**: *Bounds for Exponential Sums With Random Multiplicative Coefficients*
- **Author(s)**: Seth Hardy
- **Copyright**: Copyright © 2024 Seth Hardy (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.16256 (`arXiv:2401.16256v1`); DOI: https://doi.org/10.1093/imrn/rnae234; International Mathematics Research Notices
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
