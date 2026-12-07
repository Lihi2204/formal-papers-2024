# Formalization of *The Fekete problem in segmental polynomial interpolation* (`arXiv:2403.09378`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Ludovico Bruni Bruno and Wolfgang Erb, *The Fekete problem in
segmental polynomial interpolation*, `arXiv:2403.09378` (DOI `10.1007/s10543-024-01047-4`). Every
definition, intermediate lemma, proposition, theorem, problem formulation, and rank `1..6` tabular
characterization in `main.tex` is verified with zero `sorry`s
**under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero additional
axioms or conjectural hypotheses.

## Formalization Notes

The notes below record the statement and proof discrepancies identified while formalizing Ludovico
Bruni Bruno and Wolfgang Erb, *The Fekete problem in segmental polynomial interpolation*,
`arXiv:2403.09378` (DOI `10.1007/s10543-024-01047-4`), verified against
`main.tex`. Each entry includes a compiling Lean 4 counterexample on
the formalization's canonical carriers under all standing assumptions and documents the
corresponding amended theorem proved in Lean 4 under standard Lean axioms.

### 1. Lebesgue's Lemma Right-Hand Side (`main.tex:316`, Section 3)

- **Source statement (`arXiv:2403.09378`, `main.tex:316`)**: The unnumbered display inequality for
  Lebesgue's lemma writes
  `‖f - Π_r f‖_V ≤ (1 + ‖Π_r‖_op) inf_{p ∈ P_{r-1}} ‖p - Π_r f‖_V`.
- **Note**: Because `Π_r f ∈ P_{r-1}`, choosing `p = Π_r f` makes the infimum on the
  right-hand side identically zero (`0`). Consequently, the literal display inequality fails
  whenever `f ∉ P_{r-1}`. The intended right-hand side is the best approximation error
  `inf_{p ∈ P_{r-1}} ‖f - p‖_V` (as in Davis, *Interpolation and Approximation*, 1975, Chap. 2).
- **Lean 4 counterexample**:
  `Papers.arxiv_2403_09378.lebesgue_lemma_typo_counterexample` in
  `Papers/arxiv_2403_09378/LebesgueConstant.lean` witnesses `r = 2`, the regular endpoint-node
  support `A = {-1, 1}`, and `f(x) = x^2 ∈ C([-1, 1], ℝ)`, where the literal right-hand infimum is
  `0` while `‖f - Π_2(A) f‖ ≥ 1`.
- **Formalized statement**:
  `Papers.arxiv_2403_09378.norm_sub_supportProjector_le_bestUniformError` in
  `Papers/arxiv_2403_09378/LebesgueConstant.lean` proves the intended quasi-optimality inequality
  using `Polynomial.bestUniformError (-1) 1 (r - 1) f`.

### 2. Boundary Collapse for Concatenated Normalized Fekete Segments at `r = 2` (`main.tex:630-632`, Proposition 16)

- **Source statement (`arXiv:2403.09378`, `main.tex:630-632`)**: Proposition 16 states without a
  rank lower bound that if `S^{Fek}` maximizes `|det V^{M}(S)|` over all concatenated segments `S`
  of size `r`, then `ξ_1 = ξ_2 = -1` and `ξ_r = ξ_{r+1} = 1` (both extremal segments collapse to
  single nodes).
- **Note**: For `r = 2`, the determinant formula Eq. (25) (`main.tex:625-626`) reduces to
  `det V^{M}(S) = (ξ_3 - ξ_1) / 2`, independent of the middle point `ξ_2`. Global maximization over
  `-1 ≤ ξ_1 ≤ ξ_2 ≤ ξ_3 ≤ 1` therefore forces only `ξ_1 = -1` and `ξ_3 = 1` (as recorded in the
  source's own Table 1, `main.tex:651`). For the maximizer `ξ = (-1, 0, 1)`, neither extremal
  segment collapses (`ξ_1 ≠ ξ_2` and `ξ_2 ≠ ξ_3`). (At `r = 1`, `det V^{M}(S) = 1` identically, and
  for `r ≥ 3` the collapse conclusion holds.)
- **Lean 4 counterexample**:
  `Papers.arxiv_2403_09378.extremashrinking_counterexample_r_eq_two` in
  `Papers/arxiv_2403_09378/FeketeConcatenated.lean` proves for every basis `B` of `P_1` that
  `ξ = (-1, 0, 1)` globally maximizes `|det V^B(concatSupports ξ')|` while `ξ 0 ≠ ξ 1` and
  `ξ 1 ≠ ξ 2`.
- **Formalized statement**:
  `Papers.arxiv_2403_09378.concatSupports_fekete_endpoints_collapse` in
  `Papers/arxiv_2403_09378/FeketeConcatenated.lean` proves the endpoint collapse under the sharp
  additional hypothesis `3 ≤ r`.

### 3. Chebyshev-II Vandermonde Indexing and Sign in Eq. (27) (`main.tex:690`)

- **Source statement (`arXiv:2403.09378`, `main.tex:690`)**: Using the basis `U = {U_{j-1}}_{j=1}^r`
  (`main.tex:686`), Eq. (27) writes
  `V^U_{i,j}(S) = (1/|a_i|) ∫_{α_i}^{β_i} U_j(x) dx = (cos(j arccos α_i) - cos(j arccos β_i)) / (j (β_i - α_i)) = (1/j) (sin(j τ_i) / sin τ_i) (sin(j ρ) / sin ρ)`.
- **Note**: For segments `[α_i, β_i] = [cos(τ_i + ρ), cos(τ_i - ρ)]`, all three displayed
  expressions evaluate different quantities at the same 1-based column index `j ≥ 1`:
  1. The integral uses `U_j` instead of the `j`-th basis element `U_{j-1}`.
  2. Since `d/dx (-cos(j arccos x) / j) = -sin(j arccos x) / sin(arccos x)`, the definite
     integral of `U_{j-1}(x) = sin(j arccos x) / sin(arccos x)` over `[α_i, β_i]` equals
     `(cos(j arccos β_i) - cos(j arccos α_i)) / (j (β_i - α_i))`, opposite in sign to the
     displayed numerator `cos(j arccos α_i) - cos(j arccos β_i)`.
  3. The rightmost trigonometric product equals the true average of `U_{j-1}` (with 0-based basis
     index `k = j - 1` and factor `k + 1 = j`).
- **Lean 4 counterexample**:
  `Papers.arxiv_2403_09378.vandermonde_chebyshevU_index_typo_counterexample` in
  `Papers/arxiv_2403_09378/UniformArcLebesgue.lean` evaluates the three literal expressions at
  `r = 2`, `ρ = π / 4`, `τ = (π / 3, π / 2)`, row `i = 1`, and `j = 1`, obtaining `0`, `-1`, and
  `1` respectively (all pairwise unequal), while `vandermondeSupport (chebyshevUBasis _) S 1 0 = 1`.
- **Amended formula**:
  `Papers.arxiv_2403_09378.vandermondeSupport_chebyshevUBasis_arcSupports_apply` in
  `Papers/arxiv_2403_09378/UniformArcFekete.lean` proves the exact entry identity for 0-based
  basis index `j : Fin r` (representing `U_j` with trigonometric angle multiplier `(j : ℝ) + 1`).

### 4. Exterior Chebyshev Intermediate Estimate (`main.tex:771-775`, proof of Proposition 18)

- **Source statement (`arXiv:2403.09378`, `main.tex:771-775`)**: In the proof of Proposition 18,
  the chain of inequalities estimates
  `|T_{r-1}(1 / cos ρ)| = cosh((r - 1) ln((1 + sin ρ) / cos ρ)) ≤ cosh((r - 1) ln(1 + sin ρ)) ≤ … ≤ cosh(λ π)`
  for `r ≥ 2`, `ρ = λ π / r`, and `0 < λ < 1`.
- **Note**: For every `0 < ρ < π / 2`, we have `0 < cos ρ < 1` and `1 + sin ρ ≥ 1`, so
  dropping the denominator `cos ρ` strictly *decreases* the argument `(1 + sin ρ) / cos ρ` and
  therefore reverses the inequality:
  `1 + sin ρ < (1 + sin ρ) / cos ρ` and
  `cosh((r - 1) ln(1 + sin ρ)) < cosh((r - 1) ln((1 + sin ρ) / cos ρ))`
  for all `r ≥ 2` and `0 < ρ < π / 2`. Consequently, the claimed `r`-independent intermediate bound
  `|T_{r-1}(1 / cos(λ π / r))| ≤ cosh(λ π)` does not hold uniformly for `λ ∈ (0, 1)`: as
  `λ → 1^-` at `r = 2`, `|T_1(1 / cos(λ π / 2))| = 1 / cos(λ π / 2) → ∞` while `cosh(λ π) → cosh(π)`.
  Proposition 18 (`main.tex:745-750`) itself remains true because
  `0 < ρ = λ π / r ≤ λ π / 2 < π / 2` gives `cos ρ ≥ cos(λ π / 2) > 0` and hence the valid
  `r`-independent bound `|T_{r-1}(1 / cos ρ)| ≤ cosh(λ π / cos(λ π / 2))`.
- **Lean 4 counterexample**:
  `Papers.arxiv_2403_09378.lebesgueFeketeC2_proof_step_counterexample` in
  `Papers/arxiv_2403_09378/UniformArcLebesgue.lean` proves the universal reversal for all `r ≥ 2`
  and `0 < ρ < π / 2` together with an explicit concrete violation `cosh((99/100) π) < |T_1(1 / cos((99/100) π / 2))|`
  at `r = 2`, `λ = 99 / 100`.
- **Amended bound and proposition**:
  `Polynomial.Chebyshev.abs_T_eval_inv_cos_le_cosh_succ` in
  `PaperLib/NumericalAnalysis/Approximation/ChebyshevExterior.lean` proves
  `|T_n(1 / cos ρ)| ≤ cosh(λ π / cos(λ π / 2))`, and
  `Papers.arxiv_2403_09378.prop_lebesgueFeketeC2` in
  `Papers/arxiv_2403_09378/UniformArcLebesgue.lean` proves the complete conditioning estimate of
  Proposition 18 under standard Lean axioms.

## Source & Attribution

- **Title**: *The Fekete problem in segmental polynomial interpolation*
- **Author(s)**: Ludovico Bruni Bruno, Wolfgang Erb
- **Copyright**: Copyright © 2024 Ludovico Bruni Bruno, Wolfgang Erb (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.09378 (`arXiv:2403.09378v1`); DOI: https://doi.org/10.1007/s10543-024-01047-4; BIT Numerical Mathematics
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Source discrepancies**: Four mathematical/indexing discrepancies in
  `main.tex` (`arXiv:2403.09378`) are documented in
  `## Formalization Notes`, each accompanied by a compiling genuine-carrier counterexample
  and a repaired Lean 4 proof (`norm_sub_supportProjector_le_bestUniformError`,
  `concatSupports_fekete_endpoints_collapse` under `3 ≤ r`,
  `vandermondeSupport_chebyshevUBasis_arcSupports_apply`, and `prop_lebesgueFeketeC2`).
- **Empirical / numerical figures**: Numerical experiments, interior-point optimization plots
  (Figures 1–4), the numerically conjectured nodal constant `c ≈ 0.685`, and the numerical remark on
  monotonicity of `Λ_r(S^{Fek})` with respect to `ρ` are non-theorem empirical observations and are
  outside theorem scope.

## Module Map

### Paper Formalization (`Papers.arxiv_2403_09378`)

- `Papers/arxiv_2403_09378.lean` — Root umbrella importing all eleven paper modules.
- `Papers/arxiv_2403_09378/Defs.lean` — Unified nodal-segmental supports `Support` on `[-1, 1]`,
  normalized average `Support.avg` and unnormalized integral `Support.rawIntegral`, shrinking-segment
  continuity `Support.tendsto_avg`, classes `(A1)`–`(A3)` (`IsPureNodal`, `IsPureSegmental`,
  `IsMixedSupport`), `IsRegular`, and `IsUnisolvent`.
- `Papers/arxiv_2403_09378/Vandermonde.lean` — Canonical bases `monomialBasis` and
  `chebyshevUBasis` of `Polynomial.degreeLE ℝ (r - 1 : ℕ)`, normalized and non-normalized
  generalized Vandermonde matrices `vandermondeSupport` and `vandermondeSegment`, and basis-change
  factorizations.
- `Papers/arxiv_2403_09378/LagrangeBases.lean` — Regular unisolvence (`IsRegular.isUnisolvent`),
  cardinal Lagrange polynomials `lagrangeSupport` and `lagrangeSegment` via Cramer's rule, and zero
  localization / strict positivity (`ncard_roots_lagrangeSegment_in_segment`,
  `lagrangeSegment_pos_on_self`).
- `Papers/arxiv_2403_09378/Interpolators.lean` — Combined nodal-segmental projector
  `supportProjector`, hybrid `(A3)` splitting, shrinking-segment convergence
  `tendsto_eval_lagrangeSupport`, projector idempotence `supportProjector_apply_self`, and the
  Kharshiladze–Lozinski lower bound `kharshiladze_lozinski_supportProjector`.
- `Papers/arxiv_2403_09378/LebesgueConstant.lean` — Lebesgue's quasi-optimality bound
  `norm_sub_supportProjector_le_bestUniformError` (plus `lebesgue_lemma_typo_counterexample`),
  unified Lebesgue constant `supportLebesgueConstant`, operator-norm equivalence
  `norm_supportProjector_eq_supportLebesgueConstant`, and `L^\infty` segmental interpolator
  `segmentProjectorLp`.
- `Papers/arxiv_2403_09378/FeketeLagrangeBounds.lean` — Basis-independence of Fekete maximization,
  uniform Lagrange bounds `norm_lagrangeSupport_eq_one_of_fekete` and
  `abs_integral_lagrangeSegment_le_one_of_fekete`, automatic unisolvence of maximizers, and the nodal
  Gauss–Lobatto–Legendre (GLL) Fekete theorem and logarithmic Lebesgue bound.
- `Papers/arxiv_2403_09378/FeketeConcatenated.lean` — Class `(C1)` concatenated segments:
  non-normalized Vandermonde product formula and unique GLL solution
  (`abs_det_vandermondeSegment_concatSupports_eq_iff`), normalized product formula, sharp `3 ≤ r`
  endpoint collapse (`concatSupports_fekete_endpoints_collapse`), and the `r = 2` counterexample
  (`extremashrinking_counterexample_r_eq_two`).
- `Papers/arxiv_2403_09378/FeketeConcatenatedLowRank.lean` — Exact normalized concatenated Fekete
  characterizations for `r = 1, 2, 3, 4, 5` (`concatFekete_r_one`, ..., `concatFekete_r_five_iff`).
- `Papers/arxiv_2403_09378/FeketeConcatenatedSix.lean` — Exact normalized concatenated Fekete
  characterization at rank `r = 6` (`concatFekete_r_six_iff`).
- `Papers/arxiv_2403_09378/UniformArcFekete.lean` — Class `(C2)` segments `arcSupports` with
  uniform arc-length, Chebyshev-II Vandermonde factorization
  `vandermondeSupport_chebyshevUBasis_arcSupports_eq_mul_diagonal`, GLL characterization and
  uniqueness (`abs_det_vandermondeSupport_arcSupports_eq_iff`), and strict monotonicity and
  `ρ → 0^+` convergence in the free arc-radius `ρ`.
- `Papers/arxiv_2403_09378/UniformArcLebesgue.lean` — Cosine averaging operator `K_ρ`, spectral
  eigenfunction identity `chebyshevAvg_U_eq`, automatic unisolvence `isUnisolvent_arcSupports`,
  intertwining `supportProjectorPoly_arcSupports_eq_chebyshevAvgPolyInv`, two-sided logarithmic
  conditioning `prop_lebesgueFeketeC2`, Fejér variational characterization
  `fejer_arcSupports_max_sq_sum_eq_one_iff`, and counterexamples
  `vandermonde_chebyshevU_index_typo_counterexample` and `lebesgueFeketeC2_proof_step_counterexample`.

### Supporting `PaperLib` Modules

- `PaperLib/NumericalAnalysis/Quadrature/GaussLobattoFekete.lean` — GLL nodes on `[-1, 1]` and
  `[a, b]`, Fejér sum-of-squares characterization, and Vandermonde determinant optimality.
- `PaperLib/NumericalAnalysis/Approximation/KharshiladzeLozinski.lean` — Kharshiladze–Lozinski
  projection norm lower bound on `C([-1, 1], ℝ)`.
- `PaperLib/NumericalAnalysis/Approximation/ChebyshevExterior.lean` — Exterior Chebyshev
  growth bound on `[-1, 1]` relative to `[-cos ρ, cos ρ]`.
- `PaperLib/NumericalAnalysis/Approximation/ChebyshevAveraging/Basic.lean` — Cosine averaging
  operator `chebyshevAvg`, Chebyshev-II spectral decomposition, and polynomial inverse.
- `PaperLib/NumericalAnalysis/Approximation/ChebyshevAveraging/LowerBound.lean` — Uniform
  operator-norm bound on `chebyshevAvgPolyInv` for `ρ = λ π / r` (`0 < λ < 1`).
