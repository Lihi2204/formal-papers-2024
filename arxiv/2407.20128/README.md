# Formalization of *Finite-Sample Guarantees for Learning Dynamics in Zero-Sum Polymatrix Games*

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of Fathima Zarin Faizal, Asuman Ozdaglar,
and Martin J. Wainwright, *Finite-Sample Guarantees for Learning Dynamics in Zero-Sum Polymatrix
Games*, `arXiv:2407.20128v3` (`PolymatrixArxiv.tex`, 3,808
compiled lines).

**Scope and axioms**: Every compiled mathematical definition, algorithm, lemma, proposition,
theorem, corollary, graph spectral-norm analysis (including the 6-node star graph and `k`-regular
ring graph of Figures 1(a)–1(b)), canonical Ionescu–Tulcea stochastic process realization, joint
hypothesis non-vacuity witness, and minor statement discrepancies and adjusted formulations is formalized and proved
in Lean 4 strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with
zero external axiom extensions or open-conjecture assumptions. Eleven minor mathematical statement
discrepancies in `arXiv:2407.20128v3` (covering indexing shifts, constants, sign typos, missing
`log A_max`, `(max 1 T₁)^{1+ν}`, `(1 + k₀)^{1-η}`, `τ ≤ 1`, and `e` placement) are documented
with explicit Lean counterexample witnesses and adjusted formulations in
[Formalization Notes](#formalization-notes).

## Formalization Notes

This section records the minor mathematical statement discrepancies identified while formalizing
Fathima Zarin Faizal, Asuman Ozdaglar, and Martin J. Wainwright, *Finite-Sample Guarantees for
Learning Dynamics in Zero-Sum Polymatrix Games*, `arXiv:2407.20128v3` (`CC BY 4.0`, compiled TeX
source `PolymatrixArxiv.tex`, 3,808 lines).

Every discrepancy below is a small indexing, constant, normalization, or missing-side-condition
issue whose underlying theorem remains true under the natural adjusted formulation. For each item, the
formalization provides:
1. A public, `sorry`-free counterexample witness in `Papers/arxiv_2407_20128/Errata.lean`,
   `Papers/arxiv_2407_20128/SpectralNorm.lean`, or `Papers/arxiv_2407_20128/MinimalInfoWitness.lean`
   proved strictly under standard Lean axioms.
2. The amended statement and complete proof in the corresponding main formalization module.

---

### 1. TD Update Sign in Minimal-Information Dynamics (Algorithm 2)

- **Source location**: `PolymatrixArxiv.tex` lines 821 (Eq. (7)), 843, 856 (Eq. (8a)), 877, and
  900 (Algorithm 2) vs. line 2532.
- **Note**: In Section 2.2.3 and Algorithm 2, the temporal-difference payoff
  estimator update is written with a minus sign:
  `q_{k+1} = q_k - α_k * (E(a_k) / π_k(a_k)) (R e(a_k) - q_k)`,
  along with `E[q_{k+1} - q_k | ℱ_k] = α_k (q_k - R π_k)` at line 877. The appendix proof
  (`PolymatrixArxiv.tex` line 2532) instead uses the plus sign `q_{k+1} = q_k + α_k * (...)`,
  giving contraction toward the true expected payoff `expectedPayoff R π_k`.
- **Counterexample witness**: `Papers.arxiv_2407_20128.erratum_tdStepNeg_sign` shows on `2 × 2`
  Matching Pennies with uniform profile `π₀` (`expectedPayoff R π₀ = 0`) that `tdStepNeg` increases
  `qLyap` from `0` at `(q₀ = 0, act = (0, 0))` and expands `E[qLyap]` at `q₁ = 2`, whereas `tdStep`
  contracts it.
- **Formalization**: Formalize the plus-sign TD update as `tdStep` (`Defs.lean`) throughout the
  minimal-information analysis (`MinimalInfoDrift.lean`, `MinimalInfoBounds.lean`,
  `MinimalInfoComplexity.lean`).

### 2. Unshifted Inverse-Linear Stepsize `β_k = β / k` (Theorem 1(b), Corollary 1(b), Corollary 2(b))

- **Source location**: `PolymatrixArxiv.tex` lines 1032–1033 (Theorem 1(b)), 1090
  (Corollary 1(b)), 2042 (appendix proof of Theorem 1(b)), and 3505 (Corollary 2(b)).
- **Note**: With 1-indexed iterations `k = 1, 2, ...`, setting `β_k = β / k` for
  `β ∈ (1, 2]` gives `β_1 = β > 1`, so the first smoothed best-response update leaves the
  probability simplex.
- **Counterexample witness**: `Papers.arxiv_2407_20128.erratum_invLinear_beta_step_one` proves
  that at `k = 1` and `β = 2 ∈ (1, 2]`, `algFullStep R (1 / 2) 2` produces strictly negative entries
  on `2 × 2` Matching Pennies from both `(1, 0)` and `(9 / 10, 1 / 10)`.
- **Formalization**: Shift the schedule to `β_k = β / (k + 1)` (written `β / ((m : ℝ) + 1)` in 0-based
  index `m`), keeping `β_k ∈ (0, 1]` for all `β ∈ (1, 2]` (`nashGap_algFullIter_invLinear_le`,
  `corFullInfoPoly_invLinear`, `thmFullInfo_invLinear` in `FullInfo.lean`).

### 3. Inverse-Polynomial Offset Threshold in Full-Information Dynamics (Theorem 1(c), Corollary 1(c), Corollary 2(c))

- **Source location**: `PolymatrixArxiv.tex` lines 1041–1042 (Theorem 1(c)),
  1098–1105 (Corollary 1(c)), and 3515–3518 (Corollary 2(c)).
- **Note**: Theorem 1(c) and Corollary 1(c) state
  `k₀ ≥ ⌈((1 - η) / β)^(1 / η)⌉`, and Corollary 2(c) (lines 3515–3516) states
  `k₀ ≥ ((1 - η) / β)^(1 / (1 - η))`, whereas the appendix induction
  `u_{k+1} = (1 - β_k) u_k + β_k^2 ≤ 2 β_{k+1}` requires `k₀ + 1 ≥ (2 η / β)^(1 / (1 - η))`.
  In addition, Corollary 1(c) (line 1101) and Corollary 2(c) (line 3518) print `k₀^(1 - η)`
  rather than `(k₀ + 1)^(1 - η)`.
- **Counterexample witness**: `Papers.arxiv_2407_20128.erratum_invPoly_offset_fullInfo` exhibits
  `(β = 1 / 2, η = 1 / 2, k₀ = 1)` and `(β = 1 / 5, η = 19 / 20, k₀ = 1)` satisfying both
  `k₀ ≥ ⌈((1 - η) / β)^(1 / η)⌉ = 1` and `k₀ ≥ ((1 - η) / β)^(1 / (1 - η))`, where the one-step
  induction fails at `k = 1` and `u_{25} > 2 β_{25}` for the second parameter triple.
- **Formalization**: Require `(2 * η / β) ^ (1 / (1 - η)) ≤ (k₀ + 1 : ℝ)` and `(k₀ + 1) ^ (1 - η)` in
  `nashGap_algFullIter_invPoly_le`, `corFullInfoPoly_invPoly`, and `thmFullInfo_invPoly`
  (`FullInfo.lean`).

### 4. Small Initialization (`V₁ < ε`), `‖R‖ → 0` Scaling, Constant-Stepsize `β < 1` Regime, and Omitted `log A_max` (Corollary 1, Corollary 2)

- **Source location**: `PolymatrixArxiv.tex` lines 1082–1105 (Corollary 1),
  3494 (Corollary 2), and 3497–3521 (Corollary 2(a, b, c)).
- **Note**:
  1. In Corollary 1(a, c) and Corollary 2(a, c), the logarithmic factor `log(V₁ / ε)` is
     strictly negative whenever `V₁ < ε` (e.g., at canonical uniform initialization with `ε = 1`).
  2. In Corollary 1(b) (line 1094) and Corollary 2(b) (line 3510), the stated bound omits
     the initialization decay threshold `(3 V₁ / ε)^(1 / β)`, which cannot be absorbed into an
     `O(‖R‖^2)` bound: on `R = (2 ε) • twoPlayerBlockMatrix !![1, 1; -1, -1]` with uniform `π₀`
     and exact standing `τ = c₁ ε / (N log A_max)`, `nashGap R π₀ = 2 ε > ε` forces `K(ε) ≥ 1`,
     while the printed `‖R‖^2`-proportional bound is `< 1` for small `ε`.
  3. In Corollary 1(a) (line 1082) and Corollary 2(a) (line 3497), the printed constant
     stepsizes `β = ε^2 / (c₂ N^2 ‖R‖^2 log A_max)` and `β = ε^2 / (c₂ ‖Rbar‖^2 log A_max)` omit
     the `0 < ‖R‖` and `β < 1` small-`ε` regime: `R = 0` divides by `0`, and for small `‖R‖ > 0`
     we have `1 < β` and `algFullStep` leaves the simplex at step `1`.
  4. Line 3494 (Corollary 2) prints `τ = c ε / A_max`, omitting the `log A_max` factor
     needed to match `β` in parts `(a, b, c)`.
- **Counterexample witnesses**:
  - `Papers.arxiv_2407_20128.erratum_fullInfo_init_small_and_invLinear_scale` demonstrates all
    three issues (1)–(3) under exact standing hypotheses (`τ = c₁ ε / (2 log 2)`, uniform `π₀`),
    including `nashGap R π₀ = 2 ε > ε` with printed Corollary 1(b) bound `< 1` and
    `1 < β`, `¬ IsProbDist (algFullStep R τ β π₀ 0)` for both Corollary 1(a) and
    Corollary 2(a).
  - `Papers.arxiv_2407_20128.erratum_thmFullInfo_tau_missing_log` shows for any `c, c', ε > 0`
    that omitting `log A_max` in `τ` causes `2 ‖R‖^2 β / τ > ε` for large `A_max`.
- **Formalization**: Require `0 < ‖R‖` and the small-`ε` regime (`β < 1`) in parts `(a)`, use
  `max 0 (Real.log (3 * V₁ / ε))` in parts `(a, c)`, take `max 1 (max ((3 * V₁ / ε)^(1 / β)) (...))`
  in part `(b)`, and include `Real.log A_max` in `τ` in `corFullInfoPoly_*` and `thmFullInfo_*`
  (`FullInfo.lean`).

### 5. Temperature Restriction `τ ≤ 1` in Coupled Drift (Lemma 2)

- **Source location**: `PolymatrixArxiv.tex` lines 1632–1646 (Lemma 2 and its coupled-drift
  inequality).
- **Note**: The lemma statement omits the upper bound `τ ≤ 1` (as well as explicit stepsize
  conditions `β_k ∈ [0, 1]` and `0 < α_k ≤ 1`) used in bounding the `β_k^2 / τ` remainder and the
  strategy-drift perturbation term. For large `τ`, the literal inequality fails.
- **Counterexample witness**: `Papers.arxiv_2407_20128.erratum_coupledDrift_fails_large_tau`
  constructs an explicit `δ`-good Matching Pennies state at `τ = 20`, `r = 2 / 5`, `α = 10^{-12}`,
  `β = 10^{-4}`, `δ = 1 / 100` whose exact one-step expected `totLyap` strictly exceeds the printed
  RHS of Lemma 2.
- **Formalization**: Add `hτ1 : τ ≤ 1` (plus `β ∈ [0, 1]`, `0 < α ≤ 1`) to `totLyap_step_expected_le` and
  `integral_totLyap_succ_le` (`MinimalInfoDrift.lean`). Downstream choices `tauChoice` satisfy
  `τ ≤ ε / 4 < 1` automatically whenever `ε ≤ 1`.

### 6. Exponent and Offset in Lemma 6(b)

- **Source location**: `PolymatrixArxiv.tex` lines 2760–2767 (Lemma 6(b)),
  2861, and 2894.
- **Note**: Integrating `(x + k₀)^{-η}` gives `(K + k₀ + 1)^{1 - η} - (1 + k₀)^{1 - η}`,
  whereas lines 2767 and 2861 misprint the subtracted exponent as `(1 + k₀)^η`. In addition, the
  offset `k₀ = ⌈(2 η / β)^{1 / (1 - η)}⌉` (line 2761) omits the `(1 - 2 r)` factor needed for
  induction with effective stepsize `(1 - 2 r) β_k` at line 2894.
- **Counterexample witness**:
  `Papers.arxiv_2407_20128.erratum_lemDriftPartial_invPoly_exponent_and_k0` gives explicit
  counterexamples showing the printed exponential ratio is either strictly too small (`η = 1 / 3`) or
  strictly exceeds `1` (`η = 2 / 3`), and shows the induction step fails at `k = 1` for
  `r = 2 / 5, η = 1 / 2, β = 1 / 2, k₀ = 4`.
- **Formalization**: Use `(1 + k₀) ^ (1 - η)` and require
  `(2 * η / ((1 - 2 * r) * β₀)) ^ (1 / (1 - η)) ≤ (k₀ : ℝ)` in `lemDriftPartial_invPoly` and
  `lemNGBoundPartial_invPoly` (`MinimalInfoBounds.lean`).

### 7. Small-`‖R‖` Validity of `c_{α,β}(r, τ) ≤ r` (Section 4.2)

- **Source location**: `PolymatrixArxiv.tex` lines 1677–1689 (definition of `c_{α,β}(r, τ)` in
  Section 4.2).
- **Note**: Line 1689 invokes `c_{α,β}(r, τ) ≤ r` without a lower bound on `‖R‖` relative
  to `ε` (or `τ ≤ ‖R‖^2`, `τ ≤ 1`). When `‖R‖` is sufficiently small,
  `r (1 - r) τ^3 / (4 ‖R‖^2)` exceeds `r` and `1`.
- **Counterexample witness**: `Papers.arxiv_2407_20128.erratum_timescaleSep_gt_r_small_norm`
  shows that for `‖R‖ = 1 / 10` and `r = 1 / 4`, `timescaleSep R r τ > r` at `τ = 1 / 2` and
  `timescaleSep R r τ > 1` at `τ = 1`.
- **Formalization**: Require `ε ≤ 4 * ‖R‖ ^ 2` (and `0 < ‖R‖`, `ε ≤ 1`) in `timescaleSep_le_r_quarter`
  and downstream minimal-information complexity theorems (`MinimalInfoBounds.lean`,
  `MinimalInfoComplexity.lean`).

### 8. Block Row Operator-Norm Sum vs `‖R‖` on General Zero-Sum Polymatrix Games

- **Source location**: `PolymatrixArxiv.tex` lines 1239–1243.
- **Note**: Line 1239 states `‖R‖_2 ≤ max_i ∑_j ‖R^{(i,j)}‖_2` for general zero-sum
  polymatrix games, without requiring pairwise zero-sum/skew symmetry (`R^{(j,i)} = -(R^{(i,j)})ᵀ`)
  or taking the maximum with the column sum `max_j ∑_i ‖R^{(i,j)}‖_2`. On non-skew zero-sum
  polymatrix games (where `xᵀ R x = 0` holds via cyclic compensation across distinct players), the
  block-row `ℓ²` norm sum can be strictly smaller than `‖R‖_2`.
- **Counterexample witness**: `Papers.arxiv_2407_20128.erratum_blockRowNormSum_not_upperBound`
  exhibits a `5`-player `1`-action zero-sum polymatrix game with `blockRowNormSum R = 1` and
  `2 ≤ ‖R‖`.
- **Formalization**: Formalize the general Schur block bounds `l2_opNorm_le_sqrt_block_row_col_sum` and
  `l2_opNorm_le_block_max`, together with `l2_opNorm_le_blockRowNormSum_of_pairwiseZeroSum` /
  `l2_opNorm_le_blockRowNormSum_of_skew` under block skew symmetry and the unconditional
  entrywise bound `l2_opNorm_le_Amax_mul_dmax_mul_maxEntry` (`SpectralNorm.lean`).

### 9. Skew-Circulant Eigenvalue Lower Bound and `Ω(k)` Growth (`k`-Regular Ring Graph Appendix)

- **Source location**: `PolymatrixArxiv.tex` lines 3440–3453 (appendix spectral analysis of
  `k`-regular ring graphs).
- **Note**:
  1. The printed Fourier lower bound on `|λ_j|` at lines 3440–3451 (taking `⌊k/4⌋` times the
     minimum sine difference over all `1 < m < ℓ ≤ ⌈N/2⌉`) can exceed `|λ_j|` due to sign
     cancellation even on contiguous ring graphs (`N = 8, k = 6, j = 2` and `N = 9, k = 8, j = 2`).
  2. The general `‖A‖_2 = Ω(k)` claim for arbitrary skew-symmetric `k`-regular circulants (line 3452)
     requires contiguous structure rather than regularity alone: the `7`-node Paley skew-circulant
     is `(N - 1)`-regular (`k = 6`), yet `‖A‖_2 = √7` (more generally `√N` for Paley tournaments).
- **Counterexample witness**: `Papers.arxiv_2407_20128.erratum_circulant_eig_lb_and_omega_k`
  (`SpectralNorm.lean`, stated on canonical `Matrix.CirculantFourier.circulantPosEigval`) certifies
  all three instances: `(N = 8, k = 6, j = 2)`, `(N = 9, k = 8, j = 2)`, and the `7`-node Paley
  skew-circulant (`‖A‖_2 = Real.sqrt 7 < 6`).
- **Formalization**: Formalize the exact Fourier spectral identity `l2_opNorm_rowCirculant_eq_max_fourier`,
  the universal upper bound `l2_opNorm_le_of_isSkewCirculant`, and the linear lower bound
  `l2_opNorm_contiguousRing_ge` (`k / 6 ≤ ‖Matrix.rowCirculant (contiguousRingSymbol N k)‖`) for
  contiguous `k`-regular ring graphs (`SpectralNorm.lean`).

### 10. Omitted `max 0`, `T₁^(1 + ν)`, and `(1 + k₀)^(1 - η)` in Theorem 2 / Corollary 3, and Line 3770

- **Source location**: `PolymatrixArxiv.tex` lines 1183–1202 (Theorem 2),
  3563–3583 (Corollary 3), and 3770 (appendix proof of Proposition 1).
- **Note**:
  1. Even under canonical `π₀ = uniformProfile`, `q₀ = 0`, Matching Pennies has `3 T₁ < ε`, making
     the unguarded `Real.log (3 T₁ / ε)` in parts `(a, b)` strictly negative.
  2. Part `(b)` of both theorems omits the additive `(1 + k₀)^(1 - η)` offset (and `- k₀`) inside
     `{...}^{1 / (1 - η)}`; taking `η → 1⁻` pushes the printed complexity RHS below `1`, refuting
     every `K : ℕ` below it on `R_dom = twoPlayerBlockMatrix !![1, 1; -1, -1]` (where
     `∫ nashGap R_dom (π 0) = 1 > 1 / 2 = ε`). Part `(b)` also uses `k₀` in place of
     `(2η / ((1 - 2r) β₀))^{1/(1-η)} ≤ k₀` and shifts `β_k` as `β₀ / (k + 1 + k₀)^η` (0-indexed).
  3. Under general initial `q₁` (`PolymatrixArxiv.tex` line 1160), Theorem 2 and Corollary 3
     omit `(max 1 T₁)^(1 + ν)` from `β_0` and `K(ε)`; choosing a large initial `q₁` on `R_dom`
     (`nashGap R_dom π₀ = 1 > ε`) makes `α_k` violate the TD contraction condition in
     Lemma 2.
  4. Line 3770 (display `(i)` in the appendix proof of Proposition 1) prints an extraneous leading
     factor `τ` in front of the KL-entropy expansion before canceling it at line 3774 (the
     statement of Proposition 1 itself holds unchanged).
- **Counterexample witnesses**:
  - `Papers.arxiv_2407_20128.erratum_thmMinInfo_missing_T1_and_eta_to_one`
    (`MinimalInfoWitness.lean`) constructs strict `AlgPartial` stochastic processes (`π 0 = uniformProfile`,
    `q 0 = 0`, `α = β / timescaleSep`) witnessing (1) `3 T₁ < 1 / 2` and `log (3 T₁ / (1 / 2)) < 0`
    on Matching Pennies, (2) `((1 - η) C)^(1 / (1 - η)) < 1` while `1 / 2 < ∫ nashGap R_dom (π K)`
    for all `K ≤ ((1 - η) C)^(1 / (1 - η))` on `R_dom`, and (3) the unbounded-`T₁` TD contraction
    failure on `R_dom` with `ε < nashGap R_dom π₀`.
  - `Papers.arxiv_2407_20128.erratum_appPropLyapKL_extra_tau` (`Errata.lean`) verifies that
    display `(i)` at line 3770 differs by a factor of `2` at `τ = 2` on Matching Pennies.
- **Formalization**: Formalize `thmMinInfoPoly_const`, `thmMinInfoPoly_invPoly`, `thmMinInfo_const`, and
  `thmMinInfo_invPoly` (`MinimalInfoComplexity.lean`) with explicit `(max 1 T₁)^(1 + ν)`,
  `(1 + k₀)^(1 - η)`, `- k₀`, `max 0 (Real.log (3 T₁ / ε))`, and the `(1 - 2r)`-adjusted `k₀`
  condition.

### 11. Misplaced `e` Factor in Inverse-Polynomial Boundary-Distance Lemmas (Lemmas 4, 7, and 8)

- **Source location**: `PolymatrixArxiv.tex` lines 1845 (Lemma 4), 2945 and 2955
  (Lemma 7(b)), 2983 (Lemma 8(b)), and 3396 (appendix proof of Lemma 8).
- **Note**: Factoring out the `k = 1` term in the appendix proof of Lemma 8 (line
  3379) gives `exp(-1) exp(...) ≥ A_max δ`, so `exp(1)` multiplies `A_max δ` in the denominator
  (`log(1 / (e A_max δ))`), not the numerator (`log(e / (A_max δ))`). Likewise, the optimal
  `δ(ε, ν)` for inverse-polynomial stepsizes is `(ε / (3 T₁))^{1 + ν} / (e A_max)` rather than
  `(ε / (3 T₁))^{1 + ν} e / A_max`. Additionally, line 2955 omits the `- 1` compared to line 1766
  (Lemma 3(b)).
- **Counterexample witness**: `Papers.arxiv_2407_20128.erratum_lemUpperBound_e_factor`
  (`MinimalInfoWitness.lean`) constructs strict `AlgPartial` trajectories (`π 0 = uniformProfile`,
  `q 0 = 0`, `α (k + 1) = β (k + 1) / timescaleSep R r τ ∈ (0, 1)`) via `exists_isAlgPartialProcess`
  where (1) every printed hypothesis of Lemma 8(b) holds on
  `R_dom = twoPlayerBlockMatrix !![1, 1; -1, -1]` at `K = 3, δ = 1 / 2` yet
  `¬ IsDeltaGood (1 / 2) 3 π` (failing at `k = 2` for every `ω`), and (2) every printed hypothesis
  of Lemma 4(b) and Lemma 7(b) holds on
  `R_sym = twoPlayerBlockMatrix !![1, -(1 / 2); -(1 / 2), 1]` (`‖R_sym‖ = 3 / 2`,
  `ε = 1 / 2 ≤ 4 ‖R_sym‖^2`, `ν = 1 / 4`, `T₁ = 79 / 240`) with `δ_printed ∈ (1 / 2, 1)` and
  `¬ IsDeltaGood δ_printed 1 π`.
- **Formalization**: Formalize `lemUpperBound_general_invPoly`, `lemUpperBoundFull_invPoly`, and
  `lemUpperBound` (`MinimalInfoBounds.lean`) with `e` in the denominator
  (`(ε / (3 T₁))^{1 + ν} / (e A_max)` and `log(1 / (e A_max δ))`).

## Source & Attribution

- **Title**: *Finite-Sample Guarantees for Learning Dynamics in Zero-Sum Polymatrix Games*
- **Author(s)**: Fathima Zarin Faizal, Asuman Ozdaglar, Martin J. Wainwright
- **Copyright**: Copyright © 2025 Fathima Zarin Faizal, Asuman Ozdaglar, Martin J. Wainwright (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.20128 (`arXiv:2407.20128v3`); arXiv math.OC
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map and Upstream Carriers

All paper declarations live strictly inside `namespace Papers.arxiv_2407_20128`:

- [`Papers/arxiv_2407_20128.lean`](Papers/arxiv_2407_20128/): top-level export module importing all
  ten paper submodules.
- [`Defs.lean`](Papers/arxiv_2407_20128/Defs.lean): polymatrix payoffs (`IsPolymatrixPayoff`, `IsZeroSumPolymatrixGame`),
  Nash equilibrium and Nash gap (`IsNashEquilibrium`, `IsEpsNashEquilibrium`, `nashGap`),
  $\tau$-regularized best response (`regBestResp`, `IsTauRegNashEquilibrium`), Lyapunov functions
  (`stratLyap`, `harrisLyap`, `altLyap`, `klLyap`, `qLyap`, `totLyap`) built directly on canonical
  `InformationTheory.finiteShannonEntropy`, dynamics (`algFullStep`, `algFullIter`,
  `algPartialStrategyStep`, `tdStep`, `tdStepNeg`, `IsAlgPartialProcess`, `IsDeltaGood`),
  step-size choices, and two-player blocks.
- [`LyapunovBasic.lean`](Papers/arxiv_2407_20128/LyapunovBasic.lean): bridges to canonical game-theory primitives,
  Legendre–Fenchel `logSumExp` duality, Nash gap upper bound, KL equivalence (Proposition 1),
  strict convexity, Brouwer existence, and uniqueness of $\tau$-regularized Nash equilibria.
- [`LyapunovSmoothness.lean`](Papers/arxiv_2407_20128/LyapunovSmoothness.lean): `EuclideanSpace ℝ (Σ i, A i)` coordinates,
  exact gradient (`gradStratLyap`), $C^\infty$ smoothness and Hessian `l2_opNorm` bound (`‖R‖² / τ`),
  global $\tau^{-1}$-Lipschitzness of `regBestResp`, negative drift, and quadratic lower bounds.
- [`SpectralNorm.lean`](Papers/arxiv_2407_20128/SpectralNorm.lean): two-player block norm equality, Kronecker product
  factorization, Schur row/column block norm bounds, star-graph exact norm, skew-circulant
  unitary Fourier diagonalization (`l2_opNorm_rowCirculant_eq_max_fourier` on canonical
  `Matrix.CirculantFourier.circulantPosEigval`), `k`-regular contiguous ring linear bounds
  (`k / 6 ≤ ‖A‖ ≤ k`), mixed weak/strong edge bounds, and the circulant counterexample witness
  (`erratum_circulant_eig_lb_and_omega_k`).
- [`FullInfo.lean`](Papers/arxiv_2407_20128/FullInfo.lean): one-step strategy Lyapunov drift, discrete linear drift
  unrolling, and repaired finite-sample Nash gap and complexity guarantees (Theorem 1,
  Corollary 1, Corollary 2).
- [`MinimalInfoDrift.lean`](Papers/arxiv_2407_20128/MinimalInfoDrift.lean): deterministic one-step expectation over
  action profiles, integrability and conditional-expectation pull-out along $\delta$-good
  processes, stochastic coupled drift (`integral_totLyap_succ_le`), total Lyapunov drift
  (`integral_totLyap_succ_totalDrift_le`), and scalar unrolling lemmas.
- [`MinimalInfoBounds.lean`](Papers/arxiv_2407_20128/MinimalInfoBounds.lean): repaired conditional Nash gap drift and
  complexity bounds (Lemma 6, Lemma 3) and inverse-polynomial / constant
  boundary-distance control (Lemma 8, Lemma 7, Lemma 4).
- [`MinimalInfoComplexity.lean`](Papers/arxiv_2407_20128/MinimalInfoComplexity.lean): explicit $\nu$-dependent parameter
  families with vanishing $\nu \to 0^+$ asymptotics (`tendsto_g_zero`, `tendsto_twoPlayerG_zero`),
  and unconditional repaired minimal-information polynomial-time complexity bounds
  (Theorem 2, Corollary 3).
- [`Errata.lean`](Papers/arxiv_2407_20128/Errata.lean): `sorry`-free counterexample witnesses under standard Lean axioms
  for items 1–8 and item 10(4) in [Formalization Notes](#formalization-notes).
- [`MinimalInfoWitness.lean`](Papers/arxiv_2407_20128/MinimalInfoWitness.lean): canonical Ionescu–Tulcea stochastic process
  realization (`exists_isAlgPartialProcess`), joint non-vacuity on `!![1, 1; -1, -1]` forcing
  `1 ≤ K` (`nonvacuity_thmMinInfoPoly_and_thmMinInfo`), and strict `AlgPartial` stochastic
  counterexample witnesses for items 10–11 (`erratum_thmMinInfo_missing_T1_and_eta_to_one`,
  `erratum_lemUpperBound_e_factor`).

Shared canonical upstream carriers reused directly:
- `PaperLib.InformationTheory.Entropy.Tsallis` (`InformationTheory.finiteShannonEntropy`, `finiteShannonEntropy_nonneg`, `finiteShannonEntropy_le_log_card`).
- `PaperLib.InformationTheory.{Entropy.Shannon,Softmax.Basic,Softmax.Projection}` (`InformationTheory.shiftedNegEntropy`, `InformationTheory.temperedSoftmax`, Legendre–Fenchel `logSumExp` identities, strict convexity).
- `PaperLib.Optimization.GameTheory.{Basic,NearPotentialGame,RegularizedMatrixGame}` (`isSimplexWeightOn`, `IsMixedNashEquilibrium`, `IsEpsMixedNashEquilibrium`, `nikaidoIsodaRegretOn`).
- `PaperLib.Analysis.{GibbsMeasuresAs.LogSumExp,Matrix.HadamardProduct,Matrix.OperatorNormSchur}` (`Finset.logSumExp`, block Schur operator norm bounds).
- `PaperLib.LinearAlgebra.Matrix.{CirculantFourier,CirculantSpectral}` (`Matrix.dftMatrix`, `Matrix.CirculantFourier.circulantEigval`, `Matrix.CirculantFourier.circulantPosEigval`, `Matrix.rowCirculant`).
- `TauCeti.AlgebraicTopology.Singular.BrouwerFixedPoint` (existence of $\tau$-regularized Nash equilibria).
- `TauCeti.Analysis.Matrix.L2OpNorm` (`Matrix.l2_opNorm_mulVec`, `Matrix.l2_opNorm_conjTranspose_mul_self`, `Matrix.l2_opNorm_diagonal`, Schur bounds).
- `Mathlib.Probability.Kernel.IonescuTulcea.Traj` (`ProbabilityTheory.Kernel.traj`, `Filtration.piLE`, `Kernel.condExp_traj`).

## Correspondence with `PolymatrixArxiv.tex` (`arXiv:2407.20128v3`)

| Source item (`PolymatrixArxiv.tex`) | Lean declaration(s) | Hypotheses: source vs Lean | Conclusion: source vs Lean | Definitions used | Fidelity rules checked | Verdict |
|:--- |:--- |:--- |:--- |:--- |:--- |:--- |
| Section 2.1, Eqs. (1)–(3) (L579–615) | `IsPolymatrixPayoff`, `IsZeroSumPolymatrixGame`, `IsNashEquilibrium`, `IsEpsNashEquilibrium`, `nashGap`, `isNashEquilibrium_iff_isMixedNashEquilibrium`, `nashGap_eq_nikaidoIsodaRegretOn` | Finite player type `ι`, finite nonempty action types `A i`, block payoff matrix `R` with zero diagonal blocks and entries in `[-1, 1]`, mixed simplex profiles `IsProbDist`. | Equivalence with canonical `GameTheory` mixed Nash equilibria and Nikaidô–Isoda regret; `nashGap_nonneg` and `isEpsNashEquilibrium_of_nashGap_le`. | Canonical `IsProbDist` / `isSimplexWeightOn`, `expectedPayoff`, `polymatrixUtility`. | Equivalence verified in `LyapunovBasic.lean`; zero surrogate simplex carriers. | `FAITHFUL` |
| Section 2.2.1, Eqs. (4b), (4c), (5) (L659–708) | `InformationTheory.finiteShannonEntropy`, `regBestResp`, `IsTauRegNashEquilibrium`, `regBestResp_eq_softmax`, `sSup_inner_add_tau_shannonEntropy` | Simplex distribution `p : A i → ℝ`, regularization parameter `0 < τ`, payoff matrix `R`. | `regBestResp` agrees with `InformationTheory.temperedSoftmax` and attains `sSup` of `⟪π̂, q⟫ + τ * finiteShannonEntropy π̂` over the simplex. | `InformationTheory.finiteShannonEntropy`, `InformationTheory.shiftedNegEntropy`, `InformationTheory.temperedSoftmax`. | Non-negativity, `[0, log A_i]` entropy range, and strict positivity of `regBestResp` verified. | `FAITHFUL` |
| Algorithm 1 (L769–783) | `algFullStep`, `algFullIter`, `isProbDist_algFullIter` | Simplex profile `π`, `0 < τ`, stepsizes `β_k ∈ [0, 1]`. | Exact discrete iteration `π_{k+1} = (1 - β_k) π_k + β_k σ_τ(q(π_k))` preserves `IsProbDist` at every step `K`. | `algFullStep`, `algFullIter`, `regBestResp`. | Exact algebraic update preserved; simplex invariance checked for all `K : ℕ`. | `FAITHFUL` |
| Algorithm 2, Eqs. (7), (8a), (8b) (L820–917) | `algPartialStrategyStep`, `tdStep`, `tdStepNeg`, `IsAlgPartialProcess`, `exists_isAlgPartialProcess`, `erratum_tdStepNeg_sign` | Filtered probability space `(Ω, mΩ, μ, ℱ)` with `IsProbabilityMeasure μ`, `β (k + 1) ∈ [0, 1]`, adapted updates, conditional action sampling `∏ i, π k ω i (x i)`. | Canonical Ionescu–Tulcea realization (`Kernel.traj` on `Filtration.piLE`) inhabits `IsAlgPartialProcess` for any game and valid `(π₀, q₀)`; `erratum_tdStepNeg_sign` refutes printed `-` sign at L821/843/856/900. | `ProbabilityTheory.Kernel.traj`, `tdStep`, `algPartialStrategyStep`. | Sign discrepancy documented in [Formalization Notes](#formalization-notes) §1; `tdStep` matches proof L2532. | `SOURCE_REPAIRED` (see [Formalization Notes](#formalization-notes)) |
| Section 2.3, Eqs. (9)–(12) (L948–988) | `stratLyap`, `qLyap`, `totLyap`, `stratLyap_eq_sum_logSumExp`, `nashGap_le_stratLyap`, `stratLyap_nonneg`, `tauRegNashEquilibrium_isEpsNashEquilibrium` | Zero-sum polymatrix game `IsZeroSumPolymatrixGame R`, `0 ≤ τ`, `∀ i, IsProbDist (π i)`. | `nashGap R π ≤ stratLyap R τ π`, `0 ≤ stratLyap`, `0 ≤ qLyap`, and `τ ≤ ε / (N log A_max)` implies any `τ`-reg NE is an `ε`-NE. | `Finset.logSumExp`, `InformationTheory.finiteShannonEntropy`, `IsZeroSumPolymatrixGame`, `stratLyap`, `qLyap`, `totLyap`. | Explicit `0 ≤ τ` and `IsProbDist` guards avoid totalized `log 0` and degenerate simplices. | `FAITHFUL` |
| Theorem 1(a, b, c) (L1018–1052) | `nashGap_algFullIter_const_le`, `nashGap_algFullIter_invLinear_le`, `nashGap_algFullIter_invPoly_le`, `erratum_invLinear_beta_step_one`, `erratum_invPoly_offset_fullInfo` | `IsZeroSumPolymatrixGame R`, `0 < τ`, `∀ i, IsProbDist (π₁ i)`, `(a)` `β ∈ (0, 1)`, `(b)` `β ∈ (1, 2]` with shifted `β / (m + 1)`, `(c)` `β, η ∈ (0, 1)` with `(2 η / β)^{1/(1 - η)} ≤ k₀ + 1`. | Exact geometric, inverse-linear, and inverse-polynomial Nash gap decay bounds after `K` full-information steps. | `algFullIter`, `nashGap`, `stratLyap`, `maxActions`. | Part `(a)` matches verbatim; `(b)` shifts `k ↦ k + 1` ([Formalization Notes](#formalization-notes) §2); `(c)` repairs `k₀` ([Formalization Notes](#formalization-notes) §3). | `SOURCE_REPAIRED` (see [Formalization Notes](#formalization-notes)) |
| Corollary 1(a, b, c) (L1075–1108) | `corFullInfoPoly_const`, `corFullInfoPoly_invLinear`, `corFullInfoPoly_invPoly_of_le`, `corFullInfoPoly_invPoly`, `erratum_fullInfo_init_small_and_invLinear_scale` | `IsZeroSumPolymatrixGame R`, `2 ≤ maxActions A`, `0 < ε`, valid initial `π₁`, `0 < ‖R‖` and `β < 1` regime in `(a)`, repaired `K` thresholds using `max 0 (log (3 V₁ / ε))` and `(3 V₁ / ε)^{1/β}`. | `nashGap R (algFullIter ...) ≤ ε` for any `K` meeting the repaired iteration complexity threshold. | `algFullIter`, `nashGap`, `stratLyap`. | Repairs negative `log(V₁ / ε)` when `V₁ < ε`, missing `V₁` term in `(b)`, `0 < ‖R‖` & `β < 1` in `(a)`, and `k₀` threshold ([Formalization Notes](#formalization-notes) §§2–4). | `SOURCE_REPAIRED` (see [Formalization Notes](#formalization-notes)) |
| Theorem 2(a, b) (L1175–1205) | `thmMinInfoPoly_const`, `thmMinInfoPoly_invPoly`, `nonvacuity_thmMinInfoPoly_and_thmMinInfo`, `erratum_thmMinInfo_missing_T1_and_eta_to_one` | `IsZeroSumPolymatrixGame R`, `0 < ‖R‖`, `2 ≤ maxActions A`, `ε ∈ (0, 1)`, `ε ≤ 4 ‖R‖²`, `0 < ν`, `η ∈ (0, 1)`, `IsAlgPartialProcess`, `(maxActions A)⁻¹ ≤ π 0`, `Integrable qLyap_0`, explicit `T₁^(1 + ν)`, `(1 + k₀)^{1 - η}`, and `(2η / ((1 - 2r) β₀))^{1/(1 - η)} ≤ k₀`. | Existence of `K` obeying the repaired `O(ε^{-(8 + ν)} log(3 T₁ / ε))` (or `^{1/(1 - η)}`) bound with `∫ nashGap R (π K) ∂μ ≤ ε`; `!![1, 1; -1, -1]` witness checks joint satisfiability with `1 ≤ K`. | `gTauChoice`, `gAlphaBetaChoice`, `g1Choice`, `g2Choice`, `g3Choice`, `totLyap`. | Repairs omitted `T₁^(1 + ν)`, `(1 + k₀)^{1 - η}`, `max 0`, and `ε ≤ 4 ‖R‖²` ([Formalization Notes](#formalization-notes) §§7, 10, 11). | `SOURCE_REPAIRED` (see [Formalization Notes](#formalization-notes)) |
| Section 3.3, Figures 1(a)–1(b), `k`-regular ring appendix (L1239–1391, L3403–3454) | `l2_opNorm_edgeBlockMatrix`, `l2_opNorm_le_sqrt_block_row_col_sum`, `l2_opNorm_le_blockRowNormSum_of_skew`, `l2_opNorm_le_Amax_mul_dmax_mul_maxEntry`, `l2_opNorm_starSkew`, `l2_opNorm_starAdj6`, `l2_opNorm_rowCirculant_eq_max_fourier`, `l2_opNorm_contiguousRing_ge`, `l2_opNorm_contiguousRing_le`, `l2_opNorm_weakStrongRing_le`, `erratum_blockRowNormSum_not_upperBound`, `erratum_circulant_eig_lb_and_omega_k` | Arbitrary / pairwise-skew polymatrix block matrices `R`, star graph (`starAdj6` matching `figs/fig_star.pdf`), `IsSkewCirculant r k`, `contiguousRingSymbol N k` (`figs/fig_ring.pdf`), mixed strong/weak ring weights `ρ, ω ∈ [0, 1]`. | Proves Kronecker norm equality, Schur block row/col bounds, exact star norm `√(N - 1)` (`√5` for Fig 1(a)), exact Fourier spectral norm of row-circulants, `k / 6 ≤ ‖A‖ ≤ k` on contiguous rings, and `k ‖P‖ (ρ + (1 - ρ) ω)` bound; refutes general row-sum and non-contiguous `Ω(k)` claims. | `Matrix.l2OpNorm`, `edgeBlockMatrix`, `Matrix.rowCirculant`, `Matrix.CirculantFourier.circulantPosEigval`, `contiguousRingSymbol`. | Formalizes both Figures 1(a)–1(b) faithfully and repairs Schur/circulant gaps ([Formalization Notes](#formalization-notes) §§8–9). | `SOURCE_REPAIRED` (see [Formalization Notes](#formalization-notes)) |
| Eq. (14) and Lemma 1(a, b) (L1417–1535, L2295–2399) | `gradStratLyap`, `contDiff_two_stratLyapVec`, `l2_opNorm_hessStratLyapVec_le`, `l2_norm_gradStratLyap_sub_le`, `gradStratLyap_inner_regBestResp_sub_le`, `stratLyap_algFullStep_le` | `IsZeroSumPolymatrixGame R`, `0 < τ`, `β ∈ [0, 1]`, `IsProbDist` profiles. | Proves `‖∇² V‖ ≤ ‖R‖² / τ`, `L`-smoothness of `gradStratLyap`, negative drift along `σ_τ(q(π)) - π`, and one-step drift `V(π_{k+1}) ≤ (1 - β) V(π_k) + N τ β log A_max + N ‖R‖² β² / τ`. | `stratLyapVec`, `hessStratLyapVec`, `expectedPayoffCLM`, `TauCeti.Analysis.Matrix.L2OpNorm`. | Full Fréchet calculus proof without axiomatizing smoothness; constants match Lemma 1. | `FAITHFUL` |
| Lemma 2 and Section 4.2 total-drift analysis (L1632–1726, L2412–2735) | `totLyap_step_expected_le`, `integral_totLyap_succ_le`, `integral_totLyap_succ_totalDrift_le`, `timescaleSep_le_r_quarter`, `erratum_coupledDrift_fails_large_tau`, `erratum_timescaleSep_gt_r_small_norm` | `IsZeroSumPolymatrixGame R`, `0 < τ ≤ 1`, `r ∈ (0, 1/2)`, `0 < δ`, `β ∈ [0, 1]`, `0 < α ≤ 1`, `IsDeltaGood δ (k + 1) π`, `ε ≤ 4 ‖R‖²` for timescale matching. | Proves conditional-expectation coupled drift (Lemma 2) and combined `totLyap` drift; refutes omitting `τ ≤ 1` and small-`‖R‖` guard. | `totLyap`, `timescaleSep`, `IsAlgPartialProcess`, `IsDeltaGood`. | Explicit `τ ≤ 1`, `β ∈ [0, 1]`, `α ≤ 1`, and `ε ≤ 4 ‖R‖²` repairs ([Formalization Notes](#formalization-notes) §§5, 7). | `SOURCE_REPAIRED` (see [Formalization Notes](#formalization-notes)) |
| Lemma 5(a, b) (L2453–2476, L3090–3315) | `l2_norm_regBestResp_sub_le`, `stratLyap_ge_half_tau_mul_norm_sq`, `gradStratLyap_inner_regBestResp_perturbation_le_sharp`, `gradStratLyap_inner_regBestResp_perturbation_le` | `IsZeroSumPolymatrixGame R`, `0 < τ` (both `(a)` and `(b)` hold for all `0 < τ`, without requiring `τ ≤ 1`), `∀ i, IsProbDist (π i)`, `0 < r`. | `(a)` `(τ / 2) ‖σ_τ(q(π)) - π‖² ≤ V(π)`, `(b)` perturbation inner product bounded by `r V(π) + N τ log A_max + ‖R‖² / (2 r τ³) ‖q - q(π)‖²`. | `stratLyap`, `gradStratLyap`, `regBestResp`, `jointL2NormSq`. | Proves both sharp `(b)` and paper-bound `(b)` cleanly from `τ⁻¹`-Lipschitzness of softmax. | `GENERALIZES` |
| Lemma 6(a, b) and Lemma 3(a, b) (L1736–1770, L2745–2904) | `lemDriftPartial_const`, `lemDriftPartial_invPoly`, `lemNGBoundPartial_const`, `lemNGBoundPartial_invPoly`, `erratum_lemDriftPartial_invPoly_exponent_and_k0` | `δ`-good trajectories up to `K`, `0 < τ ≤ 1`, `r ∈ (0, 1/2)`, `β₀ ∈ (0, β(ε, r, δ)]`, repaired `(2η / ((1 - 2r) β₀))^{1/(1 - η)} ≤ k₀` and `(1 + k₀)^{1 - η}`. | Expected Nash gap unrolled drift bounds and conditional iteration complexities for constant and inverse-polynomial stepsizes. | `scalar_const_drift_unroll`, `scalar_invPoly_drift_unroll_gen`, `tauChoice`, `betaChoice`. | Generalizes to any `β₀ ∈ (0, β(ε, r, δ)]`; fixes exponent & offset ([Formalization Notes](#formalization-notes) §6). | `SOURCE_REPAIRED` (see [Formalization Notes](#formalization-notes)) |
| Lemma 4(a, b), Lemma 7(a, b), Lemma 8(a, b) (L1836–1854, L2913–2987, L3320–3398) | `lemUpperBound_general_const`, `lemUpperBound_general_invPoly`, `lemUpperBoundFull_const`, `lemUpperBoundFull_invPoly`, `lemUpperBoundFull_const_of_choice`, `lemUpperBoundFull_invPoly_of_choice`, `lemUpperBound`, `erratum_lemUpperBound_e_factor` | `β, δ ∈ (0, 1)` (with `β₀ < 1/2` and exact source condition `-(ξ * β₁) ≤ Real.log (1 - β₁)` in `(b)`), `(maxActions A)⁻¹ ≤ π 0`, universally quantified `ξ ∈ (1, 1 + ν)` / `(1, √(1 + ν))` (plus explicit `rChoice ν`, `xiChoice ν` instantiations), repaired denominator `e` in `(b)`. | `IsDeltaGood δ K π` up to the required time threshold for both schedules; `erratum_lemUpperBound_e_factor` refutes numerator `e` under strict `AlgPartial` standing hypotheses. | `rChoice`, `xiChoice`, `IsDeltaGood`, `algPartialStrategyStep_ge`. | Exact source `hξ_log`, universally quantified `ξ`, and repaired `e` placement ([Formalization Notes](#formalization-notes) §11). | `SOURCE_REPAIRED` (see [Formalization Notes](#formalization-notes)) |
| Corollary 2(a, b, c) and Corollary 3(a, b) (L3457–3585) | `l2_opNorm_twoPlayerBlockMatrix`, `thmFullInfo_const`, `thmFullInfo_invLinear`, `thmFullInfo_invPoly`, `thmMinInfo_const`, `thmMinInfo_invPoly` | Two-player payoff matrix `Rbar : Matrix B₁ B₂ ℝ` (`abs (Rbar a b) ≤ 1`), `2 ≤ max (Fintype.card B₁) (Fintype.card B₂)`, `0 < ‖Rbar‖`, uniform/valid initializations, repaired `τ`, `β`, `k₀`, and `K` conditions. | Specializes all full-information and minimal-information finite-sample guarantees to `twoPlayerBlockMatrix Rbar` with `‖R‖ = ‖Rbar‖` and `N = 2`. | `twoPlayerBlockMatrix`, `twoPlayerProfile`, `twoPlayerGTau`, `twoPlayerG1`, `twoPlayerG2`, `twoPlayerG3`. | Fixes missing `log A_max` in Corollary 2, shifted `β_k`, `β < 1` regime, and Corollary 3 terms ([Formalization Notes](#formalization-notes) §§2–4, 10). | `SOURCE_REPAIRED` (see [Formalization Notes](#formalization-notes)) |
| Proposition 1 and its appendix proof (L3588–3800) | `klLyap_eq_sum_sub_entropy_add_logSumExp`, `altLyap_eq_tau_mul_klLyap`, `strictConvexOn_altLyap`, `strictConvexOn_klLyap`, `exists_isTauRegNashEquilibrium`, `isMinOn_klLyap_iff_isTauRegNashEquilibrium`, `existsUnique_isTauRegNashEquilibrium`, `erratum_appPropLyapKL_extra_tau` | `IsZeroSumPolymatrixGame R`, `0 < τ`, `∀ i, IsProbDist (π i)`. | Proves `altLyap R τ π = τ * klLyap R τ π`, strict convexity on the product simplex, Brouwer existence, and global uniqueness (`∃!`) of the `τ`-regularized NE; `erratum_appPropLyapKL_extra_tau` notes the intermediate `τ` typo at L3770. | `altLyap`, `klLyap`, `TauCeti.AlgebraicTopology.Singular.BrouwerFixedPoint`. | Statement holds unconditionally; intermediate L3770 display documented ([Formalization Notes](#formalization-notes) §10). | `SOURCE_REPAIRED` (see [Formalization Notes](#formalization-notes)) |

## Verification

- All modules under `Papers/arxiv_2407_20128/` and `Papers/arxiv_2407_20128.lean` are verified with:
  ```bash
  lake build
  lake exe runLinter --no-build
  lake exe module-system Papers.arxiv_2407_20128
  lake exe axioms --module Papers.arxiv_2407_20128
  ```
- Joint hypothesis non-vacuity is established under standard Lean axioms by
  `Papers.arxiv_2407_20128.nonvacuity_thmMinInfoPoly_and_thmMinInfo` on the dominant-action
  zero-sum game `!![1, 1; -1, -1]` (`nashGap R π₀ = 1 > 1 / 2 = ε`, forcing `1 ≤ K`), constructing
  four genuine `IsAlgPartialProcess` trajectories with explicit `π 0 = uniformProfile`, `q 0 = 0`,
  `(α, β, k₀)` schedules, and `1 ≤ K` via `exists_isAlgPartialProcess`.
