# Formalization of `arXiv:2411.04000v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Sabir Ahammed and Molla Basir Ahamed, *"The Bohr radius for operator
valued functions on simply connected domain"* (`arXiv:2411.04000v1`,
`main.tex`).

## Formalization Notes

The notes below record statement discrepancies, missing hypotheses, and sharpness adjustments
identified while formalizing Sabir Ahammed and Molla Basir Ahamed, *"The Bohr radius for operator
valued functions on simply connected domain"* (`arXiv:2411.04000v1`,
`main.tex`) under standard Lean axioms. Every entry below is paired
with a formal Lean counterexample theorem and repaired positive result inside
`namespace Papers.arxiv_2411_04000`.

1. **Normality of `A₀` omitted in the definition of `λ_H(Ω)` (`\label{e-2.3}`, `main.tex:347–350`)**
   - *Discrepancy*: Equation `\label{e-2.3}` defines `λ_H(Ω)` as a supremum of
     `‖A_n‖ / ‖I - |A₀|²‖` over all `f ∈ H^∞(Ω, B(H))` with `‖f(z)‖ ≤ 1` and `A₀ ≠ 0`, without
     requiring `A₀` to be a normal operator.
   - *Counterexample*: `unbounded_coeff_ratio_without_isStarNormal_l2`
     (`OperatorCoefficientBounds.lean`) constructs unit-ball holomorphic functions on `B(0, 1)`
     valued in `B(ℓ²(ℕ))` (via the unilateral shift) for which `I - |A₀|² ≠ 0` yet
     `‖A₁‖ / ‖I - |A₀|²‖ > M` for arbitrarily large `M`.
   - *Repair*: `lambdaH` restricts to `IsStarNormal (f 0)`, matching the operator Anderson–Rovnyak
     coefficient framework (`norm_maclaurinCoeff_le_lambdaH_mul`, `lambdaH_ball_zero_one`,
     `lambdaH_shiftedDisk`).

2. **Omitted `(1 + |a|)^{n-1}` factor in Lemma A (`\label{Lem-BS-4.1}`, `main.tex:791–797`)**
   - *Discrepancy*: Lemma A writes `(1 - |a|²)^{n-1} ‖B^{(n)}(a) / n!‖` on the left and
     `‖I - B*(a)B(a)‖^{1/2} ‖I - B(a)B*(a)‖^{1/2} / (1 - |a|²)` on the right, omitting a factor
     `(1 + |a|)^{n-1}` for `n ≥ 2` and `a ≠ 0` (also writing `‖f(z)‖` for `‖B(z)‖`).
   - *Counterexample*: `exists_counterexample_andersonRovnyak_printed`
     (`OperatorCoefficientBounds.lean`) gives an explicit scalar contraction `B` at `a = 1 / 2` and
     `n = 2` where the printed bound fails.
   - *Repair*: `norm_maclaurinCoeffAt_le_andersonRovnyak` includes the sharp factor
     `(1 + ‖a‖) ^ (n - 1)` (which equals `1` at `a = 0`, preserving the specialization used at
     `main.tex:798–801`).

3. **Omitted scalar initial-operator condition `A₀ = a₀ I` / `A_m = a_m I` (`main.tex:388–418, 438–444, 471–473, 950–968`)**
   - *Discrepancy*: Several statements omit the hypothesis that the leading coefficient is a scalar
     multiple of the identity operator (`A₀ = a₀ I` or `A_m = a_m I`), even though their proofs rely
     on it: Theorem C (`main.tex:438–444`), Theorem 2.1 (`\label{th-3.3}`, `main.tex:388–394`),
     Theorem 2.2 (`\label{th-3.4}`, `main.tex:405–411`), Theorem 2.3 (`\label{th-3.5}`,
     `main.tex:412–418`), the unrestricted infimum in Definition 2.2 (`main.tex:471–473`), and Lemma
     3.1 (`\label{lem-3.6}`, `main.tex:950–968`, whose statement also writes `g : 𝔻 → \overline{𝔻}`
     while concluding in terms of operator coefficients `A_n`).
   - *Counterexamples*: `exists_counterexample_nonscalar_a0_finTwo` (`OperatorCoefficientBounds.lean`),
     `refinedWeightedBohrRadius_finTwo_eq_zero` (`SimplyConnectedBohr.lean`, showing the unrestricted
     operator infimum in Definition 2.2 vanishes on `B(ℂ²)` even for `μ = 0, φ_n(r) = r^n`), and
     `exists_counterexample_lem31_nonscalar_a0_finTwo` (`ShiftedDiskAreaBohr.lean`).
   - *Repair*: Formalized with explicit scalar leading-coefficient hypotheses
     `maclaurinCoeff f 0 = a₀ • 1` or `maclaurinCoeff f m = a_m • 1` (`theoremC_bohr_shiftedDisk`,
     `bohr_areaPoly_le_one`, `bohr_quadCoeff_le_one`, `bohr_refinedSq_le_one`, `lemma31_ball_area_bohr`,
     `le_refinedWeightedBohrRadius_complex_clm`).

4. **Printed prefactor `2/3` vs. sharp bound `1/2` in Theorem 2.3 (`\label{th-3.5}`, `main.tex:412–418, 743–762`)**
   - *Discrepancy*: Theorem 2.3 states `𝒞_{λ_H}^f(r) ≤ 1` with coefficient
     `2 (1 + λ_H) r / (3 (1 - r))` multiplying `∑_{n=1}^∞ ‖A_n‖² r^{2n}` for
     `r ≤ 1 / (1 + 2 λ_H)`. In `main.tex:746`, simplifying `(1 + |a₀|)²` against `1 / (1 + |a₀|)`
     drops a factor `(1 + |a₀|)` on the `2/3` term, leading to `24 - (5 + |a₀|)(1 + |a₀|) ≥ 0`.
   - *Counterexample*: `exists_counterexample_thm23_printed_finSix` (`SimplyConnectedBohr.lean`)
     constructs a unit-ball holomorphic map into `B(ℂ⁶)` at `Ω = B(0, 1)` (`λ_H = 1`) and
     `r = 1 / 3` with `maclaurinCoeff f 0 = (9 / 10) • 1` whose printed sum strictly exceeds `1`.
   - *Repair*: `bohr_refinedSq_le_one` proves the inequality for all `0 ≤ β ≤ 1 / 2`,
     `bohr_refinedSq_half_le_one` gives the sharp `β = 1 / 2` endpoint, and
     `bohr_refinedSq_eq_one_iff` characterizes equality.

5. **Unconstrained continuous multiplier `μ : [0, 1] → [0, ∞)` (`main.tex:478–492, 783–787, 909–927, 973–1021, 1228–1237, 1325–1330`)**
   - *Discrepancy*: Theorem 2.4, Theorem 3.1,
     Applications (i)–(iii), and Theorem 4.3 allow an arbitrary non-negative
     continuous function `μ : [0, 1] → [0, ∞)` (or `μ = 1` for `p = 2` in Application (i)) while
     taking `|a_m| → 1⁻` or `a → 1⁻` in the proof so that the `μ(r)`-term disappears only in the
     limit. In addition, `main.tex:485` writes `\mathcal{A}_m(f_0, φ, r)` for
     `\mathcal{A}(f_m, φ, r)`, `main.tex:487, 787` write `R_Ω(p)` vs. `R_Ω(p, m)`, and
     `main.tex:776, 780` write `φ_m(r)` inside the sum over `n ≥ m + 1`.
   - *Counterexamples*: `exists_counterexample_thm24_unconstrained_mu` (`SimplyConnectedBohr.lean`),
     `exists_counterexample_thm31_unconstrained_mu` (`ShiftedDiskBohr.lean`),
     `exists_counterexample_app1_p_two_mu_one_finTwo`, `exists_counterexample_app2_unconstrained_mu`,
     `exists_counterexample_app3_unconstrained_mu` (`ShiftedDiskApplications.lean`), and
     `exists_counterexample_thm43_unconstrained_mu` (`BlochBohr.lean`).
   - *Repair*: Proved under explicit quantitative upper bounds on `μ(r)` and unconditionally for
     `μ = 0` (`refined_weighted_bohr_simplyConnected_le`, `refined_weighted_bohr_shiftedDisk_le`,
     `refined_bohr_shiftedDisk_p_one`, `refined_bohr_shiftedDisk_p_two`,
     `bohr_shiftedDisk_p_two_mu_zero`, `refined_bohr_shiftedDisk_evenGeom`,
     `bohr_shiftedDisk_evenGeom_mu_zero`, `refined_bohr_shiftedDisk_oddGeom`,
     `bohr_shiftedDisk_oddGeom_mu_zero`, `thm43_hilbert_nuBloch_bohrRogosinski`,
     `thm43_hilbert_nuBloch_bohrRogosinski_mu_zero`).

6. **Derivative criterion in Theorem D (`\label{BS-eqq-2.3}`, `main.tex:882–902`)**
   - *Discrepancy*: Theorem D (`main.tex:898–901`) states the sharpness condition as an equivalence
     between strict positivity of the radius-equation derivative at the root `R` and the sign flip
     beyond `R`.
   - *Counterexamples and sufficiency*: `eventually_strict_ineq_of_hasDerivAt_lt` establishes the
     one-way implication, while `exists_smooth_root_strict_right_deriv_eq_zero`
     (`OperatorCoefficientBounds.lean`) gives a smooth weight sequence `φ` with a sharp root at
     `R = 1 / 2` where the sign flips on `(1 / 2, 1)` even though the right derivative vanishes.

7. **Omitted `μ(r)` prefactor and parity indexing in Corollaries 2.3–2.5 (`main.tex:543–652`)**
   - *Discrepancy*: In Corollary 2.3 (`main.tex:579–589`) and Corollary 2.4 (`main.tex:611–621`),
     the displayed inequalities (`main.tex:582, 614`) omit the factor `μ(r)` before the infinite
     sum while the root equations (`main.tex:586, 618`) retain `μ(r)`. Corollaries 2.4 and 2.5
     (`main.tex:611–652`) also exhibit parity-indexing shifts (`φ_{2n+1}(r) = r^{2n-1}` vs.
     `r^{2n+1}` and `‖A_n‖` vs. `‖A_{2n}‖`/`‖A_{2n+1}‖`); minor index slips also appear in
     `main.tex:557` (`r^m` with `m ∈ ℕ₀`) and `main.tex:588` (`R_N` vs. `R_2`).
   - *Counterexamples*: `exists_unweighted_sqMulGeom_gt_one` and
     `exists_unweighted_evenPower_gt_one` (`WeightedBohrCorollaries.lean`) show that without the
     `μ(r)` prefactor, both unweighted sums exceed `1` at `r = 1 / 2` below the printed root.
   - *Repair*: `WeightedBohrCorollaries.lean` formalizes the `μ`-weighted inequalities and sharpness
     theorems for all five corollaries under both the full-series and parity-subsequence readings
     (`cor_bohr_rogosinski_*` and `exists_cor_bohr_rogosinski_*_gt`).

8. **Extremal construction and sharpness for `m ≥ 1, γ > 0` in Theorem 3.1 (`\label{BS-thm-3.1}`, `main.tex:1023–1056`)**
   - *Discrepancy*: For `m ≥ 1` and `γ > 0`, the proof's test function `F_{a,m}(z) = z^m h_a(z)`
     fails `‖F_{a,m}‖_{Ω_γ} ≤ 1` because `Ω_γ` contains points with `|z| > 1`. As a result, the
     printed root `R_{Ω_γ}(p, m)` need not be best possible when `m ≥ 1` and `γ > 0`. Also,
     `main.tex:1029, 1033` omit `z` in the denominator `1 - aγ - a(1 - γ)z`, `main.tex:1042, 1047`
     insert an extra `a` in the denominator inside `(a(1 - γ)/(a(1 - aγ)))^{2n}`, and
     `main.tex:1050` writes `φ_0(r)` for `φ_m(r)` and `\mathcal{M}^μ_{h_a}` for `F_{a,m}`.
   - *Witness*: `refined_bohr_shiftedDisk_holds_above_root_m_one` (`ShiftedDiskBohr.lean`) proves
     that at `γ = 1 / 2`, `p = 1`, `m = 1`, `φ_n(r) = r^n`, `μ = 0`, the printed root is `R = 3 / 7`
     while the Bohr inequality still holds strictly above `R` at `r = 4 / 9`.
   - *Repair*: Sharpness holds and is proved whenever `m = 0` or `γ = 0`
     (`exists_refined_weighted_bohr_shiftedDisk_gt`).

9. **Non-sharpness of the coefficient relation in Theorem 3.2 for `γ > 0` or `m ≥ 2` (`\label{th-3.6}`, `main.tex:935–948`)**
   - *Discrepancy*: Theorem 3.2 asserts that all coefficients `c₁, ..., c_m` satisfying
     `\label{BS-eq-2.6}` (`main.tex:940`) cannot be improved simultaneously with
     `r₀ = (1 + γ) / (3 + γ)`.
   - *Counterexamples and sharpness*: While `c₁ = 8 / 9` is sharp when `γ = 0, m = 1`
     (`exists_counterexample_thm32_gamma_zero_m_one_gt_eight_ninths`), the coefficient condition is
     not sharp for `γ > 0` (`thm32_strictly_larger_c1_when_gamma_pos`: at `γ = 1 / 2, m = 1`,
     `c₁ = 5 / 4 > 8 / 9` still satisfies the inequality) or for `m ≥ 2`
     (`thm32_strictly_larger_c1_when_m_two`: at `γ = 0, m = 2`, replacing `c₁ = 4 / 9` by `1 / 2`
     still satisfies the inequality) in `ShiftedDiskAreaBohr.lean`.

10. **Omitted odd tail sums in Application (ii) and missing square in Application (iii) (`main.tex:983–1001`)**
    - *Discrepancy (Application (ii), `main.tex:983–991`)*: When `φ_{2n}(r) = r^{2n}` and
      `φ_{2n+1}(r) = 0`, the tail sums `Φ_{2n+1}(r) = r^{2n+2} / (1 - r²)` are nonzero, so
      `main.tex:985, 989` undercount `𝒜(f₀, φ, r)` by dropping those terms (and mix scalar
      `|a₀|, |a_n|` with `‖A₀‖, ‖A_{2n}‖`).
    - *Discrepancy (Application (iii), `main.tex:993–1001`)*: The printed radius
      `R_3^γ(p) = (\sqrt{1 + p² (1 + γ)} - 1) / (p (1 + γ))` (`main.tex:1001`) omits the square on
      `(1 + γ)` under the square root; the true root of `(1 + γ) r = (2 / p) ∑_{n=1}^∞ r^{2n-1}` is
      `(\sqrt{1 + p² (1 + γ)²} - 1) / (p (1 + γ))` (and `main.tex:993` writes `n ≥ 0` alongside
      `n = 1` in the series).
    - *Witnesses and repairs*: `exists_refinedBohrTerm_zero_evenGeomWeightSeq_gt`,
      `printedOddShiftedBohrRadius_lt`, and
      `refined_bohr_shiftedDisk_holds_between_printed_and_actual_odd_radius`
      (`ShiftedDiskApplications.lean`), alongside `refined_bohr_shiftedDisk_evenGeom`,
      `refined_bohr_shiftedDisk_evenPower`, `refined_bohr_shiftedDisk_oddGeom`, and
      `refined_bohr_shiftedDisk_oddPower`.

11. **Operator Parseval step and statement slips in Theorems 4.1–4.3 (`\label{Th-BS-4.1}`–`\label{Th-BS-4.3}`, `main.tex:1206–1335`)**
    - *Discrepancy*: The proof equation `\label{Eq-BS-4.4}` (`main.tex:1251–1258`) integrates
      `‖∑_{s=1}^∞ s A_s z^{s-1}‖²` over `|z| = r` and bounds it below by
      `2 π r ∑_{s=1}^∞ s² ‖A_s‖² r^{2(s-1)}`, which treats the operator norm `‖·‖` on `B(H)` as
      satisfying a Hilbert-space Parseval identity. In addition, Theorem 4.2 (`main.tex:1218`) omits
      `≤ 1` after `‖f‖_{Ω_γ, ν}`, `main.tex:1289, 1305` swap `\eqref{Eq-BS-4.6}` and
      `\eqref{Eq-BS-4.66}`, `main.tex:1321, 1325` mix `𝒢` and `𝒬`, and `main.tex:1331` writes `≤ 1`
      for `≤ 0`.
    - *Counterexample*: `exists_counterexample_thm41_thm42_finFive` (`BlochBohr.lean`) constructs
      `f(z) = diag(z, z²/√2, z³/√3, z⁴/2, z⁵/√5)` in `B(ℂ⁵)` on `B(0, 1)` with `ν = 1 / 2` and
      `nuBlochNorm (ball 0 1) (1 / 2) f ≤ 1` whose Bohr majorant strictly exceeds `1` at `r = 3 / 5`,
      refuting the unadjusted `B(H)` statements of Theorems 4.1 and 4.2.
    - *Repairs*: `BlochBohr.lean` proves Theorems 4.1–4.3 faithfully for Hilbert-space-valued maps
      (`thm41_hilbert_nuBloch_bohr`, `thm42_hilbert_shiftedDisk_nuBloch_bohr`,
      `thm43_hilbert_nuBloch_bohrRogosinski`), scalar-multiple operators
      (`thm41_scalarOp_nuBloch_bohr`, `thm42_scalarOp_shiftedDisk_nuBloch_bohr`,
      `thm43_scalarOp_nuBloch_bohrRogosinski`), finite-dimensional `B(H)` with Hilbert–Schmidt
      scaling `Module.finrank ℂ H` (`thm41_finDim_op_nuBloch_bohr`,
      `thm42_finDim_op_shiftedDisk_nuBloch_bohr`, `thm43_finDim_op_nuBloch_bohrRogosinski_mu_zero`),
      and general Banach-valued maps via Cauchy estimates
      (`opBohrMajorant_le_of_nuBlochOn_shiftedDisk`).

## Source & Attribution

- **Title**: *The Bohr radius for operator valued functions on simply connected domain*
- **Author(s)**: Sabir Ahammed, Molla Basir Ahamed
- **Copyright**: Copyright © 2024 Sabir Ahammed, Molla Basir Ahamed (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.04000 (`arXiv:2411.04000v1`); arXiv math.CV (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

- **Namespace**: All declarations live strictly in `namespace Papers.arxiv_2411_04000`, exported via
  [Papers/arxiv_2411_04000.lean](Papers/arxiv_2411_04000/).
- **Canonical carriers**: Built on `Mathlib`, `TauCeti`, and `PaperLib` carriers including
  `Complex.AnalyticOn`, `ContinuousLinearMap` (`H →L[ℂ] H`), `ContinuousLinearMap.modulus`,
  `IsSimplyConnected`, `circleIntegral`, `PaperLib`'s conformal radius and Banach holomorphic
  Schwarz–Pick APIs, and `TauCeti`'s Riemann mapping existence theorem.

## Module Map

| Module | Summary of Contents | Source Correspondence |
|:--- |:--- |:--- |
| `Foundations.lean` | Maclaurin coefficients, `IsBoundedHolomorphicOn`, `supNormOn`, `IsUnitBallHolomorphicOn`, `shiftedDisk`, `opBohrMajorant`, `opSubdiskArea`, extremal Möbius operators | Sections 1–2 (`main.tex:284–387, 431–435`) |
| `OperatorCoefficientBounds.lean` | Operator Anderson–Rovnyak bound, `lambdaH`, Theorems A–D, `ℓ²(ℕ)` and `ℂ²` counterexamples, smooth derivative-criterion counterexample | Lemma A, Theorems A–D, `\label{e-2.3}` (`main.tex:290–350, 438–444, 791–801, 874–902`) |
| `WeightSequences.lean` | `IsBohrWeightSeq`, `weightTailSum`, 7 concrete weight families, `refinedBohrTerm`, weighted/refined Bohr radii | Section 2.1 (`main.tex:419–475`) |
| `WeightedBohrRogosinski.lean` | `IsSchwarzMapOfOrder`, weighted Bohr–Rogosinski theorem and sharpness | Theorem 2.5 `\label{BS-thm-5.1}` (`main.tex:517–541, 803–864`) |
| `WeightedBohrCorollaries.lean` | Five weighted Bohr–Rogosinski corollaries, parity/full-index variants, unweighted counterexamples | Corollaries 2.1–2.5 (`main.tex:542–652`) |
| `SimplyConnectedBohr.lean` | Improved Bohr inequalities on `Ω ⊇ 𝔻` (`areaPoly`, `bohrQuadCoeffSum`, `bohrRefinedSqSum`), sharp `β ≤ 1/2`, weighted refined Bohr radius, counterexamples | Theorems 2.1–2.4, Def 2.2 (`main.tex:384–418, 466–492, 675–789`) |
| `ShiftedDiskBohr.lean` | Weighted refined Bohr inequality on `shiftedDisk γ`, sharpness for `m = 0` or `γ = 0`, strict non-sharpness for `m = 1, γ = 1/2` | Theorem 3.1 `\label{BS-thm-3.1}` (`main.tex:909–927, 1003–1056`) |
| `ShiftedDiskAreaBohr.lean` | Shifted-disk area-polynomial Bohr bounds, `ℂ²` scalar-initial counterexample, `γ = 0, m = 1` sharpness, non-sharpness for `γ > 0` or `m ≥ 2` | Lemma 3.1 `\label{lem-3.6}`, Theorem 3.2 `\label{th-3.6}` (`main.tex:929–968, 1058–1170`) |
| `ShiftedDiskApplications.lean` | Applications (i)–(iii), `ℂ²` and unconstrained-`μ` counterexamples, omitted odd tail sum witness, repaired `oddShiftedBohrRadius` | Section 3.1 Applications (i)–(iii) (`main.tex:970–1002`) |
| `HyperbolicBloch.lean` | `hyperbolicDensity`, `nuBlochSeminorm`, `nuBlochNorm`, `IsNuBlochOn`, Parseval circle-integral identities, `blochCircleMoment`, `planarDerivArea` | Section 4 preliminaries (`main.tex:1171–1280`) |
| `BlochBohr.lean` | Theorems 4.1–4.3 for Hilbert-valued, scalar-operator, `finrank`-scaled `B(H)`, and general Banach maps, plus `ℂ⁵` and unconstrained-`μ` counterexamples | Theorems 4.1–4.3 `\label{Th-BS-4.1}`–`\label{Th-BS-4.3}` (`main.tex:1206–1335`) |

## Source Fidelity & Repairs

All main theorems, lemmas, and corollaries of `arXiv:2411.04000v1` are formalized faithfully under
standard Lean axioms. Where a printed statement omits a hypothesis used in its proof or asserts an
overstrong constant or general-operator claim, both the explicit Lean counterexample refuting the
literal printed statement and the sharp amended theorem(s) are included and documented in
`## Formalization Notes`:

- **Scalar leading coefficients & normality**: `lambdaH` enforces `IsStarNormal (f 0)`, and the
  operator Bohr/area theorems enforce `maclaurinCoeff f m = a_m • 1` (`unbounded_coeff_ratio_without_isStarNormal_l2`,
  `exists_counterexample_nonscalar_a0_finTwo`, `refinedWeightedBohrRadius_finTwo_eq_zero`,
  `exists_counterexample_lem31_nonscalar_a0_finTwo`).
- **Anderson–Rovnyak factor & Theorem 2.3 constant**: `norm_maclaurinCoeffAt_le_andersonRovnyak`
  restores `(1 + ‖a‖)^(n - 1)`, and `bohr_refinedSq_le_one` / `bohr_refinedSq_half_le_one` prove the
  sharp `0 ≤ β ≤ 1/2` range in place of the printed `2/3` (`exists_counterexample_thm23_printed_finSix`).
- **Continuous weight `μ(r)` & corollaries**: Quantitative `μ`-upper bounds and `μ = 0` versions
  replace unconstrained `μ` in Theorems 2.4, 3.1, 4.3 and Applications (i)–(iii), while
  `WeightedBohrCorollaries.lean` retains the required `μ(r)` prefactors and covers both parity
  interpretations of Corollaries 2.4–2.5.
- **Shifted-disk sharpness & `oddShiftedBohrRadius`**: Full sharpness is proved for `m = 0` or
  `γ = 0` in Theorem 3.1 and for `γ = 0, m = 1` in Theorem 3.2, with formal witnesses showing where
  larger radii/coefficients hold (`refined_bohr_shiftedDisk_holds_above_root_m_one`,
  `thm32_strictly_larger_c1_when_gamma_pos`, `thm32_strictly_larger_c1_when_m_two`) and repairing the
  Application (iii) radius to `oddShiftedBohrRadius`.
- **Bloch–Bohr operator bounds**: `exists_counterexample_thm41_thm42_finFive` refutes the
  unadjusted `B(ℂ⁵)` Parseval step; exact theorems are proved for Hilbert-valued, scalar-operator,
  `Module.finrank ℂ H`-scaled `B(H)`, and general Banach-valued maps.

## Scope Notes (Numerical Tables and Prose Questions)

- **Prose remarks and open questions**: Remarks (`main.tex:395–397`), Question 1 (`\label{Eq-2.1}`,
  `main.tex:401–403`), Problem (`\label{BS-prob-2.1}`, `main.tex:904–906`), and Concluding Remarks
  (`main.tex:1345–1349`) are non-theorem prose framing; their mathematical resolutions are given by
  Theorems 2.2, 2.3, and 3.1 together with the associated repairs in `## Formalization Notes`.
- **Numerical Tables 1–4 (`main.tex:560–672`)**: Tables 1–4 display floating-point approximations to
  minimal roots of the scalar equations in Corollaries 2.2–2.5 for selected `(p, m, μ)` (with
  constant `μ(r) ≡ μ`). The underlying root equations and existence/monotonicity results are
  formalized in `WeightedBohrCorollaries.lean`, whereas the floating-point decimal entries themselves
  are not separately checked in Lean. (As a numerical note, Table 1 row 3 prints `0.067495` for
  `p = 1.5, m = 5, μ = 10` whereas the Corollary 2.2 equation yields `≈ 0.035514`, and Table 3 row 4
  repeats Table 2 row 4's `0.0295861` for `p = 2, m = 15, μ = 30` whereas the Corollary 2.4 equation
  yields `≈ 0.179605`.)
