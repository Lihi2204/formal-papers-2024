# Gauss Curvature Flow on Surfaces of Revolution -- The Noncompact Case

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Thalia D. Jeffres and Leonardo Solanilla, *Gauss Curvature Flow on
Surfaces of Revolution -- The Noncompact Case* ([arXiv:2401.02768v1](https://arxiv.org/abs/2401.02768v1),
submitted `2024-01-05`; compiled source in
`main.tex`).

## Formalization Notes

This document records mathematical statement discrepancies identified while formalizing Thalia D.
Jeffres and Leonardo Solanilla, *Gauss Curvature Flow on Surfaces of Revolution -- The Noncompact
Case* (`arXiv:2401.02768v1`, submitted `2024-01-05`, compiled source
`main.tex`). Every
counterexample below is formally verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) in
[`Errata.lean`](Papers/arxiv_2401_02768/Errata.lean) and [`ErrataCompactness.lean`](Papers/arxiv_2401_02768/ErrataCompactness.lean).

---

### 1. Theorem One omits boundedness and Hölder continuity of `f''` (`main.tex:60-65`)

* **Compiled source statement**: Assumes `f ∈ C^2(ℝ)` with `f` and `f'` bounded and `f ≥ m > 0`,
  and asserts the existence of a solution `u ∈ H_{2+α}(ℝ × (0, T))` satisfying `u(x, 0) = f(x)`.
* **Note**: Because `u ∈ H_{2+α}(ℝ × (0, T))` has uniformly bounded and `α`-Hölder
  continuous `u_{xx}` up to `t = 0`, matching `u(·, 0) = f` forces `f''` to be globally bounded and
  in `H_α(ℝ)`. A function `f ∈ C^2(ℝ)` with bounded `f` and `f'` need not have bounded `f''`.
* **Counterexample**:
  `Papers.arxiv_2401_02768.erratum_thm1_c2_bounded_unbounded_hessian`
  ([`Errata.lean`](Papers/arxiv_2401_02768/Errata.lean)) proves that
  `erratum1Init x = 2 + Real.sin (x ^ 2) / Real.sqrt (1 + x ^ 2)` is `C^∞`, satisfies
  `1 ≤ erratum1Init x ≤ 3` and `|deriv erratum1Init x| ≤ 3` everywhere on `ℝ`, yet no
  `u : TauCeti.ParabolicC2HolderSpace α ℝ ℝ hT` satisfies `u(x, 0) = erratum1Init x` for any
  `α` and `T > 0`.
* **Formalization**:
  `Papers.arxiv_2401_02768.theoremOne_globalExistence`
  ([`TheoremOneExistence.lean`](Papers/arxiv_2401_02768/TheoremOneExistence.lean)) assumes
  `f : TauCeti.CkHolderSpace 2 α ℝ ℝ` (`C^{2+α}(ℝ)`, `0 < α < 1`) with `f ≥ m > 0`.

---

### 2. Theorem Two omits `C^{2+α}` regularity (`main.tex:70-74`)

* **Compiled source statement**: Under the Section 2 standing hypothesis that `f : ℝ → ℝ` is
  positive and bounded below by a positive constant (`main.tex:50-53`, repeated at
  `main.tex:369`), Theorem Two (`main.tex:70-74`) assumes only `f ∈ C^2(ℝ)` with `f ≡ c > 0`
  outside a compact set, omitting `f'' ∈ H_α(ℝ)`.
* **Note**: Even when `f ≥ 1` is `C^2` and constant outside a compact interval, `f''` need
  only be continuous rather than `α`-Hölder continuous at `0`, obstructing `u ∈ H_{2+α}` up to
  `t = 0`.
* **Counterexample**:
  `Papers.arxiv_2401_02768.erratum_thm2_holder_counterexample`
  ([`Errata.lean`](Papers/arxiv_2401_02768/Errata.lean)) constructs `erratum2NonHolderInit ∈ C^2(ℝ)` bounded in `[1, 3]`
  and equal to `2` for `|x| ≥ 1/8` (via `x^2 / (-log x)` near `0^+`), and proves that no
  `TauCeti.ParabolicC2HolderSpace α ℝ ℝ hT` satisfies `u(x, 0) = erratum2NonHolderInit x` for any
  `α > 0` and `T > 0`.
* **Formalization**:
  `Papers.arxiv_2401_02768.theoremTwo_globalExistence` and
  `Papers.arxiv_2401_02768.theoremTwo_globalExistence_of_pos`
  ([`GlobalExistence.lean`](Papers/arxiv_2401_02768/GlobalExistence.lean)) assume `f : TauCeti.CkHolderSpace 2 α ℝ ℝ`
  (`0 < α < 1`) with `∀ x, m ≤ f x` (`m > 0`) or `∀ x, 0 < f x` (`c > 0`), recovering all
  existence, global `H_{2+α}`, gradient, and asymptotic decay conclusions.

---

### 3. Section 5 Bernstein exponential weight omits `t` and uses `M` instead of `m` (`main.tex:322, 327`)

* **Compiled source statement**: Having derived `\overline{P} v + 1/(2 u^3) v > 0` (`L321`) for
  `v = 1 + u_x^2`, defines `w(x, t) = e^{-1/(2 M^3)} v(x, t)` (`M = sup f`, `L322`), claims
  `\overline{P} w > 0`, and deduces `(1 + u_x^2)(x, t) ≤ e^{T/(2 M^3)} max(1 + f'^2)` (`L327`).
* **Note**: Because the weight factor `e^{-1/(2 M^3)}` does not depend on `t`, differentiating
  in `t` introduces no positive `+ (1/(2m^3)) w` term to absorb `-1/(2u^3) v`; furthermore, the
  required lower bound on `u` in `1/(2u^3) ≤ 1/(2m^3)` uses `m = inf u > 0`, whereas `u ≤ M`
  bounds `1/(2u^3)` in the opposite direction.
* **Counterexample**:
  `Papers.arxiv_2401_02768.erratum_sec5_bernstein_weight_fails`
  ([`Errata.lean`](Papers/arxiv_2401_02768/Errata.lean)) constructs a smooth `C^∞` Gauss curvature flow solution `u` on
  `[-2, 2] × [0, ∞)` with `1/2 ≤ u ≤ 2` (`M = 2`, `u(x, 0) = erratum3Init x`) satisfying
  `bernsteinOp u (fun x s ↦ Real.exp (-1 / (2 * M ^ 3)) * (1 + deriv (fun y ↦ u y s) x ^ 2)) 0 t < 0`
  for sufficiently small `t ∈ (0, 1)`.
* **Formalization**:
  [`BernsteinEstimate.lean`](Papers/arxiv_2401_02768/BernsteinEstimate.lean) defines `bernsteinWeightedGrad m u x t =
  Real.exp (-t / (2 * m ^ 3)) * (1 + deriv (fun y ↦ u y t) x ^ 2)`, proves
  `bernsteinOp_weightedGrad_pos` under `m ≤ u`, and establishes `finiteInterval_bernstein_grad_bound`
  and `wholeSpace_bernstein_grad_bound` with factor `Real.exp (T / (2 * m ^ 3))`.

---

### 4. Section 3 linear Cauchy map `T : H_{1+β}(Ω) → H_{1+β}(Ω)` is not compact on `ℝ × (0, T)` (`main.tex:176-179`)

* **Compiled source statement**: For `Ω = ℝ × (0, T)` and `f` satisfying Theorem One's hypotheses,
  defines the linear Cauchy solution operator `T : H_{1+β}(Ω) → H_{1+β}(Ω)` and asserts that
  higher parabolic regularity of solutions `u` makes `T` compact as a map into `H_{1+β}(Ω)` so as
  to apply Schaefer's fixed-point theorem (`main.tex:147-191`).
* **Note**: On the spatially unbounded cylinder `Ω = ℝ × (0, T)`, bounded subsets of
  `H_{2+β}(Ω)` fail to be precompact in `H_{1+β}(Ω)`. When `f` is periodic (such as
  `f(x) = 2 + cos x`), translating a fixed localized bump `v_0` by `2πn` produces a bounded
  sequence `(v_n)` in `H_{1+β}(Ω)` whose images `T(v_n)` are spatial `2πn`-translates of `T(v_0)`.
  Since `T(v_0)(x, t)` decays exponentially toward the linear heat-type profile
  `2 + e^{-t/2} cos x` as `x → ∞` while differing from it at `x = 0`, no subsequence of
  `(T(v_n))` can be Cauchy in the uniform `H_{1+β}(Ω)` norm.
* **Counterexample and formalization**:
  `Papers.arxiv_2401_02768.erratum_sec3_linearCauchyMap_not_compact`
  ([`ErrataCompactness.lean`](Papers/arxiv_2401_02768/ErrataCompactness.lean)) proves, for every `0 < β < 1` and `T > 0`,
  that for `f(x) = 2 + cos x ∈ C^{2+β}(ℝ)` there exists `C > 0` and a sequence
  `v : ℕ → TauCeti.ParabolicC1HolderSpace β ℝ ℝ 0 T` in `closedBall 0 C` such that the closure
  of `linearCauchyMap hβ0 hβ1 zero_lt_one hT f '' closedBall 0 C` is not compact.
* **Resolution and downstream impact**:
  Rather than appealing to Schaefer's fixed-point theorem on the noncompact domain `ℝ × (0, T)`, the
  formalization constructs global solutions via smooth compact-interval IBVP continuation on
  expanding intervals `[-R_k, R_k]` (`SmoothExistence.lean`), uniform finite-horizon and
  `T`-independent parabolic Schauder bounds (`LocalizedSchauder.lean`, `TimeUniformSchauder.lean`),
  and Arzelà–Ascoli diagonal exhaustion (`ArzelaAscoliExhaustion.lean`). Consequently, **no**
  repaired main results (Theorem One or Theorem Two) are omitted.

## Source & Attribution

- **Title**: *Gauss Curvature Flow on Surfaces of Revolution -- The Noncompact Case*
- **Author(s)**: Thalia D. Jeffres, Leonardo Solanilla
- **Copyright**: Copyright © 2024 Thalia D. Jeffres, Leonardo Solanilla (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.02768v1 (`arXiv:2401.02768v1`); arXiv math.DG (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

* **Mathematical coverage and formalization notes**: All compiled geometric derivations (Section 2),
  parabolic Hölder framework and maximum principles (Sections 3–4), repaired Bernstein gradient
  estimates and `C^{2;1}` bounds (Section 5), Section 6 asymptotic decay lemma and gradient maximum
  principle, and amended Theorems One and Two (Sections 2, 5, 6) are formalized. Four source
  discrepancies are documented in [Formalization Notes](#formalization-notes) and formalized by constructive
  counterexamples under standard Lean axioms (`Errata.lean`, `ErrataCompactness.lean`):
  1. Missing `f''` boundedness and `H_α` hypothesis in Theorem One (`main.tex:60-65`), repaired
     via `f : TauCeti.CkHolderSpace 2 α ℝ ℝ` in `theoremOne_globalExistence`.
  2. Missing `f'' ∈ H_α` regularity in Theorem Two (`main.tex:70-74`, under the Section 2 standing
     hypothesis `f ≥ m > 0` at `main.tex:50-53`), repaired in `theoremTwo_globalExistence` and
     `theoremTwo_globalExistence_of_pos`.
  3. Missing `-t` factor and `m` vs `M` in the Section 5 Bernstein weight (`main.tex:322, 327`),
     repaired in `bernsteinWeightedGrad` (`BernsteinEstimate.lean`).
  4. Refuted compactness of the Section 3 linear Cauchy map `T : H_{1+β}(ℝ × (0, T)) → H_{1+β}(ℝ × (0, T))`
     (`main.tex:176-179`), proved false in `Papers.arxiv_2401_02768.erratum_sec3_linearCauchyMap_not_compact`
     and bypassed in the existence proofs via expanding finite-interval smooth approximations,
     uniform Schauder estimates, and Arzelà–Ascoli diagonal exhaustion.

## Refuted & Repaired Source Claims

* **Refuted auxiliary method claim (`main.tex:176-179`, `arXiv:2401.02768`)**:
  `Papers.arxiv_2401_02768.erratum_sec3_linearCauchyMap_not_compact`
  ([`ErrataCompactness.lean`](Papers/arxiv_2401_02768/ErrataCompactness.lean); see [Formalization Notes](#formalization-notes) §4).
  *Downstream results omitted*: none (both repaired `Theorem One` and `Theorem Two` are proved
  without global Schaefer compactness via compact-interval IBVP continuation and diagonal
  exhaustion).
* **Repaired main/intermediate claims (`## Formalization Notes` §§1–3)**:
  * `Papers.arxiv_2401_02768.erratum_thm1_c2_bounded_unbounded_hessian` (`main.tex:60-65`) →
    repaired by `Papers.arxiv_2401_02768.theoremOne_globalExistence`.
  * `Papers.arxiv_2401_02768.erratum_thm2_holder_counterexample` (`main.tex:70-74`) → repaired by
    `Papers.arxiv_2401_02768.theoremTwo_globalExistence`,
    `Papers.arxiv_2401_02768.theoremTwo_globalExistence_of_pos`.
  * `Papers.arxiv_2401_02768.erratum_sec5_bernstein_weight_fails` (`main.tex:322, 327`) →
    repaired by `Papers.arxiv_2401_02768.bernsteinWeightedGrad`,
    `Papers.arxiv_2401_02768.bernsteinOp_weightedGrad_pos`, and
    `Papers.arxiv_2401_02768.wholeSpace_bernstein_grad_bound`.

## Module Overview

Root umbrella module: [`../arxiv-2401.02768.lean`](Papers/arxiv_2401_02768/)
(`Papers.arxiv_2401_02768`).

| Module | Paper Section | Key Declarations |
|:--- |:--- |:--- |
| [`GeometryDerivation.lean`](Papers/arxiv_2401_02768/GeometryDerivation.lean) | Section 2 (`L76-94`) | `surfaceOfRevolutionPoint`, `gaussCurvature`, `IsGaussCurvatureFlowPDE`, `outwardNormalVelocity_eq_neg_gaussCurvature_iff`, `gaussCurvature_eq_parametricSurface` |
| [`HolderFramework.lean`](Papers/arxiv_2401_02768/HolderFramework.lean) | Section 3 (`L123-191`) | `parabolicPtNorm`, `parabolicC2ToFin1CLE`, `schaeferFixedPoint_paper`, `smoothTruncG`, `modifiedParabolicOp`, `linearizedParabolicOp`, `linearCauchyMap` |
| [`MaximumPrinciples.lean`](Papers/arxiv_2401_02768/MaximumPrinciples.lean) | Section 4 (`L194-280`) | `krylovUpperBarrier`, `wholeSpace_modifiedOp_le_of_initial_le`, `wholeSpace_sigma_family_bounds`, `parabolicC2_sigma_one_bounds` |
| [`BernsteinEstimate.lean`](Papers/arxiv_2401_02768/BernsteinEstimate.lean) | Section 5 (`L282-328`) | `bernsteinOp`, `deriv_xt_eq_of_gcf_pde`, `bernsteinOp_one_add_sq_eq`, `bernsteinWeightedGrad`, `finiteInterval_bernstein_grad_bound`, `wholeSpace_bernstein_grad_bound` |
| [`SecondOrderBounds.lean`](Papers/arxiv_2401_02768/SecondOrderBounds.lean) | Sections 3–5 support | `deriv_t_pde`, `deriv_gradSq_pde`, `finiteInterval_timeDeriv_abs_le`, `finiteInterval_secondSpatialDeriv_abs_le` |
| [`AsymptoticDecay.lean`](Papers/arxiv_2401_02768/AsymptoticDecay.lean) | Section 6 (`L338-470`) | `protoGaussian`, `scaledGaussian`, `wholeSpace_asymptotic_decay_of_compact_perturbation`, `tendsto_deriv_x_zero_of_tendsto_const`, `wholeSpace_grad_bounds_of_decay` |
| [`InitialRegularization.lean`](Papers/arxiv_2401_02768/InitialRegularization.lean) | Regularization | `mollifiedInit`, `flatIntervalCutoff`, `compactCompatInit` |
| [`SmoothExistence.lean`](Papers/arxiv_2401_02768/SmoothExistence.lean) | Finite IBVP | `exists_smooth_finiteInterval_gcf_solution` |
| [`UniformSchauder.lean`](Papers/arxiv_2401_02768/UniformSchauder.lean) | Sections 3, 5, 6 Schauder | `holderBound_val_grad_of_c21`, `gcfDiffusivity`, `clampedGcfDiffusivity_holder_exists` |
| [`UnitBumpCutoff.lean`](Papers/arxiv_2401_02768/UnitBumpCutoff.lean) | Localization cutoff | `unitBumpInterval`, `unitBumpInterval_ckHolder_exists` |
| [`LocalizedSchauder.lean`](Papers/arxiv_2401_02768/LocalizedSchauder.lean) | Sections 3–6 Schauder | `finiteInterval_uniform_parabolicC2_cutoff_bound`, `finiteInterval_uniform_c2alpha_on_interval` |
| [`TimeUniformSchauder.lean`](Papers/arxiv_2401_02768/TimeUniformSchauder.lean) | Section 6 (`L465-474`) | `finiteInterval_time_halfHolder_of_grad_bound`, `interior_c2alpha_bound_of_grad_bound`, `timeIndependent_global_c2alpha_patch` |
| [`ArzelaAscoliExhaustion.lean`](Papers/arxiv_2401_02768/ArzelaAscoliExhaustion.lean) | Exhaustion | `exhaustionBox`, `parabolic_diagonal_exhaustion`, `continuousOn_univ_Icc_of_exhaustionBox` |
| [`ParabolicHolderAssembly.lean`](Papers/arxiv_2401_02768/ParabolicHolderAssembly.lean) | Global `H_{2+α}` assembly | `parabolicC2HolderSpace_of_global_bounds` |
| [`TheoremOneExistence.lean`](Papers/arxiv_2401_02768/TheoremOneExistence.lean) | Theorem One (`L60-65`) | `theoremOne_globalExistence` |
| [`GlobalExistence.lean`](Papers/arxiv_2401_02768/GlobalExistence.lean) | Theorem Two (`L70-74`) | `theoremTwo_globalExistence`, `theoremTwo_globalExistence_of_pos` |
| [`Errata.lean`](Papers/arxiv_2401_02768/Errata.lean) | Formalization notes §§1–3 | `erratum_thm1_c2_bounded_unbounded_hessian`, `erratum_thm2_holder_counterexample`, `erratum_sec5_bernstein_weight_fails` |
| [`ErrataCompactness.lean`](Papers/arxiv_2401_02768/ErrataCompactness.lean) | Formalization note §4 | `erratum_sec3_linearCauchyMap_not_compact` |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2401_02768
lake exe axioms --module Papers.arxiv_2401_02768
```
