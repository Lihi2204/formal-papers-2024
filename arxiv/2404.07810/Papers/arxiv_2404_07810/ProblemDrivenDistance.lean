module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingrui Zhuang, Lin Cheng, Ning Qi, Mads R.
   Almassalkhi, Feng Liu, "Problem-Driven Scenario Reduction Framework for Power System
   Stochastic Operation", arXiv:2404.07810 (v3), https://arxiv.org/abs/2404.07810v3, DOI:
   https://doi.org/10.1109/TPWRS.2024.3523220. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_07810.OptimalityGap

import Mathlib.Analysis.Normed.Group.Basic

/-!
# Problem Space Projection and Problem-Driven Distance Metric

Formalizes Sections 2.3 and 2.4, Proposition 1, and Appendix A of Zhuang, Cheng, Qi, Almassalkhi,
and Liu, *Problem-Driven Scenario Reduction Framework for Power System Stochastic Operation*
(`arXiv:2404.07810v3`):

1. **Problem space projection (`problemSpaceMatrix`)**: the pairwise scenario evaluation matrix
   `F_{ij} = F(z*_{ξᵢ}, ξⱼ)` recording the performance of each scenario-optimal decision `z*_{ξᵢ}`
   under every scenario `ξⱼ`.
2. **Opportunity cost and problem-driven distance (`opportunityCost`, `problemDrivenDist`,
   `regProblemDrivenDist`)**: directional opportunity cost `c(ζₖ, ξᵢ) = F(z*_{ζₖ}, ξᵢ) -
   F(z*_{ξᵢ}, ξᵢ)`, symmetric problem-driven distance `d(ξᵢ, ζₖ) = c(ζₖ, ξᵢ) + c(ξᵢ, ζₖ)`,
   and norm-regularized problem-driven distance `d̃(ξᵢ, ζₖ) = d(ξᵢ, ζₖ) + μ ‖ζₖ - ξᵢ‖`.
3. **Metric properties C1–C4 (Proposition 1 and Appendix A)**: consistency (`d(ζₖ, ξᵢ) = 0 ↔
   ξᵢ = ζₖ` under scenario-decision injectivity, and unconditionally for `d̃` when `μ > 0`),
   symmetricity, uniform convergence as scenario separation tends to zero under Lipschitz
   dependence, and uniform upper bounds by bounded scenario value functions.
4. **End-to-end PDSR optimality gap bound (`srOptimalityGap_le_two_mul_bound_pdd`)**: combining
   Proposition 1 with the bounded-domain optimality gap inequality.

## Main declarations

- `problemSpaceMatrix`, `problemSpaceMatrix_def`, `problemSpaceMatrix_apply`,
  `problemSpaceMatrix_diag_le`
- `opportunityCost`, `opportunityCost_def`, `opportunityCost_apply`,
  `opportunityCost_eq_problemSpaceMatrix_sub`, `opportunityCost_self`, `opportunityCost_nonneg`
- `problemDrivenDist`, `problemDrivenDist_def`, `problemDrivenDist_apply`,
  `problemDrivenDist_eq_problemSpaceMatrix`, `problemDrivenDist_self`,
  `problemDrivenDist_nonneg`, `problemDrivenDist_symm`
- `regProblemDrivenDist`, `regProblemDrivenDist_def`, `regProblemDrivenDist_apply`,
  `regProblemDrivenDist_self`, `regProblemDrivenDist_nonneg`, `regProblemDrivenDist_symm`,
  `regProblemDrivenDist_eq_zero_iff`
- `problemDrivenDist_eq_zero_of_eq`, `problemDrivenDist_eq_zero_iff_of_unique_min`,
  `problemDrivenDist_eq_zero_iff`, `problemDrivenDist_le_two_mul_lipschitz`,
  `problemDrivenDist_lt_of_norm_sub_le`, `pddBoundVal`, `pddBoundVal_def`, `pddBoundVal_apply`,
  `pddStrictBoundVal`, `pddStrictBoundVal_def`, `pddStrictBoundVal_apply`,
  `problemDrivenDist_le_pddBoundVal_add`, `problemDrivenDist_lt_pddStrictBoundVal_add`,
  `pddBoundVal_nonneg`, `pddBoundVal_le_two_mul`, `pddStrictBoundVal_abs_le`,
  `problemDrivenDist_c4_pddStrictBoundVal`, `problemDrivenDist_c4_discrete`, `problemDrivenDist_c4`
- `srOptimalityGap_le_two_mul_bound_pdd`

## Source correspondence

Corresponds to `PDSR.tex` (`arXiv:2404.07810v3`, Section II-C–D,
Proposition 1, and Appendix A):
- Section II-C (problem space matrix): `problemSpaceMatrix`, `problemSpaceMatrix_diag_le`.
- Eq. (9): `opportunityCost`, `opportunityCost_self`, `opportunityCost_nonneg`.
- Eq. (10): `problemDrivenDist`, `problemDrivenDist_eq_problemSpaceMatrix`,
  `problemDrivenDist_nonneg`, `problemDrivenDist_symm`.
- Eq. (24): `regProblemDrivenDist`, `regProblemDrivenDist_eq_zero_iff`.
- Proposition 1 and Appendix A: `problemDrivenDist_eq_zero_iff_of_unique_min`,
  `problemDrivenDist_eq_zero_iff`, `problemDrivenDist_symm`,
  `problemDrivenDist_le_two_mul_lipschitz`, `problemDrivenDist_lt_of_norm_sub_le`,
  `problemDrivenDist_le_pddBoundVal_add`, `problemDrivenDist_lt_pddStrictBoundVal_add`,
  `problemDrivenDist_c4_pddStrictBoundVal`, `problemDrivenDist_c4_discrete`, `problemDrivenDist_c4`.
- Eq. (11): `srOptimalityGap_le_two_mul_bound_pdd`.

## Formalization Notes

1. In Appendix A (proof of Proposition 1, Property C4), the paper sets
   `\lambda(\xi_i) = 2 \sup_{z \in Z} |F(z, \xi_i)|` and states strict inequality
   `d(\zeta_k, \xi_i) < \lambda(\zeta_k) + \lambda(\xi_i)`. When `F(z, \xi) \equiv 0`, both sides
   vanish so strict inequality fails (`0 < 0` is false); `problemDrivenDist_le_pddBoundVal_add`
   proves non-strict `≤` for `pddBoundVal`, `problemDrivenDist_lt_pddStrictBoundVal_add` proves
   strict `<` for `pddStrictBoundVal i = pddBoundVal i + 1`, and
   `problemDrivenDist_c4_pddStrictBoundVal`, `problemDrivenDist_c4_discrete`, and
   `problemDrivenDist_c4` establish measurability and uniform boundedness of the strict envelope.
2. In Appendix A (proof of C1), scenario-minimizer uniqueness is left implicit when deducing
   `z*_{ζₖ} = z*_{ξᵢ}` from vanishing opportunity costs, and consistency of `d̃` is stated "for any
   `μ`" right after requiring `μ > 0`; Lean makes these explicit in
   `problemDrivenDist_eq_zero_iff_of_unique_min`, `problemDrivenDist_eq_zero_iff`, and
   `regProblemDrivenDist_eq_zero_iff` (`0 < μ`) (see `README.md#formalization-notes`).
-/

public section

open Optimization

namespace Papers.arxiv_2404_07810

/-! ### 1. Problem space projection matrix and opportunity cost -/

section ProjectionAndOpportunityCost

variable {ι E : Type*}

/-- Problem space projection matrix `F_{ij} = F(z*_{ξᵢ}, ξⱼ)` evaluating the scenario-`j`
objective at an optimal decision `zStar i` of scenario `i`. -/
@[expose] def problemSpaceMatrix (f : E → ℝ) (G : ι → E → ℝ) (zStar : ι → E) (i j : ι) : ℝ :=
  scenarioObj f G j (zStar i)

/-- Definitional equation for `problemSpaceMatrix`. -/
lemma problemSpaceMatrix_def (f : E → ℝ) (G : ι → E → ℝ) (zStar : ι → E) (i j : ι) :
    problemSpaceMatrix f G zStar i j = scenarioObj f G j (zStar i) := rfl

/-- Evaluation equation for `problemSpaceMatrix`. -/
@[simp, grind =]
lemma problemSpaceMatrix_apply (f : E → ℝ) (G : ι → E → ℝ) (zStar : ι → E) (i j : ι) :
    problemSpaceMatrix f G zStar i j = f (zStar i) + G j (zStar i) := by
  rw [problemSpaceMatrix_def, scenarioObj_apply]

/-- Diagonal minimality of `problemSpaceMatrix`: if `zStar i ∈ Z` and `zStar j` minimizes
`scenarioObj f G j` on `Z`, then `F_{jj} ≤ F_{ij}`. -/
theorem problemSpaceMatrix_diag_le {Z : Set E} {f : E → ℝ} {G : ι → E → ℝ} {zStar : ι → E}
    {i j : ι} (hi : zStar i ∈ Z) (hMin : IsMinOn (scenarioObj f G j) Z (zStar j)) :
    problemSpaceMatrix f G zStar j j ≤ problemSpaceMatrix f G zStar i j :=
  hMin hi

/-- Directional opportunity cost `c(ζₖ, ξᵢ) = F(z*_{ζₖ}, ξᵢ) - F(z*_{ξᵢ}, ξᵢ)` incurred when
implementing the optimal decision `zStar k` of scenario `k` under scenario `i`. -/
@[expose] def opportunityCost (f : E → ℝ) (G : ι → E → ℝ) (zStar : ι → E) (k i : ι) : ℝ :=
  scenarioObj f G i (zStar k) - scenarioObj f G i (zStar i)

/-- Definitional equation for `opportunityCost`. -/
lemma opportunityCost_def (f : E → ℝ) (G : ι → E → ℝ) (zStar : ι → E) (k i : ι) :
    opportunityCost f G zStar k i =
      scenarioObj f G i (zStar k) - scenarioObj f G i (zStar i) := rfl

/-- Evaluation equation for `opportunityCost`. -/
@[simp, grind =]
lemma opportunityCost_apply (f : E → ℝ) (G : ι → E → ℝ) (zStar : ι → E) (k i : ι) :
    opportunityCost f G zStar k i =
      scenarioObj f G i (zStar k) - scenarioObj f G i (zStar i) := rfl

/-- Expression of `opportunityCost` in terms of `problemSpaceMatrix`:
`c(ζₖ, ξᵢ) = F_{ki} - F_{ii}`. -/
theorem opportunityCost_eq_problemSpaceMatrix_sub (f : E → ℝ) (G : ι → E → ℝ) (zStar : ι → E)
    (k i : ι) :
    opportunityCost f G zStar k i =
      problemSpaceMatrix f G zStar k i - problemSpaceMatrix f G zStar i i := rfl

/-- Self-opportunity cost vanishes: `c(ξᵢ, ξᵢ) = 0`. -/
@[grind =]
theorem opportunityCost_self (f : E → ℝ) (G : ι → E → ℝ) (zStar : ι → E) (i : ι) :
    opportunityCost f G zStar i i = 0 :=
  sub_self _

/-- Nonnegativity of `opportunityCost`: if `zStar k ∈ Z` and `zStar i` minimizes
`scenarioObj f G i` on `Z`, then `0 ≤ c(ζₖ, ξᵢ)`. -/
theorem opportunityCost_nonneg {Z : Set E} {f : E → ℝ} {G : ι → E → ℝ} {zStar : ι → E}
    {k i : ι} (hk : zStar k ∈ Z) (hMin : IsMinOn (scenarioObj f G i) Z (zStar i)) :
    0 ≤ opportunityCost f G zStar k i :=
  sub_nonneg.mpr (hMin hk)

end ProjectionAndOpportunityCost

/-! ### 2. Problem-driven distance and regularized problem-driven distance -/

section ProblemDrivenDistanceDefs

variable {ι Ξ E : Type*}

/-- Symmetric problem-driven distance (PDD) between scenarios `i` and `k`:
`d(ξᵢ, ζₖ) = c(ζₖ, ξᵢ) + c(ξᵢ, ζₖ)`. -/
@[expose] def problemDrivenDist (f : E → ℝ) (G : ι → E → ℝ) (zStar : ι → E) (i k : ι) : ℝ :=
  opportunityCost f G zStar k i + opportunityCost f G zStar i k

/-- Definitional equation for `problemDrivenDist`. -/
lemma problemDrivenDist_def (f : E → ℝ) (G : ι → E → ℝ) (zStar : ι → E) (i k : ι) :
    problemDrivenDist f G zStar i k =
      opportunityCost f G zStar k i + opportunityCost f G zStar i k := rfl

/-- Evaluation equation for `problemDrivenDist`. -/
@[simp, grind =]
lemma problemDrivenDist_apply (f : E → ℝ) (G : ι → E → ℝ) (zStar : ι → E) (i k : ι) :
    problemDrivenDist f G zStar i k =
      (scenarioObj f G i (zStar k) - scenarioObj f G i (zStar i)) +
        (scenarioObj f G k (zStar i) - scenarioObj f G k (zStar k)) := rfl

/-- Problem-space matrix formula for `problemDrivenDist`:
`d(ξᵢ, ζₖ) = F_{ki} - F_{ii} + F_{ik} - F_{kk}`. -/
theorem problemDrivenDist_eq_problemSpaceMatrix (f : E → ℝ) (G : ι → E → ℝ) (zStar : ι → E)
    (i k : ι) :
    problemDrivenDist f G zStar i k =
      problemSpaceMatrix f G zStar k i - problemSpaceMatrix f G zStar i i +
        problemSpaceMatrix f G zStar i k - problemSpaceMatrix f G zStar k k := by
  rw [problemDrivenDist_def, opportunityCost_eq_problemSpaceMatrix_sub,
    opportunityCost_eq_problemSpaceMatrix_sub]
  ring

/-- Zero self-distance: `d(ξᵢ, ξᵢ) = 0`. -/
@[grind =]
theorem problemDrivenDist_self (f : E → ℝ) (G : ι → E → ℝ) (zStar : ι → E) (i : ι) :
    problemDrivenDist f G zStar i i = 0 := by
  simp

/-- Nonnegativity of `problemDrivenDist` when `zStar i` and `zStar k` are feasible and optimal
for scenarios `i` and `k` respectively. -/
theorem problemDrivenDist_nonneg {Z : Set E} {f : E → ℝ} {G : ι → E → ℝ} {zStar : ι → E}
    {i k : ι} (hi : zStar i ∈ Z) (hk : zStar k ∈ Z)
    (hMini : IsMinOn (scenarioObj f G i) Z (zStar i))
    (hMink : IsMinOn (scenarioObj f G k) Z (zStar k)) :
    0 ≤ problemDrivenDist f G zStar i k :=
  add_nonneg (opportunityCost_nonneg hk hMini) (opportunityCost_nonneg hi hMink)

/-- Property C2 (Symmetricity): `d(ζₖ, ξᵢ) = d(ξᵢ, ζₖ)`. -/
theorem problemDrivenDist_symm (f : E → ℝ) (G : ι → E → ℝ) (zStar : ι → E) (i k : ι) :
    problemDrivenDist f G zStar k i = problemDrivenDist f G zStar i k :=
  add_comm _ _

/-- Norm-regularized problem-driven distance
`d̃(ξᵢ, ζₖ) = d(ξᵢ, ζₖ) + μ ‖ξ k - ξ i‖` (Appendix A). -/
@[expose] def regProblemDrivenDist [SeminormedAddCommGroup Ξ] (f : E → ℝ) (G : ι → E → ℝ)
    (zStar : ι → E) (ξ : ι → Ξ) (μ : ℝ) (i k : ι) : ℝ :=
  problemDrivenDist f G zStar i k + μ * ‖ξ k - ξ i‖

/-- Definitional equation for `regProblemDrivenDist`. -/
lemma regProblemDrivenDist_def [SeminormedAddCommGroup Ξ] (f : E → ℝ) (G : ι → E → ℝ)
    (zStar : ι → E) (ξ : ι → Ξ) (μ : ℝ) (i k : ι) :
    regProblemDrivenDist f G zStar ξ μ i k =
      problemDrivenDist f G zStar i k + μ * ‖ξ k - ξ i‖ := rfl

/-- Evaluation equation for `regProblemDrivenDist`. -/
@[simp, grind =]
lemma regProblemDrivenDist_apply [SeminormedAddCommGroup Ξ] (f : E → ℝ) (G : ι → E → ℝ)
    (zStar : ι → E) (ξ : ι → Ξ) (μ : ℝ) (i k : ι) :
    regProblemDrivenDist f G zStar ξ μ i k =
      problemDrivenDist f G zStar i k + μ * ‖ξ k - ξ i‖ := rfl

/-- Zero self-distance for `regProblemDrivenDist`. -/
@[grind =]
theorem regProblemDrivenDist_self [SeminormedAddCommGroup Ξ] (f : E → ℝ) (G : ι → E → ℝ)
    (zStar : ι → E) (ξ : ι → Ξ) (μ : ℝ) (i : ι) :
    regProblemDrivenDist f G zStar ξ μ i i = 0 := by
  simp

/-- Nonnegativity of `regProblemDrivenDist` for `0 ≤ μ`. -/
theorem regProblemDrivenDist_nonneg [SeminormedAddCommGroup Ξ] {Z : Set E} {f : E → ℝ}
    {G : ι → E → ℝ} {zStar : ι → E} (ξ : ι → Ξ) {μ : ℝ} (hμ : 0 ≤ μ) {i k : ι}
    (hi : zStar i ∈ Z) (hk : zStar k ∈ Z)
    (hMini : IsMinOn (scenarioObj f G i) Z (zStar i))
    (hMink : IsMinOn (scenarioObj f G k) Z (zStar k)) :
    0 ≤ regProblemDrivenDist f G zStar ξ μ i k :=
  add_nonneg (problemDrivenDist_nonneg hi hk hMini hMink) (mul_nonneg hμ (norm_nonneg _))

/-- Symmetricity of `regProblemDrivenDist`. -/
theorem regProblemDrivenDist_symm [SeminormedAddCommGroup Ξ] (f : E → ℝ) (G : ι → E → ℝ)
    (zStar : ι → E) (ξ : ι → Ξ) (μ : ℝ) (i k : ι) :
    regProblemDrivenDist f G zStar ξ μ k i = regProblemDrivenDist f G zStar ξ μ i k := by
  rw [regProblemDrivenDist_def, regProblemDrivenDist_def, problemDrivenDist_symm,
    norm_sub_rev]

end ProblemDrivenDistanceDefs

/-! ### 3. Proposition 1 and Appendix A: Properties C1–C4 -/

section PropositionOne

variable {ι Ξ E : Type*}

/-- Forward direction of C1 (Consistency): equal scenarios have zero problem-driven distance. -/
theorem problemDrivenDist_eq_zero_of_eq (f : E → ℝ) (G : ι → E → ℝ) (zStar : ι → E) {i k : ι}
    (hik : i = k) :
    problemDrivenDist f G zStar i k = 0 := by
  subst hik
  exact problemDrivenDist_self f G zStar i

/-- Property C1 (Consistency) under unique scenario minimizers and solution-to-scenario
injectivity (`zStar i = zStar k → ξ i = ξ k`): `d(ζₖ, ξᵢ) = 0 ↔ ξ i = ξ k` when `ξ` is
indexed faithfully (`ξ i = ξ k → i = k`). -/
theorem problemDrivenDist_eq_zero_iff_of_unique_min {Z : Set E} {f : E → ℝ} {G : ι → E → ℝ}
    {zStar : ι → E} (ξ : ι → Ξ)
    (hOpt : ∀ m, zStar m ∈ Z ∧ IsMinOn (scenarioObj f G m) Z (zStar m))
    (hUniq : ∀ m, ∀ z ∈ Z, IsMinOn (scenarioObj f G m) Z z → z = zStar m)
    (hInj : ∀ i k, zStar i = zStar k → ξ i = ξ k)
    (hXiInj : Function.Injective ξ) (i k : ι) :
    problemDrivenDist f G zStar i k = 0 ↔ ξ i = ξ k := by
  constructor
  · intro hd
    have hci : 0 ≤ opportunityCost f G zStar k i :=
      opportunityCost_nonneg (hOpt k).1 (hOpt i).2
    have hck : 0 ≤ opportunityCost f G zStar i k :=
      opportunityCost_nonneg (hOpt i).1 (hOpt k).2
    have hci0 : opportunityCost f G zStar k i = 0 := by
      rw [problemDrivenDist_def] at hd
      linarith
    have hMinKi : IsMinOn (scenarioObj f G i) Z (zStar k) := by
      rw [isMinOn_iff] at *
      intro z hz
      have heq : scenarioObj f G i (zStar k) = scenarioObj f G i (zStar i) :=
        sub_eq_zero.mp hci0
      rw [heq]
      exact (hOpt i).2 hz
    exact hInj i k (hUniq i (zStar k) (hOpt k).1 hMinKi).symm
  · intro hξ
    exact problemDrivenDist_eq_zero_of_eq f G zStar (hXiInj hξ)

/-- Property C1 (Consistency) under mutual-optimality scenario injectivity: if mutual optimality
of `zStar k` for `i` and `zStar i` for `k` implies `ξ i = ξ k`, then `d(ζₖ, ξᵢ) = 0 ↔ ξ i = ξ k`. -/
theorem problemDrivenDist_eq_zero_iff {Z : Set E} {f : E → ℝ} {G : ι → E → ℝ}
    {zStar : ι → E} (ξ : ι → Ξ)
    (hOpt : ∀ m, zStar m ∈ Z ∧ IsMinOn (scenarioObj f G m) Z (zStar m))
    (hMutualInj : ∀ i k,
      IsMinOn (scenarioObj f G i) Z (zStar k) →
      IsMinOn (scenarioObj f G k) Z (zStar i) → ξ i = ξ k)
    (hXiInj : Function.Injective ξ) (i k : ι) :
    problemDrivenDist f G zStar i k = 0 ↔ ξ i = ξ k := by
  constructor
  · intro hd
    have hci : 0 ≤ opportunityCost f G zStar k i :=
      opportunityCost_nonneg (hOpt k).1 (hOpt i).2
    have hck : 0 ≤ opportunityCost f G zStar i k :=
      opportunityCost_nonneg (hOpt i).1 (hOpt k).2
    have hci0 : opportunityCost f G zStar k i = 0 := by
      rw [problemDrivenDist_def] at hd
      linarith
    have hck0 : opportunityCost f G zStar i k = 0 := by
      rw [problemDrivenDist_def] at hd
      linarith
    have hMinKi : IsMinOn (scenarioObj f G i) Z (zStar k) := by
      rw [isMinOn_iff] at *
      intro z hz
      have heq : scenarioObj f G i (zStar k) = scenarioObj f G i (zStar i) :=
        sub_eq_zero.mp hci0
      rw [heq]
      exact (hOpt i).2 hz
    have hMinIk : IsMinOn (scenarioObj f G k) Z (zStar i) := by
      rw [isMinOn_iff] at *
      intro z hz
      have heq : scenarioObj f G k (zStar i) = scenarioObj f G k (zStar k) :=
        sub_eq_zero.mp hck0
      rw [heq]
      exact (hOpt k).2 hz
    exact hMutualInj i k hMinKi hMinIk
  · intro hξ
    exact problemDrivenDist_eq_zero_of_eq f G zStar (hXiInj hξ)

/-- Unconditional Property C1 (Consistency) for the regularized problem-driven distance
`regProblemDrivenDist` with `0 < μ` on a normed space `Ξ` (Appendix A):
`d̃(ξᵢ, ζₖ) = 0 ↔ ξ i = ξ k`. -/
theorem regProblemDrivenDist_eq_zero_iff [NormedAddCommGroup Ξ] {Z : Set E} {f : E → ℝ}
    {G : ι → E → ℝ} {zStar : ι → E} (ξ : ι → Ξ) {μ : ℝ} (hμ : 0 < μ)
    (hOpt : ∀ m, zStar m ∈ Z ∧ IsMinOn (scenarioObj f G m) Z (zStar m))
    (hXiInj : Function.Injective ξ) (i k : ι) :
    regProblemDrivenDist f G zStar ξ μ i k = 0 ↔ ξ i = ξ k := by
  constructor
  · intro hd
    have hdNonneg : 0 ≤ problemDrivenDist f G zStar i k :=
      problemDrivenDist_nonneg (hOpt i).1 (hOpt k).1 (hOpt i).2 (hOpt k).2
    have hNormNonneg : 0 ≤ μ * ‖ξ k - ξ i‖ := mul_nonneg hμ.le (norm_nonneg _)
    have hNormZero : μ * ‖ξ k - ξ i‖ = 0 := by
      rw [regProblemDrivenDist_def] at hd
      linarith
    have hNormEq : ‖ξ k - ξ i‖ = 0 := (mul_eq_zero.mp hNormZero).resolve_left hμ.ne'
    exact (sub_eq_zero.mp (norm_eq_zero.mp hNormEq)).symm
  · intro hξ
    have hik : i = k := hXiInj hξ
    subst hik
    exact regProblemDrivenDist_self f G zStar ξ μ i

/-- Lipschitz domination of `problemDrivenDist` (Property C3 setup): if `ξ ↦ F(z, ξ)` is
uniformly `L`-Lipschitz across `z ∈ Z`, then `d(ξᵢ, ζₖ) ≤ 2 * L * ‖ξ i - ξ k‖`. -/
theorem problemDrivenDist_le_two_mul_lipschitz [SeminormedAddCommGroup Ξ] {Z : Set E}
    {f : E → ℝ} {G : ι → E → ℝ} {zStar : ι → E} (ξ : ι → Ξ) {L : ℝ}
    (hzStar : ∀ m, zStar m ∈ Z)
    (hLip : ∀ z ∈ Z, ∀ i k : ι, |scenarioObj f G i z - scenarioObj f G k z| ≤ L * ‖ξ i - ξ k‖)
    (i k : ι) :
    problemDrivenDist f G zStar i k ≤ 2 * L * ‖ξ i - ξ k‖ := by
  have hAlg : problemDrivenDist f G zStar i k =
      (scenarioObj f G i (zStar k) - scenarioObj f G k (zStar k)) +
        (scenarioObj f G k (zStar i) - scenarioObj f G i (zStar i)) := by
    rw [problemDrivenDist_apply]
    ring
  have h1 : scenarioObj f G i (zStar k) - scenarioObj f G k (zStar k) ≤ L * ‖ξ i - ξ k‖ :=
    (le_abs_self _).trans (hLip (zStar k) (hzStar k) i k)
  have h2 : scenarioObj f G k (zStar i) - scenarioObj f G i (zStar i) ≤ L * ‖ξ i - ξ k‖ := by
    calc
      scenarioObj f G k (zStar i) - scenarioObj f G i (zStar i)
          ≤ |scenarioObj f G k (zStar i) - scenarioObj f G i (zStar i)| := le_abs_self _
      _ ≤ L * ‖ξ k - ξ i‖ := hLip (zStar i) (hzStar i) k i
      _ = L * ‖ξ i - ξ k‖ := by rw [norm_sub_rev]
  rw [hAlg]
  linarith

/-- Property C3 (Convergence): for any `ε > 0`, there exists `δ > 0` such that every pair of
scenarios with `‖ξ k - ξ i‖ ≤ δ` satisfies `d(ξᵢ, ζₖ) < ε`. -/
theorem problemDrivenDist_lt_of_norm_sub_le [SeminormedAddCommGroup Ξ] {Z : Set E}
    {f : E → ℝ} {G : ι → E → ℝ} {zStar : ι → E} (ξ : ι → Ξ) {L : ℝ} (hL : 0 ≤ L)
    (hzStar : ∀ m, zStar m ∈ Z)
    (hLip : ∀ z ∈ Z, ∀ i k : ι, |scenarioObj f G i z - scenarioObj f G k z| ≤ L * ‖ξ i - ξ k‖)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ i k : ι, ‖ξ k - ξ i‖ ≤ δ → problemDrivenDist f G zStar i k < ε := by
  refine ⟨ε / (2 * (L + 1)), by positivity, fun i k hδ ↦ ?_⟩
  have h2L : 0 ≤ 2 * L := by positivity
  calc
    problemDrivenDist f G zStar i k
        ≤ 2 * L * ‖ξ i - ξ k‖ := problemDrivenDist_le_two_mul_lipschitz ξ hzStar hLip i k
    _ = 2 * L * ‖ξ k - ξ i‖ := by rw [norm_sub_rev]
    _ ≤ 2 * L * (ε / (2 * (L + 1))) := mul_le_mul_of_nonneg_left hδ h2L
    _ < 2 * (L + 1) * (ε / (2 * (L + 1))) := by
        have hPos : 0 < ε / (2 * (L + 1)) := by positivity
        nlinarith
    _ = ε := by
        have hNe : 2 * (L + 1) ≠ 0 := by positivity
        field_simp [hNe]

/-- Scenario-wise envelope `λ₀(ξᵢ) = 2 * sSup { |F(z, ξᵢ)| | z ∈ Z }` from Appendix A. -/
@[expose] noncomputable def pddBoundVal (Z : Set E) (f : E → ℝ) (G : ι → E → ℝ) (i : ι) : ℝ :=
  2 * sSup ((fun z ↦ |scenarioObj f G i z|) '' Z)

/-- Definitional equation for `pddBoundVal`. -/
lemma pddBoundVal_def (Z : Set E) (f : E → ℝ) (G : ι → E → ℝ) (i : ι) :
    pddBoundVal Z f G i = 2 * sSup ((fun z ↦ |scenarioObj f G i z|) '' Z) := rfl

/-- Evaluation equation for `pddBoundVal`. -/
@[simp, grind =]
lemma pddBoundVal_apply (Z : Set E) (f : E → ℝ) (G : ι → E → ℝ) (i : ι) :
    pddBoundVal Z f G i = 2 * sSup ((fun z ↦ |scenarioObj f G i z|) '' Z) := rfl

/-- Strictly positive scenario-wise envelope `λ(ξᵢ) = 2 * sSup { |F(z, ξᵢ)| | z ∈ Z } + 1`
ensuring strict inequality `d(ζₖ, ξᵢ) < λ(ζₖ) + λ(ξᵢ)` even when `F ≡ 0`. -/
@[expose] noncomputable def pddStrictBoundVal (Z : Set E) (f : E → ℝ) (G : ι → E → ℝ) (i : ι) : ℝ :=
  pddBoundVal Z f G i + 1

/-- Definitional equation for `pddStrictBoundVal`. -/
lemma pddStrictBoundVal_def (Z : Set E) (f : E → ℝ) (G : ι → E → ℝ) (i : ι) :
    pddStrictBoundVal Z f G i = pddBoundVal Z f G i + 1 := rfl

/-- Evaluation equation for `pddStrictBoundVal`. -/
@[simp, grind =]
lemma pddStrictBoundVal_apply (Z : Set E) (f : E → ℝ) (G : ι → E → ℝ) (i : ι) :
    pddStrictBoundVal Z f G i = pddBoundVal Z f G i + 1 := rfl

private lemma opportunityCost_le_pddBoundVal {Z : Set E} {f : E → ℝ} {G : ι → E → ℝ}
    {zStar : ι → E} {k i : ι} (hk : zStar k ∈ Z) (hi : zStar i ∈ Z)
    (hBdd : BddAbove ((fun z ↦ |scenarioObj f G i z|) '' Z)) :
    opportunityCost f G zStar k i ≤ pddBoundVal Z f G i := by
  have h1 : |scenarioObj f G i (zStar k)| ≤ sSup ((fun z ↦ |scenarioObj f G i z|) '' Z) :=
    le_csSup hBdd ⟨zStar k, hk, rfl⟩
  have h2 : |scenarioObj f G i (zStar i)| ≤ sSup ((fun z ↦ |scenarioObj f G i z|) '' Z) :=
    le_csSup hBdd ⟨zStar i, hi, rfl⟩
  have hSub : scenarioObj f G i (zStar k) - scenarioObj f G i (zStar i) ≤
      |scenarioObj f G i (zStar k)| + |scenarioObj f G i (zStar i)| := by
    linarith [le_abs_self (scenarioObj f G i (zStar k)),
      neg_abs_le (scenarioObj f G i (zStar i))]
  rw [opportunityCost_apply, pddBoundVal_apply]
  linarith

/-- Property C4 (non-strict envelope bound): for bounded scenario objectives,
`d(ζₖ, ξᵢ) ≤ pddBoundVal Z f G k + pddBoundVal Z f G i`. -/
theorem problemDrivenDist_le_pddBoundVal_add {Z : Set E} {f : E → ℝ} {G : ι → E → ℝ}
    {zStar : ι → E} (hzStar : ∀ m, zStar m ∈ Z)
    (hBdd : ∀ m, BddAbove ((fun z ↦ |scenarioObj f G m z|) '' Z)) (k i : ι) :
    problemDrivenDist f G zStar k i ≤ pddBoundVal Z f G k + pddBoundVal Z f G i := by
  rw [problemDrivenDist_def]
  exact add_le_add
    (opportunityCost_le_pddBoundVal (hzStar i) (hzStar k) (hBdd k))
    (opportunityCost_le_pddBoundVal (hzStar k) (hzStar i) (hBdd i))

/-- Property C4 (strict envelope bound): for bounded scenario objectives,
`d(ζₖ, ξᵢ) < pddStrictBoundVal Z f G k + pddStrictBoundVal Z f G i`. -/
theorem problemDrivenDist_lt_pddStrictBoundVal_add {Z : Set E} {f : E → ℝ} {G : ι → E → ℝ}
    {zStar : ι → E} (hzStar : ∀ m, zStar m ∈ Z)
    (hBdd : ∀ m, BddAbove ((fun z ↦ |scenarioObj f G m z|) '' Z)) (k i : ι) :
    problemDrivenDist f G zStar k i <
      pddStrictBoundVal Z f G k + pddStrictBoundVal Z f G i := by
  have hLe := problemDrivenDist_le_pddBoundVal_add hzStar hBdd k i
  rw [pddStrictBoundVal_apply, pddStrictBoundVal_apply]
  linarith

/-- Nonnegativity of `pddBoundVal`: `0 ≤ λ₀(ξᵢ)` unconditionally. -/
theorem pddBoundVal_nonneg (Z : Set E) (f : E → ℝ) (G : ι → E → ℝ) (i : ι) :
    0 ≤ pddBoundVal Z f G i := by
  rw [pddBoundVal_apply]
  have hSup : 0 ≤ sSup ((fun z ↦ |scenarioObj f G i z|) '' Z) :=
    Real.sSup_nonneg fun _ ⟨_, _, hz⟩ ↦ hz ▸ abs_nonneg _
  linarith

/-- Uniform upper bound on `pddBoundVal`: if `Z` is nonempty and `|F(z, ξᵢ)| ≤ B` on `Z`,
then `λ₀(ξᵢ) ≤ 2 * B`. -/
theorem pddBoundVal_le_two_mul {Z : Set E} {f : E → ℝ} {G : ι → E → ℝ} {i : ι} {B : ℝ}
    (hZ : Z.Nonempty) (hBdd : ∀ z ∈ Z, |scenarioObj f G i z| ≤ B) :
    pddBoundVal Z f G i ≤ 2 * B := by
  rw [pddBoundVal_apply]
  have hNe : ((fun z ↦ |scenarioObj f G i z|) '' Z).Nonempty := hZ.image _
  have hSup : sSup ((fun z ↦ |scenarioObj f G i z|) '' Z) ≤ B :=
    csSup_le hNe fun _ ⟨z, hz, hEq⟩ ↦ hEq ▸ hBdd z hz
  linarith

/-- Uniform bound on `pddStrictBoundVal`: if `Z` is nonempty and `|F(z, ξᵢ)| ≤ B` on `Z`,
then `|pddStrictBoundVal Z f G i| ≤ 2 * B + 1`. -/
theorem pddStrictBoundVal_abs_le {Z : Set E} {f : E → ℝ} {G : ι → E → ℝ} {i : ι} {B : ℝ}
    (hZ : Z.Nonempty) (hBdd : ∀ z ∈ Z, |scenarioObj f G i z| ≤ B) :
    |pddStrictBoundVal Z f G i| ≤ 2 * B + 1 := by
  have hNonneg : 0 ≤ pddBoundVal Z f G i := pddBoundVal_nonneg Z f G i
  have hLe : pddBoundVal Z f G i ≤ 2 * B := pddBoundVal_le_two_mul hZ hBdd
  rw [pddStrictBoundVal_apply, abs_of_nonneg (by linarith)]
  linarith

/-- Property C4 (Triangle inequality envelope) for `pddStrictBoundVal`: when `F(z, ξ)` is
uniformly bounded on `Z × ι` and `pddBoundVal Z f G` is measurable, `pddStrictBoundVal Z f G` is
measurable, uniformly bounded, and satisfies `d(ζₖ, ξᵢ) < λ(ζₖ) + λ(ξᵢ)`. -/
theorem problemDrivenDist_c4_pddStrictBoundVal [MeasurableSpace ι] {Z : Set E} {f : E → ℝ}
    {G : ι → E → ℝ} {zStar : ι → E} (hzStar : ∀ m, zStar m ∈ Z)
    {B : ℝ} (hUnifBdd : ∀ m : ι, ∀ z ∈ Z, |scenarioObj f G m z| ≤ B)
    (hMeas : Measurable (pddBoundVal Z f G)) :
    Measurable (pddStrictBoundVal Z f G) ∧
      (∃ C : ℝ, ∀ m : ι, |pddStrictBoundVal Z f G m| ≤ C) ∧
      (∀ k i : ι, problemDrivenDist f G zStar k i <
        pddStrictBoundVal Z f G k + pddStrictBoundVal Z f G i) := by
  refine ⟨hMeas.add_const 1,
    ⟨2 * B + 1, fun m ↦ pddStrictBoundVal_abs_le ⟨zStar m, hzStar m⟩ (hUnifBdd m)⟩,
    fun k i ↦ problemDrivenDist_lt_pddStrictBoundVal_add hzStar
      (fun m ↦ ⟨B, fun _ ⟨z, hz, hEq⟩ ↦ hEq ▸ hUnifBdd m z hz⟩) k i⟩

/-- Property C4 (existential statement from Proposition 1) on any discrete measurable index space
(in particular every finite scenario set): `pddStrictBoundVal Z f G` witnesses a measurable,
uniformly bounded function `λ` satisfying `d(ζₖ, ξᵢ) < λ(ζₖ) + λ(ξᵢ)`. -/
theorem problemDrivenDist_c4_discrete [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {Z : Set E} {f : E → ℝ} {G : ι → E → ℝ} {zStar : ι → E} (hzStar : ∀ m, zStar m ∈ Z)
    {B : ℝ} (hUnifBdd : ∀ m : ι, ∀ z ∈ Z, |scenarioObj f G m z| ≤ B) :
    ∃ lam : ι → ℝ, Measurable lam ∧ (∃ C : ℝ, ∀ m : ι, |lam m| ≤ C) ∧
      ∀ k i : ι, problemDrivenDist f G zStar k i < lam k + lam i :=
  ⟨pddStrictBoundVal Z f G,
    problemDrivenDist_c4_pddStrictBoundVal hzStar hUnifBdd (.of_discrete)⟩

/-- Property C4 (Triangle inequality envelope from Proposition 1) on an arbitrary measurable space
`ι`: when `F(z, ξ)` is uniformly bounded on `Z × ι`, there exists a measurable, uniformly bounded
function `λ : ι → ℝ` satisfying `d(ζₖ, ξᵢ) < λ(ζₖ) + λ(ξᵢ)`. -/
theorem problemDrivenDist_c4 [MeasurableSpace ι] {Z : Set E} {f : E → ℝ} {G : ι → E → ℝ}
    {zStar : ι → E} (hzStar : ∀ m, zStar m ∈ Z)
    {B : ℝ} (hUnifBdd : ∀ m : ι, ∀ z ∈ Z, |scenarioObj f G m z| ≤ B) :
    ∃ lam : ι → ℝ, Measurable lam ∧ (∃ C : ℝ, ∀ m : ι, |lam m| ≤ C) ∧
      ∀ k i : ι, problemDrivenDist f G zStar k i < lam k + lam i := by
  refine ⟨fun _ ↦ 2 * max B 0 + 1, measurable_const,
    ⟨2 * max B 0 + 1, fun _ ↦ by rw [abs_of_nonneg (by positivity)]⟩, fun k i ↦ ?_⟩
  have hBdd : ∀ m, BddAbove ((fun z ↦ |scenarioObj f G m z|) '' Z) :=
    fun m ↦ ⟨B, fun _ ⟨z, hz, hEq⟩ ↦ hEq ▸ hUnifBdd m z hz⟩
  have hLe := problemDrivenDist_le_pddBoundVal_add hzStar hBdd k i
  have hk : pddBoundVal Z f G k ≤ 2 * max B 0 :=
    (pddBoundVal_le_two_mul ⟨zStar k, hzStar k⟩ (hUnifBdd k)).trans (by linarith [le_max_left B 0])
  have hi : pddBoundVal Z f G i ≤ 2 * max B 0 :=
    (pddBoundVal_le_two_mul ⟨zStar i, hzStar i⟩ (hUnifBdd i)).trans (by linarith [le_max_left B 0])
  linarith

/-- End-to-end PDSR optimality gap upper bound in terms of `problemDrivenDist`:
`OG ≤ 2 * h M * ∑ k, ∑ i ∈ C k, γ i * d(ξᵢ, ζₖ)`. -/
theorem srOptimalityGap_le_two_mul_bound_pdd {κ : Type*} [Fintype ι] [Fintype κ]
    [SeminormedAddCommGroup E] {Z : Set E} {f : E → ℝ} {G : ι → E → ℝ} {γ : ι → ℝ}
    (hγ : IsProbWeights γ) {C : κ → Finset ι} (hC : IsScenarioPartition C) (rep : κ → ι)
    {zStar : ι → E} (hOpt : ∀ m, zStar m ∈ Z ∧ IsMinOn (scenarioObj f G m) Z (zStar m))
    {h : ℝ → ℝ} {M : ℝ} (hMono : Monotone h) (hBddZ : ∀ z ∈ Z, ‖z‖ ≤ M)
    (hLip : ∀ z ∈ Z, ∀ i j : ι,
      |scenarioObj f G i z - scenarioObj f G j z| ≤
        h ‖z‖ * problemDrivenDist f G zStar i j)
    {zStarZeta zStarXi : E} (hzZeta : zStarZeta ∈ Z) (hzXi : zStarXi ∈ Z)
    (hMinZeta : IsMinOn (reducedTwoStageObj f G γ C rep) Z zStarZeta) :
    srOptimalityGap f G γ zStarZeta zStarXi ≤
      2 * h M * ∑ k : κ, ∑ i ∈ C k, γ i * problemDrivenDist f G zStar i (rep k) :=
  srOptimalityGap_le_two_mul_bound hγ hC rep hMono hBddZ
    (fun i j ↦ problemDrivenDist_nonneg (hOpt i).1 (hOpt j).1 (hOpt i).2 (hOpt j).2)
    hLip hzZeta hzXi hMinZeta

end PropositionOne

end Papers.arxiv_2404_07810
