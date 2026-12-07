module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nataliya A. Balabanova, Manh Hong Duong,
   "Adaptive dynamics for individual payoff game-theoretic models of vaccination",
   arXiv:2411.09519 (v3), https://arxiv.org/abs/2411.09519. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Set.Card
public import Papers.arxiv_2411_09519.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.IntermediateValue

/-!
# Equilibrium Existence, Convex Uniqueness, Parameter Sensitivity, and Alternating Stability

This module formalizes under standard Lean axioms the equilibrium existence theory, the complete
analytical theory for convex infection-probability functions, and the parity and alternating
stability of nondegenerate equilibria for the vaccination adaptive-dynamics model studied by
Balabanova and Duong (`arXiv:2411.09519v3`, Section 3).

## Main declarations

* `Papers.arxiv_2411_09519.exists_equilibrium_mem_Ioo_pStar`,
  `Papers.arxiv_2411_09519.exists_equilibrium`: existence of at least one equilibrium strictly
  inside `(0, pStar)` whenever `r ∈ (0, 1)` and `ε ∈ [0, 1]`.
* `Papers.arxiv_2411_09519.existsUnique_equilibrium_of_convexOn`,
  `Papers.arxiv_2411_09519.convexEquilibrium`: uniqueness of the adaptive-dynamics equilibrium
  under convexity of `π` on `[0, 1]`, together with its linear stability, nonlinear asymptotic
  stability, global attractivity on `[0, 1]`, and global symmetric Nash optimality.
* `Papers.arxiv_2411_09519.strictAnti_convexEquilibrium_r`,
  `Papers.arxiv_2411_09519.strictMono_convexEquilibrium_eps`,
  `Papers.arxiv_2411_09519.hasDerivAt_convexEquilibrium_r`,
  `Papers.arxiv_2411_09519.hasDerivAt_convexEquilibrium_eps`: strict parameter monotonicity and
  implicit-function-theorem derivatives of the unique convex-case equilibrium with respect to `r`
  and `ε`.
* `Papers.arxiv_2411_09519.convexPreimageR`, `Papers.arxiv_2411_09519.chordUpperBound`,
  `Papers.arxiv_2411_09519.convexEquilibrium_mem_Icc_chordUpperBound`: lower preimage bound
  `π⁻¹(r)`, chord upper-bound root `P̄`, two-sided enclosure `[π⁻¹(r), P̄] ⊆ [π⁻¹(r), pStar)`, and
  endpoint limits as `r → 0⁺` (`→ pStar`) and `r → 1⁻` (`→ 0` at `ε = 0` or `(r, ε) → (1, 0)`,
  and `→ P₁ ∈ (0, pStar)` for fixed `ε ∈ (0, 1]`).
* `Papers.arxiv_2411_09519.finite_equilibria_of_forall_nonDegenerate`,
  `Papers.arxiv_2411_09519.alternating_stability_of_forall_nonDegenerate`,
  `Papers.arxiv_2411_09519.odd_ncard_equilibria_of_forall_nonDegenerate`: finiteness, alternating
  linear stability/instability (starting with stable), and odd cardinality when all equilibria are
  nondegenerate.

## Source correspondence

* `main.tex`, Section 3, Theorem `\label{st: existence of zeros}`
  (lines 145–255) and Remark 3.2 (lines 268–270): equilibrium existence, convex uniqueness, Nash
  characterization, implicit-function parameter monotonicity, interval bounds, and `r → 0⁺` /
  `r → 1⁻` limits.
* `main.tex`, Section 3, Lemma `\label{st: number of equilibria}`
  (lines 278–293): odd equilibrium count and alternating stability when all equilibria are
  nondegenerate.

## Formalization Notes

* In `arXiv:2411.09519v3`, Section 3, Theorem `\label{st: existence of zeros}`(ii) (lines 150–152
  and 229–254), after deriving the valid chord upper-bound root `P̄ ∈ (0, pStar)` of
  `1 - P̄ / pStar - r - ε π'(P̄)(1 - P̄) = 0` (`P₀ ≤ P̄`), Eq. (3.3) evaluates the auxiliary
  rational expression at `P = 0` with an inverted sign to obtain `π'(P̄) ≤ (1 - r) / ε` and writes
  `P₀ ≤ (π')⁻¹((1 - r) / ε)`. Because `(1 - r) / ε > 0` while `π' ≤ 0` on `[0, 1]`, `(1 - r) / ε`
  lies outside the range of `π'`; here we formalize the sharp valid enclosure
  `P₀ ∈ [π⁻¹(r), P̄] ⊆ [π⁻¹(r), pStar)`, and the algebraic sign discrepancy is documented with a
  counterexample in `Papers/arxiv_2411_09519/Errata.lean` and `README.md#formalization-notes`.
* In `arXiv:2411.09519v3`, Section 3, Remark 3.2 (line 269) writes `P₀ → 0` as `r → 1`, whereas
  Section 4.1 (line 321) notes that the `r = 1` equilibria solve `π(P) - 1 = ε π'(P)(1 - P)`.
  When `ε = 0` (or jointly `(r, ε) → (1, 0)`), `P₀ → 0`, whereas for fixed `ε ∈ (0, 1]` under
  convexity of `π`, `P₀` converges to the unique root `P₁ ∈ (0, pStar)` of `equilibria π 1 ε`.
* In `arXiv:2411.09519v3`, Section 3, Lemma `\label{st: number of equilibria}`(1) (line 282),
  the oddness of the number of nondegenerate equilibria uses transversality at every intersection
  (matching item (2), line 283); `odd_ncard_equilibria_of_forall_nonDegenerate` states this
  hypothesis explicitly.
-/

public section

open Filter Set
open scoped Topology ContDiff

namespace Papers.arxiv_2411_09519

/-! ### Part 1: General Existence of Equilibria -/

/-- Under the standing vaccination-probability assumptions, whenever `r ∈ (0, 1)` and `0 ≤ ε`,
there exists at least one adaptive-dynamics equilibrium `P₀`, and it lies strictly in
`(0, pStar)`. -/
theorem exists_equilibrium_mem_Ioo_pStar {π : ℝ → ℝ} {pStar r ε : ℝ}
    (hπ : IsVaccinationProbability π pStar) (hr : r ∈ Ioo 0 1) (hε : 0 ≤ ε) :
    ∃ P₀ ∈ Ioo 0 pStar, P₀ ∈ equilibria π r ε := by
  have hf0 : 0 < adaptiveVectorField π r ε 0 := hπ.adaptiveVectorField_zero_pos hr.2 hε
  have hf1 : adaptiveVectorField π r ε 1 < 0 := by
    rw [hπ.adaptiveVectorField_one]; linarith [hr.1]
  obtain ⟨P₀, hP₀_Icc, hfP₀⟩ := intermediate_value_Icc' zero_le_one
    (hπ.continuous_adaptiveVectorField r ε).continuousOn ⟨hf1.le, hf0.le⟩
  have hP₀_eq : P₀ ∈ equilibria π r ε := (mem_equilibria_iff π r ε P₀).mpr ⟨hP₀_Icc, hfP₀⟩
  exact ⟨P₀, mem_Ioo_pStar_of_mem_equilibria hπ hr hε hP₀_eq, hP₀_eq⟩

/-- When `r ∈ (0, 1)` and `ε ∈ [0, 1]`, the set `equilibria π r ε` of vaccination equilibria in
`[0, 1]` is nonempty. -/
theorem exists_equilibrium {π : ℝ → ℝ} {pStar r ε : ℝ}
    (hπ : IsVaccinationProbability π pStar) (hr : r ∈ Ioo 0 1) (hε : ε ∈ Icc 0 1) :
    (equilibria π r ε).Nonempty := by
  obtain ⟨P₀, _, hP₀⟩ := exists_equilibrium_mem_Ioo_pStar hπ hr hε.1
  exact ⟨P₀, hP₀⟩

/-! ### Part 2: Convex Infection Probability — Monotonicity, Uniqueness, Stability & Nash -/

/-- If `π` is convex on `[0, 1]`, then `deriv π` is nondecreasing on `[0, 1]`. -/
theorem monotoneOn_deriv_of_convexOn {π : ℝ → ℝ} {pStar : ℝ}
    (hπ : IsVaccinationProbability π pStar) (hconv : ConvexOn ℝ (Icc 0 1) π) :
    MonotoneOn (deriv π) (Icc 0 1) :=
  hconv.monotoneOn_deriv fun P _ ↦ hπ.differentiable P

/-- If `π` is convex on `[0, 1]`, then its second derivative `iteratedDeriv 2 π` is nonnegative
everywhere on `[0, 1]`. -/
theorem iteratedDeriv_two_nonneg_of_convexOn {π : ℝ → ℝ} {pStar : ℝ}
    (hπ : IsVaccinationProbability π pStar) (hconv : ConvexOn ℝ (Icc 0 1) π) :
    ∀ P ∈ Icc 0 1, 0 ≤ iteratedDeriv 2 π P := by
  intro P hP
  have hmono := monotoneOn_deriv_of_convexOn hπ hconv
  have hd : DifferentiableAt ℝ (deriv π) P := hπ.contDiff_deriv.differentiable (by simp) P
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  rw [← hd.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one P hP)]
  exact hmono.derivWithin_nonneg

/-- If `π` is convex on `[0, 1]`, then `deriv π` is strictly negative at every point of
`[0, pStar)`. -/
theorem deriv_lt_zero_of_convexOn {π : ℝ → ℝ} {pStar : ℝ}
    (hπ : IsVaccinationProbability π pStar) (hconv : ConvexOn ℝ (Icc 0 1) π) :
    ∀ P ∈ Ico 0 pStar, deriv π P < 0 := by
  intro P hP
  have hP_Icc : P ∈ Icc 0 1 := ⟨hP.1, hP.2.le.trans hπ.pStar_le_one⟩
  rcases (hπ.deriv_nonpos_of_mem_Icc hP_Icc).lt_or_eq with hlt | heq
  · exact hlt
  · exfalso
    have hmono := monotoneOn_deriv_of_convexOn hπ hconv
    have hzero : ∀ x ∈ Icc P pStar, deriv π x = 0 := fun x hx ↦ by
      have hx_Icc : x ∈ Icc 0 1 := ⟨hP.1.trans hx.1, hx.2.trans hπ.pStar_le_one⟩
      exact le_antisymm (hπ.deriv_nonpos_of_mem_Icc hx_Icc) (heq ▸ hmono hP_Icc hx_Icc hx.1)
    have heq_val : π pStar - π P = 0 := by
      obtain ⟨c, hc, hmvc⟩ := exists_deriv_eq_slope π hP.2 hπ.continuous.continuousOn
        (fun x _ ↦ (hπ.differentiable x).differentiableWithinAt)
      have hcz : deriv π c = 0 := hzero c ⟨hc.1.le, hc.2.le⟩
      rw [hcz, eq_comm, div_eq_zero_iff] at hmvc
      exact hmvc.resolve_right (sub_ne_zero.mpr hP.2.ne')
    linarith [hπ.pos_of_mem_Ico hP, hπ.apply_pStar]

/-- If `π` is convex on `[0, 1]`, then `π` is strictly decreasing on `[0, pStar]`. -/
theorem strictAntiOn_of_convexOn {π : ℝ → ℝ} {pStar : ℝ}
    (hπ : IsVaccinationProbability π pStar) (hconv : ConvexOn ℝ (Icc 0 1) π) :
    StrictAntiOn π (Icc 0 pStar) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc 0 pStar) hπ.continuous.continuousOn ?_
  intro x hx
  rw [interior_Icc] at hx
  exact deriv_lt_zero_of_convexOn hπ hconv x ⟨hx.1.le, hx.2⟩

/-- Under convexity of `π` on `[0, 1]` and `0 ≤ ε`, the Jacobian `deriv (adaptiveVectorField π r ε)`
is strictly negative throughout `[0, pStar)`. -/
theorem deriv_adaptiveVectorField_lt_zero_of_convexOn {π : ℝ → ℝ} {pStar ε : ℝ}
    (hπ : IsVaccinationProbability π pStar) (hconv : ConvexOn ℝ (Icc 0 1) π) (r : ℝ) (hε : 0 ≤ ε) :
    ∀ P ∈ Ico 0 pStar, deriv (adaptiveVectorField π r ε) P < 0 := by
  intro P hP
  have hP_Icc : P ∈ Icc 0 1 := ⟨hP.1, hP.2.le.trans hπ.pStar_le_one⟩
  rw [hπ.deriv_adaptiveVectorField r ε P]
  have hd_neg : deriv π P < 0 := deriv_lt_zero_of_convexOn hπ hconv P hP
  have h1 : deriv π P * (1 + ε) < 0 := mul_neg_of_neg_of_pos hd_neg (by linarith)
  have h2 : 0 ≤ ε * (1 - P) * iteratedDeriv 2 π P :=
    mul_nonneg (mul_nonneg hε (sub_nonneg.mpr hP_Icc.2))
      (iteratedDeriv_two_nonneg_of_convexOn hπ hconv P hP_Icc)
  linarith

/-- Under convexity of `π` on `[0, 1]` and `0 ≤ ε`, `adaptiveVectorField π r ε` is strictly
decreasing on `[0, pStar]`. -/
theorem strictAntiOn_adaptiveVectorField_of_convexOn {π : ℝ → ℝ} {pStar ε : ℝ}
    (hπ : IsVaccinationProbability π pStar) (hconv : ConvexOn ℝ (Icc 0 1) π) (r : ℝ) (hε : 0 ≤ ε) :
    StrictAntiOn (adaptiveVectorField π r ε) (Icc 0 pStar) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc 0 pStar)
    (hπ.continuous_adaptiveVectorField r ε).continuousOn ?_
  intro P hP
  rw [interior_Icc] at hP
  exact deriv_adaptiveVectorField_lt_zero_of_convexOn hπ hconv r hε P ⟨hP.1.le, hP.2⟩

/-- Under convexity of `π` on `[0, 1]` and `0 ≤ ε`, `adaptiveVectorField π r ε` is nonincreasing on
the entire unit interval `[0, 1]`. -/
theorem antitoneOn_adaptiveVectorField_of_convexOn {π : ℝ → ℝ} {pStar ε : ℝ}
    (hπ : IsVaccinationProbability π pStar) (hconv : ConvexOn ℝ (Icc 0 1) π) (r : ℝ) (hε : 0 ≤ ε) :
    AntitoneOn (adaptiveVectorField π r ε) (Icc 0 1) := by
  refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
    (hπ.continuous_adaptiveVectorField r ε).continuousOn
    (fun P _ ↦ (hπ.differentiable_adaptiveVectorField r ε P).differentiableWithinAt) ?_
  intro P hP
  rw [interior_Icc] at hP
  have hP_Icc : P ∈ Icc 0 1 := ⟨hP.1.le, hP.2.le⟩
  rw [hπ.deriv_adaptiveVectorField r ε P]
  have h1 : deriv π P * (1 + ε) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (hπ.deriv_nonpos_of_mem_Icc hP_Icc) (by linarith)
  have h2 : 0 ≤ ε * (1 - P) * iteratedDeriv 2 π P :=
    mul_nonneg (mul_nonneg hε (sub_nonneg.mpr hP_Icc.2))
      (iteratedDeriv_two_nonneg_of_convexOn hπ hconv P hP_Icc)
  linarith

/-- If `π` is convex on `[0, 1]`, `r ∈ (0, 1)`, and `ε ∈ [0, 1]`, there exists a unique
adaptive-dynamics equilibrium `P₀ ∈ equilibria π r ε`. -/
theorem existsUnique_equilibrium_of_convexOn {π : ℝ → ℝ} {pStar r ε : ℝ}
    (hπ : IsVaccinationProbability π pStar) (hconv : ConvexOn ℝ (Icc 0 1) π)
    (hr : r ∈ Ioo 0 1) (hε : ε ∈ Icc 0 1) :
    ∃! P₀, P₀ ∈ equilibria π r ε := by
  obtain ⟨P₀, hP₀_Ioo, hP₀⟩ := exists_equilibrium_mem_Ioo_pStar hπ hr hε.1
  refine ⟨P₀, hP₀, fun Q hQ ↦ ?_⟩
  have hQ_Ioo := mem_Ioo_pStar_of_mem_equilibria hπ hr hε.1 hQ
  have hanti := strictAntiOn_adaptiveVectorField_of_convexOn hπ hconv r hε.1
  have h0P : adaptiveVectorField π r ε P₀ = 0 := ((mem_equilibria_iff π r ε P₀).mp hP₀).2
  have h0Q : adaptiveVectorField π r ε Q = 0 := ((mem_equilibria_iff π r ε Q).mp hQ).2
  exact hanti.injOn ⟨hQ_Ioo.1.le, hQ_Ioo.2.le⟩ ⟨hP₀_Ioo.1.le, hP₀_Ioo.2.le⟩ (h0Q.trans h0P.symm)

/-- The unique adaptive-dynamics equilibrium in `[0, 1]` when `π` is convex on `[0, 1]`,
`r ∈ (0, 1)`, and `ε ∈ [0, 1]`. -/
noncomputable def convexEquilibrium {π : ℝ → ℝ} {pStar : ℝ}
    (hπ : IsVaccinationProbability π pStar) (hconv : ConvexOn ℝ (Icc 0 1) π)
    {r ε : ℝ} (hr : r ∈ Ioo 0 1) (hε : ε ∈ Icc 0 1) : ℝ :=
  (existsUnique_equilibrium_of_convexOn hπ hconv hr hε).choose

/-- The equilibrium `convexEquilibrium hπ hconv hr hε` belongs to `equilibria π r ε`. -/
theorem convexEquilibrium_mem_equilibria {π : ℝ → ℝ} {pStar : ℝ}
    (hπ : IsVaccinationProbability π pStar) (hconv : ConvexOn ℝ (Icc 0 1) π)
    {r ε : ℝ} (hr : r ∈ Ioo 0 1) (hε : ε ∈ Icc 0 1) :
    convexEquilibrium hπ hconv hr hε ∈ equilibria π r ε :=
  (existsUnique_equilibrium_of_convexOn hπ hconv hr hε).choose_spec.1

/-- Uniqueness characterization: any `P ∈ equilibria π r ε` equals
`convexEquilibrium hπ hconv hr hε`. -/
theorem eq_convexEquilibrium_of_mem_equilibria {π : ℝ → ℝ} {pStar : ℝ}
    (hπ : IsVaccinationProbability π pStar) (hconv : ConvexOn ℝ (Icc 0 1) π)
    {r ε P : ℝ} (hr : r ∈ Ioo 0 1) (hε : ε ∈ Icc 0 1) (hP : P ∈ equilibria π r ε) :
    P = convexEquilibrium hπ hconv hr hε :=
  (existsUnique_equilibrium_of_convexOn hπ hconv hr hε).choose_spec.2 P hP

/-- The unique equilibrium `convexEquilibrium hπ hconv hr hε` lies strictly in `(0, pStar)`. -/
theorem convexEquilibrium_mem_Ioo_pStar {π : ℝ → ℝ} {pStar : ℝ}
    (hπ : IsVaccinationProbability π pStar) (hconv : ConvexOn ℝ (Icc 0 1) π)
    {r ε : ℝ} (hr : r ∈ Ioo 0 1) (hε : ε ∈ Icc 0 1) :
    convexEquilibrium hπ hconv hr hε ∈ Ioo 0 pStar :=
  mem_Ioo_pStar_of_mem_equilibria hπ hr hε.1 (convexEquilibrium_mem_equilibria hπ hconv hr hε)

/-- At `convexEquilibrium hπ hconv hr hε`, `adaptiveVectorField π r ε` vanishes. -/
@[simp, grind =]
theorem adaptiveVectorField_convexEquilibrium {π : ℝ → ℝ} {pStar : ℝ}
    (hπ : IsVaccinationProbability π pStar) (hconv : ConvexOn ℝ (Icc 0 1) π)
    {r ε : ℝ} (hr : r ∈ Ioo 0 1) (hε : ε ∈ Icc 0 1) :
    adaptiveVectorField π r ε (convexEquilibrium hπ hconv hr hε) = 0 :=
  ((mem_equilibria_iff π r ε _).mp (convexEquilibrium_mem_equilibria hπ hconv hr hε)).2

/-- Under convexity of `π` on `[0, 1]`, the unique equilibrium `convexEquilibrium hπ hconv hr hε`
is linearly stable (`f'(P₀) < 0`). -/
theorem convexEquilibrium_isLinearlyStable {π : ℝ → ℝ} {pStar : ℝ}
    (hπ : IsVaccinationProbability π pStar) (hconv : ConvexOn ℝ (Icc 0 1) π)
    {r ε : ℝ} (hr : r ∈ Ioo 0 1) (hε : ε ∈ Icc 0 1) :
    IsLinearlyStableEquilibrium π r ε (convexEquilibrium hπ hconv hr hε) := by
  have hmem := convexEquilibrium_mem_equilibria hπ hconv hr hε
  have hIoo := convexEquilibrium_mem_Ioo_pStar hπ hconv hr hε
  exact (isLinearlyStableEquilibrium_iff π r ε _).mpr
    ⟨hmem, deriv_adaptiveVectorField_lt_zero_of_convexOn hπ hconv r hε.1 _ ⟨hIoo.1.le, hIoo.2⟩⟩

/-- Under convexity of `π` on `[0, 1]`, `convexEquilibrium hπ hconv hr hε` is locally Lyapunov and
asymptotically stable for forward trajectories of the adaptive-dynamics ODE. -/
theorem convexEquilibrium_isAsymptoticallyStable {π : ℝ → ℝ} {pStar : ℝ}
    (hπ : IsVaccinationProbability π pStar) (hconv : ConvexOn ℝ (Icc 0 1) π)
    {r ε : ℝ} (hr : r ∈ Ioo 0 1) (hε : ε ∈ Icc 0 1) :
    IsAsymptoticallyStableEquilibrium π r ε (convexEquilibrium hπ hconv hr hε) :=
  (convexEquilibrium_isLinearlyStable hπ hconv hr hε).isAsymptoticallyStableEquilibrium hπ

/-- Global asymptotic attractivity on `[0, 1]` in the convex case: every forward ODE trajectory
`P` on `[0, ∞)` starting anywhere in `[0, 1]` converges to `convexEquilibrium hπ hconv hr hε` as
`t → ∞`. -/
theorem tendsto_convexEquilibrium_of_isAdaptiveSolution {π : ℝ → ℝ} {pStar r ε : ℝ} {P : ℝ → ℝ}
    (hπ : IsVaccinationProbability π pStar) (hconv : ConvexOn ℝ (Icc 0 1) π)
    (hr : r ∈ Ioo 0 1) (hε : ε ∈ Icc 0 1)
    (hP : IsAdaptiveSolution π r ε P (Ici 0)) (hP0 : P 0 ∈ Icc 0 1) :
    Tendsto P atTop (nhds (convexEquilibrium hπ hconv hr hε)) := by
  set P₀ := convexEquilibrium hπ hconv hr hε
  have hP₀_eq := convexEquilibrium_mem_equilibria hπ hconv hr hε
  have hP₀_Icc : P₀ ∈ Icc 0 1 := ((mem_equilibria_iff π r ε P₀).mp hP₀_eq).1
  have hf₀ : adaptiveVectorField π r ε P₀ = 0 := ((mem_equilibria_iff π r ε P₀).mp hP₀_eq).2
  have hP₀_Ioo := convexEquilibrium_mem_Ioo_pStar hπ hconv hr hε
  have hanti := strictAntiOn_adaptiveVectorField_of_convexOn hπ hconv r hε.1
  have hpos : ∀ x ∈ Ico 0 P₀, 0 < adaptiveVectorField π r ε x := fun x hx ↦ by
    have := hanti ⟨hx.1, hx.2.le.trans hP₀_Ioo.2.le⟩ ⟨hP₀_Ioo.1.le, hP₀_Ioo.2.le⟩ hx.2
    linarith [hf₀]
  have hneg : ∀ x ∈ Ioc P₀ 1, adaptiveVectorField π r ε x < 0 := fun x hx ↦ by
    rcases lt_or_ge x pStar with hlt | hge
    · have := hanti ⟨hP₀_Ioo.1.le, hP₀_Ioo.2.le⟩ ⟨hP₀_Ioo.1.le.trans hx.1.le, hlt.le⟩ hx.1
      linarith [hf₀]
    · rw [hπ.adaptiveVectorField_eq_neg_r_of_ge hge]; linarith [hr.1]
  exact (tendsto_of_isAdaptiveSolution_sign hπ hP₀_Icc hf₀ hpos hneg hP hP0).2.2

/-- If `π` is convex on `[0, 1]`, `ε ∈ [0, 1]`, and `Q ∈ [0, 1]`, then the individual payoff
`P ↦ mutantPayoff π r ε P Q` is concave on `[0, 1]`. -/
theorem concaveOn_mutantPayoff_of_convexOn {π : ℝ → ℝ} {pStar ε Q : ℝ}
    (hπ : IsVaccinationProbability π pStar) (hconv : ConvexOn ℝ (Icc 0 1) π) (r : ℝ)
    (hε : ε ∈ Icc 0 1) (hQ : Q ∈ Icc 0 1) :
    ConcaveOn ℝ (Icc 0 1) (fun P ↦ mutantPayoff π r ε P Q) := by
  let g : ℝ → ℝ := fun P ↦ mutantPayoff π r ε P Q
  have hg_smooth : ContDiff ℝ (⊤ : ℕ∞) g := by
    have hfun : g = fun P ↦ -r * P - π (ε * P + (1 - ε) * Q) * (1 - P) :=
      funext fun P ↦ mutantPayoff_eq π r ε P Q
    rw [hfun]
    exact (contDiff_const.mul contDiff_id).sub
      ((hπ.smooth.comp ((contDiff_const.mul contDiff_id).add contDiff_const)).mul
        (contDiff_const.sub contDiff_id))
  refine concaveOn_of_deriv2_nonpos (convex_Icc 0 1) hg_smooth.continuous.continuousOn
    (fun x _ ↦ (hg_smooth.differentiable (by simp) x).differentiableWithinAt)
    (fun x _ ↦ ((hg_smooth.of_le (by simp : (2 : ℕ∞ω) ≤ (⊤ : ℕ∞))).differentiable_deriv_two
      x).differentiableWithinAt) ?_
  intro P hP
  rw [interior_Icc] at hP
  have hP_Icc : P ∈ Icc 0 1 := ⟨hP.1.le, hP.2.le⟩
  have hcov : populationCoverage ε P Q ∈ Icc 0 1 := populationCoverage_mem_Icc hε hP_Icc hQ
  change deriv (deriv (fun P' ↦ mutantPayoff π r ε P' Q)) P ≤ 0
  rw [hπ.deriv2_mutantPayoff_left r ε P Q]
  have h1 : 2 * ε * deriv π (populationCoverage ε P Q) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith [hε.1]) (hπ.deriv_nonpos_of_mem_Icc hcov)
  have h2 : 0 ≤ ε ^ 2 * (1 - P) * iteratedDeriv 2 π (populationCoverage ε P Q) :=
    mul_nonneg (mul_nonneg (sq_nonneg ε) (sub_nonneg.mpr hP_Icc.2))
      (iteratedDeriv_two_nonneg_of_convexOn hπ hconv _ hcov)
  linarith

/-- Under convexity of `π` on `[0, 1]`, `convexEquilibrium hπ hconv hr hε` is a global symmetric
Nash equilibrium on `[0, 1]`. -/
theorem convexEquilibrium_isSymmetricNashEquilibrium {π : ℝ → ℝ} {pStar : ℝ}
    (hπ : IsVaccinationProbability π pStar) (hconv : ConvexOn ℝ (Icc 0 1) π)
    {r ε : ℝ} (hr : r ∈ Ioo 0 1) (hε : ε ∈ Icc 0 1) :
    IsSymmetricNashEquilibrium π r ε (convexEquilibrium hπ hconv hr hε) := by
  set P₀ := convexEquilibrium hπ hconv hr hε
  have hP₀_eq := convexEquilibrium_mem_equilibria hπ hconv hr hε
  have hP₀_Icc : P₀ ∈ Icc 0 1 := ((mem_equilibria_iff π r ε P₀).mp hP₀_eq).1
  have hf₀ : adaptiveVectorField π r ε P₀ = 0 := ((mem_equilibria_iff π r ε P₀).mp hP₀_eq).2
  refine (isSymmetricNashEquilibrium_iff π r ε P₀).mpr ⟨hP₀_Icc, fun P hP ↦ ?_⟩
  rcases eq_or_ne P P₀ with rfl | hne
  · exact le_rfl
  · have hconc := concaveOn_mutantPayoff_of_convexOn hπ hconv r hε hP₀_Icc
    have hneg_conv : ConvexOn ℝ (Icc 0 1) (fun x ↦ -mutantPayoff π r ε x P₀) := hconc.neg
    have hd : HasDerivAt (fun x ↦ -mutantPayoff π r ε x P₀) 0 P₀ := by
      simpa [hf₀] using
        (hasDerivAt_mutantPayoff_diag (r := r) (ε := ε) (hπ.differentiable P₀)).fun_neg
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hsl := hneg_conv.slope_le_of_hasDerivAt hP hP₀_Icc hlt hd
      rw [slope_def_field, div_nonpos_iff] at hsl
      rcases hsl with ⟨_, hden⟩ | ⟨hnum, _⟩ <;> linarith
    · have hsl := hneg_conv.le_slope_of_hasDerivAt hP₀_Icc hP hgt hd
      rw [slope_def_field, div_nonneg_iff] at hsl
      rcases hsl with ⟨hnum, _⟩ | ⟨_, hden⟩ <;> linarith

/-- Under convexity of `π` on `[0, 1]`, `convexEquilibrium hπ hconv hr hε` is the unique global
symmetric Nash equilibrium in `[0, 1]`. -/
theorem eq_convexEquilibrium_of_isSymmetricNashEquilibrium {π : ℝ → ℝ} {pStar r ε P₀ : ℝ}
    (hπ : IsVaccinationProbability π pStar) (hconv : ConvexOn ℝ (Icc 0 1) π)
    (hr : r ∈ Ioo 0 1) (hε : ε ∈ Icc 0 1) (hNash : IsSymmetricNashEquilibrium π r ε P₀) :
    P₀ = convexEquilibrium hπ hconv hr hε :=
  eq_convexEquilibrium_of_mem_equilibria hπ hconv hr hε
    (hNash.mem_equilibria hπ hr hε.1)

/-- Strict global Nash optimality when `ε ∈ (0, 1]`: under convexity of `π` on `[0, 1]`, any
strategy `P ∈ [0, 1]` distinct from `convexEquilibrium hπ hconv hr hε` achieves strictly smaller
payoff against a resident population at `convexEquilibrium`. -/
theorem mutantPayoff_lt_of_ne_convexEquilibrium {π : ℝ → ℝ} {pStar r ε P : ℝ}
    (hπ : IsVaccinationProbability π pStar) (hconv : ConvexOn ℝ (Icc 0 1) π)
    (hr : r ∈ Ioo 0 1) (hε : ε ∈ Ioc 0 1) (hP : P ∈ Icc 0 1)
    (hne : P ≠ convexEquilibrium hπ hconv hr ⟨hε.1.le, hε.2⟩) :
    mutantPayoff π r ε P (convexEquilibrium hπ hconv hr ⟨hε.1.le, hε.2⟩) <
      mutantPayoff π r ε (convexEquilibrium hπ hconv hr ⟨hε.1.le, hε.2⟩)
        (convexEquilibrium hπ hconv hr ⟨hε.1.le, hε.2⟩) := by
  have hε_Icc : ε ∈ Icc 0 1 := ⟨hε.1.le, hε.2⟩
  set P₀ := convexEquilibrium hπ hconv hr hε_Icc
  have hNash := convexEquilibrium_isSymmetricNashEquilibrium hπ hconv hr hε_Icc
  have hle : mutantPayoff π r ε P P₀ ≤ mutantPayoff π r ε P₀ P₀ :=
    ((isSymmetricNashEquilibrium_iff π r ε P₀).mp hNash).2 P hP
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have hstrict : IsStrictLocalNashEquilibrium π r ε P₀ :=
    (convexEquilibrium_isLinearlyStable hπ hconv hr hε_Icc).isStrictLocalNashEquilibrium hπ hε
  have hev := ((isStrictLocalNashEquilibrium_iff π r ε P₀).mp hstrict).2
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ_pos, hδ⟩ := hev
  have hP₀_Icc : P₀ ∈ Icc 0 1 := ((isSymmetricNashEquilibrium_iff π r ε P₀).mp hNash).1
  have hconc := concaveOn_mutantPayoff_of_convexOn hπ hconv r hε_Icc hP₀_Icc
  have hdist_pos : 0 < |P - P₀| := abs_pos.mpr (sub_ne_zero.mpr hne)
  set θ : ℝ := min (1 / 2) (δ / (2 * |P - P₀|))
  have hθ_pos : 0 < θ := lt_min (by norm_num) (div_pos hδ_pos (by linarith))
  have hθ_lt_one : θ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  set Q : ℝ := θ * P + (1 - θ) * P₀
  have hQ_Icc : Q ∈ Icc 0 1 := (convex_Icc 0 1) hP hP₀_Icc hθ_pos.le (by linarith) (by linarith)
  have hQ_ne : Q ≠ P₀ := by
    intro hQP
    have : θ * (P - P₀) = 0 := by linarith [hQP]
    exact (mul_eq_zero.mp this).elim hθ_pos.ne' (sub_ne_zero.mpr hne)
  have hQ_dist : dist Q P₀ < δ := by
    rw [Real.dist_eq]
    have hdiff : Q - P₀ = θ * (P - P₀) := by ring
    rw [hdiff, abs_mul, abs_of_pos hθ_pos]
    have hle_θ : θ ≤ δ / (2 * |P - P₀|) := min_le_right _ _
    have hmul : θ * |P - P₀| ≤ δ / 2 := by
      have := mul_le_mul_of_nonneg_right hle_θ hdist_pos.le
      have hsimp : δ / (2 * |P - P₀|) * |P - P₀| = δ / 2 := by field_simp [hdist_pos.ne']
      linarith
    linarith
  have hlt_Q : mutantPayoff π r ε Q P₀ < mutantPayoff π r ε P₀ P₀ :=
    hδ hQ_dist ⟨hQ_Icc, hQ_ne⟩
  have hge_Q : θ * mutantPayoff π r ε P P₀ + (1 - θ) * mutantPayoff π r ε P₀ P₀ ≤
      mutantPayoff π r ε Q P₀ :=
    hconc.2 hP hP₀_Icc hθ_pos.le (by linarith) (by linarith)
  nlinarith [heq, hlt_Q, hge_Q]

/-! ### Parameter Monotonicity and Implicit Function Theorem Derivatives -/

private theorem lt_of_strictAntiOn {g : ℝ → ℝ} {s : Set ℝ} {x y : ℝ}
    (hanti : StrictAntiOn g s) (hx : x ∈ s) (hy : y ∈ s) (h : g y < g x) : x < y := by
  by_contra hle; push Not at hle
  rcases hle.eq_or_lt with rfl | hlt
  · exact h.false
  · exact (h.trans (hanti hy hx hlt)).false

private theorem le_of_strictAntiOn {g : ℝ → ℝ} {s : Set ℝ} {x y : ℝ}
    (hanti : StrictAntiOn g s) (hx : x ∈ s) (hy : y ∈ s) (h : g y ≤ g x) : x ≤ y := by
  by_contra hlt; push Not at hlt
  exact (h.trans_lt (hanti hy hx hlt)).false

private theorem continuous_adaptiveVectorField_params (π : ℝ → ℝ) (P : ℝ) :
    Continuous fun p : ℝ × ℝ ↦ adaptiveVectorField π p.1 p.2 P := by
  have : (fun p : ℝ × ℝ ↦ adaptiveVectorField π p.1 p.2 P) =
      fun p : ℝ × ℝ ↦ -p.1 - p.2 * (deriv π P * (1 - P)) + π P := by
    ext p; rw [adaptiveVectorField_def]; ring
  rw [this]; fun_prop

/-- Strict decrease with respect to vaccination relative risk `r`: if `π` is convex on `[0, 1]`
and `r₁ < r₂` in `(0, 1)`, then `convexEquilibrium` at `r₂` is strictly smaller than at `r₁`. -/
theorem strictAnti_convexEquilibrium_r {π : ℝ → ℝ} {pStar r₁ r₂ ε : ℝ}
    (hπ : IsVaccinationProbability π pStar) (hconv : ConvexOn ℝ (Icc 0 1) π)
    (hr₁ : r₁ ∈ Ioo 0 1) (hr₂ : r₂ ∈ Ioo 0 1) (hε : ε ∈ Icc 0 1) (hlt : r₁ < r₂) :
    convexEquilibrium hπ hconv hr₂ hε < convexEquilibrium hπ hconv hr₁ hε := by
  set P₁ := convexEquilibrium hπ hconv hr₁ hε
  set P₂ := convexEquilibrium hπ hconv hr₂ hε
  have hP₁_Ioo := convexEquilibrium_mem_Ioo_pStar hπ hconv hr₁ hε
  have hP₂_Ioo := convexEquilibrium_mem_Ioo_pStar hπ hconv hr₂ hε
  have hf₁ : adaptiveVectorField π r₁ ε P₁ = 0 :=
    adaptiveVectorField_convexEquilibrium hπ hconv hr₁ hε
  have hf₂ : adaptiveVectorField π r₂ ε P₂ = 0 :=
    adaptiveVectorField_convexEquilibrium hπ hconv hr₂ hε
  have hf₂_P₁ : adaptiveVectorField π r₂ ε P₁ < adaptiveVectorField π r₂ ε P₂ := by
    rw [hf₂]; rw [adaptiveVectorField_def] at hf₁ ⊢; linarith
  exact lt_of_strictAntiOn (strictAntiOn_adaptiveVectorField_of_convexOn hπ hconv r₂ hε.1)
    ⟨hP₂_Ioo.1.le, hP₂_Ioo.2.le⟩ ⟨hP₁_Ioo.1.le, hP₁_Ioo.2.le⟩ hf₂_P₁

/-- Strict increase with respect to deviating fraction `ε`: if `π` is convex on `[0, 1]` and
`ε₁ < ε₂` in `[0, 1]`, then `convexEquilibrium` at `ε₁` is strictly smaller than at `ε₂`. -/
theorem strictMono_convexEquilibrium_eps {π : ℝ → ℝ} {pStar r ε₁ ε₂ : ℝ}
    (hπ : IsVaccinationProbability π pStar) (hconv : ConvexOn ℝ (Icc 0 1) π)
    (hr : r ∈ Ioo 0 1) (hε₁ : ε₁ ∈ Icc 0 1) (hε₂ : ε₂ ∈ Icc 0 1) (hlt : ε₁ < ε₂) :
    convexEquilibrium hπ hconv hr hε₁ < convexEquilibrium hπ hconv hr hε₂ := by
  set P₁ := convexEquilibrium hπ hconv hr hε₁
  set P₂ := convexEquilibrium hπ hconv hr hε₂
  have hP₁_Ioo := convexEquilibrium_mem_Ioo_pStar hπ hconv hr hε₁
  have hP₂_Ioo := convexEquilibrium_mem_Ioo_pStar hπ hconv hr hε₂
  have hf₁ : adaptiveVectorField π r ε₁ P₁ = 0 :=
    adaptiveVectorField_convexEquilibrium hπ hconv hr hε₁
  have hf₂ : adaptiveVectorField π r ε₂ P₂ = 0 :=
    adaptiveVectorField_convexEquilibrium hπ hconv hr hε₂
  have hd_neg : deriv π P₁ < 0 := deriv_lt_zero_of_convexOn hπ hconv P₁ ⟨hP₁_Ioo.1.le, hP₁_Ioo.2⟩
  have h1P₁_pos : 0 < 1 - P₁ := by linarith [hP₁_Ioo.2, hπ.pStar_le_one]
  have hprod_pos : 0 < (ε₁ - ε₂) * deriv π P₁ * (1 - P₁) :=
    mul_pos (mul_pos_of_neg_of_neg (by linarith) hd_neg) h1P₁_pos
  have hf₂_P₁ : adaptiveVectorField π r ε₂ P₂ < adaptiveVectorField π r ε₂ P₁ := by
    have hdiff : adaptiveVectorField π r ε₂ P₁ - adaptiveVectorField π r ε₁ P₁ =
        (ε₁ - ε₂) * deriv π P₁ * (1 - P₁) := by
      rw [adaptiveVectorField_def, adaptiveVectorField_def]; ring
    linarith
  exact lt_of_strictAntiOn (strictAntiOn_adaptiveVectorField_of_convexOn hπ hconv r hε₂.1)
    ⟨hP₁_Ioo.1.le, hP₁_Ioo.2.le⟩ ⟨hP₂_Ioo.1.le, hP₂_Ioo.2.le⟩ hf₂_P₁

private theorem tendsto_root_of_param_nhds {π : ℝ → ℝ} {pStar r₀ ε₀ P₀ : ℝ}
    (hπ : IsVaccinationProbability π pStar) (hconv : ConvexOn ℝ (Icc 0 1) π)
    (hε₀ : 0 ≤ ε₀) (hP₀_Ioo : P₀ ∈ Ioo 0 pStar) (hf₀ : adaptiveVectorField π r₀ ε₀ P₀ = 0)
    {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ r ε P, dist (r, ε) (r₀, ε₀) < δ → 0 ≤ ε → P ∈ Icc 0 pStar →
      adaptiveVectorField π r ε P = 0 → |P - P₀| < η := by
  set a := max (P₀ - η / 2) (P₀ / 2)
  set b := min (P₀ + η / 2) ((P₀ + pStar) / 2)
  have ha_Icc : a ∈ Icc 0 pStar :=
    ⟨by linarith [hP₀_Ioo.1, le_max_right (P₀ - η / 2) (P₀ / 2)],
     max_le (by linarith [hP₀_Ioo.2]) (by linarith [hP₀_Ioo.1, hP₀_Ioo.2])⟩
  have hb_Icc : b ∈ Icc 0 pStar :=
    ⟨le_min (by linarith [hP₀_Ioo.1]) (by linarith [hP₀_Ioo.1, hπ.pStar_pos]),
     (min_le_right _ _).trans (by linarith [hP₀_Ioo.2])⟩
  have hanti₀ := strictAntiOn_adaptiveVectorField_of_convexOn hπ hconv r₀ hε₀
  have hfa_pos : 0 < (fun p : ℝ × ℝ ↦ adaptiveVectorField π p.1 p.2 a) (r₀, ε₀) := by
    dsimp
    have := hanti₀ ha_Icc ⟨hP₀_Ioo.1.le, hP₀_Ioo.2.le⟩
      (max_lt (by linarith) (by linarith [hP₀_Ioo.1]))
    linarith
  have hfb_neg : (fun p : ℝ × ℝ ↦ adaptiveVectorField π p.1 p.2 b) (r₀, ε₀) < 0 := by
    dsimp
    have := hanti₀ ⟨hP₀_Ioo.1.le, hP₀_Ioo.2.le⟩ hb_Icc
      (lt_min (by linarith) (by linarith [hP₀_Ioo.2]))
    linarith
  have hev := ((continuous_adaptiveVectorField_params π a).continuousAt.eventually
      (Ioi_mem_nhds hfa_pos)).and
    ((continuous_adaptiveVectorField_params π b).continuousAt.eventually
      (Iio_mem_nhds hfb_neg))
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨δ, hδ_pos, fun r ε P hdist hε hP_Icc hfP ↦ ?_⟩
  obtain ⟨hfa, hfb⟩ := hδ hdist
  have hanti := strictAntiOn_adaptiveVectorField_of_convexOn hπ hconv r hε
  have ha_lt : a < P := lt_of_strictAntiOn hanti ha_Icc hP_Icc (by dsimp at hfa; linarith)
  have hb_gt : P < b := lt_of_strictAntiOn hanti hP_Icc hb_Icc (by dsimp at hfb; linarith)
  rw [abs_lt]
  exact ⟨by linarith [le_max_left (P₀ - η / 2) (P₀ / 2)],
    by linarith [min_le_left (P₀ + η / 2) ((P₀ + pStar) / 2)]⟩

/-- Implicit-function-theorem derivative of the convex-case equilibrium with respect to relative
vaccination risk `r`: if `P_r` agrees with `convexEquilibrium` on `(0, 1)` for fixed `ε ∈ [0, 1]`,
then at every `r₀ ∈ (0, 1)` (`P₀ = P_r r₀`),
`P_r'(r₀) = 1 / (π'(P₀)(1 + ε) - ε(1 - P₀)π''(P₀))`. -/
theorem hasDerivAt_convexEquilibrium_r {π : ℝ → ℝ} {pStar ε r₀ : ℝ} {P_r : ℝ → ℝ}
    (hπ : IsVaccinationProbability π pStar) (hconv : ConvexOn ℝ (Icc 0 1) π)
    (hε : ε ∈ Icc 0 1) (hr₀ : r₀ ∈ Ioo 0 1)
    (hP_r : ∀ r (hr : r ∈ Ioo 0 1), P_r r = convexEquilibrium hπ hconv hr hε) :
    HasDerivAt P_r
      (1 / (deriv π (P_r r₀) * (1 + ε) - ε * (1 - P_r r₀) * iteratedDeriv 2 π (P_r r₀))) r₀ := by
  let g : ℝ → ℝ := fun P ↦ π P - ε * deriv π P * (1 - P)
  have hg_eq : g = fun P ↦ adaptiveVectorField π r₀ ε P + r₀ := by
    ext P; rw [adaptiveVectorField_def]; ring
  set P₀ := P_r r₀
  have hP₀_eq : P₀ = convexEquilibrium hπ hconv hr₀ hε := hP_r r₀ hr₀
  have hP₀_Ioo : P₀ ∈ Ioo 0 pStar := hP₀_eq ▸ convexEquilibrium_mem_Ioo_pStar hπ hconv hr₀ hε
  have hf₀ : adaptiveVectorField π r₀ ε P₀ = 0 :=
    hP₀_eq ▸ adaptiveVectorField_convexEquilibrium hπ hconv hr₀ hε
  have hg_deriv : HasDerivAt g
      (deriv π P₀ * (1 + ε) - ε * (1 - P₀) * iteratedDeriv 2 π P₀) P₀ := by
    rw [hg_eq]; exact (hπ.hasDerivAt_adaptiveVectorField r₀ ε P₀).add_const r₀
  have hd_neg : deriv π P₀ * (1 + ε) - ε * (1 - P₀) * iteratedDeriv 2 π P₀ < 0 := by
    rw [← hπ.deriv_adaptiveVectorField r₀ ε P₀]
    exact deriv_adaptiveVectorField_lt_zero_of_convexOn hπ hconv r₀ hε.1 P₀
      ⟨hP₀_Ioo.1.le, hP₀_Ioo.2⟩
  have hinv : ∀ᶠ r in nhds r₀, g (P_r r) = r := by
    filter_upwards [isOpen_Ioo.mem_nhds hr₀] with r hr
    have h0 : adaptiveVectorField π r ε (P_r r) = 0 :=
      hP_r r hr ▸ adaptiveVectorField_convexEquilibrium hπ hconv hr hε
    rw [adaptiveVectorField_def] at h0; dsimp [g]; linarith
  have hcont : ContinuousAt P_r r₀ := by
    rw [Metric.continuousAt_iff]; intro η hη
    obtain ⟨δ₀, hδ₀, hroot⟩ := tendsto_root_of_param_nhds hπ hconv hε.1 hP₀_Ioo hf₀ hη
    obtain ⟨δ₁, hδ₁, hIoo⟩ := Metric.eventually_nhds_iff.mp (isOpen_Ioo.mem_nhds hr₀)
    refine ⟨min δ₀ δ₁, lt_min hδ₀ hδ₁, fun r hr_d ↦ ?_⟩
    have hr := hIoo (hr_d.trans_le (min_le_right _ _))
    have hPr_Ioo := hP_r r hr ▸ convexEquilibrium_mem_Ioo_pStar hπ hconv hr hε
    rw [Real.dist_eq]
    exact hroot r ε (P_r r) (by simpa [Prod.dist_eq] using hr_d.trans_le (min_le_left _ _))
      hε.1 ⟨hPr_Ioo.1.le, hPr_Ioo.2.le⟩
      (hP_r r hr ▸ adaptiveVectorField_convexEquilibrium hπ hconv hr hε)
  simpa only [one_div] using hg_deriv.of_local_left_inverse hcont hd_neg.ne hinv

/-- Implicit-function-theorem derivative of the convex-case equilibrium with respect to deviating
share `ε`: if `P_ε` agrees with `convexEquilibrium` on `[0, 1]` for fixed `r ∈ (0, 1)`, then at
every `ε₀ ∈ (0, 1)` (`P₀ = P_ε ε₀`),
`P_ε'(ε₀) = π'(P₀)(1 - P₀) / (π'(P₀)(1 + ε₀) - ε₀(1 - P₀)π''(P₀))`. -/
theorem hasDerivAt_convexEquilibrium_eps {π : ℝ → ℝ} {pStar r ε₀ : ℝ} {P_ε : ℝ → ℝ}
    (hπ : IsVaccinationProbability π pStar) (hconv : ConvexOn ℝ (Icc 0 1) π)
    (hr : r ∈ Ioo 0 1) (hε₀ : ε₀ ∈ Ioo 0 1)
    (hP_ε : ∀ ε (hε : ε ∈ Icc 0 1), P_ε ε = convexEquilibrium hπ hconv hr hε) :
    HasDerivAt P_ε
      (deriv π (P_ε ε₀) * (1 - P_ε ε₀) /
        (deriv π (P_ε ε₀) * (1 + ε₀) - ε₀ * (1 - P_ε ε₀) * iteratedDeriv 2 π (P_ε ε₀))) ε₀ := by
  have hε₀_Icc : ε₀ ∈ Icc 0 1 := ⟨hε₀.1.le, hε₀.2.le⟩
  set P₀ := P_ε ε₀
  have hP₀_eq : P₀ = convexEquilibrium hπ hconv hr hε₀_Icc := hP_ε ε₀ hε₀_Icc
  have hP₀_Ioo : P₀ ∈ Ioo 0 pStar :=
    hP₀_eq ▸ convexEquilibrium_mem_Ioo_pStar hπ hconv hr hε₀_Icc
  have hP₀_mem : P₀ ∈ equilibria π r ε₀ :=
    hP₀_eq ▸ convexEquilibrium_mem_equilibria hπ hconv hr hε₀_Icc
  let u : ℝ → ℝ := fun P ↦ π P - r
  let v : ℝ → ℝ := fun P ↦ deriv π P * (1 - P)
  let k : ℝ → ℝ := fun P ↦ u P / v P
  have hv_neg : v P₀ < 0 := mul_neg_of_neg_of_pos
    (deriv_lt_zero_of_convexOn hπ hconv P₀ ⟨hP₀_Ioo.1.le, hP₀_Ioo.2⟩)
    (by linarith [hP₀_Ioo.2, hπ.pStar_le_one])
  have hu_eq : u P₀ = ε₀ * v P₀ := by
    have := pi_sub_r_eq_of_mem_equilibria hP₀_mem; dsimp [u, v]; linarith
  have hu_deriv : HasDerivAt u (deriv π P₀) P₀ := (hπ.differentiable P₀).hasDerivAt.sub_const r
  have hv_deriv : HasDerivAt v (iteratedDeriv 2 π P₀ * (1 - P₀) - deriv π P₀) P₀ := by
    have hd2 : HasDerivAt (deriv π) (iteratedDeriv 2 π P₀) P₀ := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      exact (hπ.contDiff_deriv.differentiable (by simp) P₀).hasDerivAt
    have hd_sub : HasDerivAt (fun P ↦ 1 - P) (-1) P₀ := by
      simpa using (hasDerivAt_const P₀ (1 : ℝ)).fun_sub (hasDerivAt_id P₀)
    convert hd2.fun_mul hd_sub using 1; ring
  set J := deriv π P₀ * (1 + ε₀) - ε₀ * (1 - P₀) * iteratedDeriv 2 π P₀
  have hJ_neg : J < 0 := by
    have : J = deriv (adaptiveVectorField π r ε₀) P₀ :=
      (hπ.deriv_adaptiveVectorField r ε₀ P₀).symm
    rw [this]
    exact deriv_adaptiveVectorField_lt_zero_of_convexOn hπ hconv r hε₀.1.le P₀
      ⟨hP₀_Ioo.1.le, hP₀_Ioo.2⟩
  have hk_deriv : HasDerivAt k (J / v P₀) P₀ := by
    convert hu_deriv.fun_div hv_deriv hv_neg.ne using 1
    rw [hu_eq]
    have hv_ne : v P₀ ≠ 0 := hv_neg.ne
    field_simp [hv_ne]; dsimp [J, v]; ring
  have hk_ne : J / v P₀ ≠ 0 := div_ne_zero hJ_neg.ne hv_neg.ne
  have hinv : ∀ᶠ ε in nhds ε₀, k (P_ε ε) = ε := by
    filter_upwards [isOpen_Ioo.mem_nhds hε₀] with ε hε
    have hε_Icc : ε ∈ Icc 0 1 := ⟨hε.1.le, hε.2.le⟩
    have hPε_eq := hP_ε ε hε_Icc
    have hPε_Ioo : P_ε ε ∈ Ioo 0 pStar :=
      hPε_eq ▸ convexEquilibrium_mem_Ioo_pStar hπ hconv hr hε_Icc
    have hPε_mem : P_ε ε ∈ equilibria π r ε :=
      hPε_eq ▸ convexEquilibrium_mem_equilibria hπ hconv hr hε_Icc
    have hvε_neg : v (P_ε ε) < 0 := mul_neg_of_neg_of_pos
      (deriv_lt_zero_of_convexOn hπ hconv (P_ε ε) ⟨hPε_Ioo.1.le, hPε_Ioo.2⟩)
      (by linarith [hPε_Ioo.2, hπ.pStar_le_one])
    have huε : u (P_ε ε) = ε * v (P_ε ε) := by
      have := pi_sub_r_eq_of_mem_equilibria hPε_mem; dsimp [u, v]; linarith
    dsimp [k]; rw [huε, mul_div_cancel_right₀ _ hvε_neg.ne]
  have hcont : ContinuousAt P_ε ε₀ := by
    rw [Metric.continuousAt_iff]; intro η hη
    obtain ⟨δ₀, hδ₀, hroot⟩ := tendsto_root_of_param_nhds hπ hconv hε₀.1.le hP₀_Ioo
      (hP₀_eq ▸ adaptiveVectorField_convexEquilibrium hπ hconv hr hε₀_Icc) hη
    obtain ⟨δ₁, hδ₁, hIoo⟩ := Metric.eventually_nhds_iff.mp (isOpen_Ioo.mem_nhds hε₀)
    refine ⟨min δ₀ δ₁, lt_min hδ₀ hδ₁, fun ε hε_d ↦ ?_⟩
    have hε_in := hIoo (hε_d.trans_le (min_le_right _ _))
    have hε_c : ε ∈ Icc 0 1 := ⟨hε_in.1.le, hε_in.2.le⟩
    have hPε_Ioo := hP_ε ε hε_c ▸ convexEquilibrium_mem_Ioo_pStar hπ hconv hr hε_c
    rw [Real.dist_eq]
    exact hroot r ε (P_ε ε) (by simpa [Prod.dist_eq] using hε_d.trans_le (min_le_left _ _))
      hε_c.1 ⟨hPε_Ioo.1.le, hPε_Ioo.2.le⟩
      (hP_ε ε hε_c ▸ adaptiveVectorField_convexEquilibrium hπ hconv hr hε_c)
  convert hk_deriv.of_local_left_inverse hcont hk_ne hinv using 1
  rw [inv_div]

/-! ### Interval Bounds (`π⁻¹(r)` and Chord Root `P̄`) and Endpoint Limits -/

/-- Under convexity of `π` on `[0, 1]`, every `r ∈ (0, 1)` has a unique preimage in `[0, 1]` under
`π`. -/
theorem existsUnique_preimage_of_convexOn {π : ℝ → ℝ} {pStar r : ℝ}
    (hπ : IsVaccinationProbability π pStar) (hconv : ConvexOn ℝ (Icc 0 1) π)
    (hr : r ∈ Ioo 0 1) :
    ∃! P, P ∈ Icc 0 1 ∧ π P = r := by
  have h0 : π 0 = 1 := hπ.apply_zero
  have hp : π pStar = 0 := hπ.apply_pStar
  obtain ⟨P, hP_Icc, hP_eq⟩ := intermediate_value_Icc' hπ.pStar_pos.le
    hπ.continuous.continuousOn (by rw [hp, h0]; exact ⟨hr.1.le, hr.2.le⟩)
  refine ⟨P, ⟨⟨hP_Icc.1, hP_Icc.2.trans hπ.pStar_le_one⟩, hP_eq⟩, fun Q ⟨hQ_Icc, hQ_eq⟩ ↦ ?_⟩
  have hQ_lt : Q < pStar := by
    by_contra hge; push Not at hge
    rw [hπ.eq_zero_of_ge hge] at hQ_eq; linarith [hr.1]
  exact (strictAntiOn_of_convexOn hπ hconv).injOn ⟨hQ_Icc.1, hQ_lt.le⟩ hP_Icc
    (hQ_eq.trans hP_eq.symm)

/-- Unique preimage `π⁻¹(r) ∈ (0, pStar)` for `r ∈ (0, 1)` when `π` is convex on `[0, 1]`. -/
noncomputable def convexPreimageR {π : ℝ → ℝ} {pStar : ℝ}
    (hπ : IsVaccinationProbability π pStar) (hconv : ConvexOn ℝ (Icc 0 1) π)
    {r : ℝ} (hr : r ∈ Ioo 0 1) : ℝ :=
  (existsUnique_preimage_of_convexOn hπ hconv hr).choose

/-- At `convexPreimageR hπ hconv hr`, `π` evaluates to `r`. -/
theorem apply_convexPreimageR {π : ℝ → ℝ} {pStar : ℝ}
    (hπ : IsVaccinationProbability π pStar) (hconv : ConvexOn ℝ (Icc 0 1) π)
    {r : ℝ} (hr : r ∈ Ioo 0 1) :
    π (convexPreimageR hπ hconv hr) = r :=
  (existsUnique_preimage_of_convexOn hπ hconv hr).choose_spec.1.2

/-- Uniqueness characterization of `convexPreimageR`: any `P ∈ [0, 1]` with `π P = r` equals
`convexPreimageR hπ hconv hr`. -/
theorem eq_convexPreimageR_of_apply_eq {π : ℝ → ℝ} {pStar r P : ℝ}
    (hπ : IsVaccinationProbability π pStar) (hconv : ConvexOn ℝ (Icc 0 1) π)
    (hr : r ∈ Ioo 0 1) (hP : P ∈ Icc 0 1) (h_eq : π P = r) :
    P = convexPreimageR hπ hconv hr :=
  (existsUnique_preimage_of_convexOn hπ hconv hr).choose_spec.2 P ⟨hP, h_eq⟩

/-- The preimage `convexPreimageR hπ hconv hr` lies strictly in `(0, pStar)`. -/
theorem convexPreimageR_mem_Ioo_pStar {π : ℝ → ℝ} {pStar : ℝ}
    (hπ : IsVaccinationProbability π pStar) (hconv : ConvexOn ℝ (Icc 0 1) π)
    {r : ℝ} (hr : r ∈ Ioo 0 1) :
    convexPreimageR hπ hconv hr ∈ Ioo 0 pStar := by
  have hIcc : convexPreimageR hπ hconv hr ∈ Icc 0 1 :=
    (existsUnique_preimage_of_convexOn hπ hconv hr).choose_spec.1.1
  have happly : π (convexPreimageR hπ hconv hr) = r := apply_convexPreimageR hπ hconv hr
  refine ⟨?_, ?_⟩
  · rcases hIcc.1.eq_or_lt with h0 | hpos
    · rw [← h0, hπ.apply_zero] at happly; linarith [hr.2]
    · exact hpos
  · by_contra hge; push Not at hge
    rw [hπ.eq_zero_of_ge hge] at happly; linarith [hr.1]

/-- Convexity chord inequality on `[0, pStar]`: if `π` is convex on `[0, 1]`, then
`π P ≤ 1 - P / pStar` for every `P ∈ [0, pStar]`. -/
theorem apply_le_one_sub_div_pStar_of_convexOn {π : ℝ → ℝ} {pStar : ℝ}
    (hπ : IsVaccinationProbability π pStar) (hconv : ConvexOn ℝ (Icc 0 1) π) :
    ∀ P ∈ Icc 0 pStar, π P ≤ 1 - P / pStar := by
  intro P hP
  set t : ℝ := P / pStar
  have ht0 : 0 ≤ t := div_nonneg hP.1 hπ.pStar_pos.le
  have ht1 : t ≤ 1 := (div_le_one hπ.pStar_pos).mpr hP.2
  have hcomb : (1 - t) • (0 : ℝ) + t • pStar = P := by
    simp only [smul_eq_mul, mul_zero, zero_add]
    exact div_mul_cancel₀ P hπ.pStar_pos.ne'
  have hle := hconv.2 (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Icc 0 1)
    ⟨hπ.pStar_pos.le, hπ.pStar_le_one⟩ (sub_nonneg.mpr ht1) ht0 (by ring)
  rw [hcomb, hπ.apply_zero, hπ.apply_pStar] at hle
  simpa [smul_eq_mul, t] using hle

private theorem strictAntiOn_chordAux {π : ℝ → ℝ} {pStar r ε : ℝ}
    (hπ : IsVaccinationProbability π pStar) (hconv : ConvexOn ℝ (Icc 0 1) π) (hε : 0 ≤ ε) :
    StrictAntiOn (fun P ↦ 1 - P / pStar - r - ε * deriv π P * (1 - P)) (Icc 0 1) := by
  let h : ℝ → ℝ := fun P ↦ 1 - P / pStar - r - ε * deriv π P * (1 - P)
  have hh_cont : Continuous h := by
    dsimp [h]
    exact (((continuous_const.sub (continuous_id.div_const pStar)).sub continuous_const).sub
      ((continuous_const.mul hπ.contDiff_deriv.continuous).mul
        (continuous_const.sub continuous_id)))
  refine strictAntiOn_of_deriv_neg (convex_Icc 0 1) hh_cont.continuousOn ?_
  intro P hP
  rw [interior_Icc] at hP
  have hP_Icc : P ∈ Icc 0 1 := ⟨hP.1.le, hP.2.le⟩
  have hd_lin : HasDerivAt (fun x ↦ 1 - x / pStar - r) (-1 / pStar) P := by
    have hd1 : HasDerivAt (fun x ↦ x / pStar) (1 / pStar) P := by
      simpa [div_eq_mul_inv] using (hasDerivAt_id P).mul_const pStar⁻¹
    convert ((hasDerivAt_const P (1 : ℝ)).fun_sub hd1).sub_const r using 1; ring
  have hd_π' : HasDerivAt (fun x ↦ ε * deriv π x) (ε * iteratedDeriv 2 π P) P := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact (hπ.contDiff_deriv.differentiable (by simp) P).hasDerivAt.const_mul ε
  have hd_1P : HasDerivAt (fun x ↦ 1 - x) (-1) P := by
    simpa using (hasDerivAt_const P (1 : ℝ)).fun_sub (hasDerivAt_id P)
  have hd_h : HasDerivAt h (-1 / pStar + ε * deriv π P - ε * (1 - P) * iteratedDeriv 2 π P) P := by
    convert hd_lin.fun_sub (hd_π'.fun_mul hd_1P) using 1; ring
  rw [hd_h.deriv]
  have h1 : -1 / pStar < 0 := div_neg_of_neg_of_pos (by norm_num) hπ.pStar_pos
  have h2 : ε * deriv π P ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hε (hπ.deriv_nonpos_of_mem_Icc hP_Icc)
  have h3 : 0 ≤ ε * (1 - P) * iteratedDeriv 2 π P :=
    mul_nonneg (mul_nonneg hε (sub_nonneg.mpr hP_Icc.2))
      (iteratedDeriv_two_nonneg_of_convexOn hπ hconv P hP_Icc)
  linarith

/-- Under convexity of `π` on `[0, 1]`, `r ∈ (0, 1)`, and `ε ∈ [0, 1]`, the chord upper-bound
equation `1 - P / pStar - r - ε π'(P)(1 - P) = 0` has a unique solution in `[0, 1]`. -/
theorem existsUnique_chordUpperBound {π : ℝ → ℝ} {pStar r ε : ℝ}
    (hπ : IsVaccinationProbability π pStar) (hconv : ConvexOn ℝ (Icc 0 1) π)
    (hr : r ∈ Ioo 0 1) (hε : ε ∈ Icc 0 1) :
    ∃! P, P ∈ Icc 0 1 ∧ 1 - P / pStar - r - ε * deriv π P * (1 - P) = 0 := by
  let h : ℝ → ℝ := fun P ↦ 1 - P / pStar - r - ε * deriv π P * (1 - P)
  have hh_cont : Continuous h := by
    dsimp [h]
    exact (((continuous_const.sub (continuous_id.div_const pStar)).sub continuous_const).sub
      ((continuous_const.mul hπ.contDiff_deriv.continuous).mul
        (continuous_const.sub continuous_id)))
  have hh0 : 0 < h 0 := by
    dsimp [h]; simp only [zero_div, sub_zero, mul_one]
    nlinarith [hr.2, hε.1, hπ.deriv_nonpos_of_mem_Icc (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Icc 0 1)]
  have hhp : h pStar < 0 := by
    dsimp [h]; rw [div_self hπ.pStar_pos.ne', hπ.deriv_eq_zero_of_ge le_rfl]; linarith [hr.1]
  obtain ⟨P, hP_pStar, hP_eq⟩ := intermediate_value_Icc' hπ.pStar_pos.le
    hh_cont.continuousOn ⟨hhp.le, hh0.le⟩
  have hP_Icc : P ∈ Icc 0 1 := ⟨hP_pStar.1, hP_pStar.2.trans hπ.pStar_le_one⟩
  exact ⟨P, ⟨hP_Icc, hP_eq⟩, fun Q ⟨hQ_Icc, hQ_eq⟩ ↦
    (strictAntiOn_chordAux hπ hconv hε.1).injOn hQ_Icc hP_Icc (hQ_eq.trans hP_eq.symm)⟩

/-- Unique root `P̄ ∈ (0, pStar)` of `1 - P / pStar - r - ε π'(P)(1 - P) = 0` providing the
convexity chord upper bound on `convexEquilibrium`. -/
noncomputable def chordUpperBound {π : ℝ → ℝ} {pStar : ℝ}
    (hπ : IsVaccinationProbability π pStar) (hconv : ConvexOn ℝ (Icc 0 1) π)
    {r ε : ℝ} (hr : r ∈ Ioo 0 1) (hε : ε ∈ Icc 0 1) : ℝ :=
  (existsUnique_chordUpperBound hπ hconv hr hε).choose

/-- Defining equation `1 - P̄ / pStar - r - ε π'(P̄)(1 - P̄) = 0` satisfied by `chordUpperBound`. -/
theorem chordUpperBound_spec {π : ℝ → ℝ} {pStar : ℝ}
    (hπ : IsVaccinationProbability π pStar) (hconv : ConvexOn ℝ (Icc 0 1) π)
    {r ε : ℝ} (hr : r ∈ Ioo 0 1) (hε : ε ∈ Icc 0 1) :
    1 - chordUpperBound hπ hconv hr hε / pStar - r -
      ε * deriv π (chordUpperBound hπ hconv hr hε) *
        (1 - chordUpperBound hπ hconv hr hε) = 0 :=
  (existsUnique_chordUpperBound hπ hconv hr hε).choose_spec.1.2

/-- Uniqueness characterization of `chordUpperBound` in `[0, 1]`. -/
theorem chordUpperBound_unique {π : ℝ → ℝ} {pStar r ε P : ℝ}
    (hπ : IsVaccinationProbability π pStar) (hconv : ConvexOn ℝ (Icc 0 1) π)
    (hr : r ∈ Ioo 0 1) (hε : ε ∈ Icc 0 1) (hP : P ∈ Icc 0 1)
    (h_eq : 1 - P / pStar - r - ε * deriv π P * (1 - P) = 0) :
    P = chordUpperBound hπ hconv hr hε :=
  (existsUnique_chordUpperBound hπ hconv hr hε).choose_spec.2 P ⟨hP, h_eq⟩

/-- The chord upper-bound root `chordUpperBound hπ hconv hr hε` lies strictly in `(0, pStar)`. -/
theorem chordUpperBound_mem_Ioo_pStar {π : ℝ → ℝ} {pStar : ℝ}
    (hπ : IsVaccinationProbability π pStar) (hconv : ConvexOn ℝ (Icc 0 1) π)
    {r ε : ℝ} (hr : r ∈ Ioo 0 1) (hε : ε ∈ Icc 0 1) :
    chordUpperBound hπ hconv hr hε ∈ Ioo 0 pStar := by
  set P := chordUpperBound hπ hconv hr hε
  have hP_Icc : P ∈ Icc 0 1 := (existsUnique_chordUpperBound hπ hconv hr hε).choose_spec.1.1
  have hspec : 1 - P / pStar - r - ε * deriv π P * (1 - P) = 0 :=
    chordUpperBound_spec hπ hconv hr hε
  refine ⟨?_, ?_⟩
  · rcases hP_Icc.1.eq_or_lt with h0 | hpos
    · rw [← h0, zero_div, sub_zero, mul_one] at hspec
      nlinarith [hr.2, hε.1,
        hπ.deriv_nonpos_of_mem_Icc (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Icc 0 1), hspec]
    · exact hpos
  · by_contra hge; push Not at hge
    have hdiv : 1 ≤ P / pStar := (one_le_div hπ.pStar_pos).mpr hge
    rw [hπ.deriv_eq_zero_of_ge hge] at hspec
    linarith [hr.1, hdiv, hspec]

/-- Sharp two-sided enclosure for the unique convex-case equilibrium:
`convexEquilibrium` lies in `[convexPreimageR hπ hconv hr, chordUpperBound hπ hconv hr hε]`. -/
theorem convexEquilibrium_mem_Icc_chordUpperBound {π : ℝ → ℝ} {pStar : ℝ}
    (hπ : IsVaccinationProbability π pStar) (hconv : ConvexOn ℝ (Icc 0 1) π)
    {r ε : ℝ} (hr : r ∈ Ioo 0 1) (hε : ε ∈ Icc 0 1) :
    convexEquilibrium hπ hconv hr hε ∈
      Icc (convexPreimageR hπ hconv hr) (chordUpperBound hπ hconv hr hε) := by
  set P₀ := convexEquilibrium hπ hconv hr hε
  set Q := convexPreimageR hπ hconv hr
  set Pbar := chordUpperBound hπ hconv hr hε
  have hP₀_Ioo := convexEquilibrium_mem_Ioo_pStar hπ hconv hr hε
  have hQ_Ioo := convexPreimageR_mem_Ioo_pStar hπ hconv hr
  have hPbar_Ioo := chordUpperBound_mem_Ioo_pStar hπ hconv hr hε
  have hf₀ : adaptiveVectorField π r ε P₀ = 0 :=
    adaptiveVectorField_convexEquilibrium hπ hconv hr hε
  have hanti := strictAntiOn_adaptiveVectorField_of_convexOn hπ hconv r hε.1
  refine ⟨le_of_strictAntiOn hanti ⟨hQ_Ioo.1.le, hQ_Ioo.2.le⟩ ⟨hP₀_Ioo.1.le, hP₀_Ioo.2.le⟩ ?_,
    le_of_strictAntiOn hanti ⟨hP₀_Ioo.1.le, hP₀_Ioo.2.le⟩ ⟨hPbar_Ioo.1.le, hPbar_Ioo.2.le⟩ ?_⟩
  · rw [hf₀, adaptiveVectorField_def, apply_convexPreimageR hπ hconv hr]
    have hdQ : deriv π Q < 0 := deriv_lt_zero_of_convexOn hπ hconv Q ⟨hQ_Ioo.1.le, hQ_Ioo.2⟩
    have hmul : ε * deriv π Q * (1 - Q) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos hε.1 hdQ.le) (by linarith [hQ_Ioo.2, hπ.pStar_le_one])
    linarith
  · have hchord := apply_le_one_sub_div_pStar_of_convexOn hπ hconv Pbar
      ⟨hPbar_Ioo.1.le, hPbar_Ioo.2.le⟩
    have hspec := chordUpperBound_spec hπ hconv hr hε
    rw [hf₀, adaptiveVectorField_def]; linarith

/-- Half-open enclosure
`convexEquilibrium hπ hconv hr hε ∈ [convexPreimageR hπ hconv hr, pStar)`. -/
theorem convexEquilibrium_mem_Ico_pStar {π : ℝ → ℝ} {pStar : ℝ}
    (hπ : IsVaccinationProbability π pStar) (hconv : ConvexOn ℝ (Icc 0 1) π)
    {r ε : ℝ} (hr : r ∈ Ioo 0 1) (hε : ε ∈ Icc 0 1) :
    convexEquilibrium hπ hconv hr hε ∈ Ico (convexPreimageR hπ hconv hr) pStar :=
  ⟨(convexEquilibrium_mem_Icc_chordUpperBound hπ hconv hr hε).1,
   (convexEquilibrium_mem_Ioo_pStar hπ hconv hr hε).2⟩

/-- Whenever `ε ∈ (0, 1]`, the unique convex-case equilibrium is strictly larger than `π⁻¹(r)`. -/
theorem convexPreimageR_lt_convexEquilibrium {π : ℝ → ℝ} {pStar : ℝ}
    (hπ : IsVaccinationProbability π pStar) (hconv : ConvexOn ℝ (Icc 0 1) π)
    {r ε : ℝ} (hr : r ∈ Ioo 0 1) (hε : ε ∈ Ioc 0 1) :
    convexPreimageR hπ hconv hr < convexEquilibrium hπ hconv hr ⟨hε.1.le, hε.2⟩ := by
  have hε_Icc : ε ∈ Icc 0 1 := ⟨hε.1.le, hε.2⟩
  have hle := (convexEquilibrium_mem_Icc_chordUpperBound hπ hconv hr hε_Icc).1
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  set Q := convexPreimageR hπ hconv hr
  have hQ_Ioo := convexPreimageR_mem_Ioo_pStar hπ hconv hr
  have hf₀ : adaptiveVectorField π r ε Q = 0 :=
    heq ▸ adaptiveVectorField_convexEquilibrium hπ hconv hr hε_Icc
  rw [adaptiveVectorField_def, apply_convexPreimageR hπ hconv hr] at hf₀
  have hdQ : deriv π Q < 0 := deriv_lt_zero_of_convexOn hπ hconv Q ⟨hQ_Ioo.1.le, hQ_Ioo.2⟩
  have : 0 < -ε * deriv π Q * (1 - Q) := mul_pos
    (mul_pos_of_neg_of_neg (neg_lt_zero.mpr hε.1) hdQ) (by linarith [hQ_Ioo.2, hπ.pStar_le_one])
  linarith

/-- Endpoint limit as `r → 0⁺`: for every `ε ∈ [0, 1]`, `convexEquilibrium hπ hconv hr hε`
converges to the herd-immunity threshold `pStar` as `r → 0⁺`. -/
theorem tendsto_convexEquilibrium_r_zero {π : ℝ → ℝ} {pStar ε : ℝ}
    (hπ : IsVaccinationProbability π pStar) (hconv : ConvexOn ℝ (Icc 0 1) π)
    (hε : ε ∈ Icc 0 1) :
    Tendsto (fun r ↦ if hr : r ∈ Ioo 0 1 then convexEquilibrium hπ hconv hr hε else 0)
      (nhdsWithin 0 (Ioi 0)) (nhds pStar) := by
  rw [Metric.tendsto_nhdsWithin_nhds]; intro η hη
  set a := max (pStar - η / 2) (pStar / 2)
  have ha_Ioo : a ∈ Ioo 0 pStar :=
    ⟨lt_of_lt_of_le (half_pos hπ.pStar_pos) (le_max_right _ _),
     max_lt (by linarith) (half_lt_self hπ.pStar_pos)⟩
  have hπa : π a ∈ Ioo 0 1 := hπ.pos_lt_one_on_Ioo a ha_Ioo
  refine ⟨π a, hπa.1, fun r hr_pos hr_dist ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos (mem_Ioi.mp hr_pos)] at hr_dist
  have hr_Ioo : r ∈ Ioo 0 1 := ⟨hr_pos, hr_dist.trans hπa.2⟩
  simp only [hr_Ioo, ↓reduceDIte, Real.dist_eq]
  have hP_Ico := convexEquilibrium_mem_Ico_pStar hπ hconv hr_Ioo hε
  have hQ_Ioo := convexPreimageR_mem_Ioo_pStar hπ hconv hr_Ioo
  have ha_lt_Q : a < convexPreimageR hπ hconv hr_Ioo :=
    lt_of_strictAntiOn (strictAntiOn_of_convexOn hπ hconv)
      ⟨ha_Ioo.1.le, ha_Ioo.2.le⟩ ⟨hQ_Ioo.1.le, hQ_Ioo.2.le⟩
      (by rw [apply_convexPreimageR hπ hconv hr_Ioo]; exact hr_dist)
  rw [abs_lt]
  exact ⟨by linarith [le_max_left (pStar - η / 2) (pStar / 2), hP_Ico.1], by linarith [hP_Ico.2]⟩

/-- Endpoint limit at `ε = 0` as `r → 1⁻`: when `ε = 0`, `convexEquilibrium` converges to `0`
as `r → 1⁻`. -/
theorem tendsto_convexEquilibrium_r_one_zero_eps {π : ℝ → ℝ} {pStar : ℝ}
    (hπ : IsVaccinationProbability π pStar) (hconv : ConvexOn ℝ (Icc 0 1) π) :
    Tendsto (fun r ↦ if hr : r ∈ Ioo 0 1 then
        convexEquilibrium hπ hconv hr ⟨le_rfl, zero_le_one⟩ else 0)
      (nhdsWithin 1 (Iio 1)) (nhds 0) := by
  rw [Metric.tendsto_nhdsWithin_nhds]; intro η hη
  set b := min (η / 2) (pStar / 2)
  have hb_Ioo : b ∈ Ioo 0 pStar :=
    ⟨lt_min (half_pos hη) (half_pos hπ.pStar_pos),
     (min_le_right _ _).trans_lt (half_lt_self hπ.pStar_pos)⟩
  have hπb : π b ∈ Ioo 0 1 := hπ.pos_lt_one_on_Ioo b hb_Ioo
  refine ⟨1 - π b, sub_pos.mpr hπb.2, fun r hr_lt1 hr_dist ↦ ?_⟩
  have hr_lt : r < 1 := hr_lt1
  rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hr_lt)] at hr_dist
  have hr_gt_πb : π b < r := by linarith
  have hr_Ioo : r ∈ Ioo 0 1 := ⟨hπb.1.trans hr_gt_πb, hr_lt⟩
  simp only [hr_Ioo, ↓reduceDIte, Real.dist_eq, sub_zero]
  set P₀ := convexEquilibrium hπ hconv hr_Ioo ⟨le_rfl, zero_le_one⟩
  have hP₀_Ioo := convexEquilibrium_mem_Ioo_pStar hπ hconv hr_Ioo ⟨le_rfl, zero_le_one⟩
  have hf₀ : adaptiveVectorField π r 0 P₀ = 0 :=
    adaptiveVectorField_convexEquilibrium hπ hconv hr_Ioo ⟨le_rfl, zero_le_one⟩
  rw [adaptiveVectorField_zero_eps] at hf₀
  have hP₀_lt_b : P₀ < b := lt_of_strictAntiOn (strictAntiOn_of_convexOn hπ hconv)
    ⟨hP₀_Ioo.1.le, hP₀_Ioo.2.le⟩ ⟨hb_Ioo.1.le, hb_Ioo.2.le⟩ (by linarith)
  rw [abs_of_pos hP₀_Ioo.1]
  linarith [min_le_left (η / 2) (pStar / 2)]

/-- Joint endpoint limit as `(r, ε) → (1, 0)`: `convexEquilibrium` converges to `0` along
`Ioo 0 1 ×ˢ Icc 0 1`, showing that no positive lower bound independent of `(r, ε)` exists. -/
theorem tendsto_convexEquilibrium_r_one_eps_zero {π : ℝ → ℝ} {pStar : ℝ}
    (hπ : IsVaccinationProbability π pStar) (hconv : ConvexOn ℝ (Icc 0 1) π) :
    Tendsto (fun p : ℝ × ℝ ↦
        if hp : p.1 ∈ Ioo 0 1 ∧ p.2 ∈ Icc 0 1 then
          convexEquilibrium hπ hconv hp.1 hp.2 else 0)
      (nhdsWithin (1, 0) (Ioo 0 1 ×ˢ Icc 0 1)) (nhds 0) := by
  rw [Metric.tendsto_nhdsWithin_nhds]; intro η hη
  set b := min (η / 2) (pStar / 2)
  have hb_Ioo : b ∈ Ioo 0 pStar :=
    ⟨lt_min (half_pos hη) (half_pos hπ.pStar_pos),
     (min_le_right _ _).trans_lt (half_lt_self hπ.pStar_pos)⟩
  have hval : (fun p : ℝ × ℝ ↦ adaptiveVectorField π p.1 p.2 b) (1, 0) < 0 := by
    dsimp; rw [adaptiveVectorField_zero_eps]; linarith [(hπ.pos_lt_one_on_Ioo b hb_Ioo).2]
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp
    ((continuous_adaptiveVectorField_params π b).continuousAt.eventually (Iio_mem_nhds hval))
  refine ⟨δ, hδ_pos, fun p hp_mem hp_dist ↦ ?_⟩
  have hp' : p.1 ∈ Ioo 0 1 ∧ p.2 ∈ Icc 0 1 := hp_mem
  simp only [hp'.1, hp'.2, and_self, ↓reduceDIte, Real.dist_eq, sub_zero]
  set P₀ := convexEquilibrium hπ hconv hp'.1 hp'.2
  have hP₀_Ioo := convexEquilibrium_mem_Ioo_pStar hπ hconv hp'.1 hp'.2
  have hf₀ := adaptiveVectorField_convexEquilibrium hπ hconv hp'.1 hp'.2
  have hP₀_lt_b : P₀ < b := lt_of_strictAntiOn
    (strictAntiOn_adaptiveVectorField_of_convexOn hπ hconv p.1 hp'.2.1)
    ⟨hP₀_Ioo.1.le, hP₀_Ioo.2.le⟩ ⟨hb_Ioo.1.le, hb_Ioo.2.le⟩ (by linarith [hδ hp_dist])
  rw [abs_of_pos hP₀_Ioo.1]
  linarith [min_le_left (η / 2) (pStar / 2)]

/-- At the boundary risk `r = 1`, for any strictly positive deviating share `ε ∈ (0, 1]` under
convexity of `π`, there exists a unique equilibrium `P₁ ∈ equilibria π 1 ε`, and it lies strictly
in `(0, pStar)` (so `0 < P₁`). -/
theorem existsUnique_equilibrium_r_one_of_convexOn {π : ℝ → ℝ} {pStar ε : ℝ}
    (hπ : IsVaccinationProbability π pStar) (hconv : ConvexOn ℝ (Icc 0 1) π)
    (hε : ε ∈ Ioc 0 1) :
    ∃! P₁, P₁ ∈ equilibria π 1 ε := by
  have hd0 : deriv π 0 < 0 := deriv_lt_zero_of_convexOn hπ hconv 0 ⟨le_rfl, hπ.pStar_pos⟩
  have hf0 : 0 < adaptiveVectorField π 1 ε 0 := by
    rw [hπ.adaptiveVectorField_zero]; nlinarith [hε.1, hd0]
  have hfp : adaptiveVectorField π 1 ε pStar < 0 := by
    rw [hπ.adaptiveVectorField_eq_neg_r_of_ge le_rfl]; norm_num
  obtain ⟨P₁, hP₁_pStar, hfP₁⟩ := intermediate_value_Icc' hπ.pStar_pos.le
    (hπ.continuous_adaptiveVectorField 1 ε).continuousOn ⟨hfp.le, hf0.le⟩
  have hP₁_eq : P₁ ∈ equilibria π 1 ε :=
    (mem_equilibria_iff π 1 ε P₁).mpr ⟨⟨hP₁_pStar.1, hP₁_pStar.2.trans hπ.pStar_le_one⟩, hfP₁⟩
  refine ⟨P₁, hP₁_eq, fun Q hQ ↦ ?_⟩
  obtain ⟨hQ_Icc, hfQ⟩ := (mem_equilibria_iff π 1 ε Q).mp hQ
  have hQ_lt : Q < pStar := by
    by_contra hge; push Not at hge
    rw [hπ.adaptiveVectorField_eq_neg_r_of_ge hge] at hfQ; norm_num at hfQ
  exact (strictAntiOn_adaptiveVectorField_of_convexOn hπ hconv 1 hε.1.le).injOn
    ⟨hQ_Icc.1, hQ_lt.le⟩ hP₁_pStar (hfQ.trans hfP₁.symm)

/-- For any fixed `ε ∈ (0, 1]`, as `r → 1⁻` the convex-case equilibrium `convexEquilibrium`
converges to the unique boundary equilibrium `P₁ ∈ (0, pStar)` of `equilibria π 1 ε` (which is
strictly positive rather than `0`). -/
theorem tendsto_convexEquilibrium_r_one_of_eps_pos {π : ℝ → ℝ} {pStar ε : ℝ}
    (hπ : IsVaccinationProbability π pStar) (hconv : ConvexOn ℝ (Icc 0 1) π)
    (hε : ε ∈ Ioc 0 1) :
    ∃ P₁ ∈ Ioo 0 pStar, P₁ ∈ equilibria π 1 ε ∧
      Tendsto (fun r ↦ if hr : r ∈ Ioo 0 1 then
          convexEquilibrium hπ hconv hr ⟨hε.1.le, hε.2⟩ else 0)
        (nhdsWithin 1 (Iio 1)) (nhds P₁) := by
  obtain ⟨P₁, hP₁_eq, _⟩ := existsUnique_equilibrium_r_one_of_convexOn hπ hconv hε
  obtain ⟨hP₁_Icc, hf₁⟩ := (mem_equilibria_iff π 1 ε P₁).mp hP₁_eq
  have hd0 : deriv π 0 < 0 := deriv_lt_zero_of_convexOn hπ hconv 0 ⟨le_rfl, hπ.pStar_pos⟩
  have hP₁_Ioo : P₁ ∈ Ioo 0 pStar := by
    refine ⟨hP₁_Icc.1.eq_or_lt.resolve_left fun h0 ↦ ?_, ?_⟩
    · rw [← h0, hπ.adaptiveVectorField_zero] at hf₁; nlinarith [hε.1, hd0, hf₁]
    · by_contra hge; push Not at hge
      rw [hπ.adaptiveVectorField_eq_neg_r_of_ge hge] at hf₁; norm_num at hf₁
  refine ⟨P₁, hP₁_Ioo, hP₁_eq, ?_⟩
  rw [Metric.tendsto_nhdsWithin_nhds]; intro η hη
  obtain ⟨δ₀, hδ₀, hroot⟩ := tendsto_root_of_param_nhds hπ hconv hε.1.le hP₁_Ioo hf₁ hη
  refine ⟨min δ₀ (1 / 2), lt_min hδ₀ (by norm_num), fun r hr_lt1 hr_dist ↦ ?_⟩
  have hr_lt : r < 1 := hr_lt1
  have hr_abs := hr_dist; rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hr_lt)] at hr_abs
  have hr_Ioo : r ∈ Ioo 0 1 := ⟨by linarith [min_le_right δ₀ (1 / 2)], hr_lt⟩
  simp only [hr_Ioo, ↓reduceDIte, Real.dist_eq]
  have hPr_Ioo := convexEquilibrium_mem_Ioo_pStar hπ hconv hr_Ioo ⟨hε.1.le, hε.2⟩
  exact hroot r ε _ (by simpa [Prod.dist_eq] using hr_dist.trans_le (min_le_left _ _))
    hε.1.le ⟨hPr_Ioo.1.le, hPr_Ioo.2.le⟩
    (adaptiveVectorField_convexEquilibrium hπ hconv hr_Ioo ⟨hε.1.le, hε.2⟩)

/-! ### Part 3: Finiteness, Alternating Stability, and Odd Parity of Nondegenerate Equilibria -/

private theorem local_sign_of_hasDerivAt_neg {f : ℝ → ℝ} {x₀ d : ℝ}
    (hd : HasDerivAt f d x₀) (hf₀ : f x₀ = 0) (hneg : d < 0) :
    ∃ δ > 0, (∀ x, x₀ - δ < x → x < x₀ → 0 < f x) ∧
      (∀ x, x₀ < x → x < x₀ + δ → f x < 0) := by
  have hev := hd.tendsto_slope_zero.eventually (Iio_mem_nhds hneg)
  rw [eventually_nhdsWithin_iff] at hev
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨δ, hδ_pos, fun x hx1 hx2 ↦ ?_, fun x hx1 hx2 ↦ ?_⟩
  · have hu_neg : x - x₀ < 0 := sub_neg.mpr hx2
    have hdist : dist (x - x₀) 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_neg hu_neg]; linarith
    have hq := hδ hdist (Set.mem_compl_singleton_iff.mpr hu_neg.ne)
    simp only [add_sub_cancel, smul_eq_mul, hf₀, sub_zero] at hq
    nlinarith [inv_lt_zero.mpr hu_neg]
  · have hu_pos : 0 < x - x₀ := sub_pos.mpr hx1
    have hdist : dist (x - x₀) 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hu_pos]; linarith
    have hq := hδ hdist (Set.mem_compl_singleton_iff.mpr hu_pos.ne')
    simp only [add_sub_cancel, smul_eq_mul, hf₀, sub_zero] at hq
    nlinarith [inv_pos.mpr hu_pos]

private theorem local_sign_of_hasDerivAt_pos {f : ℝ → ℝ} {x₀ d : ℝ}
    (hd : HasDerivAt f d x₀) (hf₀ : f x₀ = 0) (hpos : 0 < d) :
    ∃ δ > 0, (∀ x, x₀ - δ < x → x < x₀ → f x < 0) ∧
      (∀ x, x₀ < x → x < x₀ + δ → 0 < f x) := by
  obtain ⟨δ, hδ_pos, hleft, hright⟩ :=
    local_sign_of_hasDerivAt_neg hd.fun_neg (by simp [hf₀]) (neg_lt_zero.mpr hpos)
  exact ⟨δ, hδ_pos, fun x hx1 hx2 ↦ by linarith [hleft x hx1 hx2],
    fun x hx1 hx2 ↦ by linarith [hright x hx1 hx2]⟩

/-- Whenever every equilibrium in `equilibria π r ε` is nondegenerate (`f'(P) ≠ 0`), the set
`equilibria π r ε` is finite. -/
theorem finite_equilibria_of_forall_nonDegenerate {π : ℝ → ℝ} {pStar r ε : ℝ}
    (hπ : IsVaccinationProbability π pStar)
    (hnd : ∀ P ∈ equilibria π r ε, IsNonDegenerateEquilibrium π r ε P) :
    (equilibria π r ε).Finite := by
  have heq_set : equilibria π r ε = Icc 0 1 ∩ adaptiveVectorField π r ε ⁻¹' {0} := by
    ext x; simp only [mem_equilibria_iff, mem_inter_iff, mem_preimage, mem_singleton_iff]
  have hcomp : IsCompact (equilibria π r ε) := by
    rw [heq_set]
    exact isCompact_Icc.of_isClosed_subset
      (isClosed_Icc.inter (isClosed_singleton.preimage (hπ.continuous_adaptiveVectorField r ε)))
      inter_subset_left
  by_contra hinf
  obtain ⟨z, hz, hne⟩ := exists_nhds_ne_inf_principal_neBot hcomp hinf
  have hz_zero : adaptiveVectorField π r ε z = 0 := ((mem_equilibria_iff π r ε z).mp hz).2
  have hz_nd : deriv (adaptiveVectorField π r ε) z ≠ 0 :=
    ((isNonDegenerateEquilibrium_iff π r ε z).mp (hnd z hz)).2
  have htend :=
    (hπ.differentiable_adaptiveVectorField r ε z).hasDerivAt.tendsto_nhdsNE hz_nd
  have hev : (adaptiveVectorField π r ε ⁻¹' {0}ᶜ) ∈ nhdsWithin z {z}ᶜ := by
    rw [hz_zero] at htend
    exact htend self_mem_nhdsWithin
  have hempty : ∅ ∈ nhdsWithin z {z}ᶜ ⊓ 𝓟 (equilibria π r ε) := by
    refine Filter.empty_mem_iff_bot.mpr ?_
    rw [Filter.inf_principal_eq_bot]
    filter_upwards [hev] with x hx hx_eq
    exact hx (((mem_equilibria_iff π r ε x).mp hx_eq).2)
  exact hne.ne (Filter.empty_mem_iff_bot.mp hempty)

private theorem first_equilibrium_stable_aux {π : ℝ → ℝ} {pStar r ε : ℝ}
    (hπ : IsVaccinationProbability π pStar) (hr : r ∈ Ioo 0 1) (hε : ε ∈ Icc 0 1)
    (hnd : ∀ P ∈ equilibria π r ε, IsNonDegenerateEquilibrium π r ε P)
    (hn : 0 < (finite_equilibria_of_forall_nonDegenerate hπ hnd).toFinset.card) :
    let S := (finite_equilibria_of_forall_nonDegenerate hπ hnd).toFinset
    IsLinearlyStableEquilibrium π r ε (S.orderEmbOfFin rfl ⟨0, hn⟩) := by
  set S := (finite_equilibria_of_forall_nonDegenerate hπ hnd).toFinset
  set P₀ := S.orderEmbOfFin rfl ⟨0, hn⟩
  have hP₀_mem : P₀ ∈ equilibria π r ε :=
    (Finite.mem_toFinset _).mp (Finset.orderEmbOfFin_mem S rfl ⟨0, hn⟩)
  have hP₀_Ioo := mem_Ioo_one_of_mem_equilibria hπ hr hε.1 hP₀_mem
  have hfP₀ : adaptiveVectorField π r ε P₀ = 0 := ((mem_equilibria_iff π r ε P₀).mp hP₀_mem).2
  rcases (isNonDegenerateEquilibrium_iff_stable_or_unstable π r ε P₀).mp (hnd P₀ hP₀_mem) with
    hst | hunst
  · exact hst
  · exfalso
    have hd_pos : 0 < deriv (adaptiveVectorField π r ε) P₀ :=
      ((isLinearlyUnstableEquilibrium_iff π r ε P₀).mp hunst).2
    obtain ⟨δ, hδ_pos, hleft, _⟩ := local_sign_of_hasDerivAt_pos
      (hπ.differentiable_adaptiveVectorField r ε P₀).hasDerivAt hfP₀ hd_pos
    set x := max (P₀ / 2) (P₀ - δ / 2)
    have hx_pos : 0 < x := lt_of_lt_of_le (half_pos hP₀_Ioo.1) (le_max_left _ _)
    have hx_lt : x < P₀ := max_lt (half_lt_self hP₀_Ioo.1) (by linarith)
    have hfx_neg : adaptiveVectorField π r ε x < 0 :=
      hleft x (by linarith [le_max_right (P₀ / 2) (P₀ - δ / 2)]) hx_lt
    have hf0_pos : 0 < adaptiveVectorField π r ε 0 := hπ.adaptiveVectorField_zero_pos hr.2 hε.1
    obtain ⟨c, hc_Icc, hfc⟩ := intermediate_value_Icc' hx_pos.le
      (hπ.continuous_adaptiveVectorField r ε).continuousOn ⟨hfx_neg.le, hf0_pos.le⟩
    have hc_mem : c ∈ S := (Finite.mem_toFinset _).mpr
      ((mem_equilibria_iff π r ε c).mpr ⟨⟨hc_Icc.1, (hc_Icc.2.trans_lt hx_lt).le.trans
        hP₀_Ioo.2.le⟩, hfc⟩)
    have hmin : P₀ ≤ c := by
      simpa only [P₀, Finset.orderEmbOfFin_zero rfl hn] using
        Finset.min'_le S c hc_mem
    linarith [hc_Icc.2, hx_lt, hmin]

private theorem step_stability_aux {π : ℝ → ℝ} {pStar r ε : ℝ}
    (hπ : IsVaccinationProbability π pStar) (hr : r ∈ Ioo 0 1) (hε : ε ∈ Icc 0 1)
    (hnd : ∀ P ∈ equilibria π r ε, IsNonDegenerateEquilibrium π r ε P) {i : ℕ}
    (hi1 : i + 1 < (finite_equilibria_of_forall_nonDegenerate hπ hnd).toFinset.card) :
    let S := (finite_equilibria_of_forall_nonDegenerate hπ hnd).toFinset
    let e := S.orderEmbOfFin rfl
    let hi : i < S.card := Nat.lt_of_succ_lt hi1
    (IsLinearlyStableEquilibrium π r ε (e ⟨i, hi⟩) →
      IsLinearlyUnstableEquilibrium π r ε (e ⟨i + 1, hi1⟩)) ∧
    (IsLinearlyUnstableEquilibrium π r ε (e ⟨i, hi⟩) →
      IsLinearlyStableEquilibrium π r ε (e ⟨i + 1, hi1⟩)) := by
  set S := (finite_equilibria_of_forall_nonDegenerate hπ hnd).toFinset
  set e := S.orderEmbOfFin rfl
  have hi : i < S.card := Nat.lt_of_succ_lt hi1
  set Pi := e ⟨i, hi⟩
  set Pj := e ⟨i + 1, hi1⟩
  have hlt_ij : Pi < Pj := e.lt_iff_lt.mpr (Nat.lt_succ_self i)
  have hPi_mem : Pi ∈ equilibria π r ε :=
    (Finite.mem_toFinset _).mp (Finset.orderEmbOfFin_mem S rfl ⟨i, hi⟩)
  have hPj_mem : Pj ∈ equilibria π r ε :=
    (Finite.mem_toFinset _).mp (Finset.orderEmbOfFin_mem S rfl ⟨i + 1, hi1⟩)
  have hPi_Ioo := mem_Ioo_one_of_mem_equilibria hπ hr hε.1 hPi_mem
  have hPj_Ioo := mem_Ioo_one_of_mem_equilibria hπ hr hε.1 hPj_mem
  have hfPi : adaptiveVectorField π r ε Pi = 0 := ((mem_equilibria_iff π r ε Pi).mp hPi_mem).2
  have hfPj : adaptiveVectorField π r ε Pj = 0 := ((mem_equilibria_iff π r ε Pj).mp hPj_mem).2
  have hno_zero : ∀ c ∈ Ioo Pi Pj, adaptiveVectorField π r ε c ≠ 0 := fun c hc hfc ↦ by
    have hc_S : c ∈ (S : Set ℝ) := by
      rw [Finite.coe_toFinset]
      exact (mem_equilibria_iff π r ε c).mpr
        ⟨⟨(hPi_Ioo.1.trans hc.1).le, (hc.2.trans hPj_Ioo.2).le⟩, hfc⟩
    rw [← Finset.range_orderEmbOfFin S rfl] at hc_S
    obtain ⟨k, rfl⟩ := hc_S
    have hk1 : i < k.val := e.lt_iff_lt.mp hc.1
    have hk2 : k.val < i + 1 := e.lt_iff_lt.mp hc.2
    omega
  constructor
  · intro hst_i
    rcases (isNonDegenerateEquilibrium_iff_stable_or_unstable π r ε Pj).mp (hnd Pj hPj_mem) with
      hst_j | hunst_j
    · exfalso
      obtain ⟨δ₁, hδ₁, _, hright₁⟩ := local_sign_of_hasDerivAt_neg
        (hπ.differentiable_adaptiveVectorField r ε Pi).hasDerivAt hfPi
        (((isLinearlyStableEquilibrium_iff π r ε Pi).mp hst_i).2)
      obtain ⟨δ₂, hδ₂, hleft₂, _⟩ := local_sign_of_hasDerivAt_neg
        (hπ.differentiable_adaptiveVectorField r ε Pj).hasDerivAt hfPj
        (((isLinearlyStableEquilibrium_iff π r ε Pj).mp hst_j).2)
      set x₁ := min ((Pi + Pj) / 2) (Pi + δ₁ / 2)
      set x₂ := max ((Pi + Pj) / 2) (Pj - δ₂ / 2)
      have hx₁_gt : Pi < x₁ := lt_min (by linarith) (by linarith)
      have hx₂_lt : x₂ < Pj := max_lt (by linarith) (by linarith)
      have hx₁₂ : x₁ ≤ x₂ := (min_le_left _ _).trans (le_max_left _ _)
      have hfx₁ : adaptiveVectorField π r ε x₁ < 0 :=
        hright₁ x₁ hx₁_gt (lt_of_le_of_lt (min_le_right _ _) (by linarith))
      have hfx₂ : 0 < adaptiveVectorField π r ε x₂ :=
        hleft₂ x₂ (lt_of_lt_of_le (by linarith) (le_max_right _ _)) hx₂_lt
      obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc hx₁₂
        (hπ.continuous_adaptiveVectorField r ε).continuousOn ⟨hfx₁.le, hfx₂.le⟩
      exact hno_zero c ⟨hx₁_gt.trans_le hc.1, hc.2.trans_lt hx₂_lt⟩ hfc
    · exact hunst_j
  · intro hunst_i
    rcases (isNonDegenerateEquilibrium_iff_stable_or_unstable π r ε Pj).mp (hnd Pj hPj_mem) with
      hst_j | hunst_j
    · exact hst_j
    · exfalso
      obtain ⟨δ₁, hδ₁, _, hright₁⟩ := local_sign_of_hasDerivAt_pos
        (hπ.differentiable_adaptiveVectorField r ε Pi).hasDerivAt hfPi
        (((isLinearlyUnstableEquilibrium_iff π r ε Pi).mp hunst_i).2)
      obtain ⟨δ₂, hδ₂, hleft₂, _⟩ := local_sign_of_hasDerivAt_pos
        (hπ.differentiable_adaptiveVectorField r ε Pj).hasDerivAt hfPj
        (((isLinearlyUnstableEquilibrium_iff π r ε Pj).mp hunst_j).2)
      set x₁ := min ((Pi + Pj) / 2) (Pi + δ₁ / 2)
      set x₂ := max ((Pi + Pj) / 2) (Pj - δ₂ / 2)
      have hx₁_gt : Pi < x₁ := lt_min (by linarith) (by linarith)
      have hx₂_lt : x₂ < Pj := max_lt (by linarith) (by linarith)
      have hx₁₂ : x₁ ≤ x₂ := (min_le_left _ _).trans (le_max_left _ _)
      have hfx₁ : 0 < adaptiveVectorField π r ε x₁ :=
        hright₁ x₁ hx₁_gt (lt_of_le_of_lt (min_le_right _ _) (by linarith))
      have hfx₂ : adaptiveVectorField π r ε x₂ < 0 :=
        hleft₂ x₂ (lt_of_lt_of_le (by linarith) (le_max_right _ _)) hx₂_lt
      obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc' hx₁₂
        (hπ.continuous_adaptiveVectorField r ε).continuousOn ⟨hfx₂.le, hfx₁.le⟩
      exact hno_zero c ⟨hx₁_gt.trans_le hc.1, hc.2.trans_lt hx₂_lt⟩ hfc

/-- Alternating linear stability and instability of ordered nondegenerate equilibria: when all
equilibria in `equilibria π r ε` are nondegenerate (`r ∈ (0, 1)`, `ε ∈ [0, 1]`), ordering them in
increasing vaccination probability via `orderEmbOfFin` makes every even-indexed equilibrium
(`k = 0, 2, ...`) linearly stable and every odd-indexed equilibrium (`k = 1, 3, ...`) linearly
unstable. -/
theorem alternating_stability_of_forall_nonDegenerate {π : ℝ → ℝ} {pStar r ε : ℝ}
    (hπ : IsVaccinationProbability π pStar) (hr : r ∈ Ioo 0 1) (hε : ε ∈ Icc 0 1)
    (hnd : ∀ P ∈ equilibria π r ε, IsNonDegenerateEquilibrium π r ε P)
    (k : Fin (finite_equilibria_of_forall_nonDegenerate hπ hnd).toFinset.card) :
    let S := (finite_equilibria_of_forall_nonDegenerate hπ hnd).toFinset
    let e := S.orderEmbOfFin rfl
    (Even k.val → IsLinearlyStableEquilibrium π r ε (e k)) ∧
      (Odd k.val → IsLinearlyUnstableEquilibrium π r ε (e k)) := by
  intro S e
  have hall : ∀ m (hm : m < S.card),
      (Even m → IsLinearlyStableEquilibrium π r ε (e ⟨m, hm⟩)) ∧
      (Odd m → IsLinearlyUnstableEquilibrium π r ε (e ⟨m, hm⟩)) := by
    intro m
    induction m with
    | zero =>
      intro hm
      exact ⟨fun _ ↦ first_equilibrium_stable_aux hπ hr hε hnd hm,
        fun hodd ↦ False.elim (Nat.not_odd_zero hodd)⟩
    | succ m ih =>
      intro hm1
      have hm : m < S.card := Nat.lt_of_succ_lt hm1
      obtain ⟨ih_even, ih_odd⟩ := ih hm
      obtain ⟨hstep_st, hstep_un⟩ := step_stability_aux hπ hr hε hnd hm1
      exact ⟨fun hev1 ↦ hstep_un (ih_odd (Nat.not_even_iff_odd.mp (Nat.even_add_one.mp hev1))),
        fun hodd1 ↦ hstep_st (ih_even (Nat.not_odd_iff_even.mp (Nat.odd_add_one.mp hodd1)))⟩
  rcases k with ⟨m, hm⟩
  exact hall m hm

/-- When `r ∈ (0, 1)`, `ε ∈ [0, 1]`, and every equilibrium in `equilibria π r ε` is nondegenerate,
the cardinality `(equilibria π r ε).ncard` is odd. -/
theorem odd_ncard_equilibria_of_forall_nonDegenerate {π : ℝ → ℝ} {pStar r ε : ℝ}
    (hπ : IsVaccinationProbability π pStar) (hr : r ∈ Ioo 0 1) (hε : ε ∈ Icc 0 1)
    (hnd : ∀ P ∈ equilibria π r ε, IsNonDegenerateEquilibrium π r ε P) :
    Odd (equilibria π r ε).ncard := by
  have hfin := finite_equilibria_of_forall_nonDegenerate hπ hnd
  rw [Set.ncard_eq_toFinset_card _ hfin]
  set S := hfin.toFinset
  obtain ⟨P₀, hP₀⟩ := exists_equilibrium hπ hr hε
  have hn_pos : 0 < S.card := Finset.card_pos.mpr ⟨P₀, (Finite.mem_toFinset hfin).mpr hP₀⟩
  have hlast_lt : S.card - 1 < S.card := Nat.sub_lt hn_pos Nat.one_pos
  set k_last : Fin S.card := ⟨S.card - 1, hlast_lt⟩
  set P_last := S.orderEmbOfFin rfl k_last
  have hPlast_mem : P_last ∈ equilibria π r ε :=
    (Finite.mem_toFinset hfin).mp (Finset.orderEmbOfFin_mem S rfl k_last)
  have hPlast_Ioo := mem_Ioo_one_of_mem_equilibria hπ hr hε.1 hPlast_mem
  have hfPlast : adaptiveVectorField π r ε P_last = 0 :=
    ((mem_equilibria_iff π r ε P_last).mp hPlast_mem).2
  have hnot_unst : ¬ IsLinearlyUnstableEquilibrium π r ε P_last := fun hunst ↦ by
    obtain ⟨δ, hδ_pos, _, hright⟩ := local_sign_of_hasDerivAt_pos
      (hπ.differentiable_adaptiveVectorField r ε P_last).hasDerivAt hfPlast
      (((isLinearlyUnstableEquilibrium_iff π r ε P_last).mp hunst).2)
    set x := min ((P_last + 1) / 2) (P_last + δ / 2)
    have hx_gt : P_last < x := lt_min (by linarith [hPlast_Ioo.2]) (by linarith)
    have hx_lt1 : x < 1 := (min_le_left _ _).trans_lt (by linarith [hPlast_Ioo.2])
    have hfx_pos : 0 < adaptiveVectorField π r ε x :=
      hright x hx_gt (lt_of_le_of_lt (min_le_right _ _) (by linarith))
    have hf1_neg : adaptiveVectorField π r ε 1 < 0 := by
      rw [hπ.adaptiveVectorField_one]; linarith [hr.1]
    obtain ⟨c, hc_Icc, hfc⟩ := intermediate_value_Icc' hx_lt1.le
      (hπ.continuous_adaptiveVectorField r ε).continuousOn ⟨hf1_neg.le, hfx_pos.le⟩
    have hc_S : c ∈ S := (Finite.mem_toFinset hfin).mpr
      ((mem_equilibria_iff π r ε c).mpr
        ⟨⟨(hPlast_Ioo.1.trans (hx_gt.trans_le hc_Icc.1)).le, hc_Icc.2⟩, hfc⟩)
    have hmax : c ≤ P_last := by
      simpa only [P_last, k_last, Finset.orderEmbOfFin_last rfl hn_pos] using
        Finset.le_max' S c hc_S
    linarith [hx_gt, hc_Icc.1, hmax]
  have halt := (alternating_stability_of_forall_nonDegenerate hπ hr hε hnd k_last).2
  have heven_pred : Even (S.card - 1) :=
    Nat.not_odd_iff_even.mp fun hodd ↦ hnot_unst (halt hodd)
  have hcard_eq : S.card - 1 + 1 = S.card := Nat.sub_add_cancel hn_pos
  rw [← hcard_eq]
  exact heven_pred.add_one

end Papers.arxiv_2411_09519
