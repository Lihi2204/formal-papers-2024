module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Didier Henrion, Adrien Le Franc, Victor
   Magron, "Slow convergence of the moment-SOS hierarchy for an elementary polynomial
   optimization problem", arXiv:2403.08329 (v2), https://arxiv.org/abs/2403.08329, DOI:
   https://doi.org/10.1137/24m1645942. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Order.QuadraticModule.Basic
public import PaperLib.Optimization.SumOfSquares.MarkovLukacs
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Polynomial Optimization Models and Moment–SOS Relaxations for Arbitrarily Slow Convergence

Foundational definitions and structural equivalences for the parameterized family of polynomial
optimization problems (POPs) and their Lasserre moment–sum-of-squares (SOS) hierarchies studied in
`arXiv:2403.08329v2`:

1. **Bivariate unit-circle POPs (`lineFeasibleSet`, `lineOptVal`, `paraFeasibleSet`,
   `paraOptVal`)**: circle-and-two-lines and circle-and-parabola POPs on
   `EuclideanSpace ℝ (Fin 2)`, constraint tightness at $(-1 + \varepsilon, 0)$ and $(0, \pm 1)$,
   explicit feasible sets for $\varepsilon \in (0, 1]$ and $\varepsilon = 0$, and optimal values.
2. **Univariate parabolic reduction and quadratic modules (`circleConstraintPoly`,
   `parabolaConstraintPoly`, `univConstraintSet`, `semialgebraicSet`, `truncatedQuadraticModule`,
   `genQuadraticModule`, `IsSaturatedQuadraticModule`, `IsStableQuadraticModule`,
   `univFeasibleSet`, `univOptVal`)**: basic closed semialgebraic sets and truncated/full
   quadratic modules over `ℝ[X]`, equality with `AddSubmonoid.quadraticModuleClosure`, bivariate
   equivalence, lower semicontinuity, and discontinuity at $\varepsilon = 0$.
3. **Integer-indexed SOS cones, moment–SOS hierarchy, and exactness thresholds (`IsIntBoundedSOS`,
   `rieszFunctional`, `pointMomentVec`, `momFeasibleSet`, `momVal`, `sosFeasibleSet`,
   `sosFeasibleSlice`, `sosVal`, `relaxationVal`, `IsExactRelaxation`, `stepFeasibleSet`,
   `stepThreshold`, `reducedExactSet`, `unitBoundedSOSSet`)**: integer half-degree SOS cones
   guarding $m < 0$ by $\{0\}$, $X^2$-factorization, explicit characterization of
   $\mathcal{M}(S_\varepsilon)_{2d}$, weak duality and $[-1, 0]$ bounds, the reduced exact cone
   $\mathcal{M}^\star(S_\varepsilon)_{2d}$, step threshold $\varepsilon_d$, and the class $S_d$.

## Main declarations

- `lineFeasibleSet`, `lineOptVal`, `paraFeasibleSet`, `paraOptVal`,
  `lineFeasibleSet_eq_paraFeasibleSet`.
- `truncatedQuadraticModule`, `genQuadraticModule`, `IsSaturatedQuadraticModule`,
  `IsStableQuadraticModule`, `genQuadraticModule_eq_quadraticModuleClosure`, `univFeasibleSet`,
  `univOptVal`, `lowerSemicontinuous_univOptVal`.
- `IsIntBoundedSOS`, `mem_truncatedQuadraticModule_univConstraintSet_iff`, `rieszFunctional`,
  `momFeasibleSet`, `momVal`, `sosFeasibleSet`, `sosVal`, `relaxationVal`, `IsExactRelaxation`,
  `stepFeasibleSet`, `stepThreshold`, `reducedExactSet`, `unitBoundedSOSSet`.

## Source correspondence

- `revision_slowuniv3.tex`:
  - `\label{pop}` (Section 2.1): `lineFeasibleSet`, `lineOptVal`,
    `firstAffineConstraint_tight_neg_one_add`, `firstAffineConstraint_tight_zero_one`,
    `secondAffineConstraint_tight_neg_one_add`, `secondAffineConstraint_tight_zero_neg_one`,
    `lineFeasibleSet_eq_of_mem_Ioc`, `lineFeasibleSet_zero`, `lineOptVal_eq_zero`,
    `lineOptVal_zero`.
  - `\label{poppara}` (Section 2.2): `paraFeasibleSet`, `paraOptVal`,
    `parabolicConstraint_tight_neg_one_add`, `parabolicConstraint_tight_zero_one`,
    `parabolicConstraint_tight_zero_neg_one`, `paraFeasibleSet_eq_of_mem_Ioc`,
    `paraFeasibleSet_zero`, `lineFeasibleSet_eq_paraFeasibleSet`, `paraOptVal_eq_zero`,
    `paraOptVal_eq_neg_one`.
  - `\label{univpara}` (Section 2.3): `circleConstraintPoly`, `parabolaConstraintPoly`,
    `univConstraintSet`, `semialgebraicSet`, `truncatedQuadraticModule`, `genQuadraticModule`,
    `IsSaturatedQuadraticModule`, `IsStableQuadraticModule`,
    `genQuadraticModule_eq_quadraticModuleClosure`, `univFeasibleSet`, `univOptVal`,
    `univFeasibleSet_eq_Icc`, `univFeasibleSet_zero`, `not_convex_univFeasibleSet_zero`,
    `univOptVal_eq_zero`, `univOptVal_eq_neg_one`, `lineOptVal_eq_univOptVal`,
    `paraOptVal_eq_univOptVal`, `lowerSemicontinuous_univOptVal`,
    `lowerSemicontinuousOn_univOptVal`, `not_continuousWithinAt_univOptVal_zero`,
    `not_continuousAt_univOptVal_zero`.
  - `\label{eq:SOS_d}`, `\label{sos}` (Sections 2.3, 3.1): `IsIntBoundedSOS`,
    `mem_truncatedQuadraticModule_univConstraintSet_iff`, `rieszFunctional`, `pointMomentVec`,
    `momFeasibleSet`, `momVal`, `sosFeasibleSet`, `sosFeasibleSlice`, `sosVal`, `relaxationVal`,
    `IsExactRelaxation`, `sosVal_le_momVal`, `momVal_le_univOptVal`, `sosVal_le_univOptVal`,
    `relaxationVal_mem_Icc`, `isExactRelaxation_of_mem_sosFeasibleSet`.
  - `\label{eq:varepsilon_d}`, `\label{sosred}` (Section 3.1): `stepFeasibleSet`, `stepThreshold`,
    `reducedExactSet`, `pos_and_eval_zero_eq_one_of_mem_reducedExactSet`,
    `exists_mem_stepFeasibleSet_iff_reducedExactSet_nonempty`, `zero_le_stepThreshold`,
    `stepThreshold_le_one`, `stepThreshold_le_of_mem_stepFeasibleSet`,
    `stepThreshold_le_of_reducedExactSet_nonempty`.
  - `\label{as:poly_s}` (Section 3.3): `unitBoundedSOSSet`, `one_mem_unitBoundedSOSSet`,
    `isUniBoundedSOS_of_mem_unitBoundedSOSSet`.

## Formalization Notes

In the primal moment problem in Section 2.3 (line 337), the second localizing constraint is printed
with a minus sign as $\ell_y((x - (1 - \varepsilon)x^2) p(x)) \ge 0$, which at $d = 1$ yields primal
infimum $0 \ne \varepsilon - 1 = \mathrm{sos}_1(\varepsilon)$ for all $\varepsilon \in [0, 1)$
(`sInf_literal_minus_mom_one_eq_zero_and_ne_sosVal`), contradicting line 356; `momFeasibleSet` uses
the consistent generator $X + C(1 - \varepsilon) X^2$ matching lines 307, 346, and 352.
-/

@[expose] public section

namespace Papers.arxiv_2403_08329

open Polynomial Optimization.SumOfSquares

section BivariatePOP

/-- Feasible set of the bivariate circle-and-two-lines POP on `EuclideanSpace ℝ (Fin 2)`. -/
def lineFeasibleSet (ε : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ^ 2 + x 1 ^ 2 = 1 ∧
    0 ≤ 1 - ε + x 0 - (1 - ε) * x 1 ∧ 0 ≤ 1 - ε + x 0 + (1 - ε) * x 1}

lemma lineFeasibleSet_def (ε : ℝ) : lineFeasibleSet ε =
    {x | x 0 ^ 2 + x 1 ^ 2 = 1 ∧
      0 ≤ 1 - ε + x 0 - (1 - ε) * x 1 ∧ 0 ≤ 1 - ε + x 0 + (1 - ε) * x 1} := rfl

@[simp, grind =] theorem mem_lineFeasibleSet_iff {ε : ℝ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ lineFeasibleSet ε ↔ x 0 ^ 2 + x 1 ^ 2 = 1 ∧
      0 ≤ 1 - ε + x 0 - (1 - ε) * x 1 ∧ 0 ≤ 1 - ε + x 0 + (1 - ε) * x 1 := Iff.rfl

/-- Optimal value $v^\star(\varepsilon)$ of the bivariate circle-and-two-lines POP. -/
noncomputable def lineOptVal (ε : ℝ) : ℝ :=
  sInf ((fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) '' lineFeasibleSet ε)

lemma lineOptVal_def (ε : ℝ) :
    lineOptVal ε = sInf ((fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) '' lineFeasibleSet ε) := rfl

/-- Feasible set of the bivariate circle-and-parabola POP on `EuclideanSpace ℝ (Fin 2)`. -/
def paraFeasibleSet (ε : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ^ 2 + x 1 ^ 2 = 1 ∧ 0 ≤ 1 - ε + x 0 - (1 - ε) * x 1 ^ 2}

lemma paraFeasibleSet_def (ε : ℝ) :
    paraFeasibleSet ε = {x | x 0 ^ 2 + x 1 ^ 2 = 1 ∧ 0 ≤ 1 - ε + x 0 - (1 - ε) * x 1 ^ 2} := rfl

@[simp, grind =] theorem mem_paraFeasibleSet_iff {ε : ℝ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ paraFeasibleSet ε ↔ x 0 ^ 2 + x 1 ^ 2 = 1 ∧ 0 ≤ 1 - ε + x 0 - (1 - ε) * x 1 ^ 2 := Iff.rfl

/-- Optimal value $v^\star(\varepsilon)$ of the bivariate circle-and-parabola POP. -/
noncomputable def paraOptVal (ε : ℝ) : ℝ :=
  sInf ((fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) '' paraFeasibleSet ε)

lemma paraOptVal_def (ε : ℝ) :
    paraOptVal ε = sInf ((fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) '' paraFeasibleSet ε) := rfl

/-- Tightness of $1 - \varepsilon + x_0 - (1 - \varepsilon)x_1 \ge 0$ at $(-1 + \varepsilon, 0)$. -/
theorem firstAffineConstraint_tight_neg_one_add (ε : ℝ) :
    1 - ε + (WithLp.toLp 2 ![-1 + ε, (0 : ℝ)] : EuclideanSpace ℝ (Fin 2)) 0 -
      (1 - ε) * (WithLp.toLp 2 ![-1 + ε, (0 : ℝ)] : EuclideanSpace ℝ (Fin 2)) 1 = 0 := by simp

/-- Tightness of $1 - \varepsilon + x_0 - (1 - \varepsilon)x_1 \ge 0$ at $(0, 1)$. -/
theorem firstAffineConstraint_tight_zero_one (ε : ℝ) :
    1 - ε + (WithLp.toLp 2 ![(0 : ℝ), 1] : EuclideanSpace ℝ (Fin 2)) 0 -
      (1 - ε) * (WithLp.toLp 2 ![(0 : ℝ), 1] : EuclideanSpace ℝ (Fin 2)) 1 = 0 := by simp

/-- Tightness of $1 - \varepsilon + x_0 + (1 - \varepsilon)x_1 \ge 0$ at $(-1 + \varepsilon, 0)$. -/
theorem secondAffineConstraint_tight_neg_one_add (ε : ℝ) :
    1 - ε + (WithLp.toLp 2 ![-1 + ε, (0 : ℝ)] : EuclideanSpace ℝ (Fin 2)) 0 +
      (1 - ε) * (WithLp.toLp 2 ![-1 + ε, (0 : ℝ)] : EuclideanSpace ℝ (Fin 2)) 1 = 0 := by simp

/-- Tightness of $1 - \varepsilon + x_0 + (1 - \varepsilon)x_1 \ge 0$ at $(0, -1)$. -/
theorem secondAffineConstraint_tight_zero_neg_one (ε : ℝ) :
    1 - ε + (WithLp.toLp 2 ![(0 : ℝ), -1] : EuclideanSpace ℝ (Fin 2)) 0 +
      (1 - ε) * (WithLp.toLp 2 ![(0 : ℝ), -1] : EuclideanSpace ℝ (Fin 2)) 1 = 0 := by simp

/-- Tightness of $1 - \varepsilon + x_0 - (1 - \varepsilon)x_1^2 \ge 0$ at
$(-1 + \varepsilon, 0)$. -/
theorem parabolicConstraint_tight_neg_one_add (ε : ℝ) :
    1 - ε + (WithLp.toLp 2 ![-1 + ε, (0 : ℝ)] : EuclideanSpace ℝ (Fin 2)) 0 -
      (1 - ε) * (WithLp.toLp 2 ![-1 + ε, (0 : ℝ)] : EuclideanSpace ℝ (Fin 2)) 1 ^ 2 = 0 := by simp

/-- Tightness of $1 - \varepsilon + x_0 - (1 - \varepsilon)x_1^2 \ge 0$ at $(0, 1)$. -/
theorem parabolicConstraint_tight_zero_one (ε : ℝ) :
    1 - ε + (WithLp.toLp 2 ![(0 : ℝ), 1] : EuclideanSpace ℝ (Fin 2)) 0 -
      (1 - ε) * (WithLp.toLp 2 ![(0 : ℝ), 1] : EuclideanSpace ℝ (Fin 2)) 1 ^ 2 = 0 := by simp

/-- Tightness of $1 - \varepsilon + x_0 - (1 - \varepsilon)x_1^2 \ge 0$ at $(0, -1)$. -/
theorem parabolicConstraint_tight_zero_neg_one (ε : ℝ) :
    1 - ε + (WithLp.toLp 2 ![(0 : ℝ), -1] : EuclideanSpace ℝ (Fin 2)) 0 -
      (1 - ε) * (WithLp.toLp 2 ![(0 : ℝ), -1] : EuclideanSpace ℝ (Fin 2)) 1 ^ 2 = 0 := by simp

private lemma lineFeasibleSet_subset_paraFeasibleSet {ε : ℝ} (hε : ε ≤ 1) :
    lineFeasibleSet ε ⊆ paraFeasibleSet ε := by
  rintro x ⟨hcirc, h1, h2⟩
  refine ⟨hcirc, ?_⟩
  have hx1_sq : x 1 ^ 2 ≤ 1 := by nlinarith [sq_nonneg (x 0)]
  rcases le_total 0 (x 1) with hx1 | hx1
  · have hx1_le : x 1 ≤ 1 := by nlinarith
    nlinarith [show x 1 ^ 2 ≤ x 1 by nlinarith]
  · have hneg_le : -1 ≤ x 1 := by nlinarith
    nlinarith [show x 1 ^ 2 ≤ -x 1 by nlinarith]

private lemma nonneg_coord_of_mem_paraFeasibleSet {ε : ℝ} (hε : 0 < ε)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ paraFeasibleSet ε) : 0 ≤ x 0 := by
  rcases hx with ⟨hcirc, hpara⟩
  have hrew : 1 - ε + x 0 - (1 - ε) * x 1 ^ 2 = x 0 * (1 + x 0) - ε * x 0 ^ 2 := by
    linear_combination -(1 - ε) * hcirc
  rw [hrew] at hpara
  have hx0_ge : -1 ≤ x 0 := by nlinarith [sq_nonneg (x 1)]
  by_contra hlt
  push Not at hlt
  linarith [mul_nonpos_of_nonpos_of_nonneg hlt.le (by linarith : 0 ≤ 1 + x 0),
    mul_pos hε (sq_pos_of_ne_zero hlt.ne)]

private lemma halfCircle_subset_lineFeasibleSet {ε : ℝ} (hε : ε ≤ 1) :
    {x : EuclideanSpace ℝ (Fin 2) | x 0 ^ 2 + x 1 ^ 2 = 1 ∧ 0 ≤ x 0} ⊆ lineFeasibleSet ε := by
  rintro x ⟨hcirc, hx0⟩
  have hx1_sq : x 1 ^ 2 ≤ 1 := by nlinarith [sq_nonneg (x 0)]
  have hx1_abs : -1 ≤ x 1 ∧ x 1 ≤ 1 := ⟨by nlinarith, by nlinarith⟩
  exact ⟨hcirc, by nlinarith, by nlinarith⟩

/-- For $\varepsilon \in (0, 1]$, `paraFeasibleSet ε` is the right half-circle. -/
theorem paraFeasibleSet_eq_of_mem_Ioc {ε : ℝ} (hε : ε ∈ Set.Ioc 0 1) :
    paraFeasibleSet ε = {x | x 0 ^ 2 + x 1 ^ 2 = 1 ∧ 0 ≤ x 0} := by
  ext x
  exact ⟨fun hx ↦ ⟨hx.1, nonneg_coord_of_mem_paraFeasibleSet hε.1 hx⟩, fun hx ↦
    lineFeasibleSet_subset_paraFeasibleSet hε.2 (halfCircle_subset_lineFeasibleSet hε.2 hx)⟩

/-- For $\varepsilon \in (0, 1]$, `lineFeasibleSet ε` is the right half-circle. -/
theorem lineFeasibleSet_eq_of_mem_Ioc {ε : ℝ} (hε : ε ∈ Set.Ioc 0 1) :
    lineFeasibleSet ε = {x | x 0 ^ 2 + x 1 ^ 2 = 1 ∧ 0 ≤ x 0} := by
  refine Set.Subset.antisymm ?_ (halfCircle_subset_lineFeasibleSet hε.2)
  rw [← paraFeasibleSet_eq_of_mem_Ioc hε]
  exact lineFeasibleSet_subset_paraFeasibleSet hε.2

/-- At $\varepsilon = 0$, `paraFeasibleSet 0` is the right half-circle union $(-1, 0)$. -/
theorem paraFeasibleSet_zero :
    paraFeasibleSet 0 = {x : EuclideanSpace ℝ (Fin 2) | x 0 ^ 2 + x 1 ^ 2 = 1 ∧ 0 ≤ x 0} ∪
      {WithLp.toLp 2 ![-1, (0 : ℝ)]} := by
  ext x
  simp only [mem_paraFeasibleSet_iff, Set.mem_union, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  refine ⟨fun ⟨hcirc, hpara⟩ ↦ ?_, ?_⟩
  · have hrew : 1 - 0 + x 0 - (1 - 0) * x 1 ^ 2 = x 0 * (1 + x 0) := by linear_combination -hcirc
    rw [hrew] at hpara
    by_cases hx0 : 0 ≤ x 0
    · exact Or.inl ⟨hcirc, hx0⟩
    · push Not at hx0
      have h1 : 1 + x 0 ≤ 0 := by by_contra hpos; push Not at hpos; nlinarith
      have hx0_ge : -1 ≤ x 0 := by nlinarith [sq_nonneg (x 1)]
      have hx0_eq : x 0 = -1 := by linarith
      have hx1_eq : x 1 = 0 := by nlinarith
      refine Or.inr (by ext i; fin_cases i <;> simp [hx0_eq, hx1_eq])
  · rintro (⟨hcirc, hx0⟩ | rfl)
    · exact lineFeasibleSet_subset_paraFeasibleSet zero_le_one
        (halfCircle_subset_lineFeasibleSet zero_le_one ⟨hcirc, hx0⟩)
    · simp

/-- At $\varepsilon = 0$, `lineFeasibleSet 0` is the right half-circle union $(-1, 0)$. -/
theorem lineFeasibleSet_zero :
    lineFeasibleSet 0 = {x : EuclideanSpace ℝ (Fin 2) | x 0 ^ 2 + x 1 ^ 2 = 1 ∧ 0 ≤ x 0} ∪
      {WithLp.toLp 2 ![-1, (0 : ℝ)]} := by
  refine Set.Subset.antisymm
    (paraFeasibleSet_zero ▸ lineFeasibleSet_subset_paraFeasibleSet zero_le_one) ?_
  rintro x (hx | rfl)
  · exact halfCircle_subset_lineFeasibleSet zero_le_one hx
  · simp

/-- For $\varepsilon \in [0, 1]$, `lineFeasibleSet ε` and `paraFeasibleSet ε` coincide. -/
theorem lineFeasibleSet_eq_paraFeasibleSet {ε : ℝ} (hε : ε ∈ Set.Icc 0 1) :
    lineFeasibleSet ε = paraFeasibleSet ε := by
  rcases eq_or_lt_of_le hε.1 with rfl | hpos
  · rw [lineFeasibleSet_zero, paraFeasibleSet_zero]
  · rw [lineFeasibleSet_eq_of_mem_Ioc ⟨hpos, hε.2⟩, paraFeasibleSet_eq_of_mem_Ioc ⟨hpos, hε.2⟩]

/-- For every $\varepsilon > 0$, `paraOptVal ε = 0`. -/
theorem paraOptVal_eq_zero {ε : ℝ} (hε : 0 < ε) : paraOptVal ε = 0 := by
  rw [paraOptVal_def]
  have h0 : (0 : ℝ) ∈ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) '' paraFeasibleSet ε :=
    ⟨WithLp.toLp 2 ![0, 1], by simp, by simp⟩
  have hlb : ∀ v ∈ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) '' paraFeasibleSet ε, 0 ≤ v := by
    rintro v ⟨x, hx, rfl⟩; exact nonneg_coord_of_mem_paraFeasibleSet hε hx
  exact le_antisymm (csInf_le ⟨0, hlb⟩ h0) (le_csInf ⟨0, h0⟩ hlb)

/-- For every $\varepsilon \le 0$, `paraOptVal ε = -1`. -/
theorem paraOptVal_eq_neg_one {ε : ℝ} (hε : ε ≤ 0) : paraOptVal ε = -1 := by
  rw [paraOptVal_def]
  have hneg1 : (-1 : ℝ) ∈ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) '' paraFeasibleSet ε :=
    ⟨WithLp.toLp 2 ![-1, 0], by simp [hε], by simp⟩
  have hlb : ∀ v ∈ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) '' paraFeasibleSet ε, -1 ≤ v := by
    rintro v ⟨x, hx, rfl⟩; nlinarith [hx.1, sq_nonneg (x 1)]
  exact le_antisymm (csInf_le ⟨-1, hlb⟩ hneg1) (le_csInf ⟨-1, hneg1⟩ hlb)

/-- For every $\varepsilon \in (0, 1]$, `lineOptVal ε = 0`. -/
theorem lineOptVal_eq_zero {ε : ℝ} (hε : ε ∈ Set.Ioc 0 1) : lineOptVal ε = 0 := by
  rw [lineOptVal_def, lineFeasibleSet_eq_paraFeasibleSet ⟨hε.1.le, hε.2⟩, ← paraOptVal_def]
  exact paraOptVal_eq_zero hε.1

/-- At $\varepsilon = 0$, `lineOptVal 0 = -1`. -/
@[simp] theorem lineOptVal_zero : lineOptVal 0 = -1 := by
  rw [lineOptVal_def, lineFeasibleSet_eq_paraFeasibleSet ⟨le_rfl, zero_le_one⟩, ← paraOptVal_def]
  exact paraOptVal_eq_neg_one le_rfl

end BivariatePOP

section UnivariatePOPAndQuadraticModule

/-- Unit-interval polynomial constraint $1 - X^2 \in \mathbb{R}[X]$. -/
noncomputable def circleConstraintPoly : ℝ[X] := 1 - X ^ 2

lemma circleConstraintPoly_def : circleConstraintPoly = 1 - X ^ 2 := rfl

@[simp, grind =] theorem eval_circleConstraintPoly (x : ℝ) :
    circleConstraintPoly.eval x = 1 - x ^ 2 := by simp [circleConstraintPoly_def]

@[simp] theorem natDegree_circleConstraintPoly : circleConstraintPoly.natDegree = 2 := by
  rw [circleConstraintPoly_def]; compute_degree!

/-- Parabolic polynomial constraint $X + (1 - \varepsilon)X^2 \in \mathbb{R}[X]$. -/
noncomputable def parabolaConstraintPoly (ε : ℝ) : ℝ[X] := X + C (1 - ε) * X ^ 2

lemma parabolaConstraintPoly_def (ε : ℝ) :
    parabolaConstraintPoly ε = X + C (1 - ε) * X ^ 2 := rfl

@[simp, grind =] theorem eval_parabolaConstraintPoly (ε x : ℝ) :
    (parabolaConstraintPoly ε).eval x = x + (1 - ε) * x ^ 2 := by simp [parabolaConstraintPoly_def]

/-- The parabolic constraint polynomial $X + (1 - \varepsilon)X^2$ has `natDegree` at most $2$. -/
theorem natDegree_parabolaConstraintPoly_le (ε : ℝ) :
    (parabolaConstraintPoly ε).natDegree ≤ 2 := by rw [parabolaConstraintPoly_def]; compute_degree

/-- Generating set $S_\varepsilon = \{1 - X^2,\; X + (1 - \varepsilon)X^2\}$ in
$\mathbb{R}[X]$. -/
noncomputable def univConstraintSet (ε : ℝ) : Set ℝ[X] :=
  {circleConstraintPoly, parabolaConstraintPoly ε}

lemma univConstraintSet_def (ε : ℝ) :
    univConstraintSet ε = {circleConstraintPoly, parabolaConstraintPoly ε} := rfl

@[simp, grind =] theorem mem_univConstraintSet_iff {ε : ℝ} {g : ℝ[X]} :
    g ∈ univConstraintSet ε ↔ g = circleConstraintPoly ∨ g = parabolaConstraintPoly ε := by
  simp [univConstraintSet_def]

/-- Basic closed semialgebraic set $K(S) = \{x \in \mathbb{R} : \forall g \in S,\; g(x) \ge 0\}$. -/
def semialgebraicSet (S : Set ℝ[X]) : Set ℝ := {x : ℝ | ∀ g ∈ S, 0 ≤ g.eval x}

lemma semialgebraicSet_def (S : Set ℝ[X]) :
    semialgebraicSet S = {x : ℝ | ∀ g ∈ S, 0 ≤ g.eval x} := rfl

@[simp, grind =] theorem mem_semialgebraicSet_iff {S : Set ℝ[X]} {x : ℝ} :
    x ∈ semialgebraicSet S ↔ ∀ g ∈ S, 0 ≤ g.eval x := Iff.rfl

/-- Truncated quadratic module $\mathcal{M}(S)_{2d} \subseteq \mathbb{R}[X]$ generated by $S$. -/
def truncatedQuadraticModule (S : Set ℝ[X]) (d : ℕ) : Set ℝ[X] :=
  {p : ℝ[X] | ∃ (σ₀ : ℝ[X]) (m : ℕ) (g : Fin m → ℝ[X]) (σ : Fin m → ℝ[X]),
    IsUniBoundedSOS d σ₀ ∧ (∀ j, g j ∈ S) ∧
      (∀ j, IsUniBoundedSOS d (σ j) ∧ (σ j * g j).degree ≤ (2 * d : ℕ)) ∧
      p = σ₀ + ∑ j, σ j * g j}

lemma truncatedQuadraticModule_def (S : Set ℝ[X]) (d : ℕ) : truncatedQuadraticModule S d =
    {p : ℝ[X] | ∃ (σ₀ : ℝ[X]) (m : ℕ) (g : Fin m → ℝ[X]) (σ : Fin m → ℝ[X]),
      IsUniBoundedSOS d σ₀ ∧ (∀ j, g j ∈ S) ∧
        (∀ j, IsUniBoundedSOS d (σ j) ∧ (σ j * g j).degree ≤ (2 * d : ℕ)) ∧
        p = σ₀ + ∑ j, σ j * g j} := rfl

theorem mem_truncatedQuadraticModule_iff {S : Set ℝ[X]} {d : ℕ} {p : ℝ[X]} :
    p ∈ truncatedQuadraticModule S d ↔
      ∃ (σ₀ : ℝ[X]) (m : ℕ) (g : Fin m → ℝ[X]) (σ : Fin m → ℝ[X]),
        IsUniBoundedSOS d σ₀ ∧ (∀ j, g j ∈ S) ∧
          (∀ j, IsUniBoundedSOS d (σ j) ∧ (σ j * g j).degree ≤ (2 * d : ℕ)) ∧
          p = σ₀ + ∑ j, σ j * g j := Iff.rfl

/-- Full quadratic module $\mathcal{M}(S) = \bigcup_{d \in \mathbb{N}} \mathcal{M}(S)_{2d}$. -/
def genQuadraticModule (S : Set ℝ[X]) : Set ℝ[X] := ⋃ d : ℕ, truncatedQuadraticModule S d

lemma genQuadraticModule_def (S : Set ℝ[X]) :
    genQuadraticModule S = ⋃ d : ℕ, truncatedQuadraticModule S d := rfl

@[simp, grind =] theorem mem_genQuadraticModule_iff {S : Set ℝ[X]} {p : ℝ[X]} :
    p ∈ genQuadraticModule S ↔ ∃ d : ℕ, p ∈ truncatedQuadraticModule S d := by
  simp [genQuadraticModule_def]

/-- Saturation of $\mathcal{M}(S)$: every polynomial nonnegative on $K(S)$ belongs to
$\mathcal{M}(S)$. -/
def IsSaturatedQuadraticModule (S : Set ℝ[X]) : Prop :=
  ∀ p : ℝ[X], (∀ x ∈ semialgebraicSet S, 0 ≤ p.eval x) → p ∈ genQuadraticModule S

lemma isSaturatedQuadraticModule_def (S : Set ℝ[X]) : IsSaturatedQuadraticModule S =
    (∀ p : ℝ[X], (∀ x ∈ semialgebraicSet S, 0 ≤ p.eval x) → p ∈ genQuadraticModule S) := rfl

theorem isSaturatedQuadraticModule_iff {S : Set ℝ[X]} : IsSaturatedQuadraticModule S ↔
    ∀ p : ℝ[X], (∀ x ∈ semialgebraicSet S, 0 ≤ p.eval x) → p ∈ genQuadraticModule S := Iff.rfl

/-- Stability of $\mathcal{M}(S)$: uniform degree truncation bounds for bounded-degree elements. -/
def IsStableQuadraticModule (S : Set ℝ[X]) : Prop :=
  ∀ deg : ℕ, ∃ k : ℕ, ∀ p ∈ genQuadraticModule S, p.natDegree ≤ deg →
    p ∈ truncatedQuadraticModule S k

lemma isStableQuadraticModule_def (S : Set ℝ[X]) : IsStableQuadraticModule S =
    (∀ deg : ℕ, ∃ k : ℕ, ∀ p ∈ genQuadraticModule S,
      p.natDegree ≤ deg → p ∈ truncatedQuadraticModule S k) := rfl

theorem isStableQuadraticModule_iff {S : Set ℝ[X]} : IsStableQuadraticModule S ↔
    ∀ deg : ℕ, ∃ k : ℕ, ∀ p ∈ genQuadraticModule S,
      p.natDegree ≤ deg → p ∈ truncatedQuadraticModule S k := Iff.rfl

/-- Every polynomial in `truncatedQuadraticModule S d` has `natDegree` at most $2d$. -/
theorem natDegree_le_of_mem_truncatedQuadraticModule {S : Set ℝ[X]} {d : ℕ} {p : ℝ[X]}
    (hp : p ∈ truncatedQuadraticModule S d) : p.natDegree ≤ 2 * d := by
  rcases hp with ⟨σ₀, m, g, σ, hσ₀, _, hσ, rfl⟩
  refine (natDegree_add_le _ _).trans (max_le hσ₀.natDegree_le ?_)
  refine (natDegree_sum_le Finset.univ fun j ↦ σ j * g j).trans ?_
  rw [Finset.fold_max_le]
  exact ⟨Nat.zero_le _, fun j _ ↦ natDegree_le_iff_degree_le.mpr (hσ j).2⟩

/-- Every polynomial in `truncatedQuadraticModule S d` is nonnegative on `semialgebraicSet S`. -/
theorem eval_nonneg_of_mem_truncatedQuadraticModule {S : Set ℝ[X]} {d : ℕ} {p : ℝ[X]}
    (hp : p ∈ truncatedQuadraticModule S d) {x : ℝ} (hx : x ∈ semialgebraicSet S) :
    0 ≤ p.eval x := by
  rcases hp with ⟨σ₀, m, g, σ, hσ₀, hg, hσ, rfl⟩
  rw [eval_add]
  refine add_nonneg (hσ₀.eval_nonneg x) ?_
  change 0 ≤ evalRingHom x (∑ j, σ j * g j)
  rw [map_sum]
  exact Finset.sum_nonneg fun j _ ↦ by
    rw [map_mul]; exact mul_nonneg ((hσ j).1.eval_nonneg x) (hx (g j) (hg j))

/-- Every polynomial in `genQuadraticModule S` is nonnegative on `semialgebraicSet S`. -/
theorem eval_nonneg_of_mem_genQuadraticModule {S : Set ℝ[X]} {p : ℝ[X]}
    (hp : p ∈ genQuadraticModule S) {x : ℝ} (hx : x ∈ semialgebraicSet S) : 0 ≤ p.eval x := by
  rcases mem_genQuadraticModule_iff.mp hp with ⟨d, hd⟩
  exact eval_nonneg_of_mem_truncatedQuadraticModule hd hx

/-- `IsSaturatedQuadraticModule S` iff `genQuadraticModule S` equals all polynomials nonnegative on
`semialgebraicSet S`. -/
theorem isSaturatedQuadraticModule_iff_eq {S : Set ℝ[X]} :
    IsSaturatedQuadraticModule S ↔
      genQuadraticModule S = {p : ℝ[X] | ∀ x ∈ semialgebraicSet S, 0 ≤ p.eval x} :=
  ⟨fun hsat ↦ Set.Subset.antisymm (fun _ hp _ hx ↦ eval_nonneg_of_mem_genQuadraticModule hp hx)
    hsat, fun hEq _ hp ↦ hEq ▸ hp⟩

/-- Monotonicity of `truncatedQuadraticModule S d` in `d`. -/
theorem truncatedQuadraticModule_mono {S : Set ℝ[X]} {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) :
    truncatedQuadraticModule S d₁ ⊆ truncatedQuadraticModule S d₂ := by
  rintro p ⟨σ₀, m, g, σ, hσ₀, hg, hσ, rfl⟩
  refine ⟨σ₀, m, g, σ, hσ₀.mono hd, hg, fun j ↦ ⟨(hσ j).1.mono hd, ?_⟩, rfl⟩
  exact (hσ j).2.trans (WithBot.coe_le_coe.mpr (Nat.mul_le_mul_left 2 hd))

@[simp] theorem zero_mem_truncatedQuadraticModule (S : Set ℝ[X]) (d : ℕ) :
    (0 : ℝ[X]) ∈ truncatedQuadraticModule S d :=
  ⟨0, 0, Fin.elim0, Fin.elim0, IsUniBoundedSOS.zero d, fun j ↦ j.elim0, fun j ↦ j.elim0, by simp⟩

@[simp] theorem one_mem_truncatedQuadraticModule (S : Set ℝ[X]) (d : ℕ) :
    (1 : ℝ[X]) ∈ truncatedQuadraticModule S d :=
  ⟨1, 0, Fin.elim0, Fin.elim0, IsUniBoundedSOS.one d, fun j ↦ j.elim0, fun j ↦ j.elim0, by simp⟩

/-- Closure of `truncatedQuadraticModule S d` under addition. -/
theorem add_mem_truncatedQuadraticModule {S : Set ℝ[X]} {d : ℕ} {p q : ℝ[X]}
    (hp : p ∈ truncatedQuadraticModule S d) (hq : q ∈ truncatedQuadraticModule S d) :
    p + q ∈ truncatedQuadraticModule S d := by
  rcases hp with ⟨σ₀₁, m₁, g₁, σ₁, hσ₀₁, hg₁, hσ₁, rfl⟩
  rcases hq with ⟨σ₀₂, m₂, g₂, σ₂, hσ₀₂, hg₂, hσ₂, rfl⟩
  refine ⟨σ₀₁ + σ₀₂, m₁ + m₂, Fin.addCases g₁ g₂, Fin.addCases σ₁ σ₂,
    hσ₀₁.add hσ₀₂, ?_, ?_, ?_⟩
  · exact fun j ↦ Fin.addCases (fun i ↦ by simpa only [Fin.addCases_left] using hg₁ i)
      (fun i ↦ by simpa only [Fin.addCases_right] using hg₂ i) j
  · exact fun j ↦ Fin.addCases (fun i ↦ by simpa only [Fin.addCases_left] using hσ₁ i)
      (fun i ↦ by simpa only [Fin.addCases_right] using hσ₂ i) j
  · rw [Fin.sum_univ_add]
    have hL : ∑ i : Fin m₁, Fin.addCases σ₁ σ₂ (Fin.castAdd m₂ i) *
        Fin.addCases g₁ g₂ (Fin.castAdd m₂ i) = ∑ i, σ₁ i * g₁ i :=
      Finset.sum_congr rfl fun i _ ↦ by simp [Fin.addCases_left]
    have hR : ∑ i : Fin m₂, Fin.addCases σ₁ σ₂ (Fin.natAdd m₁ i) *
        Fin.addCases g₁ g₂ (Fin.natAdd m₁ i) = ∑ i, σ₂ i * g₂ i :=
      Finset.sum_congr rfl fun i _ ↦ by simp [Fin.addCases_right]
    rw [hL, hR]; ring

/-- Closure of `truncatedQuadraticModule S d` under nonnegative scalar multiplication. -/
theorem smul_mem_truncatedQuadraticModule {S : Set ℝ[X]} {d : ℕ} {c : ℝ} (hc : 0 ≤ c) {p : ℝ[X]}
    (hp : p ∈ truncatedQuadraticModule S d) : c • p ∈ truncatedQuadraticModule S d := by
  rcases hp with ⟨σ₀, m, g, σ, hσ₀, hg, hσ, rfl⟩
  refine ⟨c • σ₀, m, g, fun j ↦ c • σ j, hσ₀.smul_of_nonneg hc, hg,
    fun j ↦ ⟨(hσ j).1.smul_of_nonneg hc, ?_⟩, ?_⟩
  · rw [smul_mul_assoc]; exact (degree_smul_le c (σ j * g j)).trans (hσ j).2
  · rw [smul_add, Finset.smul_sum]
    exact congrArg (c • σ₀ + ·)
      (Finset.sum_congr rfl fun j _ ↦ (smul_mul_assoc c (σ j) (g j)).symm)

/-- Convexity of `truncatedQuadraticModule S d`. -/
theorem convex_truncatedQuadraticModule (S : Set ℝ[X]) (d : ℕ) :
    Convex ℝ (truncatedQuadraticModule S d) :=
  fun _ hp _ hq _ _ ha hb _ ↦
    add_mem_truncatedQuadraticModule (smul_mem_truncatedQuadraticModule ha hp)
      (smul_mem_truncatedQuadraticModule hb hq)

/-- `genQuadraticModule S` coincides with `AddSubmonoid.quadraticModuleClosure S`. -/
theorem genQuadraticModule_eq_quadraticModuleClosure (S : Set ℝ[X]) :
    genQuadraticModule S = (AddSubmonoid.quadraticModuleClosure S : Set ℝ[X]) := by
  have hQ_closure := AddSubmonoid.isQuadraticModule_quadraticModuleClosure S
  have hsub_closure := AddSubmonoid.subset_quadraticModuleClosure S
  refine Set.Subset.antisymm ?_ ?_
  · intro p hp
    rcases mem_genQuadraticModule_iff.mp hp with ⟨d, σ₀, m, g, σ, hσ₀, hg, hσ, rfl⟩
    rcases isUniBoundedSOS_iff.mp hσ₀ with ⟨k₀, f₀, _, rfl⟩
    refine (AddSubmonoid.quadraticModuleClosure S).add_mem
      ((AddSubmonoid.quadraticModuleClosure S).sum_mem fun i _ ↦ hQ_closure.sq_mem (f₀ i)) ?_
    refine (AddSubmonoid.quadraticModuleClosure S).sum_mem fun j _ ↦ ?_
    rcases isUniBoundedSOS_iff.mp (hσ j).1 with ⟨k, f, _, hEq⟩
    rw [hEq, Finset.sum_mul]
    exact (AddSubmonoid.quadraticModuleClosure S).sum_mem fun i _ ↦
      hQ_closure.sq_mul_mem (f i) (hsub_closure (hg j))
  · let M : AddSubmonoid ℝ[X] :=
      { carrier := genQuadraticModule S
        zero_mem' := mem_genQuadraticModule_iff.mpr ⟨0, zero_mem_truncatedQuadraticModule S 0⟩
        add_mem' := fun {p q} hp hq ↦ by
          rcases mem_genQuadraticModule_iff.mp hp with ⟨d₁, hd₁⟩
          rcases mem_genQuadraticModule_iff.mp hq with ⟨d₂, hd₂⟩
          exact mem_genQuadraticModule_iff.mpr ⟨max d₁ d₂, add_mem_truncatedQuadraticModule
            (truncatedQuadraticModule_mono (le_max_left d₁ d₂) hd₁)
            (truncatedQuadraticModule_mono (le_max_right d₁ d₂) hd₂)⟩ }
    have hM_qm : M.IsQuadraticModule := by
      refine ⟨mem_genQuadraticModule_iff.mpr ⟨0, one_mem_truncatedQuadraticModule S 0⟩,
        fun a p hp ↦ ?_⟩
      rcases mem_genQuadraticModule_iff.mp hp with ⟨d, σ₀, m, g, σ, hσ₀, hg, hσ, rfl⟩
      refine mem_genQuadraticModule_iff.mpr ⟨a.natDegree + d, a ^ 2 * σ₀, m, g,
        fun j ↦ a ^ 2 * σ j, (IsUniBoundedSOS.sq le_rfl).mul hσ₀, hg,
        fun j ↦ ⟨(IsUniBoundedSOS.sq le_rfl).mul (hσ j).1, ?_⟩, ?_⟩
      · rw [mul_assoc]
        have ha2 : (a ^ 2).degree ≤ (2 * a.natDegree : ℕ) :=
          natDegree_le_iff_degree_le.mp natDegree_pow_le
        exact (degree_mul_le (a ^ 2) (σ j * g j)).trans
          ((add_le_add ha2 (hσ j).2).trans (by norm_cast; omega))
      · rw [mul_add, Finset.mul_sum]
        exact congrArg (a ^ 2 * σ₀ + ·) (Finset.sum_congr rfl fun j _ ↦ by ring)
    refine (AddSubmonoid.quadraticModuleClosure_le_iff hM_qm).mpr fun g hg ↦ ?_
    refine mem_genQuadraticModule_iff.mpr ⟨g.natDegree, 0, 1, fun _ ↦ g, fun _ ↦ 1,
      IsUniBoundedSOS.zero _, fun _ ↦ hg, fun _ ↦ ⟨IsUniBoundedSOS.one _, ?_⟩, by simp⟩
    dsimp only; rw [one_mul]
    exact natDegree_le_iff_degree_le.mp (by omega)

/-- Feasible set $K(S_\varepsilon)$ of the univariate parabolic POP. -/
noncomputable def univFeasibleSet (ε : ℝ) : Set ℝ := semialgebraicSet (univConstraintSet ε)

lemma univFeasibleSet_def (ε : ℝ) : univFeasibleSet ε = semialgebraicSet (univConstraintSet ε) :=
  rfl

@[simp, grind =] theorem mem_univFeasibleSet_iff {ε x : ℝ} :
    x ∈ univFeasibleSet ε ↔ 0 ≤ 1 - x ^ 2 ∧ 0 ≤ x + (1 - ε) * x ^ 2 := by
  simp only [univFeasibleSet_def, mem_semialgebraicSet_iff, mem_univConstraintSet_iff]
  refine ⟨fun h ↦ ⟨by simpa using h _ (Or.inl rfl), by simpa using h _ (Or.inr rfl)⟩,
    fun ⟨h1, h2⟩ g hg ↦ ?_⟩
  rcases hg with rfl | rfl
  · simpa using h1
  · simpa using h2

/-- Optimal value $v^\star(\varepsilon) = \inf K(S_\varepsilon)$ of the univariate parabolic POP. -/
noncomputable def univOptVal (ε : ℝ) : ℝ := sInf (univFeasibleSet ε)

lemma univOptVal_def (ε : ℝ) : univOptVal ε = sInf (univFeasibleSet ε) := rfl

/-- The origin $0$ belongs to `univFeasibleSet ε` for every $\varepsilon \in \mathbb{R}$. -/
theorem zero_mem_univFeasibleSet (ε : ℝ) : (0 : ℝ) ∈ univFeasibleSet ε := by simp

private lemma nonneg_of_mem_univFeasibleSet {ε x : ℝ} (hε : 0 < ε) (hx : x ∈ univFeasibleSet ε) :
    0 ≤ x := by
  rcases mem_univFeasibleSet_iff.mp hx with ⟨hcirc, hpara⟩
  have hx_ge : -1 ≤ x := by nlinarith
  have hrew : x + (1 - ε) * x ^ 2 = x * (1 + x) - ε * x ^ 2 := by ring
  rw [hrew] at hpara
  by_contra hlt
  push Not at hlt
  linarith [mul_nonpos_of_nonpos_of_nonneg hlt.le (by linarith : 0 ≤ 1 + x),
    mul_pos hε (sq_pos_of_ne_zero hlt.ne)]

/-- For every $\varepsilon \in (0, 1]$, `univFeasibleSet ε` is $[0, 1]$. -/
theorem univFeasibleSet_eq_Icc {ε : ℝ} (hε : ε ∈ Set.Ioc 0 1) :
    univFeasibleSet ε = Set.Icc 0 1 := by
  ext x
  refine ⟨fun hx ↦ ⟨nonneg_of_mem_univFeasibleSet hε.1 hx, ?_⟩, fun ⟨hx0, hx1⟩ ↦ ?_⟩
  · nlinarith [(mem_univFeasibleSet_iff.mp hx).1]
  · exact mem_univFeasibleSet_iff.mpr ⟨by nlinarith, by nlinarith [hε.2, sq_nonneg x]⟩

/-- At $\varepsilon = 0$, `univFeasibleSet 0` is $[0, 1] \cup \{-1\}$. -/
theorem univFeasibleSet_zero : univFeasibleSet 0 = Set.Icc 0 1 ∪ {-1} := by
  ext x
  rw [mem_univFeasibleSet_iff, Set.mem_union, Set.mem_Icc, Set.mem_singleton_iff]
  refine ⟨fun ⟨hcirc, hpara⟩ ↦ ?_, ?_⟩
  · have hx_le : x ≤ 1 := by nlinarith
    have hx_ge : -1 ≤ x := by nlinarith
    by_cases hx0 : 0 ≤ x
    · exact Or.inl ⟨hx0, hx_le⟩
    · push Not at hx0
      have h1 : 1 + x ≤ 0 := by by_contra hpos; push Not at hpos; nlinarith
      exact Or.inr (by linarith)
  · rintro (⟨hx0, hx1⟩ | rfl)
    · exact ⟨by nlinarith, by nlinarith⟩
    · norm_num

/-- At $\varepsilon = 0$, `univFeasibleSet 0` is not convex. -/
theorem not_convex_univFeasibleSet_zero : ¬ Convex ℝ (univFeasibleSet 0) := by
  intro hconv
  have hneg1 : (-1 : ℝ) ∈ univFeasibleSet 0 := by simp [univFeasibleSet_zero]
  have hmid := hconv hneg1 (zero_mem_univFeasibleSet 0) (a := 1 / 2) (b := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num)
  rw [univFeasibleSet_zero, Set.mem_union, Set.mem_Icc, Set.mem_singleton_iff] at hmid
  rcases hmid with ⟨hge, _⟩ | heq
  · norm_num at hge
  · norm_num at heq

/-- For every $\varepsilon > 0$, `univOptVal ε = 0`. -/
theorem univOptVal_eq_zero {ε : ℝ} (hε : 0 < ε) : univOptVal ε = 0 := by
  rw [univOptVal_def]
  have h0 := zero_mem_univFeasibleSet ε
  have hlb : ∀ x ∈ univFeasibleSet ε, 0 ≤ x := fun _ hx ↦ nonneg_of_mem_univFeasibleSet hε hx
  exact le_antisymm (csInf_le ⟨0, hlb⟩ h0) (le_csInf ⟨0, h0⟩ hlb)

/-- For every $\varepsilon \le 0$, `univOptVal ε = -1`. -/
theorem univOptVal_eq_neg_one {ε : ℝ} (hε : ε ≤ 0) : univOptVal ε = -1 := by
  rw [univOptVal_def]
  have hneg1 : (-1 : ℝ) ∈ univFeasibleSet ε :=
    mem_univFeasibleSet_iff.mpr ⟨by norm_num, by linarith⟩
  have hlb : ∀ x ∈ univFeasibleSet ε, -1 ≤ x :=
    fun x hx ↦ by nlinarith [(mem_univFeasibleSet_iff.mp hx).1]
  exact le_antisymm (csInf_le ⟨-1, hlb⟩ hneg1) (le_csInf ⟨-1, hneg1⟩ hlb)

@[simp] theorem univOptVal_zero : univOptVal 0 = -1 := univOptVal_eq_neg_one le_rfl

/-- For $\varepsilon \in [0, 1]$, `lineOptVal ε = univOptVal ε`. -/
theorem lineOptVal_eq_univOptVal {ε : ℝ} (hε : ε ∈ Set.Icc 0 1) :
    lineOptVal ε = univOptVal ε := by
  rcases eq_or_lt_of_le hε.1 with rfl | hpos
  · simp
  · rw [lineOptVal_eq_zero ⟨hpos, hε.2⟩, univOptVal_eq_zero hpos]

/-- For every $\varepsilon \in \mathbb{R}$, `paraOptVal ε = univOptVal ε`. -/
theorem paraOptVal_eq_univOptVal (ε : ℝ) : paraOptVal ε = univOptVal ε := by
  by_cases hε : 0 < ε
  · rw [paraOptVal_eq_zero hε, univOptVal_eq_zero hε]
  · rw [paraOptVal_eq_neg_one (not_lt.mp hε), univOptVal_eq_neg_one (not_lt.mp hε)]

/-- Lower semicontinuity of `univOptVal` on $\mathbb{R}$. -/
theorem lowerSemicontinuous_univOptVal : LowerSemicontinuous univOptVal := by
  intro ε c hc
  by_cases hε : 0 < ε
  · rw [univOptVal_eq_zero hε] at hc
    filter_upwards [Ioi_mem_nhds hε] with y hy using by rwa [univOptVal_eq_zero hy]
  · rw [univOptVal_eq_neg_one (not_lt.mp hε)] at hc
    refine Filter.Eventually.of_forall fun y ↦ hc.trans_le ?_
    by_cases hy : 0 < y
    · rw [univOptVal_eq_zero hy]; norm_num
    · rw [univOptVal_eq_neg_one (not_lt.mp hy)]

/-- Lower semicontinuity of `univOptVal` on $[0, 1]$. -/
theorem lowerSemicontinuousOn_univOptVal : LowerSemicontinuousOn univOptVal (Set.Icc 0 1) :=
  lowerSemicontinuous_univOptVal.lowerSemicontinuousOn (Set.Icc 0 1)

/-- Discontinuity of `univOptVal` within $[0, 1]$ at $\varepsilon = 0$. -/
theorem not_continuousWithinAt_univOptVal_zero :
    ¬ ContinuousWithinAt univOptVal (Set.Icc 0 1) 0 := by
  intro hcont
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.mp hcont (1 / 2) (by norm_num)
  set y : ℝ := min (δ / 2) 1
  have hy_pos : 0 < y := lt_min (by linarith) zero_lt_one
  have hy_dist : dist y 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hy_pos]
    exact (min_le_left _ _).trans_lt (by linarith)
  have hval := hball ⟨hy_pos.le, min_le_right _ _⟩ hy_dist
  rw [univOptVal_eq_zero hy_pos, univOptVal_zero, Real.dist_eq] at hval
  norm_num at hval

/-- Discontinuity of `univOptVal` at $\varepsilon = 0$. -/
theorem not_continuousAt_univOptVal_zero : ¬ ContinuousAt univOptVal 0 :=
  fun h ↦ not_continuousWithinAt_univOptVal_zero h.continuousWithinAt

end UnivariatePOPAndQuadraticModule

section IntBoundedSOSAndHierarchy

/-- Integer-indexed degree-bounded univariate sum-of-squares predicate representing
$\Sigma[X]_{2m}$ for $m \in \mathbb{Z}$, with negative half-degrees $m < 0$ guarded to $\{0\}$. -/
def IsIntBoundedSOS (m : ℤ) (p : ℝ[X]) : Prop :=
  if m < 0 then p = 0 else IsUniBoundedSOS m.toNat p

lemma isIntBoundedSOS_def (m : ℤ) (p : ℝ[X]) :
    IsIntBoundedSOS m p = (if m < 0 then p = 0 else IsUniBoundedSOS m.toNat p) := rfl

/-- For $m < 0$, `IsIntBoundedSOS m p` holds iff $p = 0$. -/
theorem isIntBoundedSOS_of_neg {m : ℤ} {p : ℝ[X]} (hm : m < 0) :
    IsIntBoundedSOS m p ↔ p = 0 := by simp [isIntBoundedSOS_def, hm]

/-- For $m \ge 0$, `IsIntBoundedSOS m p` coincides with `IsUniBoundedSOS m.toNat p`. -/
theorem isIntBoundedSOS_of_nonneg {m : ℤ} {p : ℝ[X]} (hm : 0 ≤ m) :
    IsIntBoundedSOS m p ↔ IsUniBoundedSOS m.toNat p := by
  simp [isIntBoundedSOS_def, not_lt.mpr hm]

@[simp] theorem isIntBoundedSOS_natCast (d : ℕ) (p : ℝ[X]) :
    IsIntBoundedSOS (d : ℤ) p ↔ IsUniBoundedSOS d p := by simp [isIntBoundedSOS_def]

@[simp] theorem isIntBoundedSOS_zero_iff (p : ℝ[X]) :
    IsIntBoundedSOS 0 p ↔ IsUniBoundedSOS 0 p := by simp [isIntBoundedSOS_def]

/-- For $d \ge 1$, `IsIntBoundedSOS ((d : ℤ) - 1) p` coincides with `IsUniBoundedSOS (d - 1) p`. -/
theorem isIntBoundedSOS_sub_one_of_pos {d : ℕ} {p : ℝ[X]} (hd : 1 ≤ d) :
    IsIntBoundedSOS ((d : ℤ) - 1) p ↔ IsUniBoundedSOS (d - 1) p := by
  rw [isIntBoundedSOS_of_nonneg (by omega), show ((d : ℤ) - 1).toNat = d - 1 by omega]

/-- For $d \ge 2$, `IsIntBoundedSOS ((d : ℤ) - 2) p` coincides with `IsUniBoundedSOS (d - 2) p`. -/
theorem isIntBoundedSOS_sub_two_of_two_le {d : ℕ} {p : ℝ[X]} (hd : 2 ≤ d) :
    IsIntBoundedSOS ((d : ℤ) - 2) p ↔ IsUniBoundedSOS (d - 2) p := by
  rw [isIntBoundedSOS_of_nonneg (by omega), show ((d : ℤ) - 2).toNat = d - 2 by omega]

@[simp] theorem IsIntBoundedSOS.zero (m : ℤ) : IsIntBoundedSOS m 0 := by
  by_cases hm : m < 0 <;> simp [isIntBoundedSOS_def, hm]

/-- One satisfies `IsIntBoundedSOS m 1` whenever $m \ge 0$. -/
theorem IsIntBoundedSOS.one {m : ℤ} (hm : 0 ≤ m) : IsIntBoundedSOS m 1 :=
  (isIntBoundedSOS_of_nonneg hm).mpr (IsUniBoundedSOS.one m.toNat)

/-- Nonnegative constants satisfy `IsIntBoundedSOS m (C c)` whenever $m \ge 0$ and $c \ge 0$. -/
theorem IsIntBoundedSOS.const_of_nonneg {m : ℤ} {c : ℝ} (hm : 0 ≤ m) (hc : 0 ≤ c) :
    IsIntBoundedSOS m (C c) :=
  (isIntBoundedSOS_of_nonneg hm).mpr (IsUniBoundedSOS.const_of_nonneg m.toNat hc)

/-- Closure of `IsIntBoundedSOS m` under addition. -/
theorem IsIntBoundedSOS.add {m : ℤ} {p q : ℝ[X]} (hp : IsIntBoundedSOS m p)
    (hq : IsIntBoundedSOS m q) : IsIntBoundedSOS m (p + q) := by
  by_cases hm : m < 0
  · rw [isIntBoundedSOS_of_neg hm] at hp hq ⊢; simp [hp, hq]
  · rw [isIntBoundedSOS_of_nonneg (not_lt.mp hm)] at hp hq ⊢; exact hp.add hq

/-- Closure of `IsIntBoundedSOS m` under nonnegative scalar multiplication. -/
theorem IsIntBoundedSOS.smul_of_nonneg {m : ℤ} {c : ℝ} {p : ℝ[X]} (hc : 0 ≤ c)
    (hp : IsIntBoundedSOS m p) : IsIntBoundedSOS m (c • p) := by
  by_cases hm : m < 0
  · rw [isIntBoundedSOS_of_neg hm] at hp ⊢; simp [hp]
  · rw [isIntBoundedSOS_of_nonneg (not_lt.mp hm)] at hp ⊢; exact hp.smul_of_nonneg hc

/-- Monotonicity of `IsIntBoundedSOS m` in $m$. -/
theorem IsIntBoundedSOS.mono {m₁ m₂ : ℤ} {p : ℝ[X]} (hm : m₁ ≤ m₂) (hp : IsIntBoundedSOS m₁ p) :
    IsIntBoundedSOS m₂ p := by
  by_cases hm₁ : m₁ < 0
  · rw [(isIntBoundedSOS_of_neg hm₁).mp hp]; exact IsIntBoundedSOS.zero m₂
  · have h0₁ : 0 ≤ m₁ := not_lt.mp hm₁
    exact (isIntBoundedSOS_of_nonneg (h0₁.trans hm)).mpr
      (((isIntBoundedSOS_of_nonneg h0₁).mp hp).mono (by omega))

/-- Global nonnegativity on $\mathbb{R}$ of any polynomial satisfying `IsIntBoundedSOS m p`. -/
theorem IsIntBoundedSOS.eval_nonneg {m : ℤ} {p : ℝ[X]} (hp : IsIntBoundedSOS m p) (x : ℝ) :
    0 ≤ p.eval x := by
  by_cases hm : m < 0
  · rw [(isIntBoundedSOS_of_neg hm).mp hp, eval_zero]
  · exact ((isIntBoundedSOS_of_nonneg (not_lt.mp hm)).mp hp).eval_nonneg x

/-- Degree bound $p.\mathrm{natDegree} \le 2 \cdot m.\mathrm{toNat}$ for $m \ge 0$. -/
theorem IsIntBoundedSOS.natDegree_le {m : ℤ} {p : ℝ[X]} (hm : 0 ≤ m) (hp : IsIntBoundedSOS m p) :
    p.natDegree ≤ 2 * m.toNat :=
  ((isIntBoundedSOS_of_nonneg hm).mp hp).natDegree_le

/-- $X^2$-factorization of `IsIntBoundedSOS m p` when $p(0) = 0$. -/
theorem IsIntBoundedSOS.exists_mul_X_sq_of_eval_zero {m : ℤ} {p : ℝ[X]}
    (hp : IsIntBoundedSOS m p) (h0 : p.eval 0 = 0) :
    ∃ pTilde, IsIntBoundedSOS (m - 1) pTilde ∧ p = pTilde * X ^ 2 := by
  by_cases hm : m ≤ 0
  · refine ⟨0, IsIntBoundedSOS.zero (m - 1), ?_⟩
    rcases lt_or_eq_of_le hm with hneg | rfl
    · simp [(isIntBoundedSOS_of_neg hneg).mp hp]
    · obtain ⟨c, _, rfl⟩ := isUniBoundedSOS_zero_iff.mp ((isIntBoundedSOS_zero_iff p).mp hp)
      rw [eval_C] at h0; simp [h0]
  · push Not at hm
    obtain ⟨u, v, hu, hv, rfl⟩ :=
      isUniBoundedSOS_iff_exists_sq_add_sq.mp ((isIntBoundedSOS_of_nonneg (by omega)).mp hp)
    rw [eval_add, eval_pow, eval_pow] at h0
    have hu0 : u.eval 0 = 0 := by nlinarith [sq_nonneg (u.eval 0), sq_nonneg (v.eval 0)]
    have hv0 : v.eval 0 = 0 := by nlinarith [sq_nonneg (u.eval 0), sq_nonneg (v.eval 0)]
    obtain ⟨u₁, hu₁_eq⟩ : X ∣ u := by simpa using dvd_iff_isRoot.mpr hu0
    obtain ⟨v₁, hv₁_eq⟩ : X ∣ v := by simpa using dvd_iff_isRoot.mpr hv0
    have hu₁_deg : u₁.natDegree ≤ (m - 1).toNat := by
      by_cases hu₁0 : u₁ = 0
      · simp [hu₁0]
      · have hdeg : u.natDegree = u₁.natDegree + 1 := by rw [hu₁_eq, natDegree_X_mul hu₁0]
        omega
    have hv₁_deg : v₁.natDegree ≤ (m - 1).toNat := by
      by_cases hv₁0 : v₁ = 0
      · simp [hv₁0]
      · have hdeg : v.natDegree = v₁.natDegree + 1 := by rw [hv₁_eq, natDegree_X_mul hv₁0]
        omega
    refine ⟨u₁ ^ 2 + v₁ ^ 2, (isIntBoundedSOS_of_nonneg (by omega)).mpr
      ((IsUniBoundedSOS.sq hu₁_deg).add (IsUniBoundedSOS.sq hv₁_deg)), ?_⟩
    rw [hu₁_eq, hv₁_eq]; ring

/-- Degree shift under multiplication by $X^2$ for `IsIntBoundedSOS`. -/
theorem IsIntBoundedSOS.mul_X_sq {m : ℤ} {pTilde : ℝ[X]} (hp : IsIntBoundedSOS (m - 1) pTilde) :
    IsIntBoundedSOS m (pTilde * X ^ 2) := by
  by_cases hm : m - 1 < 0
  · rw [(isIntBoundedSOS_of_neg hm).mp hp, zero_mul]; exact IsIntBoundedSOS.zero m
  · have hm1 : 0 ≤ m - 1 := not_lt.mp hm
    rw [isIntBoundedSOS_of_nonneg hm1] at hp
    rw [isIntBoundedSOS_of_nonneg (by omega)]
    have hmul := hp.mul (IsUniBoundedSOS.sq (by simp : (X : ℝ[X]).natDegree ≤ 1))
    rwa [show (m - 1).toNat + 1 = m.toNat by omega] at hmul

private lemma natDegree_sq_add_sq_of_ne_zero {u v : ℝ[X]} (hne : u ^ 2 + v ^ 2 ≠ 0) :
    (u ^ 2 + v ^ 2).natDegree = 2 * max u.natDegree v.natDegree := by
  by_cases hu : u = 0
  · have hv : v ≠ 0 := by rintro rfl; simp [hu] at hne
    simp [hu]
  by_cases hv : v = 0
  · simp [hv]
  have hdu : (u ^ 2).natDegree = 2 * u.natDegree := by simp
  have hdv : (v ^ 2).natDegree = 2 * v.natDegree := by simp
  rcases lt_trichotomy u.natDegree v.natDegree with hlt | heq | hgt
  · rw [max_eq_right hlt.le,
      natDegree_add_eq_right_of_natDegree_lt (by omega : (u ^ 2).natDegree < (v ^ 2).natDegree),
      hdv]
  · rw [heq, max_self]
    have hduv : (u ^ 2).natDegree = (v ^ 2).natDegree := by omega
    refine le_antisymm ((natDegree_add_le _ _).trans (by rw [hdu, hdv, heq]; simp))
      (le_natDegree_of_ne_zero ?_)
    rw [coeff_add, ← hdv, ← hduv, coeff_natDegree, hduv, coeff_natDegree,
      leadingCoeff_pow, leadingCoeff_pow]
    exact (add_pos (sq_pos_of_ne_zero (leadingCoeff_ne_zero.mpr hu))
      (sq_pos_of_ne_zero (leadingCoeff_ne_zero.mpr hv))).ne'
  · rw [max_eq_left hgt.le,
      natDegree_add_eq_left_of_natDegree_lt (by omega : (v ^ 2).natDegree < (u ^ 2).natDegree),
      hdu]

/-- Any nonzero polynomial $\sigma$ satisfying `IsUniBoundedSOS d σ` has even `natDegree` $2k$ for
some $k \le d$ with `IsUniBoundedSOS k σ`. -/
theorem even_natDegree_of_isUniBoundedSOS_ne_zero {d : ℕ} {σ : ℝ[X]}
    (hσ : IsUniBoundedSOS d σ) (hne : σ ≠ 0) :
    ∃ k ≤ d, σ.natDegree = 2 * k ∧ IsUniBoundedSOS k σ := by
  obtain ⟨u, v, hu, hv, rfl⟩ := isUniBoundedSOS_iff_exists_sq_add_sq.mp hσ
  exact ⟨max u.natDegree v.natDegree, max_le hu hv, natDegree_sq_add_sq_of_ne_zero hne,
    (IsUniBoundedSOS.sq (le_max_left _ _)).add (IsUniBoundedSOS.sq (le_max_right _ _))⟩

private lemma sum_isIntBoundedSOS {ι : Type*} (s : Finset ι) (m : ℤ) (f : ι → ℝ[X])
    (hf : ∀ i ∈ s, IsIntBoundedSOS m (f i)) : IsIntBoundedSOS m (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma isIntBoundedSOS_sub_one_of_mul_degree_le {d : ℕ} {σ g : ℝ[X]}
    (hσ : IsUniBoundedSOS d σ) (hg_deg : 1 ≤ g.natDegree)
    (hdeg : (σ * g).degree ≤ (2 * d : ℕ)) : IsIntBoundedSOS ((d : ℤ) - 1) σ := by
  by_cases hσ0 : σ = 0
  · subst hσ0; exact IsIntBoundedSOS.zero _
  · have hg0 : g ≠ 0 := by rintro rfl; simp at hg_deg
    obtain ⟨k, _, hk_deg, hk_sos⟩ := even_natDegree_of_isUniBoundedSOS_ne_zero hσ hσ0
    have hmul_deg : (σ * g).natDegree ≤ 2 * d := natDegree_le_iff_degree_le.mpr hdeg
    rw [natDegree_mul hσ0 hg0, hk_deg] at hmul_deg
    exact (isIntBoundedSOS_sub_one_of_pos (by omega)).mpr (hk_sos.mono (by omega))

/-- Exact three-multiplier characterization of $\mathcal{M}(S_\varepsilon)_{2d}$ for all
$d \in \mathbb{N}$ and $\varepsilon \in \mathbb{R}$. -/
theorem mem_truncatedQuadraticModule_univConstraintSet_iff {d : ℕ} {ε : ℝ} {p : ℝ[X]} :
    p ∈ truncatedQuadraticModule (univConstraintSet ε) d ↔
      ∃ q r s : ℝ[X], IsIntBoundedSOS d q ∧ IsIntBoundedSOS ((d : ℤ) - 1) r ∧
        IsIntBoundedSOS ((d : ℤ) - 1) s ∧
        p = q + r * (1 - X ^ 2) + s * (X + C (1 - ε) * X ^ 2) := by
  classical
  refine ⟨?_, ?_⟩
  · rintro ⟨σ₀, m, g, σ, hσ₀, hg, hσ, rfl⟩
    let A : Finset (Fin m) := Finset.univ.filter fun j ↦ g j = circleConstraintPoly
    let B : Finset (Fin m) := Finset.univ.filter fun j ↦ g j ≠ circleConstraintPoly
    have hpara_deg : 1 ≤ (parabolaConstraintPoly ε).natDegree := by
      refine le_natDegree_of_ne_zero ?_
      rw [parabolaConstraintPoly_def, coeff_add, coeff_X_one, coeff_C_mul, coeff_X_pow]; norm_num
    have hr : IsIntBoundedSOS ((d : ℤ) - 1) (∑ j ∈ A, σ j) :=
      sum_isIntBoundedSOS A _ σ fun j hj ↦
        isIntBoundedSOS_sub_one_of_mul_degree_le (hσ j).1
          (by rw [(Finset.mem_filter.mp hj).2, natDegree_circleConstraintPoly]; omega) (hσ j).2
    have hs : IsIntBoundedSOS ((d : ℤ) - 1) (∑ j ∈ B, σ j) :=
      sum_isIntBoundedSOS B _ σ fun j hj ↦
        isIntBoundedSOS_sub_one_of_mul_degree_le (hσ j).1
          (by rwa [(mem_univConstraintSet_iff.mp (hg j)).resolve_left (Finset.mem_filter.mp hj).2])
          (hσ j).2
    refine ⟨σ₀, ∑ j ∈ A, σ j, ∑ j ∈ B, σ j, (isIntBoundedSOS_natCast d σ₀).mpr hσ₀, hr, hs, ?_⟩
    have hsplit : ∑ j : Fin m, σ j * g j =
        (∑ j ∈ A, σ j * g j) + ∑ j ∈ B, σ j * g j :=
      (Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun j ↦ g j = circleConstraintPoly) (fun j ↦ σ j * g j)).symm
    have hA : ∑ j ∈ A, σ j * g j = (∑ j ∈ A, σ j) * (1 - X ^ 2) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun j hj ↦ by
        rw [(Finset.mem_filter.mp hj).2, circleConstraintPoly_def]
    have hB : ∑ j ∈ B, σ j * g j = (∑ j ∈ B, σ j) * (X + C (1 - ε) * X ^ 2) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun j hj ↦ by
        rw [(mem_univConstraintSet_iff.mp (hg j)).resolve_left (Finset.mem_filter.mp hj).2,
          parabolaConstraintPoly_def]
    rw [hsplit, hA, hB, add_assoc]
  · rintro ⟨q, r, s, hq, hr, hs, rfl⟩
    refine ⟨q, 2, ![circleConstraintPoly, parabolaConstraintPoly ε], ![r, s],
      (isIntBoundedSOS_natCast d q).mp hq, Fin.forall_fin_two.mpr ⟨by simp, by simp⟩, ?_, ?_⟩
    · rcases Nat.eq_zero_or_pos d with rfl | hd
      · have hr0 : r = 0 := (isIntBoundedSOS_of_neg (by omega : ((0 : ℕ) : ℤ) - 1 < 0)).mp hr
        have hs0 : s = 0 := (isIntBoundedSOS_of_neg (by omega : ((0 : ℕ) : ℤ) - 1 < 0)).mp hs
        exact Fin.forall_fin_two.mpr ⟨by simp [hr0], by simp [hs0]⟩
      · have hr' : IsUniBoundedSOS (d - 1) r := (isIntBoundedSOS_sub_one_of_pos hd).mp hr
        have hs' : IsUniBoundedSOS (d - 1) s := (isIntBoundedSOS_sub_one_of_pos hd).mp hs
        refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
        · dsimp only [Matrix.cons_val_zero]
          refine ⟨hr'.mono (Nat.sub_le d 1),
            natDegree_le_iff_degree_le.mp (natDegree_mul_le.trans ?_)⟩
          have hrd := hr'.natDegree_le
          rw [natDegree_circleConstraintPoly]; omega
        · dsimp only [Matrix.cons_val_one, Matrix.cons_val_zero]
          refine ⟨hs'.mono (Nat.sub_le d 1),
            natDegree_le_iff_degree_le.mp (natDegree_mul_le.trans ?_)⟩
          have hsd := hs'.natDegree_le
          have hpd := natDegree_parabolaConstraintPoly_le ε
          omega
    · simp [Fin.sum_univ_two, circleConstraintPoly_def, parabolaConstraintPoly_def, add_assoc]

/-- Truncated Riesz linear functional $\ell_y : \mathbb{R}[X] \to_{\mathbb{R}} \mathbb{R}$. -/
noncomputable def rieszFunctional (d : ℕ) (y : Fin (2 * d + 1) → ℝ) : ℝ[X] →ₗ[ℝ] ℝ where
  toFun p := ∑ a : Fin (2 * d + 1), p.coeff a.1 * y a
  map_add' p q := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' c p := by simp [mul_assoc, Finset.mul_sum]

lemma rieszFunctional_def (d : ℕ) (y : Fin (2 * d + 1) → ℝ) : rieszFunctional d y =
    { toFun := fun p ↦ ∑ a : Fin (2 * d + 1), p.coeff a.1 * y a
      map_add' := fun p q ↦ by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c p ↦ by simp [mul_assoc, Finset.mul_sum] } := rfl

theorem rieszFunctional_apply (d : ℕ) (y : Fin (2 * d + 1) → ℝ) (p : ℝ[X]) :
    rieszFunctional d y p = ∑ a : Fin (2 * d + 1), p.coeff a.1 * y a := rfl

@[simp, grind =] theorem rieszFunctional_one (d : ℕ) (y : Fin (2 * d + 1) → ℝ) :
    rieszFunctional d y 1 = y 0 := by
  rw [rieszFunctional_apply]
  have hEq : ∀ a : Fin (2 * d + 1), (1 : ℝ[X]).coeff a.1 * y a = if a = 0 then y 0 else 0 := by
    intro a; rw [coeff_one]
    by_cases ha : a = 0
    · subst ha; simp
    · simp [ha, show a.1 ≠ 0 from fun h ↦ ha (Fin.ext h)]
  simp [hEq]

@[simp, grind =] theorem rieszFunctional_C (d : ℕ) (y : Fin (2 * d + 1) → ℝ) (c : ℝ) :
    rieszFunctional d y (C c) = c * y 0 := by
  have hC : (C c : ℝ[X]) = c • (1 : ℝ[X]) := by rw [smul_eq_C_mul, mul_one]
  rw [hC, map_smul, rieszFunctional_one, smul_eq_mul]

/-- Truncated Dirac moment vector $(1, x, x^2, \dots, x^{2d}) \in \mathbb{R}^{2d+1}$ at $x$. -/
def pointMomentVec (d : ℕ) (x : ℝ) : Fin (2 * d + 1) → ℝ := fun a ↦ x ^ a.1

lemma pointMomentVec_def (d : ℕ) (x : ℝ) : pointMomentVec d x = fun a ↦ x ^ a.1 := rfl

@[simp, grind =] theorem pointMomentVec_apply (d : ℕ) (x : ℝ) (a : Fin (2 * d + 1)) :
    pointMomentVec d x a = x ^ a.1 := rfl

/-- Evaluating `rieszFunctional d (pointMomentVec d x)` on $p$ with $\deg p \le 2d$ gives $p(x)$. -/
theorem rieszFunctional_pointMomentVec {d : ℕ} {x : ℝ} {p : ℝ[X]} (hp : p.natDegree ≤ 2 * d) :
    rieszFunctional d (pointMomentVec d x) p = p.eval x := by
  rw [rieszFunctional_apply, eval_eq_sum_range' (Nat.lt_succ_of_le hp) x,
    ← Fin.sum_univ_eq_sum_range]
  rfl

/-- Feasible set of the order-$d$ primal moment relaxation of the univariate parabolic POP. -/
def momFeasibleSet (d : ℕ) (ε : ℝ) : Set (Fin (2 * d + 1) → ℝ) :=
  {y | (∀ p, IsIntBoundedSOS d p → 0 ≤ rieszFunctional d y p) ∧
    (∀ p, IsIntBoundedSOS ((d : ℤ) - 1) p → 0 ≤ rieszFunctional d y ((1 - X ^ 2) * p)) ∧
    (∀ p, IsIntBoundedSOS ((d : ℤ) - 1) p →
      0 ≤ rieszFunctional d y ((X + C (1 - ε) * X ^ 2) * p)) ∧
    rieszFunctional d y 1 = 1}

lemma momFeasibleSet_def (d : ℕ) (ε : ℝ) : momFeasibleSet d ε =
    {y | (∀ p, IsIntBoundedSOS d p → 0 ≤ rieszFunctional d y p) ∧
      (∀ p, IsIntBoundedSOS ((d : ℤ) - 1) p → 0 ≤ rieszFunctional d y ((1 - X ^ 2) * p)) ∧
      (∀ p, IsIntBoundedSOS ((d : ℤ) - 1) p →
        0 ≤ rieszFunctional d y ((X + C (1 - ε) * X ^ 2) * p)) ∧
      rieszFunctional d y 1 = 1} := rfl

@[simp, grind =] theorem mem_momFeasibleSet_iff {d : ℕ} {ε : ℝ} {y : Fin (2 * d + 1) → ℝ} :
    y ∈ momFeasibleSet d ε ↔
      (∀ p, IsIntBoundedSOS d p → 0 ≤ rieszFunctional d y p) ∧
        (∀ p, IsIntBoundedSOS ((d : ℤ) - 1) p → 0 ≤ rieszFunctional d y ((1 - X ^ 2) * p)) ∧
        (∀ p, IsIntBoundedSOS ((d : ℤ) - 1) p →
          0 ≤ rieszFunctional d y ((X + C (1 - ε) * X ^ 2) * p)) ∧
        rieszFunctional d y 1 = 1 := Iff.rfl

/-- Optimal value $\mathrm{mom}_d(\varepsilon)$ of the order-$d$ primal moment relaxation. -/
noncomputable def momVal (d : ℕ) (ε : ℝ) : ℝ :=
  sInf ((fun y ↦ rieszFunctional d y X) '' momFeasibleSet d ε)

lemma momVal_def (d : ℕ) (ε : ℝ) :
    momVal d ε = sInf ((fun y ↦ rieszFunctional d y X) '' momFeasibleSet d ε) := rfl

/-- Feasible set of the order-$d$ dual sum-of-squares relaxation of the univariate parabolic POP. -/
def sosFeasibleSet (d : ℕ) (ε : ℝ) : Set (ℝ[X] × ℝ[X] × ℝ[X] × ℝ) :=
  {t | IsIntBoundedSOS d t.1 ∧ IsIntBoundedSOS ((d : ℤ) - 1) t.2.1 ∧
    IsIntBoundedSOS ((d : ℤ) - 1) t.2.2.1 ∧
    X - C t.2.2.2 = t.1 + t.2.1 * (1 - X ^ 2) + t.2.2.1 * (X + C (1 - ε) * X ^ 2)}

lemma sosFeasibleSet_def (d : ℕ) (ε : ℝ) : sosFeasibleSet d ε =
    {t | IsIntBoundedSOS d t.1 ∧ IsIntBoundedSOS ((d : ℤ) - 1) t.2.1 ∧
      IsIntBoundedSOS ((d : ℤ) - 1) t.2.2.1 ∧
      X - C t.2.2.2 = t.1 + t.2.1 * (1 - X ^ 2) + t.2.2.1 * (X + C (1 - ε) * X ^ 2)} := rfl

@[simp, grind =] theorem mem_sosFeasibleSet_iff {d : ℕ} {ε : ℝ} {t : ℝ[X] × ℝ[X] × ℝ[X] × ℝ} :
    t ∈ sosFeasibleSet d ε ↔ IsIntBoundedSOS d t.1 ∧ IsIntBoundedSOS ((d : ℤ) - 1) t.2.1 ∧
      IsIntBoundedSOS ((d : ℤ) - 1) t.2.2.1 ∧
      X - C t.2.2.2 = t.1 + t.2.1 * (1 - X ^ 2) + t.2.2.1 * (X + C (1 - ε) * X ^ 2) := Iff.rfl

/-- Value-bounded dual feasible slice $\{(q, r, s, v) \in \mathrm{sosFeasibleSet}(d, \varepsilon) :
v \in [-1, 0]\}$. -/
def sosFeasibleSlice (d : ℕ) (ε : ℝ) : Set (ℝ[X] × ℝ[X] × ℝ[X] × ℝ) :=
  {t ∈ sosFeasibleSet d ε | t.2.2.2 ∈ Set.Icc (-1) 0}

lemma sosFeasibleSlice_def (d : ℕ) (ε : ℝ) :
    sosFeasibleSlice d ε = {t ∈ sosFeasibleSet d ε | t.2.2.2 ∈ Set.Icc (-1) 0} := rfl

@[simp, grind =] theorem mem_sosFeasibleSlice_iff {d : ℕ} {ε : ℝ} {t : ℝ[X] × ℝ[X] × ℝ[X] × ℝ} :
    t ∈ sosFeasibleSlice d ε ↔ t ∈ sosFeasibleSet d ε ∧ t.2.2.2 ∈ Set.Icc (-1) 0 := Iff.rfl

/-- Optimal value $\mathrm{sos}_d(\varepsilon)$ of the order-$d$ dual sum-of-squares relaxation. -/
noncomputable def sosVal (d : ℕ) (ε : ℝ) : ℝ := sSup ((fun t ↦ t.2.2.2) '' sosFeasibleSet d ε)

lemma sosVal_def (d : ℕ) (ε : ℝ) : sosVal d ε = sSup ((fun t ↦ t.2.2.2) '' sosFeasibleSet d ε) :=
  rfl

/-- Hierarchy relaxation value $v_d(\varepsilon) := \mathrm{sos}_d(\varepsilon)$. -/
noncomputable def relaxationVal (d : ℕ) (ε : ℝ) : ℝ := sosVal d ε

lemma relaxationVal_def (d : ℕ) (ε : ℝ) : relaxationVal d ε = sosVal d ε := rfl

/-- Exactness predicate for the order-$d$ moment–SOS relaxation:
$v_d(\varepsilon) = v^\star(\varepsilon)$. -/
def IsExactRelaxation (d : ℕ) (ε : ℝ) : Prop := relaxationVal d ε = univOptVal ε

lemma isExactRelaxation_def (d : ℕ) (ε : ℝ) :
    IsExactRelaxation d ε = (relaxationVal d ε = univOptVal ε) := rfl

theorem isExactRelaxation_iff {d : ℕ} {ε : ℝ} :
    IsExactRelaxation d ε ↔ relaxationVal d ε = univOptVal ε := Iff.rfl

/-- Explicit feasible tuple $(\tfrac{1}{2}(1 + X)^2, \tfrac{1}{2}, 0, -1)$ in `sosFeasibleSet d ε`
for $d \ge 1$. -/
theorem mem_sosFeasibleSet_neg_one {d : ℕ} (hd : 1 ≤ d) (ε : ℝ) :
    ((1 / 2 : ℝ) • (1 + X : ℝ[X]) ^ 2, C (1 / 2 : ℝ), (0 : ℝ[X]), (-1 : ℝ)) ∈
      sosFeasibleSet d ε := by
  rw [mem_sosFeasibleSet_iff]
  refine ⟨?_, IsIntBoundedSOS.const_of_nonneg (by omega) (by norm_num), IsIntBoundedSOS.zero _, ?_⟩
  · rw [isIntBoundedSOS_natCast]
    exact (IsUniBoundedSOS.sq ((by compute_degree : (1 + X : ℝ[X]).natDegree ≤ 1).trans hd))
      |>.smul_of_nonneg (by norm_num)
  · have hsq : (1 + X : ℝ[X]) ^ 2 + (1 - X ^ 2) = (2 : ℝ) • (X - C (-1)) := by
      simp only [Algebra.smul_def, map_ofNat, map_neg, map_one]; ring
    rw [zero_mul, add_zero, ← smul_eq_C_mul, ← smul_add, hsq, smul_smul]; norm_num

/-- Nonemptiness of `sosFeasibleSet d ε` for $d \ge 1$. -/
theorem sosFeasibleSet_nonempty {d : ℕ} (hd : 1 ≤ d) (ε : ℝ) : (sosFeasibleSet d ε).Nonempty :=
  ⟨((1 / 2 : ℝ) • (1 + X) ^ 2, C (1 / 2), 0, -1), mem_sosFeasibleSet_neg_one hd ε⟩

/-- At order $d = 0$, no linear polynomial $X - C(v)$ belongs to $\mathcal{M}(S_\varepsilon)_0$. -/
theorem not_mem_truncatedQuadraticModule_zero_X_sub_C (ε v : ℝ) :
    X - C v ∉ truncatedQuadraticModule (univConstraintSet ε) 0 := by
  intro hmem
  have hdeg := natDegree_le_of_mem_truncatedQuadraticModule hmem
  have hpos : 1 ≤ (X - C v).natDegree := le_natDegree_of_ne_zero (by simp)
  omega

/-- Every $x \in K(S_\varepsilon)$ induces `pointMomentVec d x ∈ momFeasibleSet d ε`. -/
theorem pointMomentVec_mem_momFeasibleSet {d : ℕ} {ε x : ℝ} (hx : x ∈ univFeasibleSet ε) :
    pointMomentVec d x ∈ momFeasibleSet d ε := by
  rcases mem_univFeasibleSet_iff.mp hx with ⟨hcirc, hpara⟩
  rw [mem_momFeasibleSet_iff]
  refine ⟨?_, ?_, ?_, by simp⟩
  · intro p hp
    rw [rieszFunctional_pointMomentVec (((isIntBoundedSOS_natCast d p).mp hp).natDegree_le)]
    exact hp.eval_nonneg x
  · intro p hp
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · rw [(isIntBoundedSOS_of_neg (by omega : ((0 : ℕ) : ℤ) - 1 < 0)).mp hp, mul_zero, map_zero]
    · have hp' : IsUniBoundedSOS (d - 1) p := (isIntBoundedSOS_sub_one_of_pos hd).mp hp
      have hdeg : ((1 - X ^ 2) * p).natDegree ≤ 2 * d := natDegree_mul_le.trans (by
        have h1 : (1 - X ^ 2 : ℝ[X]).natDegree = 2 := by compute_degree!
        have hp_deg := hp'.natDegree_le; omega)
      rw [rieszFunctional_pointMomentVec hdeg, eval_mul]
      exact mul_nonneg (by simpa using hcirc) (hp'.eval_nonneg x)
  · intro p hp
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · rw [(isIntBoundedSOS_of_neg (by omega : ((0 : ℕ) : ℤ) - 1 < 0)).mp hp, mul_zero, map_zero]
    · have hp' : IsUniBoundedSOS (d - 1) p := (isIntBoundedSOS_sub_one_of_pos hd).mp hp
      have hdeg : ((X + C (1 - ε) * X ^ 2) * p).natDegree ≤ 2 * d := natDegree_mul_le.trans (by
        have h1 : (X + C (1 - ε) * X ^ 2).natDegree ≤ 2 := by compute_degree
        have hp_deg := hp'.natDegree_le; omega)
      rw [rieszFunctional_pointMomentVec hdeg, eval_mul]
      exact mul_nonneg (by simpa using hpara) (hp'.eval_nonneg x)

/-- Nonemptiness of `momFeasibleSet d ε` for every $d$ and $\varepsilon$. -/
theorem momFeasibleSet_nonempty (d : ℕ) (ε : ℝ) : (momFeasibleSet d ε).Nonempty :=
  ⟨pointMomentVec d 0, pointMomentVec_mem_momFeasibleSet (zero_mem_univFeasibleSet ε)⟩

/-- Pointwise weak duality between `sosFeasibleSet d ε` and `momFeasibleSet d ε`. -/
theorem le_rieszFunctional_X_of_mem_sosFeasibleSet {d : ℕ} {ε : ℝ}
    {t : ℝ[X] × ℝ[X] × ℝ[X] × ℝ} (ht : t ∈ sosFeasibleSet d ε)
    {y : Fin (2 * d + 1) → ℝ} (hy : y ∈ momFeasibleSet d ε) :
    t.2.2.2 ≤ rieszFunctional d y X := by
  rcases ht with ⟨hq, hr, hs, hEq⟩
  rcases hy with ⟨hyq, hyr, hys, hy1⟩
  have hy0 : y 0 = 1 := by simpa using hy1
  have hlhs : rieszFunctional d y (X - C t.2.2.2) = rieszFunctional d y X - t.2.2.2 := by
    rw [map_sub, rieszFunctional_C, hy0, mul_one]
  have hrhs : 0 ≤ rieszFunctional d y
      (t.1 + t.2.1 * (1 - X ^ 2) + t.2.2.1 * (X + C (1 - ε) * X ^ 2)) := by
    rw [map_add, map_add, mul_comm t.2.1, mul_comm t.2.2.1]
    exact add_nonneg (add_nonneg (hyq t.1 hq) (hyr t.2.1 hr)) (hys t.2.2.1 hs)
  rw [hEq] at hlhs; linarith

/-- Upper boundedness of the dual objective on `sosFeasibleSet d ε` for $d \ge 1$. -/
theorem bddAbove_sosFeasibleSet {d : ℕ} (hd : 1 ≤ d) (ε : ℝ) :
    BddAbove ((fun t ↦ t.2.2.2) '' sosFeasibleSet d ε) := by
  refine ⟨0, fun v ⟨t, ht, hv⟩ ↦ hv ▸ ?_⟩
  have hle := le_rieszFunctional_X_of_mem_sosFeasibleSet ht
    (pointMomentVec_mem_momFeasibleSet (zero_mem_univFeasibleSet ε))
  have hX : (X : ℝ[X]).natDegree ≤ 2 * d := by rw [natDegree_X]; omega
  rwa [rieszFunctional_pointMomentVec hX, eval_X] at hle

/-- Lower boundedness of the primal objective on `momFeasibleSet d ε` for $d \ge 1$. -/
theorem bddBelow_momFeasibleSet {d : ℕ} (hd : 1 ≤ d) (ε : ℝ) :
    BddBelow ((fun y ↦ rieszFunctional d y X) '' momFeasibleSet d ε) :=
  ⟨-1, fun _ ⟨_, hy, hw⟩ ↦ hw ▸ le_rieszFunctional_X_of_mem_sosFeasibleSet
    (mem_sosFeasibleSet_neg_one hd ε) hy⟩

/-- For $d \ge 1$, $-1 \le \mathrm{sos}_d(\varepsilon)$. -/
theorem neg_one_le_sosVal {d : ℕ} (hd : 1 ≤ d) (ε : ℝ) : -1 ≤ sosVal d ε :=
  sosVal_def d ε ▸ le_csSup (bddAbove_sosFeasibleSet hd ε)
    ⟨((1 / 2 : ℝ) • (1 + X) ^ 2, C (1 / 2), 0, -1), mem_sosFeasibleSet_neg_one hd ε, rfl⟩

/-- Weak duality $\mathrm{sos}_d(\varepsilon) \le \mathrm{mom}_d(\varepsilon)$ for $d \ge 1$. -/
theorem sosVal_le_momVal {d : ℕ} (hd : 1 ≤ d) (ε : ℝ) : sosVal d ε ≤ momVal d ε := by
  rw [sosVal_def, momVal_def]
  refine csSup_le ((sosFeasibleSet_nonempty hd ε).image _) fun _ ⟨t, ht, hEq⟩ ↦ hEq ▸ ?_
  exact le_csInf ((momFeasibleSet_nonempty d ε).image _) fun _ ⟨y, hy, hEq'⟩ ↦
    hEq' ▸ le_rieszFunctional_X_of_mem_sosFeasibleSet ht hy

/-- Primal relaxation lower bound $\mathrm{mom}_d(\varepsilon) \le v^\star(\varepsilon)$ for
$d \ge 1$. -/
theorem momVal_le_univOptVal {d : ℕ} (hd : 1 ≤ d) (ε : ℝ) : momVal d ε ≤ univOptVal ε := by
  rw [univOptVal_def]
  refine le_csInf ⟨0, zero_mem_univFeasibleSet ε⟩ fun x hx ↦ ?_
  rw [momVal_def]
  have hX : (X : ℝ[X]).natDegree ≤ 2 * d := by rw [natDegree_X]; omega
  exact (csInf_le (bddBelow_momFeasibleSet hd ε)
    ⟨pointMomentVec d x, pointMomentVec_mem_momFeasibleSet hx, rfl⟩).trans_eq
    (by dsimp only; rw [rieszFunctional_pointMomentVec hX, eval_X])

/-- Dual relaxation lower bound $\mathrm{sos}_d(\varepsilon) \le v^\star(\varepsilon)$ for
$d \ge 1$. -/
theorem sosVal_le_univOptVal {d : ℕ} (hd : 1 ≤ d) (ε : ℝ) : sosVal d ε ≤ univOptVal ε :=
  (sosVal_le_momVal hd ε).trans (momVal_le_univOptVal hd ε)

/-- Monotonicity of `sosFeasibleSet d ε` in `d`. -/
theorem sosFeasibleSet_mono {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) (ε : ℝ) :
    sosFeasibleSet d₁ ε ⊆ sosFeasibleSet d₂ ε :=
  fun _ ⟨hq, hr, hs, hEq⟩ ↦ ⟨hq.mono (by omega), hr.mono (by omega), hs.mono (by omega), hEq⟩

/-- Monotonicity of $\mathrm{sos}_d(\varepsilon)$ for $1 \le d_1 \le d_2$. -/
theorem sosVal_mono {d₁ d₂ : ℕ} (hd₁ : 1 ≤ d₁) (hd : d₁ ≤ d₂) (ε : ℝ) :
    sosVal d₁ ε ≤ sosVal d₂ ε := by
  rw [sosVal_def, sosVal_def]
  exact csSup_le_csSup (bddAbove_sosFeasibleSet (hd₁.trans hd) ε)
    ((sosFeasibleSet_nonempty hd₁ ε).image _) (Set.image_mono (sosFeasibleSet_mono hd ε))

/-- For $d \ge 1$ and $\varepsilon \in [0, 1]$, `relaxationVal d ε ∈ Set.Icc (-1) 0`. -/
theorem relaxationVal_mem_Icc {d : ℕ} (hd : 1 ≤ d) {ε : ℝ} (hε : ε ∈ Set.Icc 0 1) :
    relaxationVal d ε ∈ Set.Icc (-1) 0 := by
  rw [relaxationVal_def, Set.mem_Icc]
  refine ⟨neg_one_le_sosVal hd ε, (sosVal_le_univOptVal hd ε).trans ?_⟩
  rcases eq_or_lt_of_le hε.1 with rfl | hpos
  · rw [univOptVal_zero]; norm_num
  · rw [univOptVal_def, univFeasibleSet_eq_Icc ⟨hpos, hε.2⟩, csInf_Icc zero_le_one]

/-- Nonemptiness of `sosFeasibleSlice d ε` for $d \ge 1$. -/
theorem sosFeasibleSlice_nonempty {d : ℕ} (hd : 1 ≤ d) (ε : ℝ) :
    (sosFeasibleSlice d ε).Nonempty :=
  ⟨((1 / 2 : ℝ) • (1 + X) ^ 2, C (1 / 2), 0, -1), mem_sosFeasibleSet_neg_one hd ε, by norm_num⟩

/-- For $d \ge 1$, restricting the supremum to `sosFeasibleSlice d ε` preserves `sosVal d ε`. -/
theorem sosVal_eq_sSup_sosFeasibleSlice {d : ℕ} (hd : 1 ≤ d) (ε : ℝ) :
    sosVal d ε = sSup ((fun t ↦ t.2.2.2) '' sosFeasibleSlice d ε) := by
  have hsub : sosFeasibleSlice d ε ⊆ sosFeasibleSet d ε := fun _ ht ↦ ht.1
  have hbdd_slice : BddAbove ((fun t ↦ t.2.2.2) '' sosFeasibleSlice d ε) :=
    (bddAbove_sosFeasibleSet hd ε).mono (Set.image_mono hsub)
  refine le_antisymm ?_ (sosVal_def d ε ▸ csSup_le_csSup (bddAbove_sosFeasibleSet hd ε)
    ((sosFeasibleSlice_nonempty hd ε).image _) (Set.image_mono hsub))
  rw [sosVal_def]
  refine csSup_le ((sosFeasibleSet_nonempty hd ε).image _) ?_
  rintro _ ⟨t, ht, rfl⟩
  by_cases hge : -1 ≤ t.2.2.2
  · have hX : (X : ℝ[X]).natDegree ≤ 2 * d := by rw [natDegree_X]; omega
    have hle := le_rieszFunctional_X_of_mem_sosFeasibleSet ht
      (pointMomentVec_mem_momFeasibleSet (zero_mem_univFeasibleSet ε))
    rw [rieszFunctional_pointMomentVec hX, eval_X] at hle
    exact le_csSup hbdd_slice ⟨t, ⟨ht, hge, hle⟩, rfl⟩
  · push Not at hge
    exact hge.le.trans (le_csSup hbdd_slice ⟨((1 / 2 : ℝ) • (1 + X) ^ 2, C (1 / 2), 0, -1),
      ⟨mem_sosFeasibleSet_neg_one hd ε, by norm_num⟩, rfl⟩)

/-- Attainment of $v^\star(\varepsilon)$ in `sosFeasibleSet d ε` implies `IsExactRelaxation d ε`. -/
theorem isExactRelaxation_of_mem_sosFeasibleSet {d : ℕ} (hd : 1 ≤ d) {ε : ℝ} {q r s : ℝ[X]}
    (hmem : (q, r, s, univOptVal ε) ∈ sosFeasibleSet d ε) : IsExactRelaxation d ε := by
  rw [isExactRelaxation_iff, relaxationVal_def]
  exact le_antisymm (sosVal_le_univOptVal hd ε)
    (sosVal_def d ε ▸ le_csSup (bddAbove_sosFeasibleSet hd ε) ⟨(q, r, s, univOptVal ε), hmem, rfl⟩)

/-- Feasible set of the step-threshold optimization problem defining $\varepsilon_d$. -/
def stepFeasibleSet (d : ℕ) : Set (ℝ × ℝ[X] × ℝ[X] × ℝ[X]) :=
  {t | t.1 ∈ Set.Icc 0 1 ∧ IsIntBoundedSOS d t.2.1 ∧
    IsIntBoundedSOS ((d : ℤ) - 1) t.2.2.1 ∧ IsIntBoundedSOS ((d : ℤ) - 1) t.2.2.2 ∧
    X = t.2.1 + t.2.2.1 * (1 - X ^ 2) + t.2.2.2 * (X + C (1 - t.1) * X ^ 2)}

lemma stepFeasibleSet_def (d : ℕ) : stepFeasibleSet d =
    {t | t.1 ∈ Set.Icc 0 1 ∧ IsIntBoundedSOS d t.2.1 ∧
      IsIntBoundedSOS ((d : ℤ) - 1) t.2.2.1 ∧ IsIntBoundedSOS ((d : ℤ) - 1) t.2.2.2 ∧
      X = t.2.1 + t.2.2.1 * (1 - X ^ 2) + t.2.2.2 * (X + C (1 - t.1) * X ^ 2)} := rfl

@[simp, grind =] theorem mem_stepFeasibleSet_iff {d : ℕ} {t : ℝ × ℝ[X] × ℝ[X] × ℝ[X]} :
    t ∈ stepFeasibleSet d ↔ t.1 ∈ Set.Icc 0 1 ∧ IsIntBoundedSOS d t.2.1 ∧
      IsIntBoundedSOS ((d : ℤ) - 1) t.2.2.1 ∧ IsIntBoundedSOS ((d : ℤ) - 1) t.2.2.2 ∧
      X = t.2.1 + t.2.2.1 * (1 - X ^ 2) + t.2.2.2 * (X + C (1 - t.1) * X ^ 2) := Iff.rfl

/-- Exactness step threshold $\varepsilon_d$ of the order-$d$ relaxation. -/
noncomputable def stepThreshold (d : ℕ) : ℝ := sInf ((fun t ↦ t.1) '' stepFeasibleSet d)

lemma stepThreshold_def (d : ℕ) : stepThreshold d = sInf ((fun t ↦ t.1) '' stepFeasibleSet d) :=
  rfl

/-- Reduced exact SOS certificate set $\mathcal{M}^\star(S_\varepsilon)_{2d}$. -/
noncomputable def reducedExactSet (d : ℕ) (ε : ℝ) : Set (ℝ[X] × ℝ[X] × ℝ[X]) :=
  {t | IsIntBoundedSOS ((d : ℤ) - 1) t.1 ∧ IsIntBoundedSOS ((d : ℤ) - 2) t.2.1 ∧
    IsIntBoundedSOS ((d : ℤ) - 1) t.2.2 ∧
    X - C (univOptVal ε) =
      t.1 * X ^ 2 + t.2.1 * X ^ 2 * (1 - X ^ 2) + t.2.2 * (X + C (1 - ε) * X ^ 2)}

lemma reducedExactSet_def (d : ℕ) (ε : ℝ) : reducedExactSet d ε =
    {t | IsIntBoundedSOS ((d : ℤ) - 1) t.1 ∧ IsIntBoundedSOS ((d : ℤ) - 2) t.2.1 ∧
      IsIntBoundedSOS ((d : ℤ) - 1) t.2.2 ∧
      X - C (univOptVal ε) =
        t.1 * X ^ 2 + t.2.1 * X ^ 2 * (1 - X ^ 2) + t.2.2 * (X + C (1 - ε) * X ^ 2)} := rfl

@[simp, grind =] theorem mem_reducedExactSet_iff {d : ℕ} {ε : ℝ} {t : ℝ[X] × ℝ[X] × ℝ[X]} :
    t ∈ reducedExactSet d ε ↔ IsIntBoundedSOS ((d : ℤ) - 1) t.1 ∧
      IsIntBoundedSOS ((d : ℤ) - 2) t.2.1 ∧ IsIntBoundedSOS ((d : ℤ) - 1) t.2.2 ∧
      X - C (univOptVal ε) =
        t.1 * X ^ 2 + t.2.1 * X ^ 2 * (1 - X ^ 2) + t.2.2 * (X + C (1 - ε) * X ^ 2) := Iff.rfl

private lemma coeff_one_mul_X_sq (f : ℝ[X]) : (f * X ^ 2).coeff 1 = 0 := by
  rw [show f * X ^ 2 = f * X * X by ring, coeff_mul_X, coeff_mul_X_zero]

/-- Every certificate $(\tilde{q}, \tilde{r}, s) \in \mathcal{M}^\star(S_\varepsilon)_{2d}$ forces
$\varepsilon > 0$ and $s(0) = 1$. -/
theorem pos_and_eval_zero_eq_one_of_mem_reducedExactSet {d : ℕ} {ε : ℝ}
    {qTilde rTilde s : ℝ[X]} (h : (qTilde, rTilde, s) ∈ reducedExactSet d ε) :
    0 < ε ∧ s.eval 0 = 1 := by
  rcases h with ⟨_, _, _, hEq⟩
  have heval0 := congr_arg (fun p : ℝ[X] ↦ p.eval 0) hEq
  simp only [eval_sub, eval_X, eval_C, eval_add, eval_mul, eval_pow, eval_one,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero, zero_sub] at heval0
  have hpos : 0 < ε := by
    by_contra hle; rw [univOptVal_eq_neg_one (not_lt.mp hle)] at heval0; norm_num at heval0
  refine ⟨hpos, ?_⟩
  have hc1 := congr_arg (fun p : ℝ[X] ↦ p.coeff 1) hEq
  have hrw : qTilde * X ^ 2 + rTilde * X ^ 2 * (1 - X ^ 2) + s * (X + C (1 - ε) * X ^ 2) =
      qTilde * X ^ 2 + (rTilde * (1 - X ^ 2)) * X ^ 2 + s * X + (s * C (1 - ε)) * X ^ 2 := by
    ring
  rw [hrw, coeff_sub, coeff_X_one, coeff_C_of_ne_zero one_ne_zero, sub_zero,
    coeff_add, coeff_add, coeff_add, coeff_one_mul_X_sq, coeff_one_mul_X_sq,
    coeff_one_mul_X_sq, coeff_mul_X, coeff_zero_eq_eval_zero] at hc1
  linarith

/-- Every reduced certificate in `reducedExactSet d ε` lifts to `sosFeasibleSet d ε`. -/
theorem mem_sosFeasibleSet_of_mem_reducedExactSet {d : ℕ} {ε : ℝ} {qTilde rTilde s : ℝ[X]}
    (h : (qTilde, rTilde, s) ∈ reducedExactSet d ε) :
    (qTilde * X ^ 2, rTilde * X ^ 2, s, univOptVal ε) ∈ sosFeasibleSet d ε := by
  rcases h with ⟨hq, hr, hs, hEq⟩
  have hr' : IsIntBoundedSOS (((d : ℤ) - 1) - 1) rTilde := by
    rwa [show ((d : ℤ) - 1) - 1 = (d : ℤ) - 2 by ring]
  exact ⟨hq.mul_X_sq, hr'.mul_X_sq, hs, hEq⟩

/-- Equivalence between `stepFeasibleSet d` fibers and nonemptiness of `reducedExactSet d ε` for
$d \ge 1$. -/
theorem exists_mem_stepFeasibleSet_iff_reducedExactSet_nonempty {d : ℕ} (hd : 1 ≤ d) {ε : ℝ} :
    (∃ q r s, (ε, q, r, s) ∈ stepFeasibleSet d) ↔
      ε ∈ Set.Icc 0 1 ∧ (reducedExactSet d ε).Nonempty := by
  refine ⟨?_, ?_⟩
  · rintro ⟨q, r, s, hε, hq, hr, hs, hEq⟩
    have hpos : 0 < ε := by
      rcases eq_or_lt_of_le hε.1 with rfl | hpos
      · exfalso
        have hev := congr_arg (fun p : ℝ[X] ↦ p.eval (-1)) hEq
        simp only [sub_zero, map_one, one_mul, eval_X, eval_add, eval_mul, eval_sub, eval_one,
          eval_pow] at hev
        nlinarith [hq.eval_nonneg (-1)]
      · exact hpos
    have hev0 := congr_arg (fun p : ℝ[X] ↦ p.eval 0) hEq
    simp only [eval_X, eval_add, eval_mul, eval_sub, eval_one, eval_pow, eval_C,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, mul_one,
      mul_zero, add_zero] at hev0
    have hq0 : q.eval 0 = 0 := by nlinarith [hq.eval_nonneg 0, hr.eval_nonneg 0]
    have hr0 : r.eval 0 = 0 := by nlinarith [hq.eval_nonneg 0, hr.eval_nonneg 0]
    obtain ⟨qTilde, hqTilde, rfl⟩ := hq.exists_mul_X_sq_of_eval_zero hq0
    have hr_int : IsIntBoundedSOS ((d - 1 : ℕ) : ℤ) r :=
      (isIntBoundedSOS_natCast _ r).mpr ((isIntBoundedSOS_sub_one_of_pos hd).mp hr)
    obtain ⟨rTilde, hrTilde, rfl⟩ := hr_int.exists_mul_X_sq_of_eval_zero hr0
    have hrTilde' : IsIntBoundedSOS ((d : ℤ) - 2) rTilde := by
      rwa [← show ((d - 1 : ℕ) : ℤ) - 1 = (d : ℤ) - 2 by omega]
    refine ⟨hε, ⟨(qTilde, rTilde, s), hqTilde, hrTilde', hs, ?_⟩⟩
    rw [univOptVal_eq_zero hpos, map_zero, sub_zero]; exact hEq
  · rintro ⟨hε, ⟨⟨qTilde, rTilde, s⟩, hmem⟩⟩
    obtain ⟨hpos, _⟩ := pos_and_eval_zero_eq_one_of_mem_reducedExactSet hmem
    have hsos := mem_sosFeasibleSet_of_mem_reducedExactSet hmem
    rw [mem_sosFeasibleSet_iff, univOptVal_eq_zero hpos, map_zero, sub_zero] at hsos
    exact ⟨qTilde * X ^ 2, rTilde * X ^ 2, s, hε, hsos.1, hsos.2.1, hsos.2.2.1, hsos.2.2.2⟩

/-- For $d \ge 1$, $(1, 0, 0, 1) \in \mathrm{stepFeasibleSet}\,d$. -/
theorem one_mem_stepFeasibleSet {d : ℕ} (hd : 1 ≤ d) :
    ((1 : ℝ), (0 : ℝ[X]), (0 : ℝ[X]), (1 : ℝ[X])) ∈ stepFeasibleSet d :=
  mem_stepFeasibleSet_iff.mpr ⟨⟨zero_le_one, le_rfl⟩, IsIntBoundedSOS.zero _,
    IsIntBoundedSOS.zero _, IsIntBoundedSOS.one (by omega), by simp⟩

/-- Nonemptiness of `stepFeasibleSet d` for $d \ge 1$. -/
theorem stepFeasibleSet_nonempty {d : ℕ} (hd : 1 ≤ d) : (stepFeasibleSet d).Nonempty :=
  ⟨(1, 0, 0, 1), one_mem_stepFeasibleSet hd⟩

/-- Lower boundedness of the $\varepsilon$-projection of `stepFeasibleSet d`. -/
theorem bddBelow_stepFeasibleSet (d : ℕ) : BddBelow ((fun t ↦ t.1) '' stepFeasibleSet d) :=
  ⟨0, fun _ ⟨_, ht, hEq⟩ ↦ hEq ▸ ht.1.1⟩

/-- For $d \ge 1$, $0 \le \varepsilon_d$. -/
theorem zero_le_stepThreshold {d : ℕ} (hd : 1 ≤ d) : 0 ≤ stepThreshold d :=
  stepThreshold_def d ▸ le_csInf ((stepFeasibleSet_nonempty hd).image _)
    fun _ ⟨_, ht, hEq⟩ ↦ hEq ▸ ht.1.1

/-- For $d \ge 1$, $\varepsilon_d \le 1$. -/
theorem stepThreshold_le_one {d : ℕ} (hd : 1 ≤ d) : stepThreshold d ≤ 1 :=
  stepThreshold_def d ▸ csInf_le (bddBelow_stepFeasibleSet d)
    ⟨(1, 0, 0, 1), one_mem_stepFeasibleSet hd, rfl⟩

/-- Any feasible $(\varepsilon, q, r, s) \in \mathrm{stepFeasibleSet}\,d$ gives
$\varepsilon_d \le \varepsilon$. -/
theorem stepThreshold_le_of_mem_stepFeasibleSet {d : ℕ} {ε : ℝ} {q r s : ℝ[X]}
    (h : (ε, q, r, s) ∈ stepFeasibleSet d) : stepThreshold d ≤ ε :=
  stepThreshold_def d ▸ csInf_le (bddBelow_stepFeasibleSet d) ⟨(ε, q, r, s), h, rfl⟩

/-- Nonemptiness of `reducedExactSet d ε` implies $\varepsilon_d \le \varepsilon$. -/
theorem stepThreshold_le_of_reducedExactSet_nonempty {d : ℕ} {ε : ℝ}
    (h : (reducedExactSet d ε).Nonempty) : stepThreshold d ≤ ε := by
  rcases h with ⟨⟨qTilde, rTilde, s⟩, hmem⟩
  obtain ⟨hpos, hs0⟩ := pos_and_eval_zero_eq_one_of_mem_reducedExactSet hmem
  have hd : 1 ≤ d := by
    by_contra hd0
    have hd_eq : d = 0 := by omega
    subst hd_eq
    have hs_zero : s = 0 :=
      (isIntBoundedSOS_of_neg (by omega : ((0 : ℕ) : ℤ) - 1 < 0)).mp hmem.2.2.1
    simp [hs_zero] at hs0
  rcases le_or_gt ε 1 with hle | hgt
  · obtain ⟨q, r, s', hstep⟩ :=
      (exists_mem_stepFeasibleSet_iff_reducedExactSet_nonempty hd).mpr
        ⟨⟨hpos.le, hle⟩, ⟨(qTilde, rTilde, s), hmem⟩⟩
    exact stepThreshold_le_of_mem_stepFeasibleSet hstep
  · exact (stepThreshold_le_one hd).trans hgt.le

/-- Class $S_d$ of globally nonnegative univariate polynomials $s \in \mathbb{R}[X]$ of degree at
most $2d$ normalized by $s(0) = 1$ and bounded above by $1$ on $[0, 1]$. -/
def unitBoundedSOSSet (d : ℕ) : Set ℝ[X] :=
  {s : ℝ[X] | s.natDegree ≤ 2 * d ∧ s.eval 0 = 1 ∧
    (∀ x ∈ Set.Icc 0 1, s.eval x ≤ 1) ∧ ∀ x : ℝ, 0 ≤ s.eval x}

lemma unitBoundedSOSSet_def (d : ℕ) : unitBoundedSOSSet d =
    {s : ℝ[X] | s.natDegree ≤ 2 * d ∧ s.eval 0 = 1 ∧
      (∀ x ∈ Set.Icc 0 1, s.eval x ≤ 1) ∧ ∀ x : ℝ, 0 ≤ s.eval x} := rfl

@[simp, grind =] theorem mem_unitBoundedSOSSet_iff {d : ℕ} {s : ℝ[X]} :
    s ∈ unitBoundedSOSSet d ↔ s.natDegree ≤ 2 * d ∧ s.eval 0 = 1 ∧
      (∀ x ∈ Set.Icc 0 1, s.eval x ≤ 1) ∧ ∀ x : ℝ, 0 ≤ s.eval x := Iff.rfl

/-- The constant polynomial $1$ belongs to `unitBoundedSOSSet d` for every $d \in \mathbb{N}$. -/
theorem one_mem_unitBoundedSOSSet (d : ℕ) : (1 : ℝ[X]) ∈ unitBoundedSOSSet d := by simp

/-- Nonemptiness of `unitBoundedSOSSet d` for every $d \in \mathbb{N}$. -/
theorem unitBoundedSOSSet_nonempty (d : ℕ) : (unitBoundedSOSSet d).Nonempty :=
  ⟨1, one_mem_unitBoundedSOSSet d⟩

/-- Every $s \in \mathrm{unitBoundedSOSSet}\,d$ satisfies `IsUniBoundedSOS d s`. -/
theorem isUniBoundedSOS_of_mem_unitBoundedSOSSet {d : ℕ} {s : ℝ[X]}
    (hs : s ∈ unitBoundedSOSSet d) : IsUniBoundedSOS d s :=
  isUniBoundedSOS_iff_eval_nonneg.mpr ⟨hs.1, hs.2.2.2⟩

end IntBoundedSOSAndHierarchy

end Papers.arxiv_2403_08329
