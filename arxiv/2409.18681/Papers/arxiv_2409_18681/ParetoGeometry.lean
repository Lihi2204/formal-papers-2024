module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bryan Glaz, "Efficient pseudometrics for
   data-driven comparisons of nonlinear dynamical systems", arXiv:2409.18681v6,
   https://arxiv.org/abs/2409.18681, DOI: https://doi.org/10.1007/s11071-025-11085-4. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_18681.Basic
public import Papers.arxiv_2409_18681.UnitaryConjugacy
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2409_18681.AnalyticalSolutions
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Geometry of Pareto Optimality, Stone's Average Distance, and Pseudometric Analysis

This module formalizes Definition 2 (lines 358–360), Section 4.2.2 (Theorem 4.2, Eqs. (29)–(31)),
and Remark 7 (lines 649–651) of Bryan
Glaz, *Efficient pseudometrics for data-driven comparisons of nonlinear dynamical systems*
(`arXiv:2409.18681v6`), proved under standard Lean axioms.

## Main declarations

- `deviationFromConjugacy`: Euclidean deviation from conjugacy $d(r_1, r_2) = \sqrt{r_1^2 + r_2^2}$
  (Definition 2), together with nonnegativity, self-vanishing, componentwise monotonicity, and
  the Euclidean triangle inequality `deviationFromConjugacy_triangle`.
- `IsUnitaryParetoOptimal`, `pareto_point_mem_boundingRect`, `dminBound`, `dmaxBound`,
  `dminBound_le_deviationFromConjugacy`, `deviationFromConjugacy_le_dmaxBound`,
  `exists_unitaryParetoOptimal_r1_min`, `exists_unitaryParetoOptimal_r2_min`: bounding-rectangle
  containment for all unitary Pareto optimal points (Theorem 4.2, Figure 1) and existence of
  Pareto-optimal single-objective minimizers.
- `stoneCornerFactor`, `davgBound`, `davgBound_eq_double_integral`: Stone's (1991) closed-form
  average Euclidean distance over a positive rectangle $[a_1, b_1] \times [a_2, b_2]$ and its
  exact two-dimensional Fundamental Theorem of Calculus verification.
- `optEigTrajResidual`, `optEigSystemResidual`, `dminResidual`: unitary infimal trajectory and
  system residuals and the lower-bound conjugacy pseudometric $d_{\min}$, proved to satisfy
  nonnegativity, self-vanishing, symmetry, and the triangle inequality.
- `dmax_triangle_counterexample`: explicit $2 \times 2$ normalized harmonic-trajectory
  counterexample showing that $d_{\max}$ evaluated across all Pareto-optimal single-objective
  cross-minimizers $(C_{r_1}, C_{r_2})$ violates the triangle inequality in general
  (Remark 7 discrepancy).

## Source correspondence

- `metrics_paper_arxiv.tex`:
  - Definition 2 (lines 358–360)
  - Theorem 4.2, Eqs. (29)–(31) (lines 564–641) and Figure 1 (`pareto.pdf`)
  - Remark 7 (lines 649–651)

## Formalization Notes

- Remark 7 (lines 649–651) asserts that all three deviations $d_{\min}$, $d_{\max}$, and
  $d_{\mathrm{avg}}$ in Eqs. (29)–(31) are pseudometrics because they are
  Euclidean distances of vectors with components $r_1$ and $r_2$. While $d_{\min}$ is indeed a
  pseudometric (`dminResidual_triangle`), $d_{\max}$ mixes residuals evaluated at two different
  unitary transformations $C_{r_1}$ and $C_{r_2}$ and fails the triangle inequality in general
  (`dmax_triangle_counterexample`).
-/

public section

open scoped Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2409_18681

section DeviationFromConjugacy

/-- Euclidean deviation from conjugacy $d(r_1, r_2) = \sqrt{r_1^2 + r_2^2}$
(Definition 2, lines 358–360). -/
@[expose] noncomputable def deviationFromConjugacy (r₁ r₂ : ℝ) : ℝ :=
  Real.sqrt (r₁ ^ 2 + r₂ ^ 2)

@[simp]
theorem deviationFromConjugacy_def (r₁ r₂ : ℝ) :
    deviationFromConjugacy r₁ r₂ = Real.sqrt (r₁ ^ 2 + r₂ ^ 2) :=
  rfl

theorem deviationFromConjugacy_nonneg (r₁ r₂ : ℝ) :
    0 ≤ deviationFromConjugacy r₁ r₂ :=
  Real.sqrt_nonneg _

theorem deviationFromConjugacy_self_zero :
    deviationFromConjugacy 0 0 = 0 := by
  simp

theorem deviationFromConjugacy_eq_zero_iff (r₁ r₂ : ℝ) :
    deviationFromConjugacy r₁ r₂ = 0 ↔ r₁ = 0 ∧ r₂ = 0 := by
  rw [deviationFromConjugacy_def, Real.sqrt_eq_zero (by positivity)]
  constructor
  · intro h
    have hr₁ : r₁ ^ 2 = 0 := by nlinarith [sq_nonneg r₁, sq_nonneg r₂]
    have hr₂ : r₂ ^ 2 = 0 := by nlinarith [sq_nonneg r₁, sq_nonneg r₂]
    exact ⟨sq_eq_zero_iff.mp hr₁, sq_eq_zero_iff.mp hr₂⟩
  · rintro ⟨rfl, rfl⟩
    norm_num

theorem deviationFromConjugacy_monotone {a₁ b₁ a₂ b₂ : ℝ}
    (ha₁ : 0 ≤ a₁) (h₁ : a₁ ≤ b₁) (ha₂ : 0 ≤ a₂) (h₂ : a₂ ≤ b₂) :
    deviationFromConjugacy a₁ a₂ ≤ deviationFromConjugacy b₁ b₂ := by
  rw [deviationFromConjugacy_def, deviationFromConjugacy_def]
  apply Real.sqrt_le_sqrt
  have hsq₁ : a₁ ^ 2 ≤ b₁ ^ 2 := by nlinarith
  have hsq₂ : a₂ ^ 2 ≤ b₂ ^ 2 := by nlinarith
  linarith

/-- Euclidean triangle inequality in two-dimensional residual space:
$d(a_1 + b_1, a_2 + b_2) \le d(a_1, a_2) + d(b_1, b_2)$. -/
theorem deviationFromConjugacy_triangle (a₁ a₂ b₁ b₂ : ℝ) :
    deviationFromConjugacy (a₁ + b₁) (a₂ + b₂) ≤
      deviationFromConjugacy a₁ a₂ + deviationFromConjugacy b₁ b₂ := by
  rw [deviationFromConjugacy_def, deviationFromConjugacy_def, deviationFromConjugacy_def]
  set A := Real.sqrt (a₁ ^ 2 + a₂ ^ 2)
  set B := Real.sqrt (b₁ ^ 2 + b₂ ^ 2)
  have hA : 0 ≤ A := Real.sqrt_nonneg _
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  rw [Real.sqrt_le_iff]
  refine ⟨add_nonneg hA hB, ?_⟩
  have hAsq : A ^ 2 = a₁ ^ 2 + a₂ ^ 2 := Real.sq_sqrt (by positivity)
  have hBsq : B ^ 2 = b₁ ^ 2 + b₂ ^ 2 := Real.sq_sqrt (by positivity)
  have hcross : a₁ * b₁ + a₂ * b₂ ≤ A * B := by
    by_cases hneg : a₁ * b₁ + a₂ * b₂ ≤ 0
    · exact hneg.trans (mul_nonneg hA hB)
    · push Not at hneg
      have hsq : (a₁ * b₁ + a₂ * b₂) ^ 2 ≤ (A * B) ^ 2 := by
        calc (a₁ * b₁ + a₂ * b₂) ^ 2
            ≤ (a₁ * b₁ + a₂ * b₂) ^ 2 + (a₁ * b₂ - a₂ * b₁) ^ 2 :=
              le_add_of_nonneg_right (sq_nonneg _)
          _ = (a₁ ^ 2 + a₂ ^ 2) * (b₁ ^ 2 + b₂ ^ 2) := by ring
          _ = A ^ 2 * B ^ 2 := by rw [hAsq, hBsq]
          _ = (A * B) ^ 2 := by ring
      nlinarith [mul_nonneg hA hB]
  calc (a₁ + b₁) ^ 2 + (a₂ + b₂) ^ 2
      = (a₁ ^ 2 + a₂ ^ 2) + (b₁ ^ 2 + b₂ ^ 2) + 2 * (a₁ * b₁ + a₂ * b₂) := by ring
    _ ≤ A ^ 2 + B ^ 2 + 2 * (A * B) := by linarith
    _ = (A + B) ^ 2 := by ring

end DeviationFromConjugacy

section ParetoBoundingRectangle

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- A unitary transformation $C \in U(N_\Psi)$ is Pareto optimal for the bi-objective residual
problem $\min_{C \in U(N_\Psi)} (r_1(C), r_2(C))$ if no
$C' \in U(N_\Psi)$ strictly improves one residual without worsening the other. -/
def IsUnitaryParetoOptimal (Φ_f Φ_g : Matrix ι κ ℂ) (Λ_f Λ_g : Matrix ι ι ℂ)
    (C : Matrix.unitaryGroup ι ℂ) : Prop :=
  ∀ C' : Matrix.unitaryGroup ι ℂ,
    ¬ ((eigTrajResidual Φ_f Φ_g C' < eigTrajResidual Φ_f Φ_g C ∧
          unitaryEigSystemResidual Λ_f Λ_g C' ≤ unitaryEigSystemResidual Λ_f Λ_g C) ∨
       (eigTrajResidual Φ_f Φ_g C' ≤ eigTrajResidual Φ_f Φ_g C ∧
          unitaryEigSystemResidual Λ_f Λ_g C' < unitaryEigSystemResidual Λ_f Λ_g C))

theorem isUnitaryParetoOptimal_iff (Φ_f Φ_g : Matrix ι κ ℂ) (Λ_f Λ_g : Matrix ι ι ℂ)
    (C : Matrix.unitaryGroup ι ℂ) :
    IsUnitaryParetoOptimal Φ_f Φ_g Λ_f Λ_g C ↔
      ∀ C' : Matrix.unitaryGroup ι ℂ,
        ¬ ((eigTrajResidual Φ_f Φ_g C' < eigTrajResidual Φ_f Φ_g C ∧
              unitaryEigSystemResidual Λ_f Λ_g C' ≤ unitaryEigSystemResidual Λ_f Λ_g C) ∨
           (eigTrajResidual Φ_f Φ_g C' ≤ eigTrajResidual Φ_f Φ_g C ∧
              unitaryEigSystemResidual Λ_f Λ_g C' < unitaryEigSystemResidual Λ_f Λ_g C)) :=
  Iff.rfl

/-- **Theorem 4.2 (Bounding rectangle containment)**: if $C_{r_1}$ minimizes
$r_1$ over $U(N_\Psi)$ and $C_{r_2}$ minimizes $r_2$ over $U(N_\Psi)$, then every unitary Pareto
optimal transformation $C$ lies inside the bounding rectangle
$[r_1(C_{r_1}), r_1(C_{r_2})] \times [r_2(C_{r_2}), r_2(C_{r_1})]$ (Figure 1). -/
theorem pareto_point_mem_boundingRect
    {Φ_f Φ_g : Matrix ι κ ℂ} {Λ_f Λ_g : Matrix ι ι ℂ}
    {C_r1 C_r2 C : Matrix.unitaryGroup ι ℂ}
    (hCr1 : ∀ C' : Matrix.unitaryGroup ι ℂ,
      eigTrajResidual Φ_f Φ_g C_r1 ≤ eigTrajResidual Φ_f Φ_g C')
    (hCr2 : ∀ C' : Matrix.unitaryGroup ι ℂ,
      unitaryEigSystemResidual Λ_f Λ_g C_r2 ≤ unitaryEigSystemResidual Λ_f Λ_g C')
    (hC : IsUnitaryParetoOptimal Φ_f Φ_g Λ_f Λ_g C) :
    eigTrajResidual Φ_f Φ_g C_r1 ≤ eigTrajResidual Φ_f Φ_g C ∧
      eigTrajResidual Φ_f Φ_g C ≤ eigTrajResidual Φ_f Φ_g C_r2 ∧
      unitaryEigSystemResidual Λ_f Λ_g C_r2 ≤ unitaryEigSystemResidual Λ_f Λ_g C ∧
      unitaryEigSystemResidual Λ_f Λ_g C ≤ unitaryEigSystemResidual Λ_f Λ_g C_r1 := by
  refine ⟨hCr1 C, ?_, hCr2 C, ?_⟩
  · by_contra hlt
    push Not at hlt
    exact hC C_r2 (Or.inl ⟨hlt, hCr2 C⟩)
  · by_contra hlt
    push Not at hlt
    exact hC C_r1 (Or.inr ⟨hCr1 C, hlt⟩)

/-- Minimum deviation bound $d_{\min} = \sqrt{r_{1,1}^2 + r_{2,2}^2}$. -/
@[expose] noncomputable def dminBound (r1_1 r2_2 : ℝ) : ℝ :=
  deviationFromConjugacy r1_1 r2_2

theorem dminBound_def (r1_1 r2_2 : ℝ) :
    dminBound r1_1 r2_2 = deviationFromConjugacy r1_1 r2_2 :=
  rfl

/-- Maximum deviation bound $d_{\max} = \sqrt{r_{1,2}^2 + r_{2,1}^2}$. -/
@[expose] noncomputable def dmaxBound (r1_2 r2_1 : ℝ) : ℝ :=
  deviationFromConjugacy r1_2 r2_1

theorem dmaxBound_def (r1_2 r2_1 : ℝ) :
    dmaxBound r1_2 r2_1 = deviationFromConjugacy r1_2 r2_1 :=
  rfl

/-- Every point $(r_1, r_2) \in [a_1, b_1] \times [a_2, b_2]$ with $a_1, a_2 \ge 0$ satisfies
$d_{\min}(a_1, a_2) \le d(r_1, r_2)$. -/
theorem dminBound_le_deviationFromConjugacy {a₁ b₁ a₂ b₂ r₁ r₂ : ℝ}
    (ha₁ : 0 ≤ a₁) (hr₁ : r₁ ∈ Set.Icc a₁ b₁)
    (ha₂ : 0 ≤ a₂) (hr₂ : r₂ ∈ Set.Icc a₂ b₂) :
    dminBound a₁ a₂ ≤ deviationFromConjugacy r₁ r₂ :=
  deviationFromConjugacy_monotone ha₁ hr₁.1 ha₂ hr₂.1

/-- Every point $(r_1, r_2) \in [a_1, b_1] \times [a_2, b_2]$ with $a_1, a_2 \ge 0$ satisfies
$d(r_1, r_2) \le d_{\max}(b_1, b_2)$. -/
theorem deviationFromConjugacy_le_dmaxBound {a₁ b₁ a₂ b₂ r₁ r₂ : ℝ}
    (ha₁ : 0 ≤ a₁) (hr₁ : r₁ ∈ Set.Icc a₁ b₁)
    (ha₂ : 0 ≤ a₂) (hr₂ : r₂ ∈ Set.Icc a₂ b₂) :
    deviationFromConjugacy r₁ r₂ ≤ dmaxBound b₁ b₂ :=
  deviationFromConjugacy_monotone (ha₁.trans hr₁.1) hr₁.2 (ha₂.trans hr₂.1) hr₂.2

/-- **Theorem 4.2 (Extremal deviation bounds)**: for every unitary Pareto
optimal transformation $C$, its deviation from conjugacy is bounded between $d_{\min}$ and
$d_{\max}$. -/
theorem pareto_deviationFromConjugacy_mem_Icc
    {Φ_f Φ_g : Matrix ι κ ℂ} {Λ_f Λ_g : Matrix ι ι ℂ}
    {C_r1 C_r2 C : Matrix.unitaryGroup ι ℂ}
    (hCr1 : ∀ C' : Matrix.unitaryGroup ι ℂ,
      eigTrajResidual Φ_f Φ_g C_r1 ≤ eigTrajResidual Φ_f Φ_g C')
    (hCr2 : ∀ C' : Matrix.unitaryGroup ι ℂ,
      unitaryEigSystemResidual Λ_f Λ_g C_r2 ≤ unitaryEigSystemResidual Λ_f Λ_g C')
    (hC : IsUnitaryParetoOptimal Φ_f Φ_g Λ_f Λ_g C) :
    deviationFromConjugacy (eigTrajResidual Φ_f Φ_g C) (unitaryEigSystemResidual Λ_f Λ_g C) ∈
      Set.Icc
        (dminBound (eigTrajResidual Φ_f Φ_g C_r1) (unitaryEigSystemResidual Λ_f Λ_g C_r2))
        (dmaxBound (eigTrajResidual Φ_f Φ_g C_r2) (unitaryEigSystemResidual Λ_f Λ_g C_r1)) := by
  obtain ⟨hr1_lo, hr1_hi, hr2_lo, hr2_hi⟩ := pareto_point_mem_boundingRect hCr1 hCr2 hC
  exact ⟨dminBound_le_deviationFromConjugacy (norm_nonneg _) ⟨hr1_lo, hr1_hi⟩
      (norm_nonneg _) ⟨hr2_lo, hr2_hi⟩,
    deviationFromConjugacy_le_dmaxBound (norm_nonneg _) ⟨hr1_lo, hr1_hi⟩
      (norm_nonneg _) ⟨hr2_lo, hr2_hi⟩⟩

end ParetoBoundingRectangle

section StoneAverageDistance

/-- Stone's (1991) corner factor $A(\Delta_1, \Delta_2)$ appearing in Eq. (31):
$A(\Delta_1, \Delta_2) = (\Delta_2^3 \mathrm{arsinh}(\Delta_1/\Delta_2) +
\Delta_1^3 \mathrm{arsinh}(\Delta_2/\Delta_1) +
2 \Delta_1 \Delta_2 \sqrt{\Delta_1^2 + \Delta_2^2}) / (12 \Delta_1 \Delta_2)$. -/
@[expose] noncomputable def stoneCornerFactor (d₁ d₂ : ℝ) : ℝ :=
  (d₂ ^ 3 * Real.arsinh (d₁ / d₂) + d₁ ^ 3 * Real.arsinh (d₂ / d₁) +
    2 * d₁ * d₂ * Real.sqrt (d₁ ^ 2 + d₂ ^ 2)) / (12 * d₁ * d₂)

theorem stoneCornerFactor_def (d₁ d₂ : ℝ) :
    stoneCornerFactor d₁ d₂ =
      (d₂ ^ 3 * Real.arsinh (d₁ / d₂) + d₁ ^ 3 * Real.arsinh (d₂ / d₁) +
        2 * d₁ * d₂ * Real.sqrt (d₁ ^ 2 + d₂ ^ 2)) / (12 * d₁ * d₂) :=
  rfl

/-- Average Euclidean distance $d_{\mathrm{avg}}$ over the rectangle $[a_1, b_1] \times [a_2, b_2]$
in Eq. (31) via Stone's four-corner alternating formula. -/
@[expose] noncomputable def davgBound (a₁ b₁ a₂ b₂ : ℝ) : ℝ :=
  (b₁ * b₂ * stoneCornerFactor (2 * b₁) (2 * b₂) -
    b₁ * a₂ * stoneCornerFactor (2 * b₁) (2 * a₂) -
    a₁ * b₂ * stoneCornerFactor (2 * a₁) (2 * b₂) +
    a₁ * a₂ * stoneCornerFactor (2 * a₁) (2 * a₂)) /
    (b₁ * b₂ - b₁ * a₂ - a₁ * b₂ + a₁ * a₂)

theorem davgBound_def (a₁ b₁ a₂ b₂ : ℝ) :
    davgBound a₁ b₁ a₂ b₂ =
      (b₁ * b₂ * stoneCornerFactor (2 * b₁) (2 * b₂) -
        b₁ * a₂ * stoneCornerFactor (2 * b₁) (2 * a₂) -
        a₁ * b₂ * stoneCornerFactor (2 * a₁) (2 * b₂) +
        a₁ * a₂ * stoneCornerFactor (2 * a₁) (2 * a₂)) /
        (b₁ * b₂ - b₁ * a₂ - a₁ * b₂ + a₁ * a₂) :=
  rfl

private noncomputable def stonePrimitivesY (x y : ℝ) : ℝ :=
  (x ^ 2 * Real.arsinh (y / x) + y * Real.sqrt (x ^ 2 + y ^ 2)) / 2

private noncomputable def stonePrimitiveXY (x y : ℝ) : ℝ :=
  (y ^ 3 * Real.arsinh (x / y) + x ^ 3 * Real.arsinh (y / x) +
    2 * x * y * Real.sqrt (x ^ 2 + y ^ 2)) / 6

private lemma mul_stoneCornerFactor_two {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    x * y * stoneCornerFactor (2 * x) (2 * y) = stonePrimitiveXY x y := by
  have hx0 : x ≠ 0 := hx.ne'
  have hy0 : y ≠ 0 := hy.ne'
  have hdiv1 : (2 * x) / (2 * y) = x / y := by field_simp
  have hdiv2 : (2 * y) / (2 * x) = y / x := by field_simp
  have hsqrt : Real.sqrt ((2 * x) ^ 2 + (2 * y) ^ 2) = 2 * Real.sqrt (x ^ 2 + y ^ 2) := by
    have h4 : (2 * x) ^ 2 + (2 * y) ^ 2 = 2 ^ 2 * (x ^ 2 + y ^ 2) := by ring
    rw [h4, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  rw [stoneCornerFactor_def, stonePrimitiveXY, hdiv1, hdiv2, hsqrt]
  field_simp
  ring

private lemma hasDerivAt_stonePrimitivesY {x y : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t ↦ stonePrimitivesY x t) (Real.sqrt (x ^ 2 + y ^ 2)) y := by
  have hx0 : x ≠ 0 := hx.ne'
  have hsum_pos : 0 < x ^ 2 + y ^ 2 := by positivity
  have hsqrt_ne : Real.sqrt (x ^ 2 + y ^ 2) ≠ 0 := Real.sqrt_ne_zero'.mpr hsum_pos
  have h1_pos : 0 < 1 + (y / x) ^ 2 := by positivity
  have hsqrt_ratio : x * Real.sqrt (1 + (y / x) ^ 2) = Real.sqrt (x ^ 2 + y ^ 2) := by
    have hmul : x ^ 2 * (1 + (y / x) ^ 2) = x ^ 2 + y ^ 2 := by field_simp
    calc x * Real.sqrt (1 + (y / x) ^ 2)
        = Real.sqrt (x ^ 2) * Real.sqrt (1 + (y / x) ^ 2) := by rw [Real.sqrt_sq hx.le]
      _ = Real.sqrt (x ^ 2 * (1 + (y / x) ^ 2)) := (Real.sqrt_mul (sq_nonneg x) _).symm
      _ = Real.sqrt (x ^ 2 + y ^ 2) := by rw [hmul]
  have hd_div : HasDerivAt (fun t ↦ t / x) (1 / x) y := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id y).mul_const x⁻¹
  have hd_arsinh : HasDerivAt (fun t ↦ Real.arsinh (t / x))
      ((Real.sqrt (1 + (y / x) ^ 2))⁻¹ * (1 / x)) y :=
    hd_div.arsinh
  have hd_term1 : HasDerivAt (fun t ↦ x ^ 2 * Real.arsinh (t / x))
      (x ^ 2 * ((Real.sqrt (1 + (y / x) ^ 2))⁻¹ * (1 / x))) y :=
    hd_arsinh.const_mul (x ^ 2)
  have hd_poly : HasDerivAt (fun t ↦ x ^ 2 + t ^ 2) (2 * y) y := by
    simpa using (hasDerivAt_pow 2 y).const_add (x ^ 2)
  have hd_sqrt : HasDerivAt (fun t ↦ Real.sqrt (x ^ 2 + t ^ 2))
      ((2 * y) / (2 * Real.sqrt (x ^ 2 + y ^ 2))) y :=
    HasDerivAt.sqrt hd_poly hsum_pos.ne'
  have hd_term2 : HasDerivAt (fun t ↦ t * Real.sqrt (x ^ 2 + t ^ 2))
      (1 * Real.sqrt (x ^ 2 + y ^ 2) + y * ((2 * y) / (2 * Real.sqrt (x ^ 2 + y ^ 2)))) y :=
    (hasDerivAt_id y).mul hd_sqrt
  have hd_all : HasDerivAt (fun t ↦ stonePrimitivesY x t)
      ((x ^ 2 * ((Real.sqrt (1 + (y / x) ^ 2))⁻¹ * (1 / x)) +
        (1 * Real.sqrt (x ^ 2 + y ^ 2) + y * ((2 * y) / (2 * Real.sqrt (x ^ 2 + y ^ 2))))) / 2) y :=
    (hd_term1.add hd_term2).div_const 2
  refine hd_all.congr_deriv ?_
  have h_inv_ratio : (Real.sqrt (1 + (y / x) ^ 2))⁻¹ * (1 / x) = (Real.sqrt (x ^ 2 + y ^ 2))⁻¹ := by
    rw [← hsqrt_ratio, mul_inv, one_div, mul_comm]
  rw [h_inv_ratio]
  have hsq : Real.sqrt (x ^ 2 + y ^ 2) ^ 2 = x ^ 2 + y ^ 2 := Real.sq_sqrt hsum_pos.le
  field_simp
  rw [hsq]
  ring

private lemma hasDerivAt_stonePrimitiveXY {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    HasDerivAt (fun s ↦ stonePrimitiveXY s y) (stonePrimitivesY x y) x := by
  have hx0 : x ≠ 0 := hx.ne'
  have hy0 : y ≠ 0 := hy.ne'
  have hsum_pos : 0 < x ^ 2 + y ^ 2 := by positivity
  have hsqrt_ne : Real.sqrt (x ^ 2 + y ^ 2) ≠ 0 := Real.sqrt_ne_zero'.mpr hsum_pos
  have hsqrt_xy : y * Real.sqrt (1 + (x / y) ^ 2) = Real.sqrt (x ^ 2 + y ^ 2) := by
    have hmul : y ^ 2 * (1 + (x / y) ^ 2) = x ^ 2 + y ^ 2 := by field_simp; ring
    calc y * Real.sqrt (1 + (x / y) ^ 2)
        = Real.sqrt (y ^ 2) * Real.sqrt (1 + (x / y) ^ 2) := by rw [Real.sqrt_sq hy.le]
      _ = Real.sqrt (y ^ 2 * (1 + (x / y) ^ 2)) := (Real.sqrt_mul (sq_nonneg y) _).symm
      _ = Real.sqrt (x ^ 2 + y ^ 2) := by rw [hmul]
  have hsqrt_yx : x * Real.sqrt (1 + (y / x) ^ 2) = Real.sqrt (x ^ 2 + y ^ 2) := by
    have hmul : x ^ 2 * (1 + (y / x) ^ 2) = x ^ 2 + y ^ 2 := by field_simp
    calc x * Real.sqrt (1 + (y / x) ^ 2)
        = Real.sqrt (x ^ 2) * Real.sqrt (1 + (y / x) ^ 2) := by rw [Real.sqrt_sq hx.le]
      _ = Real.sqrt (x ^ 2 * (1 + (y / x) ^ 2)) := (Real.sqrt_mul (sq_nonneg x) _).symm
      _ = Real.sqrt (x ^ 2 + y ^ 2) := by rw [hmul]
  have hd_div1 : HasDerivAt (fun s ↦ s / y) (1 / y) x := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id x).mul_const y⁻¹
  have hd_t1 : HasDerivAt (fun s ↦ y ^ 3 * Real.arsinh (s / y))
      (y ^ 3 * ((Real.sqrt (1 + (x / y) ^ 2))⁻¹ * (1 / y))) x :=
    hd_div1.arsinh.const_mul (y ^ 3)
  have hd_div2 : HasDerivAt (fun s ↦ y / s) (-y / x ^ 2) x := by
    simpa [div_eq_mul_inv, neg_div] using ((hasDerivAt_id x).inv hx0).const_mul y
  have hd_t2 : HasDerivAt (fun s ↦ s ^ 3 * Real.arsinh (y / s))
      (3 * x ^ 2 * Real.arsinh (y / x) +
        x ^ 3 * ((Real.sqrt (1 + (y / x) ^ 2))⁻¹ * (-y / x ^ 2))) x := by
    have hp : HasDerivAt (fun s : ℝ ↦ s ^ 3) (3 * x ^ 2) x := by
      simpa using hasDerivAt_pow 3 x
    exact hp.mul hd_div2.arsinh
  have hd_poly : HasDerivAt (fun s ↦ s ^ 2 + y ^ 2) (2 * x) x := by
    simpa using (hasDerivAt_pow 2 x).add_const (y ^ 2)
  have hd_sqrt : HasDerivAt (fun s ↦ Real.sqrt (s ^ 2 + y ^ 2))
      ((2 * x) / (2 * Real.sqrt (x ^ 2 + y ^ 2))) x :=
    HasDerivAt.sqrt hd_poly hsum_pos.ne'
  have hd_2xy : HasDerivAt (fun s : ℝ ↦ 2 * s * y) (2 * y) x := by
    have h1 : HasDerivAt (fun s : ℝ ↦ s * (2 * y)) (1 * (2 * y)) x :=
      (hasDerivAt_id x).mul_const (2 * y)
    refine (h1.congr_deriv (by ring)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)
    ring
  have hd_t3 : HasDerivAt (fun s ↦ 2 * s * y * Real.sqrt (s ^ 2 + y ^ 2))
      (2 * y * Real.sqrt (x ^ 2 + y ^ 2) +
        2 * x * y * ((2 * x) / (2 * Real.sqrt (x ^ 2 + y ^ 2)))) x :=
    hd_2xy.mul hd_sqrt
  have hd_all : HasDerivAt (fun s ↦ stonePrimitiveXY s y)
      ((y ^ 3 * ((Real.sqrt (1 + (x / y) ^ 2))⁻¹ * (1 / y)) +
        (3 * x ^ 2 * Real.arsinh (y / x) +
          x ^ 3 * ((Real.sqrt (1 + (y / x) ^ 2))⁻¹ * (-y / x ^ 2))) +
        (2 * y * Real.sqrt (x ^ 2 + y ^ 2) +
          2 * x * y * ((2 * x) / (2 * Real.sqrt (x ^ 2 + y ^ 2))))) / 6) x :=
    ((hd_t1.add hd_t2).add hd_t3).div_const 6
  refine hd_all.congr_deriv ?_
  have h_inv1 : (Real.sqrt (1 + (x / y) ^ 2))⁻¹ * (1 / y) = (Real.sqrt (x ^ 2 + y ^ 2))⁻¹ := by
    rw [← hsqrt_xy, mul_inv, one_div, mul_comm]
  have h_inv2 : (Real.sqrt (1 + (y / x) ^ 2))⁻¹ * (-y / x ^ 2) =
      -y * (x * Real.sqrt (x ^ 2 + y ^ 2))⁻¹ := by
    have h1 : (Real.sqrt (1 + (y / x) ^ 2))⁻¹ = x * (Real.sqrt (x ^ 2 + y ^ 2))⁻¹ := by
      rw [← hsqrt_yx, mul_inv, mul_inv_cancel_left₀ hx0]
    rw [h1]
    field_simp
  rw [h_inv1, h_inv2, stonePrimitivesY]
  field_simp
  ring_nf
  rw [Real.sq_sqrt (show 0 ≤ y ^ 2 + x ^ 2 by positivity)]
  ring

/-- **Exact two-dimensional Fundamental Theorem of Calculus identity for Stone's average
distance**: on any positive rectangle $[a_1, b_1] \times [a_2, b_2]$
($0 < a_1 < b_1$, $0 < a_2 < b_2$), `davgBound a₁ b₁ a₂ b₂` equals the exact average value of
$d(x, y) = \sqrt{x^2 + y^2}$ over $[a_1, b_1] \times [a_2, b_2]$. -/
theorem davgBound_eq_double_integral {a₁ b₁ a₂ b₂ : ℝ}
    (ha₁ : 0 < a₁) (hab₁ : a₁ < b₁) (ha₂ : 0 < a₂) (hab₂ : a₂ < b₂) :
    davgBound a₁ b₁ a₂ b₂ =
      (∫ x in a₁..b₁, ∫ y in a₂..b₂, Real.sqrt (x ^ 2 + y ^ 2)) /
        ((b₁ - a₁) * (b₂ - a₂)) := by
  have hb₁ : 0 < b₁ := ha₁.trans hab₁
  have hb₂ : 0 < b₂ := ha₂.trans hab₂
  have hinner : ∀ x ∈ Set.uIcc a₁ b₁,
      (∫ y in a₂..b₂, Real.sqrt (x ^ 2 + y ^ 2)) =
        stonePrimitivesY x b₂ - stonePrimitivesY x a₂ := by
    intro x hx
    rw [Set.uIcc_of_le hab₁.le] at hx
    have hx_pos : 0 < x := ha₁.trans_le hx.1
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro y _
      exact hasDerivAt_stonePrimitivesY hx_pos
    · exact (Continuous.sqrt (by fun_prop)).intervalIntegrable a₂ b₂
  have hcongr : (∫ x in a₁..b₁, ∫ y in a₂..b₂, Real.sqrt (x ^ 2 + y ^ 2)) =
      ∫ x in a₁..b₁, (stonePrimitivesY x b₂ - stonePrimitivesY x a₂) :=
    intervalIntegral.integral_congr hinner
  have houter : (∫ x in a₁..b₁, (stonePrimitivesY x b₂ - stonePrimitivesY x a₂)) =
      (stonePrimitiveXY b₁ b₂ - stonePrimitiveXY b₁ a₂) -
        (stonePrimitiveXY a₁ b₂ - stonePrimitiveXY a₁ a₂) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro x hx
      rw [Set.uIcc_of_le hab₁.le] at hx
      have hx_pos : 0 < x := ha₁.trans_le hx.1
      exact (hasDerivAt_stonePrimitiveXY hx_pos hb₂).sub (hasDerivAt_stonePrimitiveXY hx_pos ha₂)
    · apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le hab₁.le]
      intro x hx
      have hx0 : x ≠ 0 := (ha₁.trans_le hx.1).ne'
      have hc : ContinuousAt (fun s ↦ stonePrimitivesY s b₂ - stonePrimitivesY s a₂) x := by
        unfold stonePrimitivesY
        fun_prop (disch := assumption)
      exact hc.continuousWithinAt
  rw [davgBound_def, mul_stoneCornerFactor_two hb₁ hb₂, mul_stoneCornerFactor_two hb₁ ha₂,
    mul_stoneCornerFactor_two ha₁ hb₂, mul_stoneCornerFactor_two ha₁ ha₂, hcongr, houter]
  have hden : b₁ * b₂ - b₁ * a₂ - a₁ * b₂ + a₁ * a₂ = (b₁ - a₁) * (b₂ - a₂) := by ring
  rw [hden]
  ring

end StoneAverageDistance

section PseudometricAnalysis

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]

private lemma frobenius_norm_unitary_conj (U : Matrix.unitaryGroup ι ℂ) (A : Matrix ι ι ℂ) :
    ‖(U : Matrix ι ι ℂ)ᴴ * A * (U : Matrix ι ι ℂ)‖ = ‖A‖ := by
  have hsq := Matrix.frobenius_norm_sq_conj_unitary (U : Matrix ι ι ℂ) A U.2
  nlinarith [norm_nonneg ((U : Matrix ι ι ℂ)ᴴ * A * (U : Matrix ι ι ℂ)), norm_nonneg A]

private lemma unitary_mul_conjTranspose (U : Matrix.unitaryGroup ι ℂ) :
    (U : Matrix ι ι ℂ) * (U : Matrix ι ι ℂ)ᴴ = 1 := by
  have hstar : (U : Matrix ι ι ℂ)ᴴ * (U : Matrix ι ι ℂ) = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.UnitaryGroup.star_mul_self U
  exact mul_eq_one_comm.mp hstar

private lemma eigTrajResidual_star [Fintype κ]
    (Φ_f Φ_g : Matrix ι κ ℂ) (C : Matrix.unitaryGroup ι ℂ) :
    eigTrajResidual Φ_g Φ_f (star C) = eigTrajResidual Φ_f Φ_g C := by
  have hmul : (C : Matrix ι ι ℂ) * (C : Matrix ι ι ℂ)ᴴ = 1 := unitary_mul_conjTranspose C
  rw [eigTrajResidual_def, eigTrajResidual_def]
  change ‖Φ_f - (C : Matrix ι ι ℂ)ᴴ * Φ_g‖ = ‖Φ_g - (C : Matrix ι ι ℂ) * Φ_f‖
  have hnorm := frobenius_norm_unitary_mul C (Φ_f - (C : Matrix ι ι ℂ)ᴴ * Φ_g)
  rw [← hnorm, Matrix.mul_sub, ← Matrix.mul_assoc, hmul, Matrix.one_mul, ← norm_neg, neg_sub]

private lemma eigTrajResidual_mul_le [Fintype κ]
    (Φ_a Φ_b Φ_c : Matrix ι κ ℂ) (C₁ C₂ : Matrix.unitaryGroup ι ℂ) :
    eigTrajResidual Φ_a Φ_c (C₂ * C₁) ≤
      eigTrajResidual Φ_a Φ_b C₁ + eigTrajResidual Φ_b Φ_c C₂ := by
  rw [eigTrajResidual_def, eigTrajResidual_def, eigTrajResidual_def]
  have hsplit : Φ_c - ((C₂ : Matrix ι ι ℂ) * (C₁ : Matrix ι ι ℂ)) * Φ_a =
      (Φ_c - (C₂ : Matrix ι ι ℂ) * Φ_b) +
        (C₂ : Matrix ι ι ℂ) * (Φ_b - (C₁ : Matrix ι ι ℂ) * Φ_a) := by
    rw [Matrix.mul_sub, Matrix.mul_assoc]
    abel
  rw [hsplit]
  calc ‖(Φ_c - (C₂ : Matrix ι ι ℂ) * Φ_b) +
          (C₂ : Matrix ι ι ℂ) * (Φ_b - (C₁ : Matrix ι ι ℂ) * Φ_a)‖
      ≤ ‖Φ_c - (C₂ : Matrix ι ι ℂ) * Φ_b‖ +
          ‖(C₂ : Matrix ι ι ℂ) * (Φ_b - (C₁ : Matrix ι ι ℂ) * Φ_a)‖ := norm_add_le _ _
    _ = ‖Φ_b - (C₁ : Matrix ι ι ℂ) * Φ_a‖ + ‖Φ_c - (C₂ : Matrix ι ι ℂ) * Φ_b‖ := by
        rw [frobenius_norm_unitary_mul, add_comm]

private lemma unitaryEigSystemResidual_star
    (Λ_f Λ_g : Matrix ι ι ℂ) (C : Matrix.unitaryGroup ι ℂ) :
    unitaryEigSystemResidual Λ_g Λ_f (star C) = unitaryEigSystemResidual Λ_f Λ_g C := by
  have hstar : (C : Matrix ι ι ℂ)ᴴ * (C : Matrix ι ι ℂ) = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.UnitaryGroup.star_mul_self C
  have hconj : (C : Matrix ι ι ℂ)ᴴ * ((C : Matrix ι ι ℂ) * Λ_f * (C : Matrix ι ι ℂ)ᴴ) *
      (C : Matrix ι ι ℂ) = Λ_f := by
    calc (C : Matrix ι ι ℂ)ᴴ * ((C : Matrix ι ι ℂ) * Λ_f * (C : Matrix ι ι ℂ)ᴴ) *
          (C : Matrix ι ι ℂ)
        = ((C : Matrix ι ι ℂ)ᴴ * (C : Matrix ι ι ℂ)) * Λ_f *
            ((C : Matrix ι ι ℂ)ᴴ * (C : Matrix ι ι ℂ)) := by simp only [Matrix.mul_assoc]
      _ = Λ_f := by rw [hstar, Matrix.one_mul, Matrix.mul_one]
  rw [unitaryEigSystemResidual_def, unitaryEigSystemResidual_def, Unitary.coe_star,
    Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
  calc ‖Λ_g - (C : Matrix ι ι ℂ) * Λ_f * (C : Matrix ι ι ℂ)ᴴ‖
      = ‖(C : Matrix ι ι ℂ)ᴴ * (Λ_g - (C : Matrix ι ι ℂ) * Λ_f * (C : Matrix ι ι ℂ)ᴴ) *
          (C : Matrix ι ι ℂ)‖ :=
        (frobenius_norm_unitary_conj C
          (Λ_g - (C : Matrix ι ι ℂ) * Λ_f * (C : Matrix ι ι ℂ)ᴴ)).symm
    _ = ‖(C : Matrix ι ι ℂ)ᴴ * Λ_g * (C : Matrix ι ι ℂ) - Λ_f‖ := by
        rw [Matrix.mul_sub, Matrix.sub_mul, hconj]
    _ = ‖Λ_f - (C : Matrix ι ι ℂ)ᴴ * Λ_g * (C : Matrix ι ι ℂ)‖ := by
        rw [← norm_neg, neg_sub]

private lemma unitaryEigSystemResidual_mul_le
    (Λ_a Λ_b Λ_c : Matrix ι ι ℂ) (C₁ C₂ : Matrix.unitaryGroup ι ℂ) :
    unitaryEigSystemResidual Λ_a Λ_c (C₂ * C₁) ≤
      unitaryEigSystemResidual Λ_a Λ_b C₁ + unitaryEigSystemResidual Λ_b Λ_c C₂ := by
  rw [unitaryEigSystemResidual_def, unitaryEigSystemResidual_def, unitaryEigSystemResidual_def]
  change ‖Λ_a - ((C₂ : Matrix ι ι ℂ) * (C₁ : Matrix ι ι ℂ))ᴴ * Λ_c *
        ((C₂ : Matrix ι ι ℂ) * (C₁ : Matrix ι ι ℂ))‖ ≤
    ‖Λ_a - (C₁ : Matrix ι ι ℂ)ᴴ * Λ_b * (C₁ : Matrix ι ι ℂ)‖ +
      ‖Λ_b - (C₂ : Matrix ι ι ℂ)ᴴ * Λ_c * (C₂ : Matrix ι ι ℂ)‖
  rw [Matrix.conjTranspose_mul]
  have hsplit : Λ_a - (C₁ : Matrix ι ι ℂ)ᴴ * (C₂ : Matrix ι ι ℂ)ᴴ * Λ_c *
        ((C₂ : Matrix ι ι ℂ) * (C₁ : Matrix ι ι ℂ)) =
      (Λ_a - (C₁ : Matrix ι ι ℂ)ᴴ * Λ_b * (C₁ : Matrix ι ι ℂ)) +
        (C₁ : Matrix ι ι ℂ)ᴴ * (Λ_b - (C₂ : Matrix ι ι ℂ)ᴴ * Λ_c * (C₂ : Matrix ι ι ℂ)) *
          (C₁ : Matrix ι ι ℂ) := by
    rw [Matrix.mul_sub, Matrix.sub_mul]
    simp only [Matrix.mul_assoc]
    abel
  rw [hsplit]
  calc ‖(Λ_a - (C₁ : Matrix ι ι ℂ)ᴴ * Λ_b * (C₁ : Matrix ι ι ℂ)) +
          (C₁ : Matrix ι ι ℂ)ᴴ * (Λ_b - (C₂ : Matrix ι ι ℂ)ᴴ * Λ_c * (C₂ : Matrix ι ι ℂ)) *
            (C₁ : Matrix ι ι ℂ)‖
      ≤ ‖Λ_a - (C₁ : Matrix ι ι ℂ)ᴴ * Λ_b * (C₁ : Matrix ι ι ℂ)‖ +
          ‖(C₁ : Matrix ι ι ℂ)ᴴ * (Λ_b - (C₂ : Matrix ι ι ℂ)ᴴ * Λ_c * (C₂ : Matrix ι ι ℂ)) *
            (C₁ : Matrix ι ι ℂ)‖ := norm_add_le _ _
    _ = ‖Λ_a - (C₁ : Matrix ι ι ℂ)ᴴ * Λ_b * (C₁ : Matrix ι ι ℂ)‖ +
          ‖Λ_b - (C₂ : Matrix ι ι ℂ)ᴴ * Λ_c * (C₂ : Matrix ι ι ℂ)‖ := by
        rw [frobenius_norm_unitary_conj]

/-- Optimal unitary trajectory residual $\inf_{C \in U(N_\Psi)} \|\Phi_g - C \Phi_f\|_F$. -/
@[expose] noncomputable def optEigTrajResidual [Fintype κ] (Φ_f Φ_g : Matrix ι κ ℂ) : ℝ :=
  sInf (Set.range fun C : Matrix.unitaryGroup ι ℂ ↦ eigTrajResidual Φ_f Φ_g C)

theorem optEigTrajResidual_def [Fintype κ] (Φ_f Φ_g : Matrix ι κ ℂ) :
    optEigTrajResidual Φ_f Φ_g =
      sInf (Set.range fun C : Matrix.unitaryGroup ι ℂ ↦ eigTrajResidual Φ_f Φ_g C) :=
  rfl

private lemma bddBelow_range_eigTrajResidual [Fintype κ] (Φ_f Φ_g : Matrix ι κ ℂ) :
    BddBelow (Set.range fun C : Matrix.unitaryGroup ι ℂ ↦ eigTrajResidual Φ_f Φ_g C) :=
  ⟨0, by rintro _ ⟨C, rfl⟩; exact norm_nonneg _⟩

theorem optEigTrajResidual_le [Fintype κ]
    (Φ_f Φ_g : Matrix ι κ ℂ) (C : Matrix.unitaryGroup ι ℂ) :
    optEigTrajResidual Φ_f Φ_g ≤ eigTrajResidual Φ_f Φ_g C :=
  csInf_le (bddBelow_range_eigTrajResidual Φ_f Φ_g) ⟨C, rfl⟩

theorem optEigTrajResidual_nonneg [Fintype κ] (Φ_f Φ_g : Matrix ι κ ℂ) :
    0 ≤ optEigTrajResidual Φ_f Φ_g :=
  le_csInf (Set.range_nonempty _) (by rintro _ ⟨C, rfl⟩; exact norm_nonneg _)

@[simp]
theorem optEigTrajResidual_self [Fintype κ] (Φ : Matrix ι κ ℂ) :
    optEigTrajResidual Φ Φ = 0 := by
  refine le_antisymm ?_ (optEigTrajResidual_nonneg Φ Φ)
  calc optEigTrajResidual Φ Φ
      ≤ eigTrajResidual Φ Φ 1 := optEigTrajResidual_le Φ Φ 1
    _ = 0 := by simp [eigTrajResidual_def]

theorem optEigTrajResidual_symm [Fintype κ] (Φ_f Φ_g : Matrix ι κ ℂ) :
    optEigTrajResidual Φ_f Φ_g = optEigTrajResidual Φ_g Φ_f := by
  suffices h : ∀ A B : Matrix ι κ ℂ, optEigTrajResidual A B ≤ optEigTrajResidual B A from
    le_antisymm (h Φ_f Φ_g) (h Φ_g Φ_f)
  intro A B
  refine le_csInf (Set.range_nonempty _) ?_
  rintro _ ⟨C, rfl⟩
  dsimp only
  rw [← eigTrajResidual_star]
  exact optEigTrajResidual_le A B (star C)

theorem optEigTrajResidual_triangle [Fintype κ] (Φ_a Φ_b Φ_c : Matrix ι κ ℂ) :
    optEigTrajResidual Φ_a Φ_c ≤ optEigTrajResidual Φ_a Φ_b + optEigTrajResidual Φ_b Φ_c := by
  rw [← sub_le_iff_le_add]
  refine le_csInf (Set.range_nonempty _) ?_
  rintro _ ⟨C₁, rfl⟩
  rw [sub_le_iff_le_add, add_comm, ← sub_le_iff_le_add]
  refine le_csInf (Set.range_nonempty _) ?_
  rintro _ ⟨C₂, rfl⟩
  rw [sub_le_iff_le_add, add_comm]
  exact (optEigTrajResidual_le Φ_a Φ_c (C₂ * C₁)).trans
    (eigTrajResidual_mul_le Φ_a Φ_b Φ_c C₁ C₂)

/-- Optimal unitary system residual
$\inf_{C \in U(N_\Psi)} \|\Lambda_f - C^* \Lambda_g C\|_F$. -/
@[expose] noncomputable def optEigSystemResidual (Λ_f Λ_g : Matrix ι ι ℂ) : ℝ :=
  sInf (Set.range fun C : Matrix.unitaryGroup ι ℂ ↦ unitaryEigSystemResidual Λ_f Λ_g C)

theorem optEigSystemResidual_def (Λ_f Λ_g : Matrix ι ι ℂ) :
    optEigSystemResidual Λ_f Λ_g =
      sInf (Set.range fun C : Matrix.unitaryGroup ι ℂ ↦ unitaryEigSystemResidual Λ_f Λ_g C) :=
  rfl

private lemma bddBelow_range_unitaryEigSystemResidual (Λ_f Λ_g : Matrix ι ι ℂ) :
    BddBelow (Set.range fun C : Matrix.unitaryGroup ι ℂ ↦ unitaryEigSystemResidual Λ_f Λ_g C) :=
  ⟨0, by rintro _ ⟨C, rfl⟩; exact norm_nonneg _⟩

theorem optEigSystemResidual_le (Λ_f Λ_g : Matrix ι ι ℂ) (C : Matrix.unitaryGroup ι ℂ) :
    optEigSystemResidual Λ_f Λ_g ≤ unitaryEigSystemResidual Λ_f Λ_g C :=
  csInf_le (bddBelow_range_unitaryEigSystemResidual Λ_f Λ_g) ⟨C, rfl⟩

theorem optEigSystemResidual_nonneg (Λ_f Λ_g : Matrix ι ι ℂ) :
    0 ≤ optEigSystemResidual Λ_f Λ_g :=
  le_csInf (Set.range_nonempty _) (by rintro _ ⟨C, rfl⟩; exact norm_nonneg _)

@[simp]
theorem optEigSystemResidual_self (Λ : Matrix ι ι ℂ) :
    optEigSystemResidual Λ Λ = 0 := by
  refine le_antisymm ?_ (optEigSystemResidual_nonneg Λ Λ)
  calc optEigSystemResidual Λ Λ
      ≤ unitaryEigSystemResidual Λ Λ 1 := optEigSystemResidual_le Λ Λ 1
    _ = 0 := by simp [unitaryEigSystemResidual_def]

theorem optEigSystemResidual_symm (Λ_f Λ_g : Matrix ι ι ℂ) :
    optEigSystemResidual Λ_f Λ_g = optEigSystemResidual Λ_g Λ_f := by
  suffices h : ∀ A B : Matrix ι ι ℂ, optEigSystemResidual A B ≤ optEigSystemResidual B A from
    le_antisymm (h Λ_f Λ_g) (h Λ_g Λ_f)
  intro A B
  refine le_csInf (Set.range_nonempty _) ?_
  rintro _ ⟨C, rfl⟩
  dsimp only
  rw [← unitaryEigSystemResidual_star]
  exact optEigSystemResidual_le A B (star C)

theorem optEigSystemResidual_triangle (Λ_a Λ_b Λ_c : Matrix ι ι ℂ) :
    optEigSystemResidual Λ_a Λ_c ≤
      optEigSystemResidual Λ_a Λ_b + optEigSystemResidual Λ_b Λ_c := by
  rw [← sub_le_iff_le_add]
  refine le_csInf (Set.range_nonempty _) ?_
  rintro _ ⟨C₁, rfl⟩
  rw [sub_le_iff_le_add, add_comm, ← sub_le_iff_le_add]
  refine le_csInf (Set.range_nonempty _) ?_
  rintro _ ⟨C₂, rfl⟩
  rw [sub_le_iff_le_add, add_comm]
  exact (optEigSystemResidual_le Λ_a Λ_c (C₂ * C₁)).trans
    (unitaryEigSystemResidual_mul_le Λ_a Λ_b Λ_c C₁ C₂)

/-- Minimum deviation from conjugacy pseudometric (Eq. (29), Remark 7):
$d_{\min}(f, g) = \sqrt{(\inf_{C \in U} r_1(C))^2 + (\inf_{C \in U} r_2(C))^2}$. -/
@[expose] noncomputable def dminResidual [Fintype κ]
    (Φ_f Φ_g : Matrix ι κ ℂ) (Λ_f Λ_g : Matrix ι ι ℂ) : ℝ :=
  deviationFromConjugacy (optEigTrajResidual Φ_f Φ_g) (optEigSystemResidual Λ_f Λ_g)

theorem dminResidual_def [Fintype κ]
    (Φ_f Φ_g : Matrix ι κ ℂ) (Λ_f Λ_g : Matrix ι ι ℂ) :
    dminResidual Φ_f Φ_g Λ_f Λ_g =
      deviationFromConjugacy (optEigTrajResidual Φ_f Φ_g) (optEigSystemResidual Λ_f Λ_g) :=
  rfl

theorem dminResidual_nonneg [Fintype κ]
    (Φ_f Φ_g : Matrix ι κ ℂ) (Λ_f Λ_g : Matrix ι ι ℂ) :
    0 ≤ dminResidual Φ_f Φ_g Λ_f Λ_g :=
  deviationFromConjugacy_nonneg _ _

@[simp]
theorem dminResidual_self [Fintype κ] (Φ : Matrix ι κ ℂ) (Λ : Matrix ι ι ℂ) :
    dminResidual Φ Φ Λ Λ = 0 := by
  simp [dminResidual_def]

theorem dminResidual_symm [Fintype κ]
    (Φ_f Φ_g : Matrix ι κ ℂ) (Λ_f Λ_g : Matrix ι ι ℂ) :
    dminResidual Φ_f Φ_g Λ_f Λ_g = dminResidual Φ_g Φ_f Λ_g Λ_f := by
  rw [dminResidual_def, dminResidual_def, optEigTrajResidual_symm, optEigSystemResidual_symm]

/-- **Triangle inequality for $d_{\min}$ (Remark 7)**: $d_{\min}$ is a genuine pseudometric on
pairs $(\Phi, \Lambda)$. -/
theorem dminResidual_triangle [Fintype κ]
    (Φ_a Φ_b Φ_c : Matrix ι κ ℂ) (Λ_a Λ_b Λ_c : Matrix ι ι ℂ) :
    dminResidual Φ_a Φ_c Λ_a Λ_c ≤
      dminResidual Φ_a Φ_b Λ_a Λ_b + dminResidual Φ_b Φ_c Λ_b Λ_c := by
  rw [dminResidual_def, dminResidual_def, dminResidual_def]
  exact (deviationFromConjugacy_monotone
      (optEigTrajResidual_nonneg Φ_a Φ_c) (optEigTrajResidual_triangle Φ_a Φ_b Φ_c)
      (optEigSystemResidual_nonneg Λ_a Λ_c) (optEigSystemResidual_triangle Λ_a Λ_b Λ_c)).trans
    (deviationFromConjugacy_triangle _ _ _ _)

end PseudometricAnalysis

section ParetoMinimizerExistence

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

private lemma unitaryGroup_set_isCompact :
    IsCompact {U : Matrix ι ι ℂ | U ∈ Matrix.unitaryGroup ι ℂ} := by
  have hclosed : IsClosed {U : Matrix ι ι ℂ | U ∈ Matrix.unitaryGroup ι ℂ} := by
    have heq : {U : Matrix ι ι ℂ | U ∈ Matrix.unitaryGroup ι ℂ} =
        ((fun U : Matrix ι ι ℂ ↦ U * Uᴴ) ⁻¹' {1}) ∩
          ((fun U : Matrix ι ι ℂ ↦ Uᴴ * U) ⁻¹' {1}) := by
      ext U
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
        Unitary.mem_iff, Matrix.star_eq_conjTranspose]
      tauto
    rw [heq]
    have hconj : Continuous (fun U : Matrix ι ι ℂ ↦ Uᴴ) := by
      refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
      simp only [Matrix.conjTranspose_apply]
      exact continuous_star.comp ((continuous_apply i).comp (continuous_apply j))
    exact (isClosed_singleton.preimage (continuous_id.mul hconj)).inter
      (isClosed_singleton.preimage (hconj.mul continuous_id))
  have hbounded : Bornology.IsBounded {U : Matrix ι ι ℂ | U ∈ Matrix.unitaryGroup ι ℂ} := by
    rw [isBounded_iff_forall_norm_le]
    refine ⟨Real.sqrt (Fintype.card ι), fun U hU ↦ ?_⟩
    have hsq : ‖U‖ ^ 2 = (Fintype.card ι : ℝ) := by
      have hU_mul : Uᴴ * U = 1 := by
        simpa only [Matrix.star_eq_conjTranspose] using Matrix.UnitaryGroup.star_mul_self ⟨U, hU⟩
      rw [Matrix.frobenius_norm_sq_eq_sum_normSq, Finset.sum_comm]
      calc ∑ j : ι, ∑ i : ι, Complex.normSq (U i j)
          = ∑ j : ι, (((Uᴴ * U) j j).re) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [mul_comm (star _), Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
        _ = ∑ _j : ι, (1 : ℝ) := by simp [hU_mul]
        _ = (Fintype.card ι : ℝ) := by simp
    exact Real.le_sqrt_of_sq_le hsq.le
  exact Metric.isCompact_of_isClosed_isBounded hclosed hbounded

omit [DecidableEq ι] in
private lemma continuous_eigTrajResidual_matrix (Φ_f Φ_g : Matrix ι κ ℂ) :
    Continuous (fun U : Matrix ι ι ℂ ↦ ‖Φ_g - U * Φ_f‖) := by
  classical
  have hmul : Continuous (fun U : Matrix ι ι ℂ ↦ U * Φ_f) := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    simp only [Matrix.mul_apply]
    have hsum : ∀ s : Finset ι,
        Continuous (fun U : Matrix ι ι ℂ ↦ ∑ k ∈ s, U i k * Φ_f k j) := by
      intro s
      induction s using Finset.induction with
      | empty =>
        simp only [Finset.sum_empty]
        exact continuous_const
      | @insert a s ha ih =>
        have hterm : Continuous (fun U : Matrix ι ι ℂ ↦ U i a * Φ_f a j) :=
          ((continuous_apply a).comp
            (continuous_apply i : Continuous (fun U : Matrix ι ι ℂ ↦ U i))).mul
            continuous_const
        simp_rw [Finset.sum_insert ha]
        exact hterm.add ih
    exact hsum Finset.univ
  exact (continuous_const.sub hmul).norm

private lemma continuous_unitaryEigSystemResidual_matrix (Λ_f Λ_g : Matrix ι ι ℂ) :
    Continuous (fun U : Matrix ι ι ℂ ↦ ‖Λ_f - Uᴴ * Λ_g * U‖) := by
  have hconj : Continuous (fun U : Matrix ι ι ℂ ↦ Uᴴ) := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    simp only [Matrix.conjTranspose_apply]
    exact continuous_star.comp ((continuous_apply i).comp (continuous_apply j))
  exact (continuous_const.sub ((hconj.mul continuous_const).mul continuous_id)).norm

/-- **Existence of a Pareto-optimal $r_1$-minimizer**: by compactness of $U(\iota)$ and
continuity of $r_1, r_2$, there always exists $C_{r_1} \in U(\iota)$ that minimizes $r_1$ over
$U(\iota)$ and is Pareto optimal (minimizing $r_2$ among all $r_1$-minimizers). -/
theorem exists_unitaryParetoOptimal_r1_min
    (Φ_f Φ_g : Matrix ι κ ℂ) (Λ_f Λ_g : Matrix ι ι ℂ) :
    ∃ C_r1 : Matrix.unitaryGroup ι ℂ,
      IsUnitaryParetoOptimal Φ_f Φ_g Λ_f Λ_g C_r1 ∧
      ∀ C : Matrix.unitaryGroup ι ℂ,
        eigTrajResidual Φ_f Φ_g C_r1 ≤ eigTrajResidual Φ_f Φ_g C := by
  let Uset : Set (Matrix ι ι ℂ) := {U | U ∈ Matrix.unitaryGroup ι ℂ}
  have hcomp : IsCompact Uset := unitaryGroup_set_isCompact
  have hne : Uset.Nonempty := ⟨1, Submonoid.one_mem _⟩
  obtain ⟨U₀, hU₀_mem, hU₀_min⟩ :=
    hcomp.exists_isMinOn hne (continuous_eigTrajResidual_matrix Φ_f Φ_g).continuousOn
  let S₁ : Set (Matrix ι ι ℂ) := Uset ∩ {U | ‖Φ_g - U * Φ_f‖ = ‖Φ_g - U₀ * Φ_f‖}
  have hS₁_comp : IsCompact S₁ :=
    hcomp.inter_right (isClosed_singleton.preimage (continuous_eigTrajResidual_matrix Φ_f Φ_g))
  have hS₁_ne : S₁.Nonempty := ⟨U₀, hU₀_mem, rfl⟩
  obtain ⟨U₁, hU₁_mem, hU₁_min⟩ :=
    hS₁_comp.exists_isMinOn hS₁_ne
      (continuous_unitaryEigSystemResidual_matrix Λ_f Λ_g).continuousOn
  have hU₁_eq : ‖Φ_g - U₁ * Φ_f‖ = ‖Φ_g - U₀ * Φ_f‖ := hU₁_mem.2
  have hmin1 : ∀ C : Matrix.unitaryGroup ι ℂ,
      eigTrajResidual Φ_f Φ_g U₁ ≤ eigTrajResidual Φ_f Φ_g C := fun C ↦ by
    change ‖Φ_g - U₁ * Φ_f‖ ≤ ‖Φ_g - (C : Matrix ι ι ℂ) * Φ_f‖
    rw [hU₁_eq]
    exact hU₀_min C.2
  refine ⟨⟨U₁, hU₁_mem.1⟩, fun C' hdom ↦ ?_, hmin1⟩
  rcases hdom with ⟨hlt1, _⟩ | ⟨hle1, hlt2⟩
  · exact absurd hlt1 (not_lt_of_ge (hmin1 C'))
  · have hC'_eq : ‖Φ_g - (C' : Matrix ι ι ℂ) * Φ_f‖ = ‖Φ_g - U₀ * Φ_f‖ :=
      le_antisymm (hle1.trans_eq hU₁_eq) (hU₀_min C'.2)
    have hle2 : ‖Λ_f - U₁ᴴ * Λ_g * U₁‖ ≤
        ‖Λ_f - (C' : Matrix ι ι ℂ)ᴴ * Λ_g * (C' : Matrix ι ι ℂ)‖ :=
      hU₁_min (show (C' : Matrix ι ι ℂ) ∈ S₁ from ⟨C'.2, hC'_eq⟩)
    exact absurd hlt2 (not_lt_of_ge hle2)

/-- **Existence of a Pareto-optimal $r_2$-minimizer**: by compactness of $U(\iota)$ and
continuity of $r_1, r_2$, there always exists $C_{r_2} \in U(\iota)$ that minimizes $r_2$ over
$U(\iota)$ and is Pareto optimal (minimizing $r_1$ among all $r_2$-minimizers). -/
theorem exists_unitaryParetoOptimal_r2_min
    (Φ_f Φ_g : Matrix ι κ ℂ) (Λ_f Λ_g : Matrix ι ι ℂ) :
    ∃ C_r2 : Matrix.unitaryGroup ι ℂ,
      IsUnitaryParetoOptimal Φ_f Φ_g Λ_f Λ_g C_r2 ∧
      ∀ C : Matrix.unitaryGroup ι ℂ,
        unitaryEigSystemResidual Λ_f Λ_g C_r2 ≤ unitaryEigSystemResidual Λ_f Λ_g C := by
  let Uset : Set (Matrix ι ι ℂ) := {U | U ∈ Matrix.unitaryGroup ι ℂ}
  have hcomp : IsCompact Uset := unitaryGroup_set_isCompact
  have hne : Uset.Nonempty := ⟨1, Submonoid.one_mem _⟩
  obtain ⟨U₀, hU₀_mem, hU₀_min⟩ :=
    hcomp.exists_isMinOn hne (continuous_unitaryEigSystemResidual_matrix Λ_f Λ_g).continuousOn
  let S₂ : Set (Matrix ι ι ℂ) := Uset ∩ {U | ‖Λ_f - Uᴴ * Λ_g * U‖ = ‖Λ_f - U₀ᴴ * Λ_g * U₀‖}
  have hS₂_comp : IsCompact S₂ :=
    hcomp.inter_right
      (isClosed_singleton.preimage (continuous_unitaryEigSystemResidual_matrix Λ_f Λ_g))
  have hS₂_ne : S₂.Nonempty := ⟨U₀, hU₀_mem, rfl⟩
  obtain ⟨U₂, hU₂_mem, hU₂_min⟩ :=
    hS₂_comp.exists_isMinOn hS₂_ne (continuous_eigTrajResidual_matrix Φ_f Φ_g).continuousOn
  have hU₂_eq : ‖Λ_f - U₂ᴴ * Λ_g * U₂‖ = ‖Λ_f - U₀ᴴ * Λ_g * U₀‖ := hU₂_mem.2
  have hmin2 : ∀ C : Matrix.unitaryGroup ι ℂ,
      unitaryEigSystemResidual Λ_f Λ_g ⟨U₂, hU₂_mem.1⟩ ≤ unitaryEigSystemResidual Λ_f Λ_g C :=
    fun C ↦ by
      change ‖Λ_f - U₂ᴴ * Λ_g * U₂‖ ≤ ‖Λ_f - (C : Matrix ι ι ℂ)ᴴ * Λ_g * (C : Matrix ι ι ℂ)‖
      rw [hU₂_eq]
      exact hU₀_min C.2
  refine ⟨⟨U₂, hU₂_mem.1⟩, fun C' hdom ↦ ?_, hmin2⟩
  rcases hdom with ⟨hlt1, hle2⟩ | ⟨_, hlt2⟩
  · have hC'_eq : ‖Λ_f - (C' : Matrix ι ι ℂ)ᴴ * Λ_g * (C' : Matrix ι ι ℂ)‖ =
        ‖Λ_f - U₀ᴴ * Λ_g * U₀‖ :=
      le_antisymm (hle2.trans_eq hU₂_eq) (hU₀_min C'.2)
    have hle1 : ‖Φ_g - U₂ * Φ_f‖ ≤ ‖Φ_g - (C' : Matrix ι ι ℂ) * Φ_f‖ :=
      hU₂_min (show (C' : Matrix ι ι ℂ) ∈ S₂ from ⟨C'.2, hC'_eq⟩)
    exact absurd hlt1 (not_lt_of_ge hle1)
  · exact absurd hlt2 (not_lt_of_ge (hmin2 C'))

end ParetoMinimizerExistence

section Remark7Counterexample

private def swapMat2 : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, 1; 1, 0]

private def swapUnitary2 : Matrix.unitaryGroup (Fin 2) ℂ :=
  ⟨swapMat2, by
    rw [Matrix.mem_unitaryGroup_iff']
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [swapMat2, Matrix.star_eq_conjTranspose, Matrix.mul_apply, Fin.sum_univ_two]⟩

private lemma unitary2_entry_normSq_sum (C : Matrix.unitaryGroup (Fin 2) ℂ) :
    Complex.normSq ((C : Matrix (Fin 2) (Fin 2) ℂ) 0 0) +
      Complex.normSq ((C : Matrix (Fin 2) (Fin 2) ℂ) 0 1) = 1 := by
  have hmul : (C : Matrix (Fin 2) (Fin 2) ℂ) * (C : Matrix (Fin 2) (Fin 2) ℂ)ᴴ = 1 :=
    unitary_mul_conjTranspose C
  have h00 := congr_arg Complex.re (congr_fun (congr_fun hmul 0) 0)
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
    Complex.one_re, Complex.add_re] at h00
  have hn0 : ((C : Matrix (Fin 2) (Fin 2) ℂ) 0 0 *
      star ((C : Matrix (Fin 2) (Fin 2) ℂ) 0 0)).re =
      Complex.normSq ((C : Matrix (Fin 2) (Fin 2) ℂ) 0 0) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
  have hn1 : ((C : Matrix (Fin 2) (Fin 2) ℂ) 0 1 *
      star ((C : Matrix (Fin 2) (Fin 2) ℂ) 0 1)).re =
      Complex.normSq ((C : Matrix (Fin 2) (Fin 2) ℂ) 0 1) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
  linarith

private lemma unitary2_col_normSq_sum (C : Matrix.unitaryGroup (Fin 2) ℂ) (j : Fin 2) :
    Complex.normSq ((C : Matrix (Fin 2) (Fin 2) ℂ) 0 j) +
      Complex.normSq ((C : Matrix (Fin 2) (Fin 2) ℂ) 1 j) = 1 := by
  have hmul : (C : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * (C : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.UnitaryGroup.star_mul_self C
  have hjj := congr_arg Complex.re (congr_fun (congr_fun hmul j) j)
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
    Complex.one_re, Complex.add_re] at hjj
  have hn0 : (star ((C : Matrix (Fin 2) (Fin 2) ℂ) 0 j) *
      (C : Matrix (Fin 2) (Fin 2) ℂ) 0 j).re =
      Complex.normSq ((C : Matrix (Fin 2) (Fin 2) ℂ) 0 j) := by
    rw [mul_comm (star _), Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
  have hn1 : (star ((C : Matrix (Fin 2) (Fin 2) ℂ) 1 j) *
      (C : Matrix (Fin 2) (Fin 2) ℂ) 1 j).re =
      Complex.normSq ((C : Matrix (Fin 2) (Fin 2) ℂ) 1 j) := by
    rw [mul_comm (star _), Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
  linarith

private lemma diag2_r2_sq_formula (lam_f lam_g : Fin 2 → ℂ)
    (C : Matrix.unitaryGroup (Fin 2) ℂ) :
    let p := Complex.normSq ((C : Matrix (Fin 2) (Fin 2) ℂ) 0 0)
    unitaryEigSystemResidual (Matrix.diagonal lam_f) (Matrix.diagonal lam_g) C ^ 2 =
      p * (Complex.normSq (lam_f 0 - lam_g 0) + Complex.normSq (lam_f 1 - lam_g 1)) +
      (1 - p) * (Complex.normSq (lam_f 0 - lam_g 1) + Complex.normSq (lam_f 1 - lam_g 0)) := by
  intro p
  have hrow := unitary2_entry_normSq_sum C
  have hcol0 := unitary2_col_normSq_sum C 0
  have hcol1 := unitary2_col_normSq_sum C 1
  have hc01 : Complex.normSq ((C : Matrix (Fin 2) (Fin 2) ℂ) 0 1) = 1 - p := by linarith
  have hc10 : Complex.normSq ((C : Matrix (Fin 2) (Fin 2) ℂ) 1 0) = 1 - p := by linarith
  have hc11 : Complex.normSq ((C : Matrix (Fin 2) (Fin 2) ℂ) 1 1) = p := by linarith
  rw [unitaryEigSystemResidual_diagonal_sq_eq]
  simp only [Fin.sum_univ_two, Complex.sq_norm]
  rw [hc01, hc10, hc11]
  ring

private lemma row_max_harmonic_eq_one {ι : Type*} {T : ℕ} (hT : 0 < T)
    (φ₀ lam : ι → ℂ) (hlam : ∀ i, ‖lam i‖ ≤ 1) (h0 : ∀ i, ‖φ₀ i * lam i‖ = 1) (i : ι) :
    Finset.univ.sup' ⟨⟨0, hT⟩, Finset.mem_univ _⟩
      (fun t : Fin T ↦ ‖harmonicTrajectoryMatrix φ₀ lam i t‖) = 1 := by
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun t _ ↦ ?_
    rw [harmonicTrajectoryMatrix_apply, pow_succ' (lam i), ← mul_assoc, norm_mul, h0 i, one_mul,
      norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (hlam i)
  · have hle := Finset.le_sup'
      (fun t : Fin T ↦ ‖harmonicTrajectoryMatrix φ₀ lam i t‖) (Finset.mem_univ (⟨0, hT⟩ : Fin T))
    have h0_val : (⟨0, hT⟩ : Fin T).val = 0 := rfl
    rw [harmonicTrajectoryMatrix_apply, h0_val, zero_add, pow_one, h0 i] at hle
    exact hle

private lemma le_of_sq_le {x y : ℝ} (hy : 0 ≤ y) (h : x ^ 2 ≤ y ^ 2) : x ≤ y := by
  have hdiff : (x - y) * (x + y) ≤ 0 := by linarith
  by_contra hlt
  push Not at hlt
  have hpos : 0 < (x - y) * (x + y) := mul_pos (by linarith) (by linarith)
  linarith

private lemma sum_fin_pow_lt_inv_pos {T : ℕ} {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    (∑ t : Fin T, r ^ t.val) < (1 - r)⁻¹ := by
  rw [Fin.sum_univ_eq_sum_range]
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have hmul : (∑ k ∈ Finset.range T, r ^ k) * (1 - r) = 1 - r ^ T := by
    have h := geom_sum_mul r T
    linarith
  have hrT : 0 < r ^ T := pow_pos hr0 T
  rw [← one_div, lt_div_iff₀ h1r]
  linarith


/-- **Counterexample to Remark 7 (lines 649–651) for $d_{\max}$**: even for three discrete-time
Koopman systems with genuine harmonic trajectory matrices $\Phi_{i,t} = \phi_{0,i}\lambda_i^{t+1}$
(`harmonicTrajectoryMatrix`) satisfying row-maximum normalization $\max_t |\Phi_{i,t}| = 1$ and
diagonal eigenvalue matrices $\Lambda_x = \mathrm{diag}(\lambda_x)$, Pareto-optimal single-objective
minimizers $(C_{r_1}, C_{r_2})$ exist for every pair, and **every** choice of Pareto-optimal
minimizers violates the triangle inequality $d_{\max}(a, c) + d_{\max}(c, b) \ge d_{\max}(a, b)$.

Explicitly, take $N_\Psi = 2$, $T = 144$, and
$\lambda_a = (1, \tfrac{3}{4} + i\tfrac{\sqrt{3}}{4})$,
$\lambda_c = (1, \tfrac{1}{2})$,
$\lambda_b = (1, \tfrac{3}{4} - i\tfrac{\sqrt{3}}{4})$ with
$\phi_{0,a} = \phi_{0,b} = (1, \tfrac{2}{\sqrt{3}})$ and $\phi_{0,c} = (1, 2)$.
For $(a, c)$ and $(c, b)$, the $r_2$-minimizers are precisely the diagonal unitary matrices
$\Gamma$ and Pareto optimality bounds $r_1(C_{r_2}) \le r_1(I_2) < 4$, giving
$d_{\max}(a, c) < 5$ and $d_{\max}(c, b) < 5$. For $(a, b)$, every $r_2$-minimizer has the swap
support $\Gamma P_{\mathrm{swap}}$, forcing $r_1(C_{r_2}) > 10$ and thus
$d_{\max}(a, c) + d_{\max}(c, b) < 10 < d_{\max}(a, b)$. -/
theorem dmax_triangle_counterexample :
    ∃ (T : ℕ) (hT : 0 < T)
      (φ₀_a φ₀_b φ₀_c lam_a lam_b lam_c : Fin 2 → ℂ),
      let Φ_a := harmonicTrajectoryMatrix (T := T) φ₀_a lam_a
      let Φ_b := harmonicTrajectoryMatrix (T := T) φ₀_b lam_b
      let Φ_c := harmonicTrajectoryMatrix (T := T) φ₀_c lam_c
      let Λ_a := Matrix.diagonal lam_a
      let Λ_b := Matrix.diagonal lam_b
      let Λ_c := Matrix.diagonal lam_c
      (∀ i, Finset.univ.sup' ⟨⟨0, hT⟩, Finset.mem_univ _⟩ (fun t : Fin T ↦ ‖Φ_a i t‖) = 1) ∧
      (∀ i, Finset.univ.sup' ⟨⟨0, hT⟩, Finset.mem_univ _⟩ (fun t : Fin T ↦ ‖Φ_b i t‖) = 1) ∧
      (∀ i, Finset.univ.sup' ⟨⟨0, hT⟩, Finset.mem_univ _⟩ (fun t : Fin T ↦ ‖Φ_c i t‖) = 1) ∧
      (∃ C_r1_ab C_r2_ab : Matrix.unitaryGroup (Fin 2) ℂ,
        IsUnitaryParetoOptimal Φ_a Φ_b Λ_a Λ_b C_r1_ab ∧
        (∀ C : Matrix.unitaryGroup (Fin 2) ℂ,
          eigTrajResidual Φ_a Φ_b C_r1_ab ≤ eigTrajResidual Φ_a Φ_b C) ∧
        IsUnitaryParetoOptimal Φ_a Φ_b Λ_a Λ_b C_r2_ab ∧
        (∀ C : Matrix.unitaryGroup (Fin 2) ℂ,
          unitaryEigSystemResidual Λ_a Λ_b C_r2_ab ≤ unitaryEigSystemResidual Λ_a Λ_b C)) ∧
      (∃ C_r1_ac C_r2_ac : Matrix.unitaryGroup (Fin 2) ℂ,
        IsUnitaryParetoOptimal Φ_a Φ_c Λ_a Λ_c C_r1_ac ∧
        (∀ C : Matrix.unitaryGroup (Fin 2) ℂ,
          eigTrajResidual Φ_a Φ_c C_r1_ac ≤ eigTrajResidual Φ_a Φ_c C) ∧
        IsUnitaryParetoOptimal Φ_a Φ_c Λ_a Λ_c C_r2_ac ∧
        (∀ C : Matrix.unitaryGroup (Fin 2) ℂ,
          unitaryEigSystemResidual Λ_a Λ_c C_r2_ac ≤ unitaryEigSystemResidual Λ_a Λ_c C)) ∧
      (∃ C_r1_cb C_r2_cb : Matrix.unitaryGroup (Fin 2) ℂ,
        IsUnitaryParetoOptimal Φ_c Φ_b Λ_c Λ_b C_r1_cb ∧
        (∀ C : Matrix.unitaryGroup (Fin 2) ℂ,
          eigTrajResidual Φ_c Φ_b C_r1_cb ≤ eigTrajResidual Φ_c Φ_b C) ∧
        IsUnitaryParetoOptimal Φ_c Φ_b Λ_c Λ_b C_r2_cb ∧
        (∀ C : Matrix.unitaryGroup (Fin 2) ℂ,
          unitaryEigSystemResidual Λ_c Λ_b C_r2_cb ≤ unitaryEigSystemResidual Λ_c Λ_b C)) ∧
      (∀ (C_r1_ab C_r2_ab C_r1_ac C_r2_ac C_r1_cb C_r2_cb : Matrix.unitaryGroup (Fin 2) ℂ),
        IsUnitaryParetoOptimal Φ_a Φ_b Λ_a Λ_b C_r1_ab →
        (∀ C : Matrix.unitaryGroup (Fin 2) ℂ,
          eigTrajResidual Φ_a Φ_b C_r1_ab ≤ eigTrajResidual Φ_a Φ_b C) →
        IsUnitaryParetoOptimal Φ_a Φ_b Λ_a Λ_b C_r2_ab →
        (∀ C : Matrix.unitaryGroup (Fin 2) ℂ,
          unitaryEigSystemResidual Λ_a Λ_b C_r2_ab ≤ unitaryEigSystemResidual Λ_a Λ_b C) →
        IsUnitaryParetoOptimal Φ_a Φ_c Λ_a Λ_c C_r1_ac →
        (∀ C : Matrix.unitaryGroup (Fin 2) ℂ,
          eigTrajResidual Φ_a Φ_c C_r1_ac ≤ eigTrajResidual Φ_a Φ_c C) →
        IsUnitaryParetoOptimal Φ_a Φ_c Λ_a Λ_c C_r2_ac →
        (∀ C : Matrix.unitaryGroup (Fin 2) ℂ,
          unitaryEigSystemResidual Λ_a Λ_c C_r2_ac ≤ unitaryEigSystemResidual Λ_a Λ_c C) →
        IsUnitaryParetoOptimal Φ_c Φ_b Λ_c Λ_b C_r1_cb →
        (∀ C : Matrix.unitaryGroup (Fin 2) ℂ,
          eigTrajResidual Φ_c Φ_b C_r1_cb ≤ eigTrajResidual Φ_c Φ_b C) →
        IsUnitaryParetoOptimal Φ_c Φ_b Λ_c Λ_b C_r2_cb →
        (∀ C : Matrix.unitaryGroup (Fin 2) ℂ,
          unitaryEigSystemResidual Λ_c Λ_b C_r2_cb ≤ unitaryEigSystemResidual Λ_c Λ_b C) →
        dmaxBound (eigTrajResidual Φ_a Φ_c C_r2_ac)
          (unitaryEigSystemResidual Λ_a Λ_c C_r1_ac) +
        dmaxBound (eigTrajResidual Φ_c Φ_b C_r2_cb)
          (unitaryEigSystemResidual Λ_c Λ_b C_r1_cb) <
        dmaxBound (eigTrajResidual Φ_a Φ_b C_r2_ab)
          (unitaryEigSystemResidual Λ_a Λ_b C_r1_ab)) := by
  let T : ℕ := 144
  have hT : 0 < T := by decide
  have hT_lb : (144 : ℝ) ≤ T := by norm_num
  refine ⟨T, hT, ?_⟩
  let s3 : ℝ := Real.sqrt 3
  have hs3_pos : 0 < s3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_sq : s3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  let lam_a : Fin 2 → ℂ := ![1, ((3 / 4 : ℝ) : ℂ) + ((s3 / 4 : ℝ) : ℂ) * Complex.I]
  let lam_c : Fin 2 → ℂ := ![1, (1 / 2 : ℂ)]
  let lam_b : Fin 2 → ℂ := ![1, ((3 / 4 : ℝ) : ℂ) - ((s3 / 4 : ℝ) : ℂ) * Complex.I]
  let φ₀_a : Fin 2 → ℂ := ![1, ((2 / s3 : ℝ) : ℂ)]
  let φ₀_c : Fin 2 → ℂ := ![1, 2]
  let φ₀_b : Fin 2 → ℂ := ![1, ((2 / s3 : ℝ) : ℂ)]
  let Φ_a := harmonicTrajectoryMatrix (T := T) φ₀_a lam_a
  let Φ_b := harmonicTrajectoryMatrix (T := T) φ₀_b lam_b
  let Φ_c := harmonicTrajectoryMatrix (T := T) φ₀_c lam_c
  let Λ_a := Matrix.diagonal lam_a
  let Λ_b := Matrix.diagonal lam_b
  let Λ_c := Matrix.diagonal lam_c
  have hla0 : lam_a 0 = 1 := rfl
  have hla1 : lam_a 1 = ((3 / 4 : ℝ) : ℂ) + ((s3 / 4 : ℝ) : ℂ) * Complex.I := rfl
  have hlc0 : lam_c 0 = 1 := rfl
  have hlc1 : lam_c 1 = (1 / 2 : ℂ) := rfl
  have hlb0 : lam_b 0 = 1 := rfl
  have hlb1 : lam_b 1 = ((3 / 4 : ℝ) : ℂ) + ((-(s3 / 4) : ℝ) : ℂ) * Complex.I := by
    change ((3 / 4 : ℝ) : ℂ) - ((s3 / 4 : ℝ) : ℂ) * Complex.I = _
    push_cast; ring
  have hφa0 : φ₀_a 0 = 1 := rfl
  have hφa1 : φ₀_a 1 = ((2 / s3 : ℝ) : ℂ) := rfl
  have hφc0 : φ₀_c 0 = 1 := rfl
  have hφc1 : φ₀_c 1 = 2 := rfl
  have hφb0 : φ₀_b 0 = 1 := rfl
  have hφb1 : φ₀_b 1 = ((2 / s3 : ℝ) : ℂ) := rfl
  have hns_a1 : Complex.normSq (lam_a 1) = 3 / 4 := by
    rw [hla1, Complex.normSq_add_mul_I]
    ring_nf
    rw [hs3_sq]
    norm_num
  have hns_b1 : Complex.normSq (lam_b 1) = 3 / 4 := by
    rw [hlb1, Complex.normSq_add_mul_I]
    ring_nf
    rw [hs3_sq]
    norm_num
  have hnorm_a1 : ‖lam_a 1‖ = s3 / 2 := by
    rw [Complex.norm_def, hns_a1]
    have h : (3 / 4 : ℝ) = (s3 / 2) ^ 2 := by rw [div_pow, hs3_sq]; norm_num
    rw [h, Real.sqrt_sq (by positivity)]
  have hnorm_b1 : ‖lam_b 1‖ = s3 / 2 := by
    rw [Complex.norm_def, hns_b1]
    have h : (3 / 4 : ℝ) = (s3 / 2) ^ 2 := by rw [div_pow, hs3_sq]; norm_num
    rw [h, Real.sqrt_sq (by positivity)]
  have hnorm_c1 : ‖lam_c 1‖ = 1 / 2 := by
    rw [hlc1]
    norm_num
  have hs3_lt : s3 < 7 / 4 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hnorm_a1_le : ∀ i : Fin 2, ‖lam_a i‖ ≤ 1 := Fin.forall_fin_two.mpr ⟨by
    rw [hla0, norm_one], by
    rw [hnorm_a1]; linarith⟩
  have hnorm_b1_le : ∀ i : Fin 2, ‖lam_b i‖ ≤ 1 := Fin.forall_fin_two.mpr ⟨by
    rw [hlb0, norm_one], by
    rw [hnorm_b1]; linarith⟩
  have hnorm_c1_le : ∀ i : Fin 2, ‖lam_c i‖ ≤ 1 := Fin.forall_fin_two.mpr ⟨by
    rw [hlc0, norm_one], by
    rw [hnorm_c1]; norm_num⟩
  have h0_a : ∀ i : Fin 2, ‖φ₀_a i * lam_a i‖ = 1 := Fin.forall_fin_two.mpr ⟨by
    rw [hφa0, hla0, mul_one, norm_one], by
    rw [norm_mul, hφa1, Complex.norm_real, Real.norm_of_nonneg (by positivity), hnorm_a1]
    field_simp⟩
  have h0_b : ∀ i : Fin 2, ‖φ₀_b i * lam_b i‖ = 1 := Fin.forall_fin_two.mpr ⟨by
    rw [hφb0, hlb0, mul_one, norm_one], by
    rw [norm_mul, hφb1, Complex.norm_real, Real.norm_of_nonneg (by positivity), hnorm_b1]
    field_simp⟩
  have h0_c : ∀ i : Fin 2, ‖φ₀_c i * lam_c i‖ = 1 := Fin.forall_fin_two.mpr ⟨by
    rw [hφc0, hlc0, mul_one, norm_one], by
    rw [norm_mul, hφc1, hnorm_c1]
    norm_num⟩
  have hmax_a := row_max_harmonic_eq_one hT φ₀_a lam_a hnorm_a1_le h0_a
  have hmax_b := row_max_harmonic_eq_one hT φ₀_b lam_b hnorm_b1_le h0_b
  have hmax_c := row_max_harmonic_eq_one hT φ₀_c lam_c hnorm_c1_le h0_c
  obtain ⟨Cr1_ab, hCr1_ab_po, hCr1_ab_min⟩ :=
    exists_unitaryParetoOptimal_r1_min Φ_a Φ_b Λ_a Λ_b
  obtain ⟨Cr2_ab, hCr2_ab_po, hCr2_ab_min⟩ :=
    exists_unitaryParetoOptimal_r2_min Φ_a Φ_b Λ_a Λ_b
  obtain ⟨Cr1_ac, hCr1_ac_po, hCr1_ac_min⟩ :=
    exists_unitaryParetoOptimal_r1_min Φ_a Φ_c Λ_a Λ_c
  obtain ⟨Cr2_ac, hCr2_ac_po, hCr2_ac_min⟩ :=
    exists_unitaryParetoOptimal_r2_min Φ_a Φ_c Λ_a Λ_c
  obtain ⟨Cr1_cb, hCr1_cb_po, hCr1_cb_min⟩ :=
    exists_unitaryParetoOptimal_r1_min Φ_c Φ_b Λ_c Λ_b
  obtain ⟨Cr2_cb, hCr2_cb_po, hCr2_cb_min⟩ :=
    exists_unitaryParetoOptimal_r2_min Φ_c Φ_b Λ_c Λ_b
  refine ⟨φ₀_a, φ₀_b, φ₀_c, lam_a, lam_b, lam_c,
    hmax_a, hmax_b, hmax_c,
    ⟨Cr1_ab, Cr2_ab, hCr1_ab_po, hCr1_ab_min, hCr2_ab_po, hCr2_ab_min⟩,
    ⟨Cr1_ac, Cr2_ac, hCr1_ac_po, hCr1_ac_min, hCr2_ac_po, hCr2_ac_min⟩,
    ⟨Cr1_cb, Cr2_cb, hCr1_cb_po, hCr1_cb_min, hCr2_cb_po, hCr2_cb_min⟩, ?_⟩
  -- NormSq of eigenvalue differences
  have hns_ac00 : Complex.normSq (lam_a 0 - lam_c 0) = 0 := by rw [hla0, hlc0, sub_self, map_zero]
  have hns_ac11 : Complex.normSq (lam_a 1 - lam_c 1) = 1 / 4 := by
    have h : lam_a 1 - lam_c 1 = ((1 / 4 : ℝ) : ℂ) + ((s3 / 4 : ℝ) : ℂ) * Complex.I := by
      rw [hla1, hlc1]; push_cast; ring
    rw [h, Complex.normSq_add_mul_I]; ring_nf; rw [hs3_sq]; norm_num
  have hns_ac01 : Complex.normSq (lam_a 0 - lam_c 1) = 1 / 4 := by
    have h : lam_a 0 - lam_c 1 = ((1 / 2 : ℝ) : ℂ) := by rw [hla0, hlc1]; norm_num
    rw [h, Complex.normSq_ofReal]; norm_num
  have hns_ac10 : Complex.normSq (lam_a 1 - lam_c 0) = 1 / 4 := by
    have h : lam_a 1 - lam_c 0 = ((-1 / 4 : ℝ) : ℂ) + ((s3 / 4 : ℝ) : ℂ) * Complex.I := by
      rw [hla1, hlc0]; push_cast; ring
    rw [h, Complex.normSq_add_mul_I]; ring_nf; rw [hs3_sq]; norm_num
  have hns_cb00 : Complex.normSq (lam_c 0 - lam_b 0) = 0 := by rw [hlc0, hlb0, sub_self, map_zero]
  have hns_cb11 : Complex.normSq (lam_c 1 - lam_b 1) = 1 / 4 := by
    have h : lam_c 1 - lam_b 1 = ((-1 / 4 : ℝ) : ℂ) + ((s3 / 4 : ℝ) : ℂ) * Complex.I := by
      rw [hlc1, hlb1]; push_cast; ring
    rw [h, Complex.normSq_add_mul_I]; ring_nf; rw [hs3_sq]; norm_num
  have hns_cb01 : Complex.normSq (lam_c 0 - lam_b 1) = 1 / 4 := by
    have h : lam_c 0 - lam_b 1 = ((1 / 4 : ℝ) : ℂ) + ((s3 / 4 : ℝ) : ℂ) * Complex.I := by
      rw [hlc0, hlb1]; push_cast; ring
    rw [h, Complex.normSq_add_mul_I]; ring_nf; rw [hs3_sq]; norm_num
  have hns_cb10 : Complex.normSq (lam_c 1 - lam_b 0) = 1 / 4 := by
    have h : lam_c 1 - lam_b 0 = ((-1 / 2 : ℝ) : ℂ) := by rw [hlc1, hlb0]; norm_num
    rw [h, Complex.normSq_ofReal]; norm_num
  have hns_ab00 : Complex.normSq (lam_a 0 - lam_b 0) = 0 := by rw [hla0, hlb0, sub_self, map_zero]
  have hns_ab11 : Complex.normSq (lam_a 1 - lam_b 1) = 3 / 4 := by
    have h : lam_a 1 - lam_b 1 = ((0 : ℝ) : ℂ) + ((s3 / 2 : ℝ) : ℂ) * Complex.I := by
      rw [hla1, hlb1]; push_cast; ring
    rw [h, Complex.normSq_add_mul_I]; ring_nf; rw [hs3_sq]; norm_num
  have hns_ab01 : Complex.normSq (lam_a 0 - lam_b 1) = 1 / 4 := by
    have h : lam_a 0 - lam_b 1 = ((1 / 4 : ℝ) : ℂ) + ((s3 / 4 : ℝ) : ℂ) * Complex.I := by
      rw [hla0, hlb1]; push_cast; ring
    rw [h, Complex.normSq_add_mul_I]; ring_nf; rw [hs3_sq]; norm_num
  have hns_ab10 : Complex.normSq (lam_a 1 - lam_b 0) = 1 / 4 := by
    have h : lam_a 1 - lam_b 0 = ((-1 / 4 : ℝ) : ℂ) + ((s3 / 4 : ℝ) : ℂ) * Complex.I := by
      rw [hla1, hlb0]; push_cast; ring
    rw [h, Complex.normSq_add_mul_I]; ring_nf; rw [hs3_sq]; norm_num
  have hr2_ac_sq : ∀ C : Matrix.unitaryGroup (Fin 2) ℂ,
      unitaryEigSystemResidual Λ_a Λ_c C ^ 2 =
        1 / 2 - Complex.normSq ((C : Matrix (Fin 2) (Fin 2) ℂ) 0 0) / 4 := fun C ↦ by
    dsimp only [Λ_a, Λ_c]
    rw [diag2_r2_sq_formula lam_a lam_c C, hns_ac00, hns_ac11, hns_ac01, hns_ac10]
    ring
  have hr2_cb_sq : ∀ C : Matrix.unitaryGroup (Fin 2) ℂ,
      unitaryEigSystemResidual Λ_c Λ_b C ^ 2 =
        1 / 2 - Complex.normSq ((C : Matrix (Fin 2) (Fin 2) ℂ) 0 0) / 4 := fun C ↦ by
    dsimp only [Λ_c, Λ_b]
    rw [diag2_r2_sq_formula lam_c lam_b C, hns_cb00, hns_cb11, hns_cb01, hns_cb10]
    ring
  have hr2_ab_sq : ∀ C : Matrix.unitaryGroup (Fin 2) ℂ,
      unitaryEigSystemResidual Λ_a Λ_b C ^ 2 =
        1 / 2 + Complex.normSq ((C : Matrix (Fin 2) (Fin 2) ℂ) 0 0) / 4 := fun C ↦ by
    dsimp only [Λ_a, Λ_b]
    rw [diag2_r2_sq_formula lam_a lam_b C, hns_ab00, hns_ab11, hns_ab01, hns_ab10]
    ring
  -- Row-1 norm sums
  have hsum_a1_sq : (∑ t : Fin T, ‖Φ_a 1 t‖ ^ 2) < 4 := by
    have hterm : ∀ t : Fin T, ‖Φ_a 1 t‖ ^ 2 = (3 / 4 : ℝ) ^ t.val := fun t ↦ by
      rw [show Φ_a 1 t = harmonicTrajectoryMatrix φ₀_a lam_a 1 t from rfl,
        harmonicTrajectoryMatrix_apply, pow_succ' (lam_a 1), ← mul_assoc, norm_mul, h0_a 1,
        one_mul, norm_pow, ← pow_mul, mul_comm t.val 2, pow_mul, hnorm_a1, div_pow, hs3_sq]
      norm_num
    simp_rw [hterm]
    have hlt := sum_fin_pow_lt_inv_pos (T := T) (r := (3 / 4 : ℝ)) (by norm_num) (by norm_num)
    linarith
  have hsum_b1_sq : (∑ t : Fin T, ‖Φ_b 1 t‖ ^ 2) < 4 := by
    have hterm : ∀ t : Fin T, ‖Φ_b 1 t‖ ^ 2 = (3 / 4 : ℝ) ^ t.val := fun t ↦ by
      rw [show Φ_b 1 t = harmonicTrajectoryMatrix φ₀_b lam_b 1 t from rfl,
        harmonicTrajectoryMatrix_apply, pow_succ' (lam_b 1), ← mul_assoc, norm_mul, h0_b 1,
        one_mul, norm_pow, ← pow_mul, mul_comm t.val 2, pow_mul, hnorm_b1, div_pow, hs3_sq]
      norm_num
    simp_rw [hterm]
    have hlt := sum_fin_pow_lt_inv_pos (T := T) (r := (3 / 4 : ℝ)) (by norm_num) (by norm_num)
    linarith
  have hsum_c1_sq : (∑ t : Fin T, ‖Φ_c 1 t‖ ^ 2) < 4 := by
    have hterm : ∀ t : Fin T, ‖Φ_c 1 t‖ ^ 2 = (1 / 4 : ℝ) ^ t.val := fun t ↦ by
      rw [show Φ_c 1 t = harmonicTrajectoryMatrix φ₀_c lam_c 1 t from rfl,
        harmonicTrajectoryMatrix_apply, pow_succ' (lam_c 1), ← mul_assoc, norm_mul, h0_c 1,
        one_mul, norm_pow, ← pow_mul, mul_comm t.val 2, pow_mul, hnorm_c1]
      norm_num
    simp_rw [hterm]
    have hlt := sum_fin_pow_lt_inv_pos (T := T) (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num)
    linarith
  have hsum_a1_norm : (∑ t : Fin T, ‖Φ_a 1 t‖) < 8 := by
    have hterm : ∀ t : Fin T, ‖Φ_a 1 t‖ = (s3 / 2 : ℝ) ^ t.val := fun t ↦ by
      rw [show Φ_a 1 t = harmonicTrajectoryMatrix φ₀_a lam_a 1 t from rfl,
        harmonicTrajectoryMatrix_apply, pow_succ' (lam_a 1), ← mul_assoc, norm_mul, h0_a 1,
        one_mul, norm_pow, hnorm_a1]
    simp_rw [hterm]
    have hlt := sum_fin_pow_lt_inv_pos (T := T) (r := s3 / 2) (by positivity) (by linarith)
    have hinv : (1 - s3 / 2)⁻¹ < 8 := by
      rw [inv_lt_iff_one_lt_mul₀ (by linarith)]
      linarith
    linarith
  have hr1_one_ac_sq : eigTrajResidual Φ_a Φ_c (1 : Matrix.unitaryGroup (Fin 2) ℂ) ^ 2 < 16 := by
    rw [eigTrajResidual_def, Matrix.frobenius_norm_sq_eq_sum_normSq]
    simp only [Matrix.UnitaryGroup.one_val, Matrix.one_mul, Fin.sum_univ_two]
    have hrow0 : ∑ t : Fin T, Complex.normSq ((Φ_c - Φ_a) 0 t) = 0 := by
      refine Finset.sum_eq_zero fun t _ ↦ ?_
      simp [Φ_c, Φ_a, harmonicTrajectoryMatrix_apply, hφc0, hφa0, hlc0, hla0]
    have hrow1 : ∑ t : Fin T, Complex.normSq ((Φ_c - Φ_a) 1 t) ≤
        2 * (∑ t : Fin T, ‖Φ_c 1 t‖ ^ 2 + ∑ t : Fin T, ‖Φ_a 1 t‖ ^ 2) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun t _ ↦ ?_
      rw [Matrix.sub_apply, Complex.normSq_eq_norm_sq]
      have htri : ‖Φ_c 1 t - Φ_a 1 t‖ ≤ ‖Φ_c 1 t‖ + ‖Φ_a 1 t‖ := norm_sub_le _ _
      have hsq1 : ‖Φ_c 1 t - Φ_a 1 t‖ ^ 2 ≤ (‖Φ_c 1 t‖ + ‖Φ_a 1 t‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 2
      have hsq2 : (‖Φ_c 1 t‖ + ‖Φ_a 1 t‖) ^ 2 ≤ 2 * (‖Φ_c 1 t‖ ^ 2 + ‖Φ_a 1 t‖ ^ 2) := by
        linarith [sq_nonneg (‖Φ_c 1 t‖ - ‖Φ_a 1 t‖)]
      exact hsq1.trans hsq2
    rw [hrow0, zero_add]
    exact hrow1.trans_lt (by linarith [hsum_c1_sq, hsum_a1_sq])
  have hr1_one_cb_sq : eigTrajResidual Φ_c Φ_b (1 : Matrix.unitaryGroup (Fin 2) ℂ) ^ 2 < 16 := by
    rw [eigTrajResidual_def, Matrix.frobenius_norm_sq_eq_sum_normSq]
    simp only [Matrix.UnitaryGroup.one_val, Matrix.one_mul, Fin.sum_univ_two]
    have hrow0 : ∑ t : Fin T, Complex.normSq ((Φ_b - Φ_c) 0 t) = 0 := by
      refine Finset.sum_eq_zero fun t _ ↦ ?_
      simp [Φ_b, Φ_c, harmonicTrajectoryMatrix_apply, hφb0, hφc0, hlb0, hlc0]
    have hrow1 : ∑ t : Fin T, Complex.normSq ((Φ_b - Φ_c) 1 t) ≤
        2 * (∑ t : Fin T, ‖Φ_b 1 t‖ ^ 2 + ∑ t : Fin T, ‖Φ_c 1 t‖ ^ 2) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun t _ ↦ ?_
      rw [Matrix.sub_apply, Complex.normSq_eq_norm_sq]
      have htri : ‖Φ_b 1 t - Φ_c 1 t‖ ≤ ‖Φ_b 1 t‖ + ‖Φ_c 1 t‖ := norm_sub_le _ _
      have hsq1 : ‖Φ_b 1 t - Φ_c 1 t‖ ^ 2 ≤ (‖Φ_b 1 t‖ + ‖Φ_c 1 t‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 2
      have hsq2 : (‖Φ_b 1 t‖ + ‖Φ_c 1 t‖) ^ 2 ≤ 2 * (‖Φ_b 1 t‖ ^ 2 + ‖Φ_c 1 t‖ ^ 2) := by
        linarith [sq_nonneg (‖Φ_b 1 t‖ - ‖Φ_c 1 t‖)]
      exact hsq1.trans hsq2
    rw [hrow0, zero_add]
    exact hrow1.trans_lt (by linarith [hsum_b1_sq, hsum_c1_sq])
  -- Now prove the universally quantified triangle inequality violation
  intro C_r1_ab C_r2_ab C_r1_ac C_r2_ac C_r1_cb C_r2_cb
    _ _ _ hCr2_ab_m _ _ hCr2_ac_po hCr2_ac_m _ _ hCr2_cb_po hCr2_cb_m
  -- Upper bound on dmax(a, c)
  have hdmax_ac : dmaxBound (eigTrajResidual Φ_a Φ_c C_r2_ac)
      (unitaryEigSystemResidual Λ_a Λ_c C_r1_ac) < 5 := by
    have hr2_one_le :
        unitaryEigSystemResidual Λ_a Λ_c 1 ≤ unitaryEigSystemResidual Λ_a Λ_c C_r2_ac := by
      refine le_of_sq_le (norm_nonneg _) ?_
      rw [hr2_ac_sq 1, hr2_ac_sq C_r2_ac]
      have hle : Complex.normSq ((C_r2_ac : Matrix (Fin 2) (Fin 2) ℂ) 0 0) ≤ 1 := by
        linarith [unitary2_entry_normSq_sum C_r2_ac,
          Complex.normSq_nonneg ((C_r2_ac : Matrix (Fin 2) (Fin 2) ℂ) 0 1)]
      simp only [Matrix.UnitaryGroup.one_val, Matrix.one_apply_eq, Complex.normSq_one]
      linarith
    have hr1_ac_le : eigTrajResidual Φ_a Φ_c C_r2_ac ≤
        eigTrajResidual Φ_a Φ_c (1 : Matrix.unitaryGroup (Fin 2) ℂ) := by
      by_contra hlt
      push Not at hlt
      exact hCr2_ac_po 1 (Or.inl ⟨hlt, hr2_one_le⟩)
    have hr1_ac_sq : eigTrajResidual Φ_a Φ_c C_r2_ac ^ 2 < 16 := by
      have hsq : eigTrajResidual Φ_a Φ_c C_r2_ac ^ 2 ≤
          eigTrajResidual Φ_a Φ_c (1 : Matrix.unitaryGroup (Fin 2) ℂ) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hr1_ac_le 2
      exact lt_of_le_of_lt hsq hr1_one_ac_sq
    have hr2_ac_C_sq : unitaryEigSystemResidual Λ_a Λ_c C_r1_ac ^ 2 ≤ 1 / 2 := by
      rw [hr2_ac_sq C_r1_ac]
      linarith [Complex.normSq_nonneg ((C_r1_ac : Matrix (Fin 2) (Fin 2) ℂ) 0 0)]
    rw [dmaxBound_def, deviationFromConjugacy_def, Real.sqrt_lt' (by norm_num)]
    calc eigTrajResidual Φ_a Φ_c C_r2_ac ^ 2 + unitaryEigSystemResidual Λ_a Λ_c C_r1_ac ^ 2
        < 16 + (1 / 2 : ℝ) := add_lt_add_of_lt_of_le hr1_ac_sq hr2_ac_C_sq
      _ < 5 ^ 2 := by norm_num
  -- Upper bound on dmax(c, b)
  have hdmax_cb : dmaxBound (eigTrajResidual Φ_c Φ_b C_r2_cb)
      (unitaryEigSystemResidual Λ_c Λ_b C_r1_cb) < 5 := by
    have hr2_one_le :
        unitaryEigSystemResidual Λ_c Λ_b 1 ≤ unitaryEigSystemResidual Λ_c Λ_b C_r2_cb := by
      refine le_of_sq_le (norm_nonneg _) ?_
      rw [hr2_cb_sq 1, hr2_cb_sq C_r2_cb]
      have hle : Complex.normSq ((C_r2_cb : Matrix (Fin 2) (Fin 2) ℂ) 0 0) ≤ 1 := by
        linarith [unitary2_entry_normSq_sum C_r2_cb,
          Complex.normSq_nonneg ((C_r2_cb : Matrix (Fin 2) (Fin 2) ℂ) 0 1)]
      simp only [Matrix.UnitaryGroup.one_val, Matrix.one_apply_eq, Complex.normSq_one]
      linarith
    have hr1_cb_le : eigTrajResidual Φ_c Φ_b C_r2_cb ≤
        eigTrajResidual Φ_c Φ_b (1 : Matrix.unitaryGroup (Fin 2) ℂ) := by
      by_contra hlt
      push Not at hlt
      exact hCr2_cb_po 1 (Or.inl ⟨hlt, hr2_one_le⟩)
    have hr1_cb_sq : eigTrajResidual Φ_c Φ_b C_r2_cb ^ 2 < 16 := by
      have hsq : eigTrajResidual Φ_c Φ_b C_r2_cb ^ 2 ≤
          eigTrajResidual Φ_c Φ_b (1 : Matrix.unitaryGroup (Fin 2) ℂ) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hr1_cb_le 2
      exact lt_of_le_of_lt hsq hr1_one_cb_sq
    have hr2_cb_C_sq : unitaryEigSystemResidual Λ_c Λ_b C_r1_cb ^ 2 ≤ 1 / 2 := by
      rw [hr2_cb_sq C_r1_cb]
      linarith [Complex.normSq_nonneg ((C_r1_cb : Matrix (Fin 2) (Fin 2) ℂ) 0 0)]
    rw [dmaxBound_def, deviationFromConjugacy_def, Real.sqrt_lt' (by norm_num)]
    calc eigTrajResidual Φ_c Φ_b C_r2_cb ^ 2 + unitaryEigSystemResidual Λ_c Λ_b C_r1_cb ^ 2
        < 16 + (1 / 2 : ℝ) := add_lt_add_of_lt_of_le hr1_cb_sq hr2_cb_C_sq
      _ < 5 ^ 2 := by norm_num
  -- Lower bound on dmax(a, b)
  have hdmax_ab : 10 < dmaxBound (eigTrajResidual Φ_a Φ_b C_r2_ab)
      (unitaryEigSystemResidual Λ_a Λ_b C_r1_ab) := by
    have hmin_swap := hCr2_ab_m swapUnitary2
    have hsq_le : unitaryEigSystemResidual Λ_a Λ_b C_r2_ab ^ 2 ≤
        unitaryEigSystemResidual Λ_a Λ_b swapUnitary2 ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hmin_swap 2
    rw [hr2_ab_sq C_r2_ab, hr2_ab_sq swapUnitary2] at hsq_le
    have hswap00 : Complex.normSq ((swapUnitary2 : Matrix (Fin 2) (Fin 2) ℂ) 0 0) = 0 := by
      simp [swapUnitary2, swapMat2]
    rw [hswap00] at hsq_le
    have hc00_ns : Complex.normSq ((C_r2_ab : Matrix (Fin 2) (Fin 2) ℂ) 0 0) = 0 :=
      le_antisymm (by linarith) (Complex.normSq_nonneg _)
    have hc00 : (C_r2_ab : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = 0 :=
      Complex.normSq_eq_zero.mp hc00_ns
    have hc01_ns : Complex.normSq ((C_r2_ab : Matrix (Fin 2) (Fin 2) ℂ) 0 1) = 1 := by
      linarith [unitary2_entry_normSq_sum C_r2_ab]
    have hc01_norm : ‖(C_r2_ab : Matrix (Fin 2) (Fin 2) ℂ) 0 1‖ = 1 := by
      rw [Complex.norm_def, hc01_ns, Real.sqrt_one]
    have hr1_ab_gt : (10 : ℝ) ^ 2 < eigTrajResidual Φ_a Φ_b C_r2_ab ^ 2 := by
      rw [eigTrajResidual_def, Matrix.frobenius_norm_sq_eq_sum_normSq, Fin.sum_univ_two]
      have hrow1_nonneg : 0 ≤ ∑ t : Fin T,
          Complex.normSq ((Φ_b - (C_r2_ab : Matrix (Fin 2) (Fin 2) ℂ) * Φ_a) 1 t) :=
        Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _
      have hrow0_lb : 128 < ∑ t : Fin T,
          Complex.normSq ((Φ_b - (C_r2_ab : Matrix (Fin 2) (Fin 2) ℂ) * Φ_a) 0 t) := by
        have hterm : ∀ t : Fin T,
            1 - 2 * ‖Φ_a 1 t‖ ≤
              Complex.normSq ((Φ_b - (C_r2_ab : Matrix (Fin 2) (Fin 2) ℂ) * Φ_a) 0 t) := by
          intro t
          rw [Complex.normSq_eq_norm_sq, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two,
            hc00, zero_mul, zero_add]
          have hΦb0 : Φ_b 0 t = 1 := by
            simp [Φ_b, harmonicTrajectoryMatrix_apply, hφb0, hlb0]
          rw [hΦb0]
          have htri : 1 - ‖Φ_a 1 t‖ ≤ ‖1 - (C_r2_ab : Matrix (Fin 2) (Fin 2) ℂ) 0 1 * Φ_a 1 t‖ := by
            have h1 := norm_sub_norm_le (1 : ℂ) ((C_r2_ab : Matrix (Fin 2) (Fin 2) ℂ) 0 1 * Φ_a 1 t)
            rw [norm_one, norm_mul, hc01_norm, one_mul] at h1
            exact h1
          have hle1 : ‖Φ_a 1 t‖ ≤ 1 := by
            rw [show Φ_a 1 t = harmonicTrajectoryMatrix φ₀_a lam_a 1 t from rfl,
              harmonicTrajectoryMatrix_apply, pow_succ' (lam_a 1), ← mul_assoc, norm_mul, h0_a 1,
              one_mul, norm_pow]
            exact pow_le_one₀ (norm_nonneg _) (hnorm_a1_le 1)
          have hsq1 : (1 - ‖Φ_a 1 t‖) ^ 2 ≤
              ‖1 - (C_r2_ab : Matrix (Fin 2) (Fin 2) ℂ) 0 1 * Φ_a 1 t‖ ^ 2 :=
            pow_le_pow_left₀ (sub_nonneg.mpr hle1) htri 2
          have hlin : 1 - 2 * ‖Φ_a 1 t‖ ≤ (1 - ‖Φ_a 1 t‖) ^ 2 := by
            linarith [sq_nonneg ‖Φ_a 1 t‖]
          exact hlin.trans hsq1
        calc (128 : ℝ)
            < (T : ℝ) - 2 * (∑ t : Fin T, ‖Φ_a 1 t‖) := by linarith
          _ = ∑ _t : Fin T, (1 : ℝ) - 2 * (∑ t : Fin T, ‖Φ_a 1 t‖) := by simp
          _ = ∑ t : Fin T, (1 - 2 * ‖Φ_a 1 t‖) := by
              rw [Finset.sum_sub_distrib, Finset.mul_sum]
          _ ≤ ∑ t : Fin T,
              Complex.normSq ((Φ_b - (C_r2_ab : Matrix (Fin 2) (Fin 2) ℂ) * Φ_a) 0 t) :=
              Finset.sum_le_sum fun t _ ↦ hterm t
      calc (10 : ℝ) ^ 2 < 128 := by norm_num
        _ < ∑ t : Fin T,
            Complex.normSq ((Φ_b - (C_r2_ab : Matrix (Fin 2) (Fin 2) ℂ) * Φ_a) 0 t) := hrow0_lb
        _ ≤ _ := le_add_of_nonneg_right hrow1_nonneg
    rw [dmaxBound_def, deviationFromConjugacy_def, Real.lt_sqrt (by norm_num)]
    exact lt_of_lt_of_le hr1_ab_gt
      (le_add_of_nonneg_right (sq_nonneg (unitaryEigSystemResidual Λ_a Λ_b C_r1_ab)))
  exact ((add_lt_add hdmax_ac hdmax_cb).trans_le (by norm_num)).trans hdmax_ab

end Remark7Counterexample

section Witnesses

/-- Non-degenerate witness showing `IsUnitaryParetoOptimal` is inhabited on distinct-eigenvalue
$2 \times 2$ systems. -/
theorem isUnitaryParetoOptimal_witness :
    let Φ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, 2]
    let Λ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, 2]
    IsUnitaryParetoOptimal Φ Φ Λ Λ 1 := by
  intro Φ Λ C'
  have hr1 :
      eigTrajResidual Φ Φ ((1 : Matrix.unitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) = 0 := by
    simp [eigTrajResidual_def]
  have hr2 : unitaryEigSystemResidual Λ Λ 1 = 0 := by simp [unitaryEigSystemResidual_def]
  have hn1 : 0 ≤ eigTrajResidual Φ Φ C' := norm_nonneg _
  have hn2 : 0 ≤ unitaryEigSystemResidual Λ Λ C' := norm_nonneg _
  rw [hr1, hr2]
  rintro (⟨h1, _⟩ | ⟨_, h2⟩) <;> linarith

/-- Positive evaluation witness showing `dminResidual` does not collapse to zero. -/
theorem dminResidual_pos_witness :
    let Φ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, 2]
    let Λ₁ : Matrix (Fin 2) (Fin 2) ℂ := 1
    let Λ₂ : Matrix (Fin 2) (Fin 2) ℂ := (2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
    0 < dminResidual Φ Φ Λ₁ Λ₂ := by
  intro Φ Λ₁ Λ₂
  have hconst : ∀ C : Matrix.unitaryGroup (Fin 2) ℂ,
      unitaryEigSystemResidual Λ₁ Λ₂ C = Real.sqrt 2 := by
    intro C
    have hCstar : (C : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * (C : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
      simpa only [Matrix.star_eq_conjTranspose] using Matrix.UnitaryGroup.star_mul_self C
    have hdiff : Λ₁ - (C : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * Λ₂ * (C : Matrix (Fin 2) (Fin 2) ℂ) =
        -(1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      simp only [Λ₁, Λ₂, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hCstar]
      ext i j
      fin_cases i <;> fin_cases j <;> simp <;> norm_num
    rw [unitaryEigSystemResidual_def, hdiff, norm_neg]
    have hsq : ‖(1 : Matrix (Fin 2) (Fin 2) ℂ)‖ ^ 2 = 2 := by
      rw [Matrix.frobenius_norm_sq_eq_sum_normSq]
      simp [Fin.sum_univ_two]
      norm_num
    exact ((Real.sqrt_eq_iff_eq_sq (by norm_num) (norm_nonneg _)).mpr hsq.symm).symm
  have hopt : optEigSystemResidual Λ₁ Λ₂ = Real.sqrt 2 := by
    rw [optEigSystemResidual_def]
    have hrange : (Set.range fun C : Matrix.unitaryGroup (Fin 2) ℂ ↦
        unitaryEigSystemResidual Λ₁ Λ₂ C) = {Real.sqrt 2} := by
      ext x
      simp only [Set.mem_range, Set.mem_singleton_iff]
      constructor
      · rintro ⟨C, rfl⟩
        exact hconst C
      · rintro rfl
        exact ⟨1, hconst 1⟩
    rw [hrange, csInf_singleton]
  rw [dminResidual_def, optEigTrajResidual_self, hopt, deviationFromConjugacy_def]
  norm_num

end Witnesses

end Papers.arxiv_2409_18681
