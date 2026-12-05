module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bryan Glaz, "Efficient pseudometrics for
   data-driven comparisons of nonlinear dynamical systems", arXiv:2409.18681,
   https://arxiv.org/abs/2409.18681, DOI: https://doi.org/10.1007/s11071-025-11085-4. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_18681.Basic
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Geometry of Pareto Optimality, Stone's Average Distance, and Pseudometric Analysis

This module formalizes Definition 2 (lines 358–360), Section 4.2.2 (`\label{avg_pareto}`, Eq.
21), and Remark 5 (lines 649–651) of Bryan
Glaz, *Efficient pseudometrics for data-driven comparisons of nonlinear dynamical systems*
(`arXiv:2409.18681`), proved under standard Lean axioms.

## Main declarations

- `deviationFromConjugacy`: Euclidean deviation from conjugacy $d(r_1, r_2) = \sqrt{r_1^2 + r_2^2}$
  (Definition 2), together with nonnegativity, self-vanishing, componentwise monotonicity, and
  the Euclidean triangle inequality `deviationFromConjugacy_triangle`.
- `IsUnitaryParetoOptimal`, `pareto_point_mem_boundingRect`, `dminBound`, `dmaxBound`,
  `dminBound_le_deviationFromConjugacy`, `deviationFromConjugacy_le_dmaxBound`: bounding-rectangle
  containment for all unitary Pareto optimal points (`\label{avg_pareto}`, Fig. `\label{pareto}`).
- `stoneCornerFactor`, `davgBound`, `davgBound_eq_double_integral`: Stone's (1991) closed-form
  average Euclidean distance over a positive rectangle $[a_1, b_1] \times [a_2, b_2]$ and its
  exact two-dimensional Fundamental Theorem of Calculus verification.
- `optEigTrajResidual`, `optEigSystemResidual`, `dminResidual`: unitary infimal trajectory and
  system residuals and the lower-bound conjugacy pseudometric $d_{\min}$, proved to satisfy
  nonnegativity, self-vanishing, symmetry, and the triangle inequality.
- `dmax_triangle_counterexample`: explicit $2 \times 2$ complex matrix counterexample showing
  that $d_{\max}$ evaluated at cross-minimizers $(C_{r_1}, C_{r_2})$ violates the triangle
  inequality in general (Remark 5 erratum).

## Source correspondence

- `metrics_paper_arxiv.tex`:
  - Definition 2 (lines 358–360)
  - Theorem `\label{avg_pareto}`, Eqs. `\label{dmin}`, `\label{davg}` (lines
    564–641) and Fig. `\label{pareto}` (`pareto.pdf`)
  - Remark 5 (lines 649–651)

## Formalization Notes

- Remark 5 (lines 649–651) asserts that all three deviations $d_{\min}$, $d_{\max}$, and
  $d_{\mathrm{avg}}$ in Eqs. `\label{dmin}`–`\label{davg}` are pseudometrics because they are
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

/-- **Theorem `\label{avg_pareto}` (Bounding rectangle containment)**: if $C_{r_1}$ minimizes
$r_1$ over $U(N_\Psi)$ and $C_{r_2}$ minimizes $r_2$ over $U(N_\Psi)$, then every unitary Pareto
optimal transformation $C$ lies inside the bounding rectangle
$[r_1(C_{r_1}), r_1(C_{r_2})] \times [r_2(C_{r_2}), r_2(C_{r_1})]$ (Fig. `\label{pareto}`). -/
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

/-- **Theorem `\label{avg_pareto}` (Extremal deviation bounds)**: for every unitary Pareto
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

/-- Stone's (1991) corner factor $A(\Delta_1, \Delta_2)$ appearing in Eq. `\label{davg}`:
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
in Eq. `\label{davg}` via Stone's four-corner alternating formula. -/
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
  ring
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

private lemma frobenius_norm_unitary_mul [Fintype κ]
    (U : Matrix.unitaryGroup ι ℂ) (A : Matrix ι κ ℂ) :
    ‖(U : Matrix ι ι ℂ) * A‖ = ‖A‖ := by
  classical
  have hU_star : (U : Matrix ι ι ℂ)ᴴ * (U : Matrix ι ι ℂ) = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.UnitaryGroup.star_mul_self U
  have hsq : ‖(U : Matrix ι ι ℂ) * A‖ ^ 2 = ‖A‖ ^ 2 := by
    rw [Matrix.frobenius_norm_sq_eq_sum_normSq, Matrix.frobenius_norm_sq_eq_sum_normSq]
    rw [Finset.sum_comm]
    nth_rw 2 [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    calc ∑ i : ι, Complex.normSq (((U : Matrix ι ι ℂ) * A) i j)
        = ∑ i : ι, (((U : Matrix ι ι ℂ) * A) i j * star (((U : Matrix ι ι ℂ) * A) i j)).re := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
      _ = (∑ i : ι, ∑ l : ι, ∑ k : ι,
            star (A l j) * (star ((U : Matrix ι ι ℂ) i l) * (U : Matrix ι ι ℂ) i k) *
              A k j).re := by
          rw [Complex.re_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          congr 1
          simp only [Matrix.mul_apply, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
          ring
      _ = (∑ l : ι, ∑ k : ι,
            star (A l j) * (((U : Matrix ι ι ℂ)ᴴ * (U : Matrix ι ι ℂ)) l k) * A k j).re := by
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.mul_sum, Finset.sum_mul]
      _ = (∑ l : ι, A l j * star (A l j)).re := by
          rw [hU_star]
          congr 1
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          simp [Matrix.one_apply, mul_comm]
      _ = ∑ l : ι, Complex.normSq (A l j) := by
          rw [Complex.re_sum]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
  nlinarith [norm_nonneg ((U : Matrix ι ι ℂ) * A), norm_nonneg A]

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

/-- Minimum deviation from conjugacy pseudometric (`\label{dmin}`, Remark 5):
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

/-- **Triangle inequality for $d_{\min}$ (Remark 5)**: $d_{\min}$ is a genuine pseudometric on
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

section Remark5Counterexample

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

private lemma diag2_unitary_residual_sq {lx ly : ℂ}
    (hlx : Complex.normSq lx = 1) (hly : Complex.normSq ly = 1)
    (C : Matrix.unitaryGroup (Fin 2) ℂ) :
    unitaryEigSystemResidual (Matrix.diagonal ![lx, 0]) (Matrix.diagonal ![ly, 0]) C ^ 2 =
      2 - 2 * (lx * star ly).re * Complex.normSq ((C : Matrix (Fin 2) (Fin 2) ℂ) 0 0) := by
  rw [unitaryEigSystemResidual_def, Matrix.frobenius_norm_sq_eq_sum_normSq]
  simp only [Fin.sum_univ_two, Matrix.sub_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.diagonal_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    ↓reduceIte, Fin.isValue, zero_ne_one, one_ne_zero, mul_zero, add_zero, zero_mul]
  set c00 := (C : Matrix (Fin 2) (Fin 2) ℂ) 0 0
  set c01 := (C : Matrix (Fin 2) (Fin 2) ℂ) 0 1
  have hsum : Complex.normSq c00 + Complex.normSq c01 = 1 := unitary2_entry_normSq_sum C
  have h00 : Complex.normSq (lx - star c00 * ly * c00) =
      1 - 2 * (lx * star ly).re * Complex.normSq c00 + Complex.normSq c00 ^ 2 := by
    rw [Complex.normSq_sub, Complex.normSq_mul, Complex.normSq_mul,
      Complex.star_def, Complex.normSq_conj, hlx, hly]
    have hre : (lx * (starRingEnd ℂ) ((starRingEnd ℂ) c00 * ly * c00)).re =
        (lx * (starRingEnd ℂ) ly).re * Complex.normSq c00 := by
      have hterm : lx * (starRingEnd ℂ) ((starRingEnd ℂ) c00 * ly * c00) =
          (lx * star ly) * (c00 * star c00) := by
        rw [← Complex.star_def]
        simp only [star_mul', star_star]
        ring
      rw [hterm, Complex.star_def, Complex.mul_conj, Complex.re_mul_ofReal]
    rw [hre]
    ring
  have h01 : Complex.normSq (0 - star c00 * ly * c01) =
      Complex.normSq c00 * Complex.normSq c01 := by
    rw [zero_sub, Complex.normSq_neg, Complex.normSq_mul, Complex.normSq_mul,
      Complex.star_def, Complex.normSq_conj, hly]
    ring
  have h10 : Complex.normSq (0 - star c01 * ly * c00) =
      Complex.normSq c00 * Complex.normSq c01 := by
    rw [zero_sub, Complex.normSq_neg, Complex.normSq_mul, Complex.normSq_mul,
      Complex.star_def, Complex.normSq_conj, hly]
    ring
  have h11 : Complex.normSq (0 - star c01 * ly * c01) =
      Complex.normSq c01 ^ 2 := by
    rw [zero_sub, Complex.normSq_neg, Complex.normSq_mul, Complex.normSq_mul,
      Complex.star_def, Complex.normSq_conj, hly]
    ring
  rw [h00, h01, h10, h11]
  have hsq1 : (Complex.normSq c00 + Complex.normSq c01) ^ 2 = 1 := by rw [hsum]; norm_num
  linarith

private lemma eq_of_sq_eq {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ^ 2 = y ^ 2) : x = y := by
  have hdiff : (x - y) * (x + y) = 0 := by linarith
  rcases mul_eq_zero.mp hdiff with h1 | h2
  · linarith
  · linarith

private lemma le_of_sq_le {x y : ℝ} (hy : 0 ≤ y) (h : x ^ 2 ≤ y ^ 2) : x ≤ y := by
  have hdiff : (x - y) * (x + y) ≤ 0 := by linarith
  by_contra hlt
  push Not at hlt
  have hpos : 0 < (x - y) * (x + y) := mul_pos (by linarith) (by linarith)
  linarith

/-- **Counterexample to Remark 5 (lines 649–651) for $d_{\max}$**: even when all systems share the
same trajectory matrix $\Phi_a = \Phi_b = \Phi_c = \mathrm{diag}(100, 0)$ and normal
eigenvalue matrices $\Lambda_a = \mathrm{diag}(1, 0)$,
$\Lambda_c = \mathrm{diag}(e^{i\pi/3}, 0)$,
$\Lambda_b = \mathrm{diag}(e^{i 2\pi/3}, 0)$, evaluating $d_{\max}$ at the cross-minimizers
$(C_{r_1}, C_{r_2})$ gives $d_{\max}(a, c) = 1$, $d_{\max}(c, b) = 1$, and
$d_{\max}(a, b) = \sqrt{20003} > 2 = d_{\max}(a, c) + d_{\max}(c, b)$. -/
theorem dmax_triangle_counterexample :
    ∃ (Φ_a Φ_b Φ_c Λ_a Λ_b Λ_c : Matrix (Fin 2) (Fin 2) ℂ)
      (C_r1_ab C_r2_ab C_r1_ac C_r2_ac C_r1_cb C_r2_cb : Matrix.unitaryGroup (Fin 2) ℂ),
      (∀ C : Matrix.unitaryGroup (Fin 2) ℂ,
        eigTrajResidual Φ_a Φ_b C_r1_ab ≤ eigTrajResidual Φ_a Φ_b C) ∧
      (∀ C : Matrix.unitaryGroup (Fin 2) ℂ,
        unitaryEigSystemResidual Λ_a Λ_b C_r2_ab ≤ unitaryEigSystemResidual Λ_a Λ_b C) ∧
      (∀ C : Matrix.unitaryGroup (Fin 2) ℂ,
        eigTrajResidual Φ_a Φ_c C_r1_ac ≤ eigTrajResidual Φ_a Φ_c C) ∧
      (∀ C : Matrix.unitaryGroup (Fin 2) ℂ,
        unitaryEigSystemResidual Λ_a Λ_c C_r2_ac ≤ unitaryEigSystemResidual Λ_a Λ_c C) ∧
      (∀ C : Matrix.unitaryGroup (Fin 2) ℂ,
        eigTrajResidual Φ_c Φ_b C_r1_cb ≤ eigTrajResidual Φ_c Φ_b C) ∧
      (∀ C : Matrix.unitaryGroup (Fin 2) ℂ,
        unitaryEigSystemResidual Λ_c Λ_b C_r2_cb ≤ unitaryEigSystemResidual Λ_c Λ_b C) ∧
      dmaxBound (eigTrajResidual Φ_a Φ_c C_r2_ac)
        (unitaryEigSystemResidual Λ_a Λ_c C_r1_ac) +
      dmaxBound (eigTrajResidual Φ_c Φ_b C_r2_cb)
        (unitaryEigSystemResidual Λ_c Λ_b C_r1_cb) <
      dmaxBound (eigTrajResidual Φ_a Φ_b C_r2_ab)
        (unitaryEigSystemResidual Λ_a Λ_b C_r1_ab) := by
  let Φ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![100, 0]
  let la : ℂ := 1
  let lc : ℂ := Complex.exp (Complex.I * (Real.pi / 3))
  let lb : ℂ := Complex.exp (Complex.I * (2 * Real.pi / 3))
  let Λ_a : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![la, 0]
  let Λ_c : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![lc, 0]
  let Λ_b : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![lb, 0]
  have hlc_eq : lc = (1 / 2 : ℝ) + (Real.sqrt 3 / 2 : ℝ) * Complex.I := by
    have harg : Complex.I * ((Real.pi : ℂ) / 3) = ((Real.pi / 3 : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [show lc = Complex.exp (Complex.I * ((Real.pi : ℂ) / 3)) from rfl, harg,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_three, Real.sin_pi_div_three]
  have hlb_eq : lb = ((-1 / 2 : ℝ) : ℂ) + (Real.sqrt 3 / 2 : ℝ) * Complex.I := by
    have h2pi3 : (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 := by ring
    have harg : Complex.I * (2 * (Real.pi : ℂ) / 3) =
        ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [show lb = Complex.exp (Complex.I * (2 * (Real.pi : ℂ) / 3)) from rfl, harg,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, h2pi3,
      Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]
    push_cast
    ring
  have hsqrt3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hla_ns : Complex.normSq la = 1 := by simp [la]
  have hlc_ns : Complex.normSq lc = 1 := by
    rw [hlc_eq, Complex.normSq_add_mul_I]
    ring_nf
    rw [hsqrt3]
    norm_num
  have hlb_ns : Complex.normSq lb = 1 := by
    rw [hlb_eq, Complex.normSq_add_mul_I]
    ring_nf
    rw [hsqrt3]
    norm_num
  have hre_ac : (la * star lc).re = 1 / 2 := by
    rw [hlc_eq]
    simp only [la, one_mul, star_add, star_mul', Complex.star_def, Complex.conj_ofReal,
      Complex.conj_I, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im]
    norm_num
  have hre_cb : (lc * star lb).re = 1 / 2 := by
    rw [hlc_eq, hlb_eq]
    simp only [star_add, star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_I,
      Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
      Complex.mul_im, Complex.I_re, Complex.I_im]
    ring_nf
    rw [hsqrt3]
    norm_num
  have hre_ab : (la * star lb).re = -(1 / 2) := by
    rw [hlb_eq]
    simp only [la, one_mul, star_add, star_mul', Complex.star_def, Complex.conj_ofReal,
      Complex.conj_I, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im]
    norm_num
  have hr1_one : eigTrajResidual Φ Φ (1 : Matrix (Fin 2) (Fin 2) ℂ) = 0 := by
    simp [eigTrajResidual_def]
  have hr1_min : ∀ C : Matrix.unitaryGroup (Fin 2) ℂ,
      eigTrajResidual Φ Φ (1 : Matrix.unitaryGroup (Fin 2) ℂ) ≤ eigTrajResidual Φ Φ C :=
    fun C ↦ by
      change eigTrajResidual Φ Φ (1 : Matrix (Fin 2) (Fin 2) ℂ) ≤ eigTrajResidual Φ Φ C
      rw [hr1_one]
      exact norm_nonneg _
  have hr2_ac_one : unitaryEigSystemResidual Λ_a Λ_c 1 = 1 := by
    refine eq_of_sq_eq (norm_nonneg _) zero_le_one ?_
    dsimp only [Λ_a, Λ_c]
    rw [diag2_unitary_residual_sq hla_ns hlc_ns, hre_ac]
    norm_num
  have hr2_ac_min : ∀ C : Matrix.unitaryGroup (Fin 2) ℂ,
      unitaryEigSystemResidual Λ_a Λ_c 1 ≤ unitaryEigSystemResidual Λ_a Λ_c C := by
    intro C
    have hle1 : Complex.normSq ((C : Matrix (Fin 2) (Fin 2) ℂ) 0 0) ≤ 1 := by
      linarith [unitary2_entry_normSq_sum C,
        Complex.normSq_nonneg ((C : Matrix (Fin 2) (Fin 2) ℂ) 0 1)]
    rw [hr2_ac_one]
    refine le_of_sq_le (norm_nonneg _) ?_
    dsimp only [Λ_a, Λ_c]
    rw [diag2_unitary_residual_sq hla_ns hlc_ns, hre_ac]
    linarith
  have hr2_cb_one : unitaryEigSystemResidual Λ_c Λ_b 1 = 1 := by
    refine eq_of_sq_eq (norm_nonneg _) zero_le_one ?_
    dsimp only [Λ_c, Λ_b]
    rw [diag2_unitary_residual_sq hlc_ns hlb_ns, hre_cb]
    norm_num
  have hr2_cb_min : ∀ C : Matrix.unitaryGroup (Fin 2) ℂ,
      unitaryEigSystemResidual Λ_c Λ_b 1 ≤ unitaryEigSystemResidual Λ_c Λ_b C := by
    intro C
    have hle1 : Complex.normSq ((C : Matrix (Fin 2) (Fin 2) ℂ) 0 0) ≤ 1 := by
      linarith [unitary2_entry_normSq_sum C,
        Complex.normSq_nonneg ((C : Matrix (Fin 2) (Fin 2) ℂ) 0 1)]
    rw [hr2_cb_one]
    refine le_of_sq_le (norm_nonneg _) ?_
    dsimp only [Λ_c, Λ_b]
    rw [diag2_unitary_residual_sq hlc_ns hlb_ns, hre_cb]
    linarith
  have hr2_ab_swap_sq : unitaryEigSystemResidual Λ_a Λ_b swapUnitary2 ^ 2 = 2 := by
    dsimp only [Λ_a, Λ_b]
    rw [diag2_unitary_residual_sq hla_ns hlb_ns, hre_ab]
    simp [swapUnitary2, swapMat2]
  have hr2_ab_min : ∀ C : Matrix.unitaryGroup (Fin 2) ℂ,
      unitaryEigSystemResidual Λ_a Λ_b swapUnitary2 ≤ unitaryEigSystemResidual Λ_a Λ_b C := by
    intro C
    have hge0 : 0 ≤ Complex.normSq ((C : Matrix (Fin 2) (Fin 2) ℂ) 0 0) :=
      Complex.normSq_nonneg _
    refine le_of_sq_le (norm_nonneg _) ?_
    rw [hr2_ab_swap_sq]
    dsimp only [Λ_a, Λ_b]
    rw [diag2_unitary_residual_sq hla_ns hlb_ns, hre_ab]
    linarith
  have hr1_ab_swap_sq : eigTrajResidual Φ Φ swapUnitary2 ^ 2 = 20000 := by
    rw [eigTrajResidual_def, Matrix.frobenius_norm_sq_eq_sum_normSq]
    simp only [Fin.sum_univ_two, Φ, swapUnitary2, swapMat2, Matrix.sub_apply, Matrix.mul_apply,
      Matrix.diagonal_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      ↓reduceIte, Fin.isValue, zero_ne_one, one_ne_zero]
    norm_num
  have hr2_ab_one_sq : unitaryEigSystemResidual Λ_a Λ_b 1 ^ 2 = 3 := by
    dsimp only [Λ_a, Λ_b]
    rw [diag2_unitary_residual_sq hla_ns hlb_ns, hre_ab]
    norm_num
  refine ⟨Φ, Φ, Φ, Λ_a, Λ_b, Λ_c, 1, swapUnitary2, 1, 1, 1, 1,
    hr1_min, hr2_ab_min, hr1_min, hr2_ac_min, hr1_min, hr2_cb_min, ?_⟩
  change dmaxBound (eigTrajResidual Φ Φ (1 : Matrix (Fin 2) (Fin 2) ℂ))
      (unitaryEigSystemResidual Λ_a Λ_c 1) +
    dmaxBound (eigTrajResidual Φ Φ (1 : Matrix (Fin 2) (Fin 2) ℂ))
      (unitaryEigSystemResidual Λ_c Λ_b 1) <
    dmaxBound (eigTrajResidual Φ Φ swapUnitary2)
      (unitaryEigSystemResidual Λ_a Λ_b 1)
  rw [hr1_one, hr2_ac_one, hr2_cb_one]
  have hdmax_ac : dmaxBound 0 1 = 1 := by
    simp [dmaxBound_def]
  rw [hdmax_ac, dmaxBound_def, deviationFromConjugacy_def]
  have hgt : (2 : ℝ) < Real.sqrt (eigTrajResidual Φ Φ swapUnitary2 ^ 2 +
      unitaryEigSystemResidual Λ_a Λ_b 1 ^ 2) := by
    rw [hr1_ab_swap_sq, hr2_ab_one_sq, Real.lt_sqrt (by norm_num)]
    norm_num
  linarith

end Remark5Counterexample

end Papers.arxiv_2409_18681
