module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Peña, Michael Jauch, "Properties of
   the generalized inverse Gaussian with applications to Monte Carlo simulation and distribution
   function evaluation", arXiv:2401.00749 (v3), https://arxiv.org/abs/2401.00749. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Coupling.RosenthalDrift
public import Papers.arxiv_2401_00749.GibbsSampler

import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.Probability.Distributions.InverseGaussian.Moments

/-!
# Foster--Lyapunov Drift and Doeblin Minorization for the GIG Gibbs Sampler

Formalization of the inverse Gaussian reciprocal moments, two-stage Foster--Lyapunov drift
inequalities, repaired linear drift for `-1 / 2 < p`, and one-step small-set Doeblin minorization
for the data-augmented GIG Gibbs sampler from Peña and Jauch (`arXiv:2401.00749v3`), Section 2
(`prop:geo`) and Appendix A.1 (lines 436--508), under standard Lean axioms.

## Main declarations

* `integrable_inv_inverseGaussianMeasure_sqrt`, `integral_inv_inverseGaussianMeasure_sqrt`,
  `integrable_inv_sq_inverseGaussianMeasure_sqrt`, `integral_inv_sq_inverseGaussianMeasure_sqrt`:
  reciprocal first and second moments `E[X⁻¹]` and `E[X⁻²]` under `InvGauss(√(b / a), b)`.
* `negLyapX`, `negLyapY`, `negStageX_integral_eq`, `negStageX_drift_le`, `negStageY_drift_le`,
  `gibbsNegLyap`, `gibbsNegSmallSet`, `satisfiesUnivariateDrift_gibbsNegYKernel`: two-stage
  quadratic Lyapunov bounds and univariate drift for `p < -1 / 2`.
* `posCase_quad_unbounded`, `gibbsPosLyap`, `gibbsPosSmallSet`, `posStageX_integral_eq`,
  `posStageY_integral_eq`, `satisfiesUnivariateDrift_gibbsPosYKernel`: counterexample to the
  paper's quadratic drift claim and repaired linear Lyapunov drift for `-1 / 2 < p`.
* `doeblinRefIoi`, `isSmallSetDoeblinMinorized_gibbsNegYKernel`,
  `isSmallSetDoeblinMinorized_gibbsPosYKernel`: reference probability measure on `[1, 2]` and
  one-step Doeblin minorization on bounded sublevel sets `(0, M]`.

## Source correspondence

* `output.tex` (`arXiv:2401.00749v3`):
  - Section 2 (`prop:geo`, lines 138--141) and Appendix A.1 (lines 436--508).

## Formalization notes

* In Appendix A.1 (`prop:geo`, lines 472--508), the case `-1 / 2 < p` claims
  `E[g(Y) ∣ X = x] ≤ f(x) + c₀` by asserting that
  `Q(x) = β(p + 1/2) x^2 + [β(p + 1/2)^2 - α] (x - θ)^2` is bounded above by `c₀ > 0` (also
  misstating `a^2` as `a` in line 477). Since `Q(x)` has strictly positive leading coefficient,
  `Q(x) → +∞` as `x → +∞` (`posCase_quad_unbounded`). We replace the quadratic Lyapunov function
  in `-1 / 2 < p` with the linear function `V(y) = 1 + y`.
* In Appendix A.1 (`prop:geo`, lines 456 and 469), the case `p < -1 / 2` omits the factor `9` on
  `β (1/2 - p) / (4 b^2)` in line 456 and writes `α^2 / b` instead of `α^2 / b^2` in line 469;
  the proof here uses the exact constants.
-/

public section

noncomputable section

namespace Papers.arxiv_2401_00749

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory Real Topology

/-! ### Inverse Gaussian reciprocal moments -/

/-- Integrability of `x⁻¹` under `InvGauss(√(b / a), b)` for `0 < a` and `0 < b`. -/
theorem integrable_inv_inverseGaussianMeasure_sqrt {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Integrable (fun x : ℝ ↦ x⁻¹) (inverseGaussianMeasure (Real.sqrt (b / a)) b) := by
  rw [← gigMeasure_neg_one_half ha hb]
  simpa only [Real.rpow_neg_one] using integrable_rpow_gigMeasure (-1 / 2) a b (-1)

/-- Reciprocal first moment `E[X⁻¹] = √(a / b) + 1 / b` for `X ~ InvGauss(√(b / a), b)`. -/
theorem integral_inv_inverseGaussianMeasure_sqrt {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ x : ℝ, x⁻¹ ∂inverseGaussianMeasure (Real.sqrt (b / a)) b =
      Real.sqrt (a / b) + 1 / b := by
  rw [← gigMeasure_neg_one_half ha hb]
  have hr := integral_rpow_gigMeasure (-1 / 2) ha hb (-1)
  simp only [Real.rpow_neg_one] at hr
  rw [hr]
  set z := Real.sqrt (a * b)
  have hz : 0 < z := Real.sqrt_pos.mpr (mul_pos ha hb)
  have hK1 : Real.besselK (-1 / 2) z = Real.besselK (1 / 2) z := by
    rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.besselK_neg_left]
  have hK3 : Real.besselK (-1 / 2 + -1) z = Real.besselK (1 / 2) z * (1 + 1 / z) := by
    rw [show (-1 / 2 : ℝ) + -1 = -(3 / 2) by ring, Real.besselK_neg_left,
      Real.besselK_three_halves hz, Real.besselK_one_half hz]
  have hba : (b / a) ^ ((-1 : ℝ) / 2) = Real.sqrt (a / b) := by
    rw [show (-1 : ℝ) / 2 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg (div_pos hb ha).le,
      ← Real.sqrt_eq_rpow, ← Real.sqrt_inv, inv_div]
  have hKpos : Real.besselK (1 / 2) z ≠ 0 := (Real.besselK_pos (1 / 2) hz).ne'
  rw [hK1, hK3, hba]
  have hsqrt_div : Real.sqrt (a / b) / z = 1 / b := by
    dsimp only [z]
    rw [Real.sqrt_div ha.le, Real.sqrt_mul ha.le]
    field_simp [(Real.sqrt_pos.mpr ha).ne', (Real.sqrt_pos.mpr hb).ne']
    exact (Real.sq_sqrt hb.le).symm
  calc Real.sqrt (a / b) * (Real.besselK (1 / 2) z * (1 + 1 / z)) / Real.besselK (1 / 2) z
      = Real.sqrt (a / b) * (1 + 1 / z) := by field_simp [hKpos]
    _ = Real.sqrt (a / b) + Real.sqrt (a / b) / z := by ring
    _ = Real.sqrt (a / b) + 1 / b := by rw [hsqrt_div]

/-- Integrability of `(x⁻¹) ^ 2` under `InvGauss(√(b / a), b)` for `0 < a` and `0 < b`. -/
theorem integrable_inv_sq_inverseGaussianMeasure_sqrt {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Integrable (fun x : ℝ ↦ (x⁻¹) ^ 2) (inverseGaussianMeasure (Real.sqrt (b / a)) b) := by
  have hint := integrable_rpow_gigMeasure (-1 / 2) a b (-2)
  rw [gigMeasure_neg_one_half ha hb] at hint
  refine hint.congr ?_
  filter_upwards [ae_pos_inverseGaussianMeasure (Real.sqrt (b / a)) b] with x hx
  rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hx.le,
    Real.rpow_natCast, inv_pow]

/-- Reciprocal second moment `E[X⁻²] = a / b + 3 * √(a / b) / b + 3 / b ^ 2` for
`X ~ InvGauss(√(b / a), b)`. -/
theorem integral_inv_sq_inverseGaussianMeasure_sqrt {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ x : ℝ, (x⁻¹) ^ 2 ∂inverseGaussianMeasure (Real.sqrt (b / a)) b =
      a / b + 3 * Real.sqrt (a / b) / b + 3 / b ^ 2 := by
  have hae : (fun x : ℝ ↦ (x⁻¹) ^ 2) =ᵐ[inverseGaussianMeasure (Real.sqrt (b / a)) b]
      fun x : ℝ ↦ x ^ (-2 : ℝ) := by
    filter_upwards [ae_pos_inverseGaussianMeasure (Real.sqrt (b / a)) b] with x hx
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hx.le,
      Real.rpow_natCast, inv_pow]
  rw [integral_congr_ae hae, ← gigMeasure_neg_one_half ha hb,
    integral_rpow_gigMeasure (-1 / 2) ha hb (-2)]
  set z := Real.sqrt (a * b)
  have hz : 0 < z := Real.sqrt_pos.mpr (mul_pos ha hb)
  have hK1 : Real.besselK (-1 / 2) z = Real.besselK (1 / 2) z := by
    rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.besselK_neg_left]
  have hK5 : Real.besselK (-1 / 2 + -2) z =
      Real.besselK (1 / 2) z * (1 + 3 / z + 3 / z ^ 2) := by
    rw [show (-1 / 2 : ℝ) + -2 = -(5 / 2) by ring, Real.besselK_neg_left,
      show (5 / 2 : ℝ) = 3 / 2 + 1 by ring, besselK_add_one (3 / 2) hz,
      show (3 / 2 : ℝ) - 1 = 1 / 2 by ring, Real.besselK_three_halves hz,
      Real.besselK_one_half hz]
    field_simp [hz.ne']; ring
  have hba : (b / a) ^ ((-2 : ℝ) / 2) = a / b := by
    rw [show (-2 : ℝ) / 2 = -1 by norm_num, Real.rpow_neg_one, inv_div]
  have hKpos : Real.besselK (1 / 2) z ≠ 0 := (Real.besselK_pos (1 / 2) hz).ne'
  have hz2 : z ^ 2 = a * b := Real.sq_sqrt (mul_pos ha hb).le
  have hsqrt_div : Real.sqrt (a / b) / z = 1 / b := by
    dsimp only [z]
    rw [Real.sqrt_div ha.le, Real.sqrt_mul ha.le]
    field_simp [(Real.sqrt_pos.mpr ha).ne', (Real.sqrt_pos.mpr hb).ne']
    exact (Real.sq_sqrt hb.le).symm
  rw [hK1, hK5, hba]
  calc (a / b) * (Real.besselK (1 / 2) z * (1 + 3 / z + 3 / z ^ 2)) / Real.besselK (1 / 2) z
      = (a / b) * (1 + 3 / z + 3 / z ^ 2) := by field_simp [hKpos]
    _ = a / b + 3 * (Real.sqrt (a / b) / z) * Real.sqrt (a / b) + 3 * (a / b) / z ^ 2 := by
        have hsq : Real.sqrt (a / b) * Real.sqrt (a / b) = a / b :=
          Real.mul_self_sqrt (div_pos ha hb).le
        calc (a / b) * (1 + 3 / z + 3 / z ^ 2)
            = a / b + 3 * (Real.sqrt (a / b) * Real.sqrt (a / b)) / z + 3 * (a / b) / z ^ 2 := by
              rw [hsq]; ring
          _ = _ := by ring
    _ = a / b + 3 * Real.sqrt (a / b) / b + 3 / b ^ 2 := by
        rw [hsqrt_div, hz2]; field_simp [ha.ne', hb.ne']

/-! ### Two-stage drift inequalities and univariate Foster--Lyapunov drift -/

/-- First-stage Lyapunov function `f(x) = 1 + α (1 / x - 3 / (2 b)) ^ 2` for `p < -1 / 2`. -/
@[expose] def negLyapX (α b : ℝ) (x : Ioi (0 : ℝ)) : ℝ :=
  1 + α * ((x : ℝ)⁻¹ - 3 / (2 * b)) ^ 2

/-- Second-stage Lyapunov function `g(y) = 1 + β (y - 3 (1 / 2 - p) / (2 b)) ^ 2`
for `p < -1 / 2`. -/
@[expose] def negLyapY (p β b : ℝ) (y : Ioi (0 : ℝ)) : ℝ :=
  1 + β * ((y : ℝ) - 3 * (1 / 2 - p) / (2 * b)) ^ 2

/-- Exact first-stage identity `E[f(X) ∣ Y = y] = 1 + 9 α / (4 b ^ 2) + α (a + 2 y) / b`
for `p < -1 / 2` (Appendix A.1, line 442). -/
theorem negStageX_integral_eq {p a b α : ℝ} (ha : 0 < a) (hb : 0 < b) (y : Ioi (0 : ℝ)) :
    Integrable (negLyapX α b) (gibbsNegXCondY p a b y) ∧
      ∫ x, negLyapX α b x ∂(gibbsNegXCondY p a b y) =
        1 + 9 * α / (4 * b ^ 2) + α * (a + 2 * (y : ℝ)) / b := by
  have hy : 0 < (y : ℝ) := y.2
  have hay : 0 < a + 2 * (y : ℝ) := by linarith
  have hint1 := integrable_inv_inverseGaussianMeasure_sqrt hay hb
  have hint2 := integrable_inv_sq_inverseGaussianMeasure_sqrt hay hb
  let φ : ℝ → ℝ := fun x ↦ 1 + α * (x⁻¹ - 3 / (2 * b)) ^ 2
  have hφ_meas : Measurable φ := by dsimp [φ]; fun_prop
  have hφ_eq : φ = fun x : ℝ ↦
      (1 + α * (3 / (2 * b)) ^ 2) + (-2 * α * (3 / (2 * b))) * x⁻¹ + α * (x⁻¹) ^ 2 := by
    ext x; dsimp [φ]; ring
  have hφ_int : Integrable φ (inverseGaussianMeasure (Real.sqrt (b / (a + 2 * (y : ℝ)))) b) := by
    rw [hφ_eq]
    exact ((integrable_const _).add (hint1.const_mul _)).add (hint2.const_mul _)
  rw [gibbsNegXCondY_apply]
  refine ⟨integrable_comap_Ioi (ae_pos_inverseGaussianMeasure _ _) hφ_meas hφ_int, ?_⟩
  change ∫ x : Ioi (0 : ℝ), φ (x : ℝ) ∂_ = _
  rw [integral_comap_Ioi (ae_pos_inverseGaussianMeasure _ _) hφ_meas, hφ_eq]
  have h1 := integral_add
    ((integrable_const (1 + α * (3 / (2 * b)) ^ 2)).add (hint1.const_mul (-2 * α * (3 / (2 * b)))))
    (hint2.const_mul α)
  have h2 := integral_add
    (integrable_const (1 + α * (3 / (2 * b)) ^ 2)) (hint1.const_mul (-2 * α * (3 / (2 * b))))
  simp only [Pi.add_apply] at h1
  rw [h1, h2, integral_const_mul, integral_const_mul,
    integral_inv_inverseGaussianMeasure_sqrt hay hb,
    integral_inv_sq_inverseGaussianMeasure_sqrt hay hb]
  have _ := isProbabilityMeasure_inverseGaussianMeasure
    (Real.sqrt_pos.mpr (div_pos hb hay)) hb
  rw [integral_const, probReal_univ, one_smul]
  field_simp [hb.ne']; ring

/-- First-stage drift inequality `E[f(X) ∣ Y = y] ≤ g(y) + k` for `p < -1 / 2` and
`α ^ 2 / b ^ 2 ≤ β` (Appendix A.1, lines 444--450). -/
theorem negStageX_drift_le {p a b α β : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hβ : α ^ 2 / b ^ 2 ≤ β) (y : Ioi (0 : ℝ)) :
    ∫ x, negLyapX α b x ∂(gibbsNegXCondY p a b y) ≤
      negLyapY p β b y +
        (1 + 9 * α / (4 * b ^ 2) + α * a / b + 2 * α * (3 * (1 / 2 - p) / (2 * b)) / b) := by
  rw [(negStageX_integral_eq (p := p) (α := α) ha hb y).2, negLyapY]
  set μ := 3 * (1 / 2 - p) / (2 * b)
  have hβ0 : 0 ≤ β := (div_nonneg (sq_nonneg α) (sq_nonneg b)).trans hβ
  have hquad : 2 * α * ((y : ℝ) - μ) / b ≤ 1 + β * ((y : ℝ) - μ) ^ 2 := by
    have hsq : 0 ≤ (α / b * ((y : ℝ) - μ) - 1) ^ 2 := sq_nonneg _
    have hmul : (α ^ 2 / b ^ 2) * ((y : ℝ) - μ) ^ 2 ≤ β * ((y : ℝ) - μ) ^ 2 :=
      mul_le_mul_of_nonneg_right hβ (sq_nonneg _)
    have hexp : 2 * α * ((y : ℝ) - μ) / b ≤ 1 + (α ^ 2 / b ^ 2) * ((y : ℝ) - μ) ^ 2 := by
      have hid : (α / b * ((y : ℝ) - μ) - 1) ^ 2 =
          (α ^ 2 / b ^ 2) * ((y : ℝ) - μ) ^ 2 - 2 * α * ((y : ℝ) - μ) / b + 1 := by ring
      linarith
    linarith
  have hrew : 1 + 9 * α / (4 * b ^ 2) + α * (a + 2 * (y : ℝ)) / b =
      (1 + 9 * α / (4 * b ^ 2) + α * a / b + 2 * α * μ / b) + 2 * α * ((y : ℝ) - μ) / b := by
    ring
  linarith

/-- Exact second-stage identity and drift bound `E[g(Y') ∣ X = x] ≤ m f(x) + n` for `p < -1 / 2`
with `m = β (p ^ 2 - 1 / 4) / α` and repaired `n = 1 + 9 β (1 / 2 - p) / (4 b ^ 2)`
(Appendix A.1, lines 454--463). -/
theorem negStageY_drift_le {p b α β : ℝ} (hb : 0 < b) (hp : p < -1 / 2)
    (hα : 0 < α) (hβ : 0 < β) (x : Ioi (0 : ℝ)) :
    Integrable (negLyapY p β b) (gibbsNegYCondX p x) ∧
      ∫ y, negLyapY p β b y ∂(gibbsNegYCondX p x) =
        1 + 9 * β * (1 / 2 - p) / (4 * b ^ 2) +
          β * (p ^ 2 - 1 / 4) * ((x : ℝ)⁻¹ - 3 / (2 * b)) ^ 2 ∧
      ∫ y, negLyapY p β b y ∂(gibbsNegYCondX p x) ≤
        (β * (p ^ 2 - 1 / 4) / α) * negLyapX α b x +
          (1 + 9 * β * (1 / 2 - p) / (4 * b ^ 2)) := by
  have hr : 0 < -(p + 1 / 2) := by linarith
  have hx : 0 < (x : ℝ) := x.2
  have _ := ProbabilityTheory.isProbabilityMeasure_gammaMeasure hr hx
  set μ := 3 * (1 / 2 - p) / (2 * b)
  let ψ : ℝ → ℝ := fun y ↦ 1 + β * (y - μ) ^ 2
  have hψ_meas : Measurable ψ := by dsimp [ψ]; fun_prop
  have hψ_eq : ψ = fun y : ℝ ↦ (1 + β * μ ^ 2) + (-2 * β * μ) * y + β * y ^ 2 := by
    ext y; dsimp [ψ]; ring
  have hint1 := integrable_pow_gammaMeasure hr hx 1
  have hint2 := integrable_pow_gammaMeasure hr hx 2
  simp only [pow_one] at hint1
  have hψ_int : Integrable ψ (gammaMeasure (-(p + 1 / 2)) (x : ℝ)) := by
    rw [hψ_eq]
    exact ((integrable_const _).add (hint1.const_mul _)).add (hint2.const_mul _)
  rw [gibbsNegYCondX_apply]
  have hint_Ioi : Integrable (negLyapY p β b)
      ((gammaMeasure (-(p + 1 / 2)) (x : ℝ)).comap Subtype.val) :=
    integrable_comap_Ioi (ae_pos_gammaMeasure _ _) hψ_meas hψ_int
  have heq : ∫ y, negLyapY p β b y ∂((gammaMeasure (-(p + 1 / 2)) (x : ℝ)).comap Subtype.val) =
      1 + 9 * β * (1 / 2 - p) / (4 * b ^ 2) +
        β * (p ^ 2 - 1 / 4) * ((x : ℝ)⁻¹ - 3 / (2 * b)) ^ 2 := by
    change ∫ y : Ioi (0 : ℝ), ψ (y : ℝ) ∂_ = _
    rw [integral_comap_Ioi (ae_pos_gammaMeasure _ _) hψ_meas, hψ_eq]
    have h1 := integral_add
      ((integrable_const (1 + β * μ ^ 2)).add (hint1.const_mul (-2 * β * μ)))
      (hint2.const_mul β)
    have h2 := integral_add
      (integrable_const (1 + β * μ ^ 2)) (hint1.const_mul (-2 * β * μ))
    simp only [Pi.add_apply] at h1
    rw [h1, h2, integral_const_mul, integral_const_mul,
      integral_id_gammaMeasure hr hx, integral_sq_gammaMeasure hr hx,
      integral_const, probReal_univ, one_smul]
    dsimp only [μ]
    field_simp [hb.ne', hx.ne']; ring
  refine ⟨hint_Ioi, heq, ?_⟩
  rw [heq, negLyapX]
  have hm : 0 < β * (p ^ 2 - 1 / 4) / α :=
    div_pos (mul_pos hβ (by nlinarith)) hα
  have hcancel : (β * (p ^ 2 - 1 / 4) / α) * (1 + α * ((x : ℝ)⁻¹ - 3 / (2 * b)) ^ 2) =
      (β * (p ^ 2 - 1 / 4) / α) + β * (p ^ 2 - 1 / 4) * ((x : ℝ)⁻¹ - 3 / (2 * b)) ^ 2 := by
    field_simp [hα.ne']
  linarith

/-- Explicit Lyapunov function `V_neg` on `(0, ∞)` for `p < -1 / 2`. -/
@[expose] def gibbsNegLyap (p b : ℝ) (y : Ioi (0 : ℝ)) : ℝ :=
  negLyapY p (3 * b ^ 2 / (8 * (p ^ 2 - 1 / 4) ^ 2)) b y

@[simp]
theorem gibbsNegLyap_apply (p b : ℝ) (y : Ioi (0 : ℝ)) :
    gibbsNegLyap p b y =
      1 + (3 * b ^ 2 / (8 * (p ^ 2 - 1 / 4) ^ 2)) *
        ((y : ℝ) - 3 * (1 / 2 - p) / (2 * b)) ^ 2 := rfl

/-- Sublevel small set `C_neg = {y ∈ (0, ∞) | gibbsNegLyap p b y ≤ d}` for `p < -1 / 2`. -/
@[expose] def gibbsNegSmallSet (p a b : ℝ) : Set (Ioi (0 : ℝ)) :=
  let D := p ^ 2 - 1 / 4
  let α := b ^ 2 / (2 * D)
  let β := 3 * b ^ 2 / (8 * D ^ 2)
  let μ := 3 * (1 / 2 - p) / (2 * b)
  let k := 1 + 9 * α / (4 * b ^ 2) + α * a / b + 2 * α * μ / b
  let n := 1 + 9 * β * (1 / 2 - p) / (4 * b ^ 2)
  let bTot := (3 / 4) * k + n
  {y : Ioi (0 : ℝ) | gibbsNegLyap p b y ≤ 8 * bTot}

/-- `gibbsNegYKernel p a b` satisfies `SatisfiesUnivariateDrift` on `gibbsNegSmallSet p a b`
with rate `7 / 8` and bounded small set `⊆ Ioc 0 M` for `0 < a`, `0 < b`, and `p < -1 / 2`. -/
theorem satisfiesUnivariateDrift_gibbsNegYKernel {p a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hp : p < -1 / 2) :
    ∃ (bDrift d M : ℝ), 0 < bDrift ∧ 0 < d ∧ 0 < M ∧
      MeasurableSet (gibbsNegSmallSet p a b) ∧
      (∀ y ∈ gibbsNegSmallSet p a b, (y : ℝ) ≤ M) ∧
      (∀ y ∉ gibbsNegSmallSet p a b, d ≤ gibbsNegLyap p b y) ∧
      bDrift / (1 - 7 / 8) - 1 < d ∧
      SatisfiesUnivariateDrift (gibbsNegYKernel p a b) (gibbsNegSmallSet p a b)
        (gibbsNegLyap p b) (7 / 8) bDrift := by
  have _ := isMarkovKernel_gibbsNegXCondY (p := p) ha hb
  have _ := isMarkovKernel_gibbsNegYCondX hp
  have _ := isMarkovKernel_gibbsNegYKernel ha hb hp
  set D : ℝ := p ^ 2 - 1 / 4
  have hD : 0 < D := by dsimp [D]; nlinarith
  set α : ℝ := b ^ 2 / (2 * D)
  set β : ℝ := 3 * b ^ 2 / (8 * D ^ 2)
  have hα : 0 < α := by dsimp [α]; positivity
  have hβ : 0 < β := by dsimp [β]; positivity
  have hβα : α ^ 2 / b ^ 2 ≤ β := by
    dsimp [α, β]; field_simp [hb.ne', hD.ne']; norm_num
  have hm : β * D / α = 3 / 4 := by
    dsimp [α, β]; field_simp [hb.ne', hD.ne']; norm_num
  set μ : ℝ := 3 * (1 / 2 - p) / (2 * b)
  set k : ℝ := 1 + 9 * α / (4 * b ^ 2) + α * a / b + 2 * α * μ / b
  set n : ℝ := 1 + 9 * β * (1 / 2 - p) / (4 * b ^ 2)
  set bTot : ℝ := (3 / 4) * k + n
  have hμ : 0 < μ := by dsimp [μ]; exact div_pos (by linarith) (by positivity)
  have hk : 0 < k := by dsimp [k]; positivity
  have hn : 0 < n := by
    dsimp [n]
    exact add_pos zero_lt_one (div_pos (by nlinarith) (by positivity))
  have hbTot : 0 < bTot := by dsimp [bTot]; positivity
  set V : Ioi (0 : ℝ) → ℝ := gibbsNegLyap p b
  have hV_meas : Measurable V := by
    change Measurable fun y : Ioi (0 : ℝ) ↦
      1 + (3 * b ^ 2 / (8 * (p ^ 2 - 1 / 4) ^ 2)) * ((y : ℝ) - 3 * (1 / 2 - p) / (2 * b)) ^ 2
    fun_prop
  have hV_ge1 : ∀ y : Ioi (0 : ℝ), 1 ≤ V y := fun y ↦ by
    dsimp [V, gibbsNegLyap, negLyapY]
    linarith [mul_nonneg hβ.le (sq_nonneg ((y : ℝ) - 3 * (1 / 2 - p) / (2 * b)))]
  have hstep : ∀ y : Ioi (0 : ℝ),
      Integrable V (gibbsNegYKernel p a b y) ∧
        ∫ y', V y' ∂(gibbsNegYKernel p a b y) ≤ (3 / 4) * V y + bTot := fun y ↦ by
    have hY := fun x ↦ negStageY_drift_le (p := p) (b := b) (α := α) (β := β) hb hp hα hβ x
    have hX := negStageX_integral_eq (p := p) (α := α) ha hb y
    have hX_le := negStageX_drift_le (p := p) (α := α) (β := β) ha hb hβα y
    have hm' : β * (p ^ 2 - 1 / 4) / α = 3 / 4 := hm
    have hbound_int : Integrable (fun x : Ioi (0 : ℝ) ↦ ∫ y', V y' ∂(gibbsNegYCondX p x))
        (gibbsNegXCondY p a b y) := by
      refine (hX.1.const_mul (3 / 4) |>.add (integrable_const n)).mono'
        (hV_meas.stronglyMeasurable.integral_kernel).aestronglyMeasurable
        (ae_of_all _ fun x ↦ ?_)
      have hnn : 0 ≤ ∫ y', V y' ∂(gibbsNegYCondX p x) :=
        integral_nonneg fun z ↦ zero_le_one.trans (hV_ge1 z)
      rw [Real.norm_of_nonneg hnn]
      have hyx := (hY x).2.2
      rw [hm'] at hyx
      exact hyx
    have hbind_int : Integrable V (gibbsNegYKernel p a b y) := by
      rw [gibbsNegYKernel_def, Kernel.comp_apply]
      refine (Measure.integrable_bind_iff (gibbsNegYCondX p).measurable
        hV_meas.aestronglyMeasurable).mpr ⟨ae_of_all _ fun x ↦ (hY x).1, ?_⟩
      simpa only [Real.norm_of_nonneg (zero_le_one.trans (hV_ge1 _))] using hbound_int
    refine ⟨hbind_int, ?_⟩
    rw [gibbsNegYKernel_def, Kernel.comp_apply,
      Measure.integral_bind (gibbsNegYCondX p).aemeasurable hbind_int]
    have hmono : ∫ x, ∫ y', V y' ∂(gibbsNegYCondX p x) ∂(gibbsNegXCondY p a b y) ≤
        ∫ x, ((3 / 4) * negLyapX α b x + n) ∂(gibbsNegXCondY p a b y) := by
      refine integral_mono hbound_int ((hX.1.const_mul (3 / 4)).add (integrable_const n)) fun x ↦ ?_
      have hyx := (hY x).2.2
      rw [hm'] at hyx
      exact hyx
    rw [integral_add (hX.1.const_mul (3 / 4)) (integrable_const n),
      integral_const_mul, integral_const, probReal_univ, one_smul] at hmono
    have hV_eq : V y = negLyapY p β b y := rfl
    dsimp only [bTot]
    linarith [hX_le, hV_eq]
  set d : ℝ := 8 * bTot
  set M : ℝ := μ + Real.sqrt (d / β) + 1
  have hd_pos : 0 < d := by dsimp [d]; positivity
  have hM_pos : 0 < M := by dsimp [M]; positivity
  refine ⟨bTot, d, M, hbTot, hd_pos, hM_pos, hV_meas measurableSet_Iic,
    fun y hy ↦ ?_, fun y hy ↦ ?_, by dsimp [d]; norm_num; linarith,
    ⟨by norm_num, by norm_num, hbTot.le, hV_meas, hV_ge1, fun y ↦ (hstep y).1,
      fun y _ ↦ by linarith [(hstep y).2, hV_ge1 y],
      fun y hy ↦ by
        have hgt : d < V y := not_le.mp hy
        dsimp [d] at hgt
        linarith [(hstep y).2]⟩⟩
  · have hyv : 1 + β * ((y : ℝ) - μ) ^ 2 ≤ d := hy
    have hsq : ((y : ℝ) - μ) ^ 2 ≤ d / β := by
      rw [le_div_iff₀ hβ]; linarith
    have habs : |(y : ℝ) - μ| ≤ Real.sqrt (d / β) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt hsq
    have hle := (abs_sub_le_iff.mp habs).1
    dsimp [M]; linarith
  · exact le_of_not_ge hy

/-! ### Repaired linear drift for `-1 / 2 < p` and unboundedness of the paper's quadratic -/

/-- Counterexample witnessing that the paper's quadratic `Q(x)` in `-1 / 2 < p` (Appendix A.1,
lines 497--500) is unbounded above on `(0, ∞)` whenever `α > 0` and `β > α / (p + 1 / 2) ^ 2`. -/
theorem posCase_quad_unbounded {p a α β : ℝ} (hp : -1 / 2 < p) (ha : 0 < a)
    (hα : 0 < α) (hβ : α / (p + 1 / 2) ^ 2 < β) (c₀ : ℝ) :
    0 < 1 / (2 * a) ∧ ∃ x : ℝ, 0 < x ∧
      c₀ < β * (p + 1 / 2) * x ^ 2 + (β * (p + 1 / 2) ^ 2 - α) * (x - 1 / (2 * a)) ^ 2 := by
  have hp1 : 0 < p + 1 / 2 := by linarith
  have hβpos : 0 < β := lt_trans (div_pos hα (sq_pos_of_pos hp1)) hβ
  have hβ1 : 0 < β * (p + 1 / 2) := mul_pos hβpos hp1
  have hβ2 : 0 < β * (p + 1 / 2) ^ 2 - α := by
    have hlt : α < β * (p + 1 / 2) ^ 2 := (div_lt_iff₀ (sq_pos_of_pos hp1)).mp hβ
    linarith
  set x := max 1 (|c₀| / (β * (p + 1 / 2)) + 1)
  have hx1 : 1 ≤ x := le_max_left _ _
  have hx0 : 0 < x := zero_lt_one.trans_le hx1
  refine ⟨by positivity, x, hx0, ?_⟩
  have hx2 : x ≤ x ^ 2 := by nlinarith
  have hx_ge : |c₀| / (β * (p + 1 / 2)) + 1 ≤ x := le_max_right _ _
  have hmul : |c₀| + β * (p + 1 / 2) ≤ β * (p + 1 / 2) * x := by
    have h1 := (div_le_iff₀ hβ1).mp (by linarith : |c₀| / (β * (p + 1 / 2)) ≤ x - 1)
    linarith
  have hquad1 : β * (p + 1 / 2) * x ≤ β * (p + 1 / 2) * x ^ 2 :=
    mul_le_mul_of_nonneg_left hx2 hβ1.le
  have hterm2 : 0 ≤ (β * (p + 1 / 2) ^ 2 - α) * (x - 1 / (2 * a)) ^ 2 :=
    mul_nonneg hβ2.le (sq_nonneg _)
  linarith [le_abs_self c₀]

/-- Repaired linear Lyapunov function `V_pos(y) = 1 + y` on `(0, ∞)` for `-1 / 2 < p`. -/
@[expose] def gibbsPosLyap (y : Ioi (0 : ℝ)) : ℝ := 1 + (y : ℝ)

@[simp]
theorem gibbsPosLyap_apply (y : Ioi (0 : ℝ)) : gibbsPosLyap y = 1 + (y : ℝ) := rfl

/-- Sublevel small set `C_pos = {y ∈ (0, ∞) | 1 + y ≤ 4 b_pos}` for `-1 / 2 < p`. -/
@[expose] def gibbsPosSmallSet (p a b : ℝ) : Set (Ioi (0 : ℝ)) :=
  {y : Ioi (0 : ℝ) | gibbsPosLyap y ≤ 4 * (1 / 2 + b / 4 + (p + 1 / 2) ^ 2 / a)}

/-- First-stage linear bound `E[X ∣ Y = y] = √((b + 2 y) / a)` for `-1 / 2 < p`. -/
theorem posStageX_integral_eq {p a b : ℝ} (ha : 0 < a) (hb : 0 < b) (y : Ioi (0 : ℝ)) :
    Integrable (fun x : Ioi (0 : ℝ) ↦ (x : ℝ)) (gibbsPosXCondY p a b y) ∧
      ∫ x : Ioi (0 : ℝ), (x : ℝ) ∂(gibbsPosXCondY p a b y) =
        Real.sqrt ((b + 2 * (y : ℝ)) / a) := by
  have hy : 0 < (y : ℝ) := y.2
  have hby : 0 < b + 2 * (y : ℝ) := by linarith
  have hμ : 0 < Real.sqrt ((b + 2 * (y : ℝ)) / a) := Real.sqrt_pos.mpr (div_pos hby ha)
  have hint := (memLp_id_inverseGaussianMeasure (Real.sqrt ((b + 2 * (y : ℝ)) / a))
    (b + 2 * (y : ℝ)) 1).integrable le_rfl
  rw [gibbsPosXCondY_apply]
  refine ⟨integrable_comap_Ioi (ae_pos_inverseGaussianMeasure _ _) measurable_id hint, ?_⟩
  change ∫ x : Ioi (0 : ℝ), id (x : ℝ) ∂_ = _
  rw [integral_comap_Ioi (ae_pos_inverseGaussianMeasure _ _) measurable_id]
  exact integral_id_inverseGaussianMeasure hμ hby

/-- Second-stage linear bound `E[1 + Y' ∣ X = x] = 1 + (p + 1 / 2) x` for `-1 / 2 < p`. -/
theorem posStageY_integral_eq {p : ℝ} (hp : -1 / 2 < p) (x : Ioi (0 : ℝ)) :
    Integrable gibbsPosLyap (gibbsPosYCondX p x) ∧
      ∫ y, gibbsPosLyap y ∂(gibbsPosYCondX p x) = 1 + (p + 1 / 2) * (x : ℝ) := by
  have hr : 0 < p + 1 / 2 := by linarith
  have hx : 0 < (x : ℝ)⁻¹ := inv_pos.mpr x.2
  have _ := ProbabilityTheory.isProbabilityMeasure_gammaMeasure hr hx
  have hint := integrable_pow_gammaMeasure hr hx 1
  simp only [pow_one] at hint
  rw [gibbsPosYCondX_apply]
  refine ⟨integrable_comap_Ioi (ae_pos_gammaMeasure _ _) (by fun_prop)
    ((integrable_const (1 : ℝ)).add hint), ?_⟩
  change ∫ y : Ioi (0 : ℝ), (1 + (y : ℝ)) ∂_ = _
  rw [integral_comap_Ioi (ae_pos_gammaMeasure _ _) (by fun_prop)]
  change ∫ y : ℝ, ((1 : ℝ) + y) ∂_ = _
  rw [integral_add (integrable_const (1 : ℝ)) hint, integral_id_gammaMeasure hr hx,
    integral_const, probReal_univ, one_smul, div_inv_eq_mul, mul_comm (p + 1 / 2)]

/-- `gibbsPosYKernel p a b` satisfies `SatisfiesUnivariateDrift` on `gibbsPosSmallSet p a b`
with Lyapunov function `1 + y`, rate `3 / 4`, and bounded small set `⊆ Ioc 0 M` for `0 < a`,
`0 < b`, and `-1 / 2 < p`. -/
theorem satisfiesUnivariateDrift_gibbsPosYKernel {p a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hp : -1 / 2 < p) :
    ∃ (bDrift d M : ℝ), 0 < bDrift ∧ 0 < d ∧ 0 < M ∧
      MeasurableSet (gibbsPosSmallSet p a b) ∧
      (∀ y ∈ gibbsPosSmallSet p a b, (y : ℝ) ≤ M) ∧
      (∀ y ∉ gibbsPosSmallSet p a b, d ≤ gibbsPosLyap y) ∧
      bDrift / (1 - 3 / 4) - 1 < d ∧
      SatisfiesUnivariateDrift (gibbsPosYKernel p a b) (gibbsPosSmallSet p a b)
        gibbsPosLyap (3 / 4) bDrift := by
  have _ := isMarkovKernel_gibbsPosXCondY (p := p) ha hb
  have _ := isMarkovKernel_gibbsPosYCondX hp
  have _ := isMarkovKernel_gibbsPosYKernel ha hb hp
  have hp1 : 0 < p + 1 / 2 := by linarith
  set bDrift : ℝ := 1 / 2 + b / 4 + (p + 1 / 2) ^ 2 / a
  have hbDrift : 0 < bDrift := by dsimp [bDrift]; positivity
  set V : Ioi (0 : ℝ) → ℝ := gibbsPosLyap
  have hV_meas : Measurable V := by
    change Measurable fun y : Ioi (0 : ℝ) ↦ 1 + (y : ℝ); fun_prop
  have hV_ge1 : ∀ y : Ioi (0 : ℝ), 1 ≤ V y := fun y ↦ by
    dsimp [V, gibbsPosLyap]; linarith [y.2.le]
  have hstep : ∀ y : Ioi (0 : ℝ),
      Integrable V (gibbsPosYKernel p a b y) ∧
        ∫ y', V y' ∂(gibbsPosYKernel p a b y) ≤ (1 / 2) * V y + bDrift := fun y ↦ by
    have hX := posStageX_integral_eq (p := p) ha hb y
    have hY := fun x ↦ posStageY_integral_eq hp x
    have hbound_int : Integrable (fun x : Ioi (0 : ℝ) ↦ ∫ y', V y' ∂(gibbsPosYCondX p x))
        (gibbsPosXCondY p a b y) := by
      refine (integrable_const (1 : ℝ) |>.add (hX.1.const_mul (p + 1 / 2))).mono'
        (hV_meas.stronglyMeasurable.integral_kernel).aestronglyMeasurable
        (ae_of_all _ fun x ↦ ?_)
      have hnn : 0 ≤ ∫ y', V y' ∂(gibbsPosYCondX p x) :=
        integral_nonneg fun z ↦ zero_le_one.trans (hV_ge1 z)
      rw [Real.norm_of_nonneg hnn]
      exact (hY x).2.le
    have hbind_int : Integrable V (gibbsPosYKernel p a b y) := by
      rw [gibbsPosYKernel_def, Kernel.comp_apply]
      refine (Measure.integrable_bind_iff (gibbsPosYCondX p).measurable
        hV_meas.aestronglyMeasurable).mpr ⟨ae_of_all _ fun x ↦ (hY x).1, ?_⟩
      simpa only [Real.norm_of_nonneg (zero_le_one.trans (hV_ge1 _))] using hbound_int
    refine ⟨hbind_int, ?_⟩
    rw [gibbsPosYKernel_def, Kernel.comp_apply,
      Measure.integral_bind (gibbsPosYCondX p).aemeasurable hbind_int]
    have heq : ∫ x, ∫ y', V y' ∂(gibbsPosYCondX p x) ∂(gibbsPosXCondY p a b y) =
        1 + (p + 1 / 2) * Real.sqrt ((b + 2 * (y : ℝ)) / a) := by
      have hY_eq : (fun x : Ioi (0 : ℝ) ↦ ∫ y', V y' ∂(gibbsPosYCondX p x)) =
          fun x : Ioi (0 : ℝ) ↦ (1 : ℝ) + (p + 1 / 2) * (x : ℝ) := funext fun x ↦ (hY x).2
      rw [hY_eq, integral_add (integrable_const (1 : ℝ)) (hX.1.const_mul (p + 1 / 2)),
        integral_const_mul, hX.2, integral_const, probReal_univ, one_smul]
    rw [heq]
    set s : ℝ := a / (4 * (p + 1 / 2))
    have hs : 0 < s := by dsimp [s]; positivity
    have hsqrt_le : Real.sqrt ((b + 2 * (y : ℝ)) / a) ≤
        s * ((b + 2 * (y : ℝ)) / a) + 1 / (4 * s) := by
      have hy : 0 < (y : ℝ) := y.2
      have ht : 0 ≤ (b + 2 * (y : ℝ)) / a := by positivity
      have hsq_nonneg : 0 ≤ (s * ((b + 2 * (y : ℝ)) / a) - 1 / (4 * s)) ^ 2 := sq_nonneg _
      have hsq1 : (Real.sqrt ((b + 2 * (y : ℝ)) / a)) ^ 2 ≤
          (s * ((b + 2 * (y : ℝ)) / a) + 1 / (4 * s)) ^ 2 := by
        rw [Real.sq_sqrt ht]
        have hdiff : (s * ((b + 2 * (y : ℝ)) / a) + 1 / (4 * s)) ^ 2 -
            (b + 2 * (y : ℝ)) / a =
            (s * ((b + 2 * (y : ℝ)) / a) - 1 / (4 * s)) ^ 2 := by
          field_simp [hs.ne']; ring
        linarith
      have hsr : 0 ≤ Real.sqrt ((b + 2 * (y : ℝ)) / a) := Real.sqrt_nonneg _
      have hrhs : 0 ≤ s * ((b + 2 * (y : ℝ)) / a) + 1 / (4 * s) := by positivity
      exact (sq_le_sq₀ hsr hrhs).mp hsq1
    have hmul := mul_le_mul_of_nonneg_left hsqrt_le hp1.le
    have hlin : (p + 1 / 2) * (s * ((b + 2 * (y : ℝ)) / a) + 1 / (4 * s)) =
        (1 / 2) * (y : ℝ) + b / 4 + (p + 1 / 2) ^ 2 / a := by
      have hp2 : p * 2 + 1 ≠ 0 := by linarith
      dsimp only [s]
      field_simp [ha.ne', hp2]; ring
    dsimp only [V, gibbsPosLyap, bDrift]
    linarith
  set d : ℝ := 4 * bDrift
  set M : ℝ := 4 * bDrift
  have hd_pos : 0 < d := by dsimp [d]; positivity
  have hM_pos : 0 < M := by dsimp [M]; positivity
  refine ⟨bDrift, d, M, hbDrift, hd_pos, hM_pos, hV_meas measurableSet_Iic,
    fun y hy ↦ by dsimp [gibbsPosSmallSet, gibbsPosLyap, bDrift, M] at hy ⊢; linarith,
    fun y hy ↦ le_of_not_ge hy, by dsimp [d]; norm_num; linarith,
    ⟨by norm_num, by norm_num, hbDrift.le, hV_meas, hV_ge1, fun y ↦ (hstep y).1,
      fun y _ ↦ by linarith [(hstep y).2, hV_ge1 y],
      fun y hy ↦ by
        have hgt : d < V y := not_le.mp hy
        dsimp [d] at hgt
        linarith [(hstep y).2]⟩⟩

/-! ### One-step Doeblin minorization on bounded sublevel sets -/

/-- Reference probability measure supported on `[1, 2] ⊆ (0, ∞)` for Doeblin minorization. -/
def doeblinRefIoi : Measure (Ioi (0 : ℝ)) :=
  (volume.restrict (Icc (1 : ℝ) 2)).comap Subtype.val

private lemma isProbabilityMeasure_doeblinRefIoi : IsProbabilityMeasure doeblinRefIoi := by
  have hvol : (volume.restrict (Icc (1 : ℝ) 2)) univ = 1 := by
    rw [Measure.restrict_apply .univ, univ_inter, Real.volume_Icc]; norm_num
  have _ : IsProbabilityMeasure (volume.restrict (Icc (1 : ℝ) 2)) := ⟨hvol⟩
  have hae : ∀ᵐ x ∂(volume.restrict (Icc (1 : ℝ) 2)),
      x ∈ range (Subtype.val : Ioi (0 : ℝ) → ℝ) := by
    rw [ae_iff, Measure.restrict_apply' measurableSet_Icc]
    have hemp : {a : ℝ | a ∉ range (Subtype.val : Ioi (0 : ℝ) → ℝ)} ∩ Icc (1 : ℝ) 2 = ∅ := by
      ext x
      simp only [mem_inter_iff, mem_ofPred_eq, Subtype.range_coe, mem_Ioi, mem_empty_iff_false,
        iff_false, not_and]
      exact fun hnot hx ↦ hnot (lt_of_lt_of_le zero_lt_one hx.1)
    rw [hemp, measure_empty]
  exact measurableEmbedding_Ioi.isProbabilityMeasure_comap hae

private lemma isSmallSetDoeblinMinorized_comp_Ioi
    {κX κY : Kernel (Ioi (0 : ℝ)) (Ioi (0 : ℝ))}
    {C : Set (Ioi (0 : ℝ))} {cX cY : ℝ} (hcX : 0 < cX) (hcY : 0 < cY)
    (hX : ∀ y ∈ C, ENNReal.ofReal cX ≤ κX y {x : Ioi (0 : ℝ) | 1 ≤ (x : ℝ) ∧ (x : ℝ) ≤ 2})
    (hY : ∀ x : Ioi (0 : ℝ), 1 ≤ (x : ℝ) → (x : ℝ) ≤ 2 →
      ∀ ⦃B : Set (Ioi (0 : ℝ))⦄, MeasurableSet B → ENNReal.ofReal cY * doeblinRefIoi B ≤ κY x B) :
    IsSmallSetDoeblinMinorized (κY ∘ₖ κX) C (cX * cY) doeblinRefIoi := by
  have _ := isProbabilityMeasure_doeblinRefIoi
  refine isSmallSetDoeblinMinorized_iff.mpr ⟨mul_nonneg hcX.le hcY.le, inferInstance,
    fun y hy B hB ↦ ?_⟩
  let S₁ : Set (Ioi (0 : ℝ)) := {x : Ioi (0 : ℝ) | 1 ≤ (x : ℝ) ∧ (x : ℝ) ≤ 2}
  have hS₁ : MeasurableSet S₁ :=
    (measurableSet_Ici.preimage measurable_subtype_coe).inter
      (measurableSet_Iic.preimage measurable_subtype_coe)
  rw [Kernel.comp_apply' _ _ _ hB]
  calc ENNReal.ofReal (cX * cY) * doeblinRefIoi B
      = (ENNReal.ofReal cY * doeblinRefIoi B) * ENNReal.ofReal cX := by
          rw [ENNReal.ofReal_mul hcX.le]; ring
    _ ≤ (ENNReal.ofReal cY * doeblinRefIoi B) * κX y S₁ :=
          mul_le_mul_of_nonneg_left (hX y hy) zero_le
    _ = ∫⁻ _ in S₁, (ENNReal.ofReal cY * doeblinRefIoi B) ∂(κX y) := by rw [setLIntegral_const]
    _ ≤ ∫⁻ x in S₁, κY x B ∂(κX y) := setLIntegral_mono' hS₁ fun x hx ↦ hY x hx.1 hx.2 hB
    _ ≤ ∫⁻ x, κY x B ∂(κX y) := setLIntegral_le_lintegral S₁ _

private lemma invGauss_comap_Icc_ge {μ lam cX : ℝ} (hμ : 0 < μ) (hlam : 0 < lam)
    (hcX_le : cX ≤ Real.sqrt (lam / (16 * Real.pi)) *
      Real.exp (-(lam * (4 + μ ^ 2) / μ ^ 2))) :
    ENNReal.ofReal cX ≤
      ((inverseGaussianMeasure μ lam).comap Subtype.val)
        {x : Ioi (0 : ℝ) | 1 ≤ (x : ℝ) ∧ (x : ℝ) ≤ 2} := by
  let S₁ : Set (Ioi (0 : ℝ)) := {x : Ioi (0 : ℝ) | 1 ≤ (x : ℝ) ∧ (x : ℝ) ≤ 2}
  have hS₁ : MeasurableSet S₁ :=
    (measurableSet_Ici.preimage measurable_subtype_coe).inter
      (measurableSet_Iic.preimage measurable_subtype_coe)
  have himg : (Subtype.val : Ioi (0 : ℝ) → ℝ) '' S₁ = Icc (1 : ℝ) 2 := by
    ext x
    simp only [mem_image, mem_ofPred_eq, S₁, mem_Icc, Subtype.exists, mem_Ioi, exists_prop]
    exact ⟨fun ⟨_, _, ⟨h1, h2⟩, h3⟩ ↦ h3 ▸ ⟨h1, h2⟩,
      fun ⟨h1, h2⟩ ↦ ⟨x, lt_of_lt_of_le zero_lt_one h1, ⟨h1, h2⟩, rfl⟩⟩
  rw [measurableEmbedding_Ioi.comap_apply _ S₁, himg, inverseGaussianMeasure_eq_withDensity,
    withDensity_apply _ measurableSet_Icc]
  calc ENNReal.ofReal cX
      = ∫⁻ _ in Icc (1 : ℝ) 2, ENNReal.ofReal cX ∂volume := by
          rw [setLIntegral_const, Real.volume_Icc]; norm_num
    _ ≤ ∫⁻ x in Icc (1 : ℝ) 2, inverseGaussianPDF μ lam x ∂volume := by
          refine setLIntegral_mono' measurableSet_Icc fun x hx ↦ ?_
          rw [inverseGaussianPDF_eq_ofReal]
          refine ENNReal.ofReal_le_ofReal (hcX_le.trans ?_)
          have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx.1
          rw [inverseGaussianPDFReal_of_pos hμ hlam hx0]
          refine mul_le_mul ?_ ?_ (Real.exp_nonneg _) (Real.sqrt_nonneg _)
          · refine Real.sqrt_le_sqrt (div_le_div_of_nonneg_left hlam.le (by positivity) ?_)
            have hx2 : x ^ 2 ≤ 4 := by nlinarith [hx.1, hx.2]
            have hx3 : x ^ 3 ≤ 8 := by nlinarith [hx.1, hx.2]
            nlinarith [Real.pi_pos]
          · rw [neg_div]
            refine Real.exp_le_exp.mpr (neg_le_neg ?_)
            have hnum : lam * (x - μ) ^ 2 ≤ lam * (8 + 2 * μ ^ 2) := by
              refine mul_le_mul_of_nonneg_left ?_ hlam.le
              nlinarith [hx.1, hx.2, sq_nonneg (x + μ)]
            have hden : 2 * μ ^ 2 ≤ 2 * μ ^ 2 * x := by nlinarith [hx.1, sq_pos_of_pos hμ]
            calc lam * (x - μ) ^ 2 / (2 * μ ^ 2 * x)
                ≤ lam * (8 + 2 * μ ^ 2) / (2 * μ ^ 2 * x) :=
                  div_le_div_of_nonneg_right hnum (by positivity)
              _ ≤ lam * (8 + 2 * μ ^ 2) / (2 * μ ^ 2) :=
                  div_le_div_of_nonneg_left (by positivity) (by positivity) hden
              _ = lam * (4 + μ ^ 2) / μ ^ 2 := by field_simp [hμ.ne']; ring

private lemma gamma_comap_Icc_ge {r rate cY : ℝ} (hr : 0 < r) (hrate : 0 < rate)
    (hcY_le : cY ≤ (rate ^ r / Real.Gamma r) * min 1 ((2 : ℝ) ^ (r - 1)) * Real.exp (-(rate * 2)))
    {B : Set (Ioi (0 : ℝ))} (hB : MeasurableSet B) :
    ENNReal.ofReal cY * doeblinRefIoi B ≤ ((gammaMeasure r rate).comap Subtype.val) B := by
  have himgB : MeasurableSet ((Subtype.val : Ioi (0 : ℝ) → ℝ) '' B) :=
    measurableEmbedding_Ioi.measurableSet_image.mpr hB
  rw [doeblinRefIoi, measurableEmbedding_Ioi.comap_apply _ B,
    measurableEmbedding_Ioi.comap_apply _ B, gammaMeasure, withDensity_apply _ himgB,
    Measure.restrict_apply himgB]
  calc ENNReal.ofReal cY * volume ((Subtype.val '' B) ∩ Icc (1 : ℝ) 2)
      = ∫⁻ _ in (Subtype.val '' B) ∩ Icc (1 : ℝ) 2, ENNReal.ofReal cY ∂volume := by
          rw [setLIntegral_const, mul_comm]
    _ ≤ ∫⁻ y in (Subtype.val '' B) ∩ Icc (1 : ℝ) 2, gammaPDF r rate y ∂volume := by
          refine setLIntegral_mono' (himgB.inter measurableSet_Icc) fun y hy ↦ ?_
          rw [gammaPDF_eq]
          refine ENNReal.ofReal_le_ofReal (hcY_le.trans ?_)
          have hy0 : 0 ≤ y := le_trans zero_le_one hy.2.1
          have hypos : 0 < y := lt_of_lt_of_le zero_lt_one hy.2.1
          simp only [hy0, ↓reduceIte]
          have hpref : 0 ≤ rate ^ r / Real.Gamma r :=
            div_nonneg (Real.rpow_nonneg hrate.le r) (Real.Gamma_pos_of_pos hr).le
          refine mul_le_mul ?_ (Real.exp_le_exp.mpr (by nlinarith [hy.2.2]))
            (Real.exp_nonneg _) (mul_nonneg hpref (Real.rpow_nonneg hy0 _))
          refine mul_le_mul_of_nonneg_left ?_ hpref
          by_cases hr1 : 0 ≤ r - 1
          · exact (min_le_left _ _).trans (Real.one_le_rpow hy.2.1 hr1)
          · push Not at hr1
            exact (min_le_right _ _).trans
              (Real.rpow_le_rpow_of_nonpos hypos hy.2.2 hr1.le)
    _ ≤ ∫⁻ y in Subtype.val '' B, gammaPDF r rate y ∂volume :=
          lintegral_mono_set inter_subset_left

/-- One-step Doeblin minorization for `gibbsNegYKernel p a b` on any bounded set `C ⊆ (0, M]`. -/
theorem isSmallSetDoeblinMinorized_gibbsNegYKernel {p a b M : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hp : p < -1 / 2)
    {C : Set (Ioi (0 : ℝ))} (hC : ∀ y ∈ C, (y : ℝ) ≤ M) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧
      IsSmallSetDoeblinMinorized (gibbsNegYKernel p a b) C ε doeblinRefIoi := by
  have _ := isMarkovKernel_gibbsNegXCondY (p := p) ha hb
  have _ := isMarkovKernel_gibbsNegYCondX hp
  have hr : 0 < -(p + 1 / 2) := by linarith
  set cX : ℝ := Real.sqrt (b / (16 * Real.pi)) * Real.exp (-(4 * (a + 2 * M) + b))
  set cY : ℝ := (1 / Real.Gamma (-(p + 1 / 2))) *
    min 1 ((2 : ℝ) ^ (-(p + 1 / 2) - 1)) * Real.exp (-4)
  have hcX : 0 < cX := mul_pos (Real.sqrt_pos.mpr (by positivity)) (Real.exp_pos _)
  have hcY : 0 < cY := by
    have := Real.Gamma_pos_of_pos hr
    have : 0 < min (1 : ℝ) ((2 : ℝ) ^ (-(p + 1 / 2) - 1)) := lt_min zero_lt_one (by positivity)
    positivity
  have hmin := isSmallSetDoeblinMinorized_comp_Ioi (κX := gibbsNegXCondY p a b)
    (κY := gibbsNegYCondX p) hcX hcY
    (fun y hy ↦ by
      rw [gibbsNegXCondY_apply]
      have hy0 : 0 < (y : ℝ) := y.2
      have hay : 0 < a + 2 * (y : ℝ) := by linarith
      refine invGauss_comap_Icc_ge (Real.sqrt_pos.mpr (div_pos hb hay)) hb
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.sqrt_nonneg _))
      have hsq : (Real.sqrt (b / (a + 2 * (y : ℝ)))) ^ 2 = b / (a + 2 * (y : ℝ)) :=
        Real.sq_sqrt (div_pos hb hay).le
      have hyM : (y : ℝ) ≤ M := hC y hy
      have hid : b * (4 + (Real.sqrt (b / (a + 2 * (y : ℝ)))) ^ 2) /
          (Real.sqrt (b / (a + 2 * (y : ℝ)))) ^ 2 = 4 * (a + 2 * (y : ℝ)) + b := by
        rw [hsq]; field_simp [hb.ne', hay.ne']
      linarith)
    (fun x hx1 hx2 B hB ↦ by
      rw [gibbsNegYCondX_apply]
      have hx : 0 < (x : ℝ) := x.2
      have h1 : 1 ≤ (x : ℝ) ^ (-(p + 1 / 2)) := Real.one_le_rpow hx1 hr.le
      have hG := Real.Gamma_pos_of_pos hr
      have hmn : 0 ≤ min (1 : ℝ) ((2 : ℝ) ^ (-(p + 1 / 2) - 1)) :=
        le_min zero_le_one (by positivity)
      refine gamma_comap_Icc_ge hr hx (mul_le_mul
        (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h1 hG.le) hmn)
        (Real.exp_le_exp.mpr (by linarith)) (Real.exp_nonneg _)
        (mul_nonneg (div_nonneg (Real.rpow_nonneg hx.le _) hG.le) hmn)) hB)
  have _ := isProbabilityMeasure_doeblinRefIoi
  refine ⟨min (1 / 2) (cX * cY), by positivity, by linarith [min_le_left (1 / 2 : ℝ) (cX * cY)],
    hmin.mono_eps (by positivity) (min_le_right _ _)⟩

/-- One-step Doeblin minorization for `gibbsPosYKernel p a b` on any bounded set `C ⊆ (0, M]`. -/
theorem isSmallSetDoeblinMinorized_gibbsPosYKernel {p a b M : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hp : -1 / 2 < p)
    {C : Set (Ioi (0 : ℝ))} (hC : ∀ y ∈ C, (y : ℝ) ≤ M) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧
      IsSmallSetDoeblinMinorized (gibbsPosYKernel p a b) C ε doeblinRefIoi := by
  have _ := isMarkovKernel_gibbsPosXCondY (p := p) ha hb
  have _ := isMarkovKernel_gibbsPosYCondX hp
  have hr : 0 < p + 1 / 2 := by linarith
  set cX : ℝ := Real.sqrt (b / (16 * Real.pi)) * Real.exp (-(4 * a + b + 2 * M))
  set cY : ℝ := ((1 / 2 : ℝ) ^ (p + 1 / 2) / Real.Gamma (p + 1 / 2)) *
    min 1 ((2 : ℝ) ^ (p + 1 / 2 - 1)) * Real.exp (-2)
  have hcX : 0 < cX := mul_pos (Real.sqrt_pos.mpr (by positivity)) (Real.exp_pos _)
  have hcY : 0 < cY := by
    have := Real.Gamma_pos_of_pos hr
    have : 0 < min (1 : ℝ) ((2 : ℝ) ^ (p + 1 / 2 - 1)) := lt_min zero_lt_one (by positivity)
    positivity
  have hmin := isSmallSetDoeblinMinorized_comp_Ioi (κX := gibbsPosXCondY p a b)
    (κY := gibbsPosYCondX p) hcX hcY
    (fun y hy ↦ by
      rw [gibbsPosXCondY_apply]
      have hy0 : 0 < (y : ℝ) := y.2
      have hby : 0 < b + 2 * (y : ℝ) := by linarith
      refine invGauss_comap_Icc_ge (Real.sqrt_pos.mpr (div_pos hby ha)) hby
        (mul_le_mul (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (by linarith) (by positivity)))
          (Real.exp_le_exp.mpr ?_) (Real.exp_nonneg _) (Real.sqrt_nonneg _))
      have hsq : (Real.sqrt ((b + 2 * (y : ℝ)) / a)) ^ 2 = (b + 2 * (y : ℝ)) / a :=
        Real.sq_sqrt (div_pos hby ha).le
      have hyM : (y : ℝ) ≤ M := hC y hy
      have hid : (b + 2 * (y : ℝ)) * (4 + (Real.sqrt ((b + 2 * (y : ℝ)) / a)) ^ 2) /
          (Real.sqrt ((b + 2 * (y : ℝ)) / a)) ^ 2 = 4 * a + b + 2 * (y : ℝ) := by
        rw [hsq]; field_simp [ha.ne', hby.ne']; ring
      linarith)
    (fun x hx1 hx2 B hB ↦ by
      rw [gibbsPosYCondX_apply]
      have hx : 0 < (x : ℝ) := x.2
      have hinv : 1 / 2 ≤ (x : ℝ)⁻¹ := by
        rw [one_div]; exact (inv_le_inv₀ zero_lt_two hx).mpr hx2
      have hinv1 : (x : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hx1
      have hpow : (1 / 2 : ℝ) ^ (p + 1 / 2) ≤ (x : ℝ)⁻¹ ^ (p + 1 / 2) :=
        Real.rpow_le_rpow (by norm_num) hinv hr.le
      have hG := Real.Gamma_pos_of_pos hr
      have hmn : 0 ≤ min (1 : ℝ) ((2 : ℝ) ^ (p + 1 / 2 - 1)) :=
        le_min zero_le_one (by positivity)
      refine gamma_comap_Icc_ge hr (inv_pos.mpr hx) (mul_le_mul
        (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hpow hG.le) hmn)
        (Real.exp_le_exp.mpr (by linarith)) (Real.exp_nonneg _)
        (mul_nonneg (div_nonneg (by positivity) hG.le) hmn)) hB)
  have _ := isProbabilityMeasure_doeblinRefIoi
  refine ⟨min (1 / 2) (cX * cY), by positivity, by linarith [min_le_left (1 / 2 : ℝ) (cX * cY)],
    hmin.mono_eps (by positivity) (min_le_right _ _)⟩

end Papers.arxiv_2401_00749
