module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timoteo Carletti, Lorenzo Giambagli,
   Riccardo Muolo, Ginestra Bianconi, "Global Topological Dirac Synchronization",
   arXiv:2410.15338 (v2), https://arxiv.org/abs/2410.15338, DOI:
   https://doi.org/10.1088/2632-072X/add0fe. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Topology.MetricSpace.Contracting
public import Papers.arxiv_2410_15338.StuartLandau

import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.MetricSpace.Basic

/-!
# Stuart–Landau Dirac Synchronization: Small-`b` Eigenvalue Asymptotics and Root Localization

Formalizes the small-`b` perturbation theory and `O(|b| ^ 3)` eigenvalue localization for the
`4 × 4` Stuart–Landau Dirac mode Jacobian `slModeMatrix` from *Global Topological Dirac
Synchronization* (`arXiv:2410.15338v2`) under standard Lean axioms:

1. **Unperturbed `b = 0` spectrum**: `slRoot_charpoly_zero`, `slRoot_roots_charpoly_zero`,
   `slRoot_aeval_charpoly_zero_iff`, `slRoot_rootMultiplicity_zero_at_zero`,
   `slRoot_rootMultiplicity_zero_at_neg_two_sigma`.
2. **Perturbation ansatz and matching equations**: `slPerturbA2Zero`, `slPerturbA2Two`,
   `slAsympC1Term`, `slAsympLambda2`, `slPerturbRemainder`, `slPerturb_aeval_charpoly_ansatz`,
   `slPerturb_constraint1_iff`, `slPerturb_constraint1_iff_eq_pm`, `slPerturb_constraint2_iff`.
3. **Blow-up contraction and `O(|b| ^ 3)` root localization**: `slPerturbP0`,
   `slPerturbBlowupRem`, `slPerturbContraction`, `slRootBoundConst`,
   `slPerturb_blowup_contraction_small_b`, `slRootThree`, `slRootFour`,
   `slRoot_localization_small_b`, complex-conjugate (`slC1 < 0`) and real-bifurcation
   (`0 < slC1`) regimes, full `4`-root factorization (`slRootOne`, `slRootTwo`,
   `slRoot_four_factor_small_b`), and asymptotic Hurwitz stability recovery.

## Source correspondence

- `Global_Dirac_resubmission_final.tex` (`arXiv:2410.15338v2`):
  Sec. 7.2 (`\label{eq:rootapprox}`, L618–640) and App. D (`\label{sec:perturbcalc}`, L908–970).
-/

public section

open Filter Matrix Polynomial Set
open scoped Topology NNReal

namespace Papers.arxiv_2410_15338

noncomputable section

/-! ### 1. Unperturbed `b = 0` Spectrum -/

section UnperturbedSpectrum

/-- Exact factorization `X ^ 2 * (X + C (2 * σ_re)) ^ 2` of the unperturbed `b = 0` mode
characteristic polynomial. -/
theorem slRoot_charpoly_zero (σ_re β_re β_im : ℝ) (μ₀ μ₁ : ℂ) :
    (slModeMatrix σ_re β_re β_im μ₀ μ₁ 0).charpoly = X ^ 2 * (X + C (2 * σ_re)) ^ 2 := by
  rw [Matrix.charpoly_fin_four, Matrix.trace_fin_four, Matrix.principalMinorSum_two_fin_four,
    Matrix.principalMinorSum_three_fin_four, Matrix.det_fin_four_quartic_routh_hurwitz]
  simp only [slModeMatrix_apply, neg_zero, zero_mul, mul_zero, add_zero, sub_zero,
    map_add, map_neg, map_mul, map_ofNat, map_zero]; ring

/-- Complexified unperturbed `b = 0` characteristic polynomial factored into linear factors. -/
theorem slRoot_charpoly_zero_map_complex (σ_re β_re β_im : ℝ) (μ₀ μ₁ : ℂ) :
    ((slModeMatrix σ_re β_re β_im μ₀ μ₁ 0).charpoly).map (algebraMap ℝ ℂ) =
      X ^ 2 * (X - C ((-2 * σ_re : ℝ) : ℂ)) ^ 2 := by
  rw [slRoot_charpoly_zero]
  simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add, Polynomial.map_X,
    Polynomial.map_C, Complex.coe_algebraMap]
  push_cast; simp only [map_neg, map_mul, map_ofNat]; ring

/-- Exact real root multiset `{0, 0, -2 * σ_re, -2 * σ_re}` of `slModeMatrix` at `b = 0`. -/
theorem slRoot_roots_charpoly_zero (σ_re β_re β_im : ℝ) (μ₀ μ₁ : ℂ) :
    (slModeMatrix σ_re β_re β_im μ₀ μ₁ 0).charpoly.roots = {0, 0, -2 * σ_re, -2 * σ_re} := by
  rw [slRoot_charpoly_zero]
  have hX2 : (X : ℝ[X]) ^ 2 ≠ 0 := pow_ne_zero 2 X_ne_zero
  have hS2 : (X + C (2 * σ_re) : ℝ[X]) ^ 2 ≠ 0 := pow_ne_zero 2 (X_add_C_ne_zero _)
  rw [Polynomial.roots_mul (mul_ne_zero hX2 hS2), Polynomial.roots_X_pow, Polynomial.roots_pow,
    Polynomial.roots_X_add_C, show -(2 * σ_re) = -2 * σ_re by ring]
  ext a; simp only [Multiset.count_add, Multiset.count_nsmul, Multiset.count_singleton,
    Multiset.insert_eq_cons, Multiset.count_cons]; split_ifs <;> omega

/-- Complex root characterization for `slModeMatrix` at `b = 0`: `z = 0` or `z = -2 * σ_re`. -/
theorem slRoot_aeval_charpoly_zero_iff (σ_re β_re β_im : ℝ) (μ₀ μ₁ : ℂ) (z : ℂ) :
    aeval z (slModeMatrix σ_re β_re β_im μ₀ μ₁ 0).charpoly = 0 ↔
      z = 0 ∨ z = ((-2 * σ_re : ℝ) : ℂ) := by
  rw [slRoot_charpoly_zero]
  simp only [map_mul, map_pow, map_add, aeval_X, aeval_C, Complex.coe_algebraMap, mul_eq_zero,
    sq_eq_zero_iff]; push_cast
  exact ⟨fun h ↦ h.imp_right fun hz ↦ by linear_combination hz,
    fun h ↦ h.imp (fun hz ↦ hz) fun hz ↦ by linear_combination hz⟩

/-- Complex root set `{0, -2 * σ_re}` of `slModeMatrix` at `b = 0`. -/
theorem slRoot_setOf_aeval_charpoly_zero (σ_re β_re β_im : ℝ) (μ₀ μ₁ : ℂ) :
    {z : ℂ | aeval z (slModeMatrix σ_re β_re β_im μ₀ μ₁ 0).charpoly = 0} =
      {0, ((-2 * σ_re : ℝ) : ℂ)} := by
  ext z; simp only [Set.mem_ofPred, Set.mem_insert_iff, Set.mem_singleton_iff,
    slRoot_aeval_charpoly_zero_iff]

/-- Algebraic multiplicity `2` of the root `0` at `b = 0` when `0 < σ_re`. -/
theorem slRoot_rootMultiplicity_zero_at_zero {σ_re : ℝ} (hσ : 0 < σ_re)
    (β_re β_im : ℝ) (μ₀ μ₁ : ℂ) :
    (slModeMatrix σ_re β_re β_im μ₀ μ₁ 0).charpoly.rootMultiplicity 0 = 2 := by
  rw [slRoot_charpoly_zero]
  have hX2 : (X : ℝ[X]) ^ 2 ≠ 0 := pow_ne_zero 2 X_ne_zero
  have hS2 : (X + C (2 * σ_re) : ℝ[X]) ^ 2 ≠ 0 := pow_ne_zero 2 (X_add_C_ne_zero _)
  rw [Polynomial.rootMultiplicity_mul (mul_ne_zero hX2 hS2)]
  have hm1 : ((X : ℝ[X]) ^ 2).rootMultiplicity 0 = 2 := by
    simpa using Polynomial.rootMultiplicity_X_sub_C_pow (0 : ℝ) 2
  have hm2 : ((X + C (2 * σ_re) : ℝ[X]) ^ 2).rootMultiplicity 0 = 0 :=
    Polynomial.rootMultiplicity_eq_zero (by
      rw [Polynomial.IsRoot.def, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_C, zero_add]; positivity)
  omega

/-- Algebraic multiplicity `2` of the root `-2 * σ_re` at `b = 0` when `0 < σ_re`. -/
theorem slRoot_rootMultiplicity_zero_at_neg_two_sigma {σ_re : ℝ} (hσ : 0 < σ_re)
    (β_re β_im : ℝ) (μ₀ μ₁ : ℂ) :
    (slModeMatrix σ_re β_re β_im μ₀ μ₁ 0).charpoly.rootMultiplicity (-2 * σ_re) = 2 := by
  rw [slRoot_charpoly_zero]
  have hX2 : (X : ℝ[X]) ^ 2 ≠ 0 := pow_ne_zero 2 X_ne_zero
  have hS2 : (X + C (2 * σ_re) : ℝ[X]) ^ 2 ≠ 0 := pow_ne_zero 2 (X_add_C_ne_zero _)
  rw [Polynomial.rootMultiplicity_mul (mul_ne_zero hX2 hS2)]
  have hm1 : ((X : ℝ[X]) ^ 2).rootMultiplicity (-2 * σ_re) = 0 :=
    Polynomial.rootMultiplicity_eq_zero (by
      rw [Polynomial.IsRoot.def, Polynomial.eval_pow, Polynomial.eval_X]
      exact pow_ne_zero 2 (by linarith))
  have hm2 : ((X + C (2 * σ_re) : ℝ[X]) ^ 2).rootMultiplicity (-2 * σ_re) = 2 := by
    rw [show (X + C (2 * σ_re) : ℝ[X]) = X - C (-2 * σ_re) by
      rw [show (-2 * σ_re : ℝ) = -(2 * σ_re) by ring, map_neg, sub_neg_eq_add]]
    exact Polynomial.rootMultiplicity_X_sub_C_pow (-2 * σ_re) 2
  omega

end UnperturbedSpectrum

/-! ### 2. Perturbation Ansatz and Matching Equations -/

section PerturbationAnsatz

/-- Constant `b ^ 0` part `4 * σ_re ^ 2` of the quadratic characteristic coefficient `slA2`. -/
def slPerturbA2Zero (σ_re : ℝ) : ℝ := 4 * σ_re ^ 2
/-- Unapplied definitional equality for `slPerturbA2Zero`. -/
theorem slPerturbA2Zero_def : slPerturbA2Zero = fun σ_re ↦ 4 * σ_re ^ 2 := by rfl
/-- Evaluation of `slPerturbA2Zero`. -/
@[simp, grind =] theorem slPerturbA2Zero_apply (σ_re : ℝ) :
    slPerturbA2Zero σ_re = 4 * σ_re ^ 2 := by rfl

/-- Coefficient `-2 * (μ₀ * μ₁).re` of `b ^ 2` in `slA2`. -/
def slPerturbA2Two (μ₀ μ₁ : ℂ) : ℝ := -2 * (μ₀ * μ₁).re
/-- Unapplied definitional equality for `slPerturbA2Two`. -/
theorem slPerturbA2Two_def : slPerturbA2Two = fun μ₀ μ₁ ↦ -2 * (μ₀ * μ₁).re := by rfl
/-- Evaluation of `slPerturbA2Two`. -/
@[simp, grind =] theorem slPerturbA2Two_apply (μ₀ μ₁ : ℂ) :
    slPerturbA2Two μ₀ μ₁ = -2 * (μ₀ * μ₁).re := by rfl

/-- Decomposition `slA2 σ_re μ₀ μ₁ b = b ^ 2 * slPerturbA2Two μ₀ μ₁ + slPerturbA2Zero σ_re`. -/
theorem slPerturb_slA2_eq (σ_re : ℝ) (μ₀ μ₁ : ℂ) (b : ℝ) :
    slA2 σ_re μ₀ μ₁ b = b ^ 2 * slPerturbA2Two μ₀ μ₁ + slPerturbA2Zero σ_re := by
  rw [slA2_def, slPerturbA2Two_apply, slPerturbA2Zero_apply]; ring

/-- Principal complex square-root coefficient `√C₁ / β_re` (real when `0 ≤ c1_val`, purely
imaginary `i * √(-C₁) / β_re` when `c1_val < 0`) for the linear small-`b` eigenvalue term. -/
def slAsympC1Term (β_re c1_val : ℝ) : ℂ :=
  if 0 ≤ c1_val then ((Real.sqrt c1_val / β_re : ℝ) : ℂ)
  else Complex.I * ((Real.sqrt (-c1_val) / β_re : ℝ) : ℂ)
/-- Unapplied definitional equality for `slAsympC1Term`. -/
theorem slAsympC1Term_def : slAsympC1Term = fun β_re c1_val ↦
    if 0 ≤ c1_val then ((Real.sqrt c1_val / β_re : ℝ) : ℂ)
    else Complex.I * ((Real.sqrt (-c1_val) / β_re : ℝ) : ℂ) := by rfl
/-- Evaluation of `slAsympC1Term`. -/
@[simp, grind =] theorem slAsympC1Term_apply (β_re c1_val : ℝ) :
    slAsympC1Term β_re c1_val =
      if 0 ≤ c1_val then ((Real.sqrt c1_val / β_re : ℝ) : ℂ)
      else Complex.I * ((Real.sqrt (-c1_val) / β_re : ℝ) : ℂ) := by rfl

/-- Evaluation of `slAsympC1Term` when `0 ≤ c1_val`. -/
theorem slAsympC1Term_of_nonneg {β_re c1_val : ℝ} (hc : 0 ≤ c1_val) :
    slAsympC1Term β_re c1_val = ((Real.sqrt c1_val / β_re : ℝ) : ℂ) := by
  rw [slAsympC1Term_apply, ite_eq_left_iff.mpr fun h ↦ absurd hc h]

/-- Evaluation of `slAsympC1Term` when `c1_val < 0`. -/
theorem slAsympC1Term_of_neg {β_re c1_val : ℝ} (hc : c1_val < 0) :
    slAsympC1Term β_re c1_val = Complex.I * ((Real.sqrt (-c1_val) / β_re : ℝ) : ℂ) := by
  rw [slAsympC1Term_apply, ite_eq_right_iff.mpr fun h ↦ absurd hc (not_lt.mpr h)]

/-- Universal squaring identity `(slAsympC1Term β_re c1_val) ^ 2 = c1_val / β_re ^ 2`. -/
theorem slAsympC1Term_sq (β_re c1_val : ℝ) :
    slAsympC1Term β_re c1_val ^ 2 = ((c1_val / β_re ^ 2 : ℝ) : ℂ) := by
  rw [slAsympC1Term_apply]; split_ifs with hc
  · rw [← Complex.ofReal_pow, div_pow, Real.sq_sqrt hc]
  · rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, div_pow, Real.sq_sqrt (by linarith)]
    push_cast; ring

/-- Nonvanishing of `slAsympC1Term β_re c1_val` when `β_re ≠ 0` and `c1_val ≠ 0`. -/
theorem slAsympC1Term_ne_zero {β_re c1_val : ℝ} (hβ : β_re ≠ 0) (hc : c1_val ≠ 0) :
    slAsympC1Term β_re c1_val ≠ 0 := fun h0 ↦ by
  have hsq := slAsympC1Term_sq β_re c1_val
  rw [h0, zero_pow (by decide), eq_comm, Complex.ofReal_eq_zero, div_eq_zero_iff] at hsq
  exact hsq.elim hc fun hβ2 ↦ hβ (sq_eq_zero_iff.mp hβ2)

/-- Complex conjugation flips the sign of `slAsympC1Term` when `c1_val < 0`. -/
theorem slAsympC1Term_star_of_neg {β_re c1_val : ℝ} (hc : c1_val < 0) :
    star (slAsympC1Term β_re c1_val) = -slAsympC1Term β_re c1_val := by
  rw [slAsympC1Term_of_neg hc, star_mul', Complex.star_def, Complex.conj_I,
    Complex.conj_ofReal, neg_mul]

/-- Real part of `slAsympC1Term` vanishes when `c1_val < 0`. -/
theorem slAsympC1Term_re_of_neg {β_re c1_val : ℝ} (hc : c1_val < 0) :
    (slAsympC1Term β_re c1_val).re = 0 := by rw [slAsympC1Term_of_neg hc]; simp

/-- Complex conjugation fixes `slAsympC1Term` when `0 ≤ c1_val`. -/
theorem slAsympC1Term_star_of_nonneg {β_re c1_val : ℝ} (hc : 0 ≤ c1_val) :
    star (slAsympC1Term β_re c1_val) = slAsympC1Term β_re c1_val := by
  rw [slAsympC1Term_of_nonneg hc, Complex.star_def, Complex.conj_ofReal]

/-- Imaginary part of `slAsympC1Term` vanishes when `0 ≤ c1_val`. -/
theorem slAsympC1Term_im_of_nonneg {β_re c1_val : ℝ} (hc : 0 ≤ c1_val) :
    (slAsympC1Term β_re c1_val).im = 0 := by rw [slAsympC1Term_of_nonneg hc]; simp

/-- Strict positivity of `(slAsympC1Term β_re c1_val).re` when `0 < β_re` and `0 < c1_val`. -/
theorem slAsympC1Term_re_pos {β_re c1_val : ℝ} (hβ : 0 < β_re) (hc : 0 < c1_val) :
    0 < (slAsympC1Term β_re c1_val).re := by
  rw [slAsympC1Term_of_nonneg hc.le, Complex.ofReal_re]
  exact div_pos (Real.sqrt_pos.mpr hc) hβ

/-- Quadratic asymptotic eigenvalue coefficient
`-(μ₀.im * μ₁.im) / (2 * β_re ^ 2 * σ_re) * ‖β‖ ^ 2`. -/
def slAsympLambda2 (σ_re β_re β_im : ℝ) (μ₀ μ₁ : ℂ) : ℝ :=
  -(μ₀.im * μ₁.im) / (2 * β_re ^ 2 * σ_re) * Complex.normSq ⟨β_re, β_im⟩
/-- Unapplied definitional equality for `slAsympLambda2`. -/
theorem slAsympLambda2_def : slAsympLambda2 = fun σ_re β_re β_im μ₀ μ₁ ↦
    -(μ₀.im * μ₁.im) / (2 * β_re ^ 2 * σ_re) * Complex.normSq ⟨β_re, β_im⟩ := by rfl
/-- Evaluation of `slAsympLambda2`. -/
@[simp, grind =] theorem slAsympLambda2_apply (σ_re β_re β_im : ℝ) (μ₀ μ₁ : ℂ) :
    slAsympLambda2 σ_re β_re β_im μ₀ μ₁ =
      -(μ₀.im * μ₁.im) / (2 * β_re ^ 2 * σ_re) * Complex.normSq ⟨β_re, β_im⟩ := by rfl

/-- Algebraic reduction of the second-order matching ratio to `slAsympLambda2` via `slC1_sub_eq`.
-/
theorem slAsympLambda2_eq_sub {σ_re β_re : ℝ} (hσ : σ_re ≠ 0) (hβ : β_re ≠ 0)
    (β_im : ℝ) (μ₀ μ₁ : ℂ) :
    -(1 / (2 * σ_re)) * (slC1 ⟨β_re, β_im⟩ μ₀ μ₁ / β_re ^ 2) +
        1 / (2 * σ_re * β_re) * (β_re * (μ₀ * μ₁).re + β_im * (μ₀ * μ₁).im) =
      slAsympLambda2 σ_re β_re β_im μ₀ μ₁ := by
  rw [slAsympLambda2_apply]; have hid := slC1_sub_eq ⟨β_re, β_im⟩ μ₀ μ₁
  field_simp [hσ, hβ]; linear_combination -hid

/-- Strict negativity of `slAsympLambda2` when `0 < σ_re`, `β_re ≠ 0`, and `0 < μ₀.im * μ₁.im`. -/
theorem slAsympLambda2_neg_of_mul_im_pos {σ_re β_re : ℝ} (hσ : 0 < σ_re) (hβ : β_re ≠ 0)
    (β_im : ℝ) {μ₀ μ₁ : ℂ} (hmim : 0 < μ₀.im * μ₁.im) :
    slAsympLambda2 σ_re β_re β_im μ₀ μ₁ < 0 := by
  rw [slAsympLambda2_apply]
  have hβns : 0 < Complex.normSq ⟨β_re, β_im⟩ := by
    rw [Complex.normSq_apply]; nlinarith [sq_pos_of_ne_zero hβ]
  have hden : 0 < 2 * β_re ^ 2 * σ_re := mul_pos (mul_pos (by norm_num) (sq_pos_of_ne_zero hβ)) hσ
  exact mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (neg_neg_of_pos hmim) hden) hβns

/-- Strict positivity of `slAsympLambda2` when `0 < σ_re`, `β_re ≠ 0`, and `μ₀.im * μ₁.im < 0`. -/
theorem slAsympLambda2_pos_of_mul_im_neg {σ_re β_re : ℝ} (hσ : 0 < σ_re) (hβ : β_re ≠ 0)
    (β_im : ℝ) {μ₀ μ₁ : ℂ} (hmim : μ₀.im * μ₁.im < 0) :
    0 < slAsympLambda2 σ_re β_re β_im μ₀ μ₁ := by
  rw [slAsympLambda2_apply]
  have hβns : 0 < Complex.normSq ⟨β_re, β_im⟩ := by
    rw [Complex.normSq_apply]; nlinarith [sq_pos_of_ne_zero hβ]
  have hden : 0 < 2 * β_re ^ 2 * σ_re := mul_pos (mul_pos (by norm_num) (sq_pos_of_ne_zero hβ)) hσ
  exact mul_pos (div_pos (neg_pos.mpr hmim) hden) hβns

/-- Explicit `O(b ^ 4)` polynomial remainder coefficient when substituting
`lam₁ * b + lam₂ * b ^ 2` into `(slModeMatrix σ_re β_re β_im μ₀ μ₁ b).charpoly`. -/
def slPerturbRemainder (σ_re β_re β_im : ℝ) (μ₀ μ₁ : ℂ) (lam₁ lam₂ : ℂ) (b : ℝ) : ℂ :=
  (lam₁ + lam₂ * (b : ℂ)) ^ 4 + (slA1 σ_re : ℂ) * (3 * lam₁ ^ 2 * lam₂ +
      3 * lam₁ * lam₂ ^ 2 * (b : ℂ) + lam₂ ^ 3 * (b : ℂ) ^ 2) +
    (slPerturbA2Zero σ_re : ℂ) * lam₂ ^ 2 +
    (slPerturbA2Two μ₀ μ₁ : ℂ) * (lam₁ + lam₂ * (b : ℂ)) ^ 2 +
    (slA3Coeff σ_re β_re β_im μ₀ μ₁ : ℂ) * lam₂ + (slA4QuadCoeff μ₀ μ₁ : ℂ)
/-- Unapplied definitional equality for `slPerturbRemainder`. -/
theorem slPerturbRemainder_def : slPerturbRemainder =
    fun σ_re β_re β_im μ₀ μ₁ lam₁ lam₂ (b : ℝ) ↦
      (lam₁ + lam₂ * (b : ℂ)) ^ 4 + (slA1 σ_re : ℂ) * (3 * lam₁ ^ 2 * lam₂ +
          3 * lam₁ * lam₂ ^ 2 * (b : ℂ) + lam₂ ^ 3 * (b : ℂ) ^ 2) +
        (slPerturbA2Zero σ_re : ℂ) * lam₂ ^ 2 +
        (slPerturbA2Two μ₀ μ₁ : ℂ) * (lam₁ + lam₂ * (b : ℂ)) ^ 2 +
        (slA3Coeff σ_re β_re β_im μ₀ μ₁ : ℂ) * lam₂ + (slA4QuadCoeff μ₀ μ₁ : ℂ) := by rfl
/-- Evaluation of `slPerturbRemainder`. -/
@[simp, grind =] theorem slPerturbRemainder_apply (σ_re β_re β_im : ℝ) (μ₀ μ₁ : ℂ)
    (lam₁ lam₂ : ℂ) (b : ℝ) :
    slPerturbRemainder σ_re β_re β_im μ₀ μ₁ lam₁ lam₂ b =
      (lam₁ + lam₂ * (b : ℂ)) ^ 4 + (slA1 σ_re : ℂ) * (3 * lam₁ ^ 2 * lam₂ +
          3 * lam₁ * lam₂ ^ 2 * (b : ℂ) + lam₂ ^ 3 * (b : ℂ) ^ 2) +
        (slPerturbA2Zero σ_re : ℂ) * lam₂ ^ 2 +
        (slPerturbA2Two μ₀ μ₁ : ℂ) * (lam₁ + lam₂ * (b : ℂ)) ^ 2 +
        (slA3Coeff σ_re β_re β_im μ₀ μ₁ : ℂ) * lam₂ + (slA4QuadCoeff μ₀ μ₁ : ℂ) := by rfl

/-- **Exact polynomial power-series expansion in `b`** of the mode characteristic polynomial
evaluated on the quadratic perturbation ansatz `lam₁ * b + lam₂ * b ^ 2`. -/
theorem slPerturb_aeval_charpoly_ansatz (σ_re : ℝ) {β_re : ℝ} (hβ : β_re ≠ 0) (β_im : ℝ)
    (μ₀ μ₁ : ℂ) (lam₁ lam₂ : ℂ) (b : ℝ) :
    aeval (lam₁ * (b : ℂ) + lam₂ * (b : ℂ) ^ 2)
        (slModeMatrix σ_re β_re β_im μ₀ μ₁ b).charpoly =
      (b : ℂ) ^ 2 * ((slA4LinCoeff σ_re β_re β_im μ₀ μ₁ : ℂ) +
          (slPerturbA2Zero σ_re : ℂ) * lam₁ ^ 2) +
        (b : ℂ) ^ 3 * ((slA1 σ_re : ℂ) * lam₁ ^ 3 +
          2 * (slPerturbA2Zero σ_re : ℂ) * lam₁ * lam₂ +
          (slA3Coeff σ_re β_re β_im μ₀ μ₁ : ℂ) * lam₁) +
        (b : ℂ) ^ 4 * slPerturbRemainder σ_re β_re β_im μ₀ μ₁ lam₁ lam₂ b := by
  rw [charpoly_slModeMatrix hβ, slPerturb_slA2_eq, slA3_eq_sq_mul, slA4_eq_sq_poly,
    slPerturbRemainder_apply]
  simp only [map_add, map_mul, map_pow, aeval_X, aeval_C, Complex.coe_algebraMap]; ring

/-- **First-order matching equation**: the `b ^ 2` coefficient vanishes if and only if
`lam₁ ^ 2 = slC1 ⟨β_re, β_im⟩ μ₀ μ₁ / β_re ^ 2`. -/
theorem slPerturb_constraint1_iff {σ_re β_re β_im : ℝ} (hσ : 0 < σ_re) (_hβ : β_re ≠ 0)
    (μ₀ μ₁ : ℂ) (lam₁ : ℂ) :
    (slA4LinCoeff σ_re β_re β_im μ₀ μ₁ : ℂ) + (slPerturbA2Zero σ_re : ℂ) * lam₁ ^ 2 = 0 ↔
      lam₁ ^ 2 = ((slC1 ⟨β_re, β_im⟩ μ₀ μ₁ / β_re ^ 2 : ℝ) : ℂ) := by
  rw [slA4LinCoeff_def, slPerturbA2Zero_apply]
  have hfac : ((-4 * (σ_re ^ 2 / β_re ^ 2) * slC1 ⟨β_re, β_im⟩ μ₀ μ₁ : ℝ) : ℂ) +
      ((4 * σ_re ^ 2 : ℝ) : ℂ) * lam₁ ^ 2 = ((4 * σ_re ^ 2 : ℝ) : ℂ) *
        (lam₁ ^ 2 - ((slC1 ⟨β_re, β_im⟩ μ₀ μ₁ / β_re ^ 2 : ℝ) : ℂ)) := by push_cast; ring
  have h4σ : ((4 * σ_re ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  rw [hfac, mul_eq_zero, or_iff_right h4σ, sub_eq_zero]

/-- Characterization of solutions to the first-order matching equation as
`±slAsympC1Term β_re (slC1 ⟨β_re, β_im⟩ μ₀ μ₁)`. -/
theorem slPerturb_constraint1_iff_eq_pm {σ_re β_re β_im : ℝ} (hσ : 0 < σ_re) (hβ : β_re ≠ 0)
    (μ₀ μ₁ : ℂ) (lam₁ : ℂ) :
    (slA4LinCoeff σ_re β_re β_im μ₀ μ₁ : ℂ) + (slPerturbA2Zero σ_re : ℂ) * lam₁ ^ 2 = 0 ↔
      lam₁ = slAsympC1Term β_re (slC1 ⟨β_re, β_im⟩ μ₀ μ₁) ∨
        lam₁ = -slAsympC1Term β_re (slC1 ⟨β_re, β_im⟩ μ₀ μ₁) := by
  rw [slPerturb_constraint1_iff hσ hβ, ← slAsympC1Term_sq, sq_eq_sq_iff_eq_or_eq_neg]

/-- **Second-order matching equation**: for any nonzero root `lam₁` of the first-order matching
equation, the `b ^ 3` coefficient vanishes if and only if `lam₂ = slAsympLambda2`. -/
theorem slPerturb_constraint2_iff {σ_re β_re β_im : ℝ} (hσ : 0 < σ_re) (hβ : β_re ≠ 0)
    (μ₀ μ₁ : ℂ) {lam₁ : ℂ} (hlam₁_ne : lam₁ ≠ 0)
    (hlam₁_sq : lam₁ ^ 2 = ((slC1 ⟨β_re, β_im⟩ μ₀ μ₁ / β_re ^ 2 : ℝ) : ℂ)) (lam₂ : ℂ) :
    (slA1 σ_re : ℂ) * lam₁ ^ 3 + 2 * (slPerturbA2Zero σ_re : ℂ) * lam₁ * lam₂ +
        (slA3Coeff σ_re β_re β_im μ₀ μ₁ : ℂ) * lam₁ = 0 ↔
      lam₂ = (slAsympLambda2 σ_re β_re β_im μ₀ μ₁ : ℂ) := by
  rw [show lam₁ ^ 3 = lam₁ * lam₁ ^ 2 by ring, hlam₁_sq]
  have hreal : slA1 σ_re * (slC1 ⟨β_re, β_im⟩ μ₀ μ₁ / β_re ^ 2) +
      slA3Coeff σ_re β_re β_im μ₀ μ₁ =
      -2 * slPerturbA2Zero σ_re * slAsympLambda2 σ_re β_re β_im μ₀ μ₁ := by
    rw [slA1_def, slA3Coeff_def, slPerturbA2Zero_apply, slAsympLambda2_apply]
    have hid := slC1_sub_eq ⟨β_re, β_im⟩ μ₀ μ₁; dsimp only at hid
    field_simp [hσ.ne', hβ]; linear_combination hid
  have hfac : (slA1 σ_re : ℂ) * (lam₁ * ((slC1 ⟨β_re, β_im⟩ μ₀ μ₁ / β_re ^ 2 : ℝ) : ℂ)) +
      2 * (slPerturbA2Zero σ_re : ℂ) * lam₁ * lam₂ +
      (slA3Coeff σ_re β_re β_im μ₀ μ₁ : ℂ) * lam₁ = lam₁ * ((2 * (slPerturbA2Zero σ_re : ℂ)) *
        (lam₂ - (slAsympLambda2 σ_re β_re β_im μ₀ μ₁ : ℂ))) := by
    have hrealC := congrArg (fun r : ℝ ↦ (r : ℂ)) hreal
    push_cast at hrealC ⊢; linear_combination lam₁ * hrealC
  have h8σ : 2 * (slPerturbA2Zero σ_re : ℂ) ≠ 0 := by
    rw [slPerturbA2Zero_apply]
    exact mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity))
  rw [hfac, mul_eq_zero, or_iff_right hlam₁_ne, mul_eq_zero, or_iff_right h8σ, sub_eq_zero]

end PerturbationAnsatz

/-! ### 3. Blow-Up Contraction and Rigorous `O(|b| ^ 3)` Root Localization -/

section BlowupContraction

/-- Leading `b = 0` constant term `P₀(s)` of the `O(b ^ 4)` blow-up remainder. -/
def slPerturbP0 (σ_re β_re β_im : ℝ) (μ₀ μ₁ : ℂ) (s : ℂ) : ℂ :=
  slPerturbRemainder σ_re β_re β_im μ₀ μ₁ s (slAsympLambda2 σ_re β_re β_im μ₀ μ₁ : ℂ) 0
/-- Unapplied definitional equality for `slPerturbP0`. -/
theorem slPerturbP0_def : slPerturbP0 = fun σ_re β_re β_im μ₀ μ₁ s ↦
    slPerturbRemainder σ_re β_re β_im μ₀ μ₁ s
      (slAsympLambda2 σ_re β_re β_im μ₀ μ₁ : ℂ) 0 := by rfl
/-- Evaluation of `slPerturbP0`. -/
@[simp, grind =] theorem slPerturbP0_apply (σ_re β_re β_im : ℝ) (μ₀ μ₁ : ℂ) (s : ℂ) :
    slPerturbP0 σ_re β_re β_im μ₀ μ₁ s = slPerturbRemainder σ_re β_re β_im μ₀ μ₁ s
      (slAsympLambda2 σ_re β_re β_im μ₀ μ₁ : ℂ) 0 := by rfl

/-- Evenness `slPerturbP0 ... (-s) = slPerturbP0 ... s` in the linear blow-up root `s`. -/
theorem slPerturbP0_neg (σ_re β_re β_im : ℝ) (μ₀ μ₁ : ℂ) (s : ℂ) :
    slPerturbP0 σ_re β_re β_im μ₀ μ₁ (-s) = slPerturbP0 σ_re β_re β_im μ₀ μ₁ s := by
  simp only [slPerturbP0_apply, slPerturbRemainder_apply, Complex.ofReal_zero, mul_zero, add_zero]
  ring

/-- Conjugation equivariance of `slPerturbP0`. -/
theorem slPerturbP0_star (σ_re β_re β_im : ℝ) (μ₀ μ₁ : ℂ) (s : ℂ) :
    star (slPerturbP0 σ_re β_re β_im μ₀ μ₁ s) = slPerturbP0 σ_re β_re β_im μ₀ μ₁ (star s) := by
  simp only [slPerturbP0_apply, slPerturbRemainder_apply, Complex.ofReal_zero, mul_zero, add_zero,
    Complex.star_def, map_add, map_mul, map_pow, map_ofNat, map_zero, Complex.conj_ofReal]

/-- Explicit polynomial remainder `R(s, b, u)` in the blow-up `λ = b * (s + c₂ * b + b ^ 2 * u)`.
-/
def slPerturbBlowupRem (σ_re β_re β_im : ℝ) (μ₀ μ₁ : ℂ) (s : ℂ) (b : ℝ) (u : ℂ) : ℂ :=
  let B : ℂ := (b : ℂ); let c₂ : ℂ := (slAsympLambda2 σ_re β_re β_im μ₀ μ₁ : ℂ)
  let z₀ : ℂ := s * B + c₂ * B ^ 2; let a₁ : ℂ := (slA1 σ_re : ℂ)
  let a₂₀ : ℂ := (slPerturbA2Zero σ_re : ℂ); let a₂₂ : ℂ := (slPerturbA2Two μ₀ μ₁ : ℂ)
  let a₃₂ : ℂ := (slA3Coeff σ_re β_re β_im μ₀ μ₁ : ℂ)
  (s * c₂ * (4 * s ^ 2 + 6 * s * c₂ * B + 4 * c₂ ^ 2 * B ^ 2) + c₂ ^ 4 * B ^ 3 +
      a₁ * (3 * s * c₂ ^ 2 + c₂ ^ 3 * B) + a₂₂ * c₂ * (2 * s + c₂ * B)) +
    (4 * B * (s + c₂ * B) ^ 3 + 3 * a₁ * (s + c₂ * B) ^ 2 + 2 * a₂₀ * c₂ +
      2 * a₂₂ * B * (s + c₂ * B) + a₃₂) * u +
    (B * (6 * z₀ ^ 2 + 3 * a₁ * z₀ + (a₂₀ + B ^ 2 * a₂₂))) * u ^ 2 +
    (B ^ 4 * (4 * z₀ + a₁)) * u ^ 3 + B ^ 7 * u ^ 4
/-- Unapplied definitional equality for `slPerturbBlowupRem`. -/
theorem slPerturbBlowupRem_def : slPerturbBlowupRem = fun σ_re β_re β_im μ₀ μ₁ s (b : ℝ) u ↦
    let B : ℂ := (b : ℂ); let c₂ : ℂ := (slAsympLambda2 σ_re β_re β_im μ₀ μ₁ : ℂ)
    let z₀ : ℂ := s * B + c₂ * B ^ 2; let a₁ : ℂ := (slA1 σ_re : ℂ)
    let a₂₀ : ℂ := (slPerturbA2Zero σ_re : ℂ); let a₂₂ : ℂ := (slPerturbA2Two μ₀ μ₁ : ℂ)
    let a₃₂ : ℂ := (slA3Coeff σ_re β_re β_im μ₀ μ₁ : ℂ)
    (s * c₂ * (4 * s ^ 2 + 6 * s * c₂ * B + 4 * c₂ ^ 2 * B ^ 2) + c₂ ^ 4 * B ^ 3 +
        a₁ * (3 * s * c₂ ^ 2 + c₂ ^ 3 * B) + a₂₂ * c₂ * (2 * s + c₂ * B)) +
      (4 * B * (s + c₂ * B) ^ 3 + 3 * a₁ * (s + c₂ * B) ^ 2 + 2 * a₂₀ * c₂ +
        2 * a₂₂ * B * (s + c₂ * B) + a₃₂) * u +
      (B * (6 * z₀ ^ 2 + 3 * a₁ * z₀ + (a₂₀ + B ^ 2 * a₂₂))) * u ^ 2 +
      (B ^ 4 * (4 * z₀ + a₁)) * u ^ 3 + B ^ 7 * u ^ 4 := by rfl
/-- Evaluation of `slPerturbBlowupRem`. -/
@[simp, grind =] theorem slPerturbBlowupRem_apply (σ_re β_re β_im : ℝ) (μ₀ μ₁ : ℂ)
    (s : ℂ) (b : ℝ) (u : ℂ) :
    slPerturbBlowupRem σ_re β_re β_im μ₀ μ₁ s b u =
      let B : ℂ := (b : ℂ); let c₂ : ℂ := (slAsympLambda2 σ_re β_re β_im μ₀ μ₁ : ℂ)
      let z₀ : ℂ := s * B + c₂ * B ^ 2; let a₁ : ℂ := (slA1 σ_re : ℂ)
      let a₂₀ : ℂ := (slPerturbA2Zero σ_re : ℂ); let a₂₂ : ℂ := (slPerturbA2Two μ₀ μ₁ : ℂ)
      let a₃₂ : ℂ := (slA3Coeff σ_re β_re β_im μ₀ μ₁ : ℂ)
      (s * c₂ * (4 * s ^ 2 + 6 * s * c₂ * B + 4 * c₂ ^ 2 * B ^ 2) + c₂ ^ 4 * B ^ 3 +
          a₁ * (3 * s * c₂ ^ 2 + c₂ ^ 3 * B) + a₂₂ * c₂ * (2 * s + c₂ * B)) +
        (4 * B * (s + c₂ * B) ^ 3 + 3 * a₁ * (s + c₂ * B) ^ 2 + 2 * a₂₀ * c₂ +
          2 * a₂₂ * B * (s + c₂ * B) + a₃₂) * u +
        (B * (6 * z₀ ^ 2 + 3 * a₁ * z₀ + (a₂₀ + B ^ 2 * a₂₂))) * u ^ 2 +
        (B ^ 4 * (4 * z₀ + a₁)) * u ^ 3 + B ^ 7 * u ^ 4 := by rfl

/-- Conjugation equivariance of `slPerturbBlowupRem`. -/
theorem slPerturbBlowupRem_star (σ_re β_re β_im : ℝ) (μ₀ μ₁ : ℂ) (s : ℂ) (b : ℝ) (u : ℂ) :
    star (slPerturbBlowupRem σ_re β_re β_im μ₀ μ₁ s b u) =
      slPerturbBlowupRem σ_re β_re β_im μ₀ μ₁ (star s) b (star u) := by
  simp only [slPerturbBlowupRem_apply, Complex.star_def, map_add, map_mul, map_pow, map_ofNat,
    Complex.conj_ofReal]

/-- **Exact blow-up factorization**: after cancelling the `b ^ 2` and `b ^ 3` terms via the two
matching constraints, evaluating `charpoly` at `b * (s + c₂ * b + b ^ 2 * u)` factors out `b ^ 4`.
-/
theorem slPerturb_aeval_blowup {σ_re β_re β_im : ℝ} (hσ : 0 < σ_re) (hβ : β_re ≠ 0)
    (μ₀ μ₁ : ℂ) {s : ℂ} (hs_ne : s ≠ 0)
    (hs_sq : s ^ 2 = ((slC1 ⟨β_re, β_im⟩ μ₀ μ₁ / β_re ^ 2 : ℝ) : ℂ)) (b : ℝ) (u : ℂ) :
    aeval ((b : ℂ) * (s + (slAsympLambda2 σ_re β_re β_im μ₀ μ₁ : ℂ) * (b : ℂ) +
        (b : ℂ) ^ 2 * u)) (slModeMatrix σ_re β_re β_im μ₀ μ₁ b).charpoly =
      (b : ℂ) ^ 4 * (8 * (σ_re : ℂ) ^ 2 * s * u + slPerturbP0 σ_re β_re β_im μ₀ μ₁ s +
        (b : ℂ) * slPerturbBlowupRem σ_re β_re β_im μ₀ μ₁ s b u) := by
  let c₂ : ℂ := (slAsympLambda2 σ_re β_re β_im μ₀ μ₁ : ℂ)
  have hc1 := (slPerturb_constraint1_iff hσ hβ μ₀ μ₁ s).mpr hs_sq
  have hc2 := (slPerturb_constraint2_iff hσ hβ μ₀ μ₁ hs_ne hs_sq c₂).mpr rfl
  have hz0 := slPerturb_aeval_charpoly_ansatz σ_re hβ β_im μ₀ μ₁ s c₂ b
  rw [hc1, hc2, mul_zero, zero_add, mul_zero, zero_add] at hz0
  have hdiff : aeval ((b : ℂ) * (s + c₂ * (b : ℂ) + (b : ℂ) ^ 2 * u))
        (slModeMatrix σ_re β_re β_im μ₀ μ₁ b).charpoly -
      aeval (s * (b : ℂ) + c₂ * (b : ℂ) ^ 2) (slModeMatrix σ_re β_re β_im μ₀ μ₁ b).charpoly =
      (b : ℂ) ^ 4 * (8 * (σ_re : ℂ) ^ 2 * s * u + slPerturbP0 σ_re β_re β_im μ₀ μ₁ s +
        (b : ℂ) * slPerturbBlowupRem σ_re β_re β_im μ₀ μ₁ s b u -
        slPerturbRemainder σ_re β_re β_im μ₀ μ₁ s c₂ b) := by
    rw [charpoly_slModeMatrix hβ, slPerturb_slA2_eq, slA3_eq_sq_mul, slA4_eq_sq_poly,
      slPerturbP0_apply, slPerturbBlowupRem_apply, slPerturbRemainder_apply,
      slPerturbRemainder_apply]
    simp only [c₂, map_add, map_mul, map_pow, aeval_X, aeval_C, Complex.coe_algebraMap,
      Complex.ofReal_zero]
    rw [slPerturbA2Zero_apply, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_pow]; ring
  linear_combination hdiff + hz0

/-- Banach contraction operator `T_b(u) = -(P₀ + b * R(b, u)) / (8 * σ_re ^ 2 * s)`. -/
def slPerturbContraction (σ_re β_re β_im : ℝ) (μ₀ μ₁ : ℂ) (s : ℂ) (b : ℝ) (u : ℂ) : ℂ :=
  -(slPerturbP0 σ_re β_re β_im μ₀ μ₁ s +
      (b : ℂ) * slPerturbBlowupRem σ_re β_re β_im μ₀ μ₁ s b u) / (8 * (σ_re : ℂ) ^ 2 * s)
/-- Unapplied definitional equality for `slPerturbContraction`. -/
theorem slPerturbContraction_def : slPerturbContraction =
    fun σ_re β_re β_im μ₀ μ₁ s (b : ℝ) u ↦ -(slPerturbP0 σ_re β_re β_im μ₀ μ₁ s +
      (b : ℂ) * slPerturbBlowupRem σ_re β_re β_im μ₀ μ₁ s b u) /
        (8 * (σ_re : ℂ) ^ 2 * s) := by rfl
/-- Evaluation of `slPerturbContraction`. -/
@[simp, grind =] theorem slPerturbContraction_apply (σ_re β_re β_im : ℝ) (μ₀ μ₁ : ℂ)
    (s : ℂ) (b : ℝ) (u : ℂ) :
    slPerturbContraction σ_re β_re β_im μ₀ μ₁ s b u = -(slPerturbP0 σ_re β_re β_im μ₀ μ₁ s +
      (b : ℂ) * slPerturbBlowupRem σ_re β_re β_im μ₀ μ₁ s b u) /
        (8 * (σ_re : ℂ) ^ 2 * s) := by rfl

/-- Conjugation equivariance of `slPerturbContraction`. -/
theorem slPerturbContraction_star (σ_re β_re β_im : ℝ) (μ₀ μ₁ : ℂ) (s : ℂ) (b : ℝ) (u : ℂ) :
    star (slPerturbContraction σ_re β_re β_im μ₀ μ₁ s b u) =
      slPerturbContraction σ_re β_re β_im μ₀ μ₁ (star s) b (star u) := by
  simp only [slPerturbContraction_apply, Complex.star_def, map_div₀, map_neg, map_add, map_mul,
    map_pow, map_ofNat, Complex.conj_ofReal]
  simp only [← Complex.star_def, slPerturbP0_star, slPerturbBlowupRem_star]

/-- Fixed points of `slPerturbContraction` yield exact roots of `charpoly`. -/
theorem slPerturb_aeval_zero_of_fixedPt {σ_re β_re β_im : ℝ} (hσ : 0 < σ_re) (hβ : β_re ≠ 0)
    (μ₀ μ₁ : ℂ) {s : ℂ} (hs_ne : s ≠ 0)
    (hs_sq : s ^ 2 = ((slC1 ⟨β_re, β_im⟩ μ₀ μ₁ / β_re ^ 2 : ℝ) : ℂ)) (b : ℝ) {u : ℂ}
    (hfix : slPerturbContraction σ_re β_re β_im μ₀ μ₁ s b u = u) :
    aeval ((b : ℂ) * (s + (slAsympLambda2 σ_re β_re β_im μ₀ μ₁ : ℂ) * (b : ℂ) +
        (b : ℂ) ^ 2 * u)) (slModeMatrix σ_re β_re β_im μ₀ μ₁ b).charpoly = 0 := by
  rw [slPerturb_aeval_blowup hσ hβ μ₀ μ₁ hs_ne hs_sq b u]
  have hden : 8 * (σ_re : ℂ) ^ 2 * s ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num)
    (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hσ.ne'))) hs_ne
  rw [slPerturbContraction_apply, div_eq_iff hden] at hfix
  rw [show 8 * (σ_re : ℂ) ^ 2 * s * u + slPerturbP0 σ_re β_re β_im μ₀ μ₁ s +
    (b : ℂ) * slPerturbBlowupRem σ_re β_re β_im μ₀ μ₁ s b u = 0 by linear_combination -hfix,
    mul_zero]

/-- Explicit closed-ball radius `M = ‖P₀‖ / (4 * σ_re ^ 2 * ‖w₀‖) + 1` for the blow-up Banach
contraction and `O(|b| ^ 3)` error bound. -/
def slRootBoundConst (σ_re β_re β_im : ℝ) (μ₀ μ₁ : ℂ) : ℝ :=
  let w₀ := slAsympC1Term β_re (slC1 ⟨β_re, β_im⟩ μ₀ μ₁)
  ‖slPerturbP0 σ_re β_re β_im μ₀ μ₁ w₀‖ / (4 * σ_re ^ 2 * ‖w₀‖) + 1
/-- Unapplied definitional equality for `slRootBoundConst`. -/
theorem slRootBoundConst_def : slRootBoundConst = fun σ_re β_re β_im μ₀ μ₁ ↦
    let w₀ := slAsympC1Term β_re (slC1 ⟨β_re, β_im⟩ μ₀ μ₁)
    ‖slPerturbP0 σ_re β_re β_im μ₀ μ₁ w₀‖ / (4 * σ_re ^ 2 * ‖w₀‖) + 1 := by rfl
/-- Evaluation of `slRootBoundConst`. -/
@[simp, grind =] theorem slRootBoundConst_apply (σ_re β_re β_im : ℝ) (μ₀ μ₁ : ℂ) :
    slRootBoundConst σ_re β_re β_im μ₀ μ₁ =
      ‖slPerturbP0 σ_re β_re β_im μ₀ μ₁ (slAsympC1Term β_re (slC1 ⟨β_re, β_im⟩ μ₀ μ₁))‖ /
        (4 * σ_re ^ 2 * ‖slAsympC1Term β_re (slC1 ⟨β_re, β_im⟩ μ₀ μ₁)‖) + 1 := by rfl

/-- Lower bound `1 ≤ slRootBoundConst`. -/
theorem one_le_slRootBoundConst (σ_re β_re β_im : ℝ) (μ₀ μ₁ : ℂ) :
    1 ≤ slRootBoundConst σ_re β_re β_im μ₀ μ₁ := by
  rw [slRootBoundConst_apply]
  linarith [div_nonneg (norm_nonneg (slPerturbP0 σ_re β_re β_im μ₀ μ₁
    (slAsympC1Term β_re (slC1 ⟨β_re, β_im⟩ μ₀ μ₁))))
    (mul_nonneg (by positivity : 0 ≤ 4 * σ_re ^ 2)
      (norm_nonneg (slAsympC1Term β_re (slC1 ⟨β_re, β_im⟩ μ₀ μ₁))))]

private lemma quartic_norm_le {d₀ d₁ d₂ d₃ d₄ u : ℂ} {M : ℝ} (hu : ‖u‖ ≤ M) :
    ‖d₀ + d₁ * u + d₂ * u ^ 2 + d₃ * u ^ 3 + d₄ * u ^ 4‖ ≤
      ‖d₀‖ + ‖d₁‖ * M + ‖d₂‖ * M ^ 2 + ‖d₃‖ * M ^ 3 + ‖d₄‖ * M ^ 4 := by
  have hu2 : ‖u ^ 2‖ ≤ M ^ 2 := by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg u) hu 2
  have hu3 : ‖u ^ 3‖ ≤ M ^ 3 := by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg u) hu 3
  have hu4 : ‖u ^ 4‖ ≤ M ^ 4 := by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg u) hu 4
  calc ‖d₀ + d₁ * u + d₂ * u ^ 2 + d₃ * u ^ 3 + d₄ * u ^ 4‖
      ≤ ‖d₀‖ + ‖d₁‖ * ‖u‖ + ‖d₂‖ * ‖u ^ 2‖ + ‖d₃‖ * ‖u ^ 3‖ + ‖d₄‖ * ‖u ^ 4‖ := by
        simp only [← norm_mul]
        linarith [norm_add_le (d₀ + d₁ * u + d₂ * u ^ 2 + d₃ * u ^ 3) (d₄ * u ^ 4),
          norm_add_le (d₀ + d₁ * u + d₂ * u ^ 2) (d₃ * u ^ 3),
          norm_add_le (d₀ + d₁ * u) (d₂ * u ^ 2), norm_add_le d₀ (d₁ * u)]
    _ ≤ ‖d₀‖ + ‖d₁‖ * M + ‖d₂‖ * M ^ 2 + ‖d₃‖ * M ^ 3 + ‖d₄‖ * M ^ 4 := by gcongr

private lemma quartic_lip_le {d₀ d₁ d₂ d₃ d₄ u₁ u₂ : ℂ} {M : ℝ} (hM : 0 ≤ M)
    (hu₁ : ‖u₁‖ ≤ M) (hu₂ : ‖u₂‖ ≤ M) :
    ‖(d₀ + d₁ * u₁ + d₂ * u₁ ^ 2 + d₃ * u₁ ^ 3 + d₄ * u₁ ^ 4) -
        (d₀ + d₁ * u₂ + d₂ * u₂ ^ 2 + d₃ * u₂ ^ 3 + d₄ * u₂ ^ 4)‖ ≤
      (‖d₁‖ + 2 * M * ‖d₂‖ + 3 * M ^ 2 * ‖d₃‖ + 4 * M ^ 3 * ‖d₄‖) * ‖u₁ - u₂‖ := by
  have hfac : (d₀ + d₁ * u₁ + d₂ * u₁ ^ 2 + d₃ * u₁ ^ 3 + d₄ * u₁ ^ 4) -
      (d₀ + d₁ * u₂ + d₂ * u₂ ^ 2 + d₃ * u₂ ^ 3 + d₄ * u₂ ^ 4) =
      (d₁ + d₂ * (u₁ + u₂) + d₃ * (u₁ ^ 2 + u₁ * u₂ + u₂ ^ 2) +
        d₄ * ((u₁ + u₂) * (u₁ ^ 2 + u₂ ^ 2))) * (u₁ - u₂) := by ring
  rw [hfac, norm_mul]; refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  have hs1 : ‖u₁ + u₂‖ ≤ 2 * M := by linarith [norm_add_le u₁ u₂]
  have hq1 : ‖u₁ ^ 2‖ ≤ M ^ 2 := by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg u₁) hu₁ 2
  have hq2 : ‖u₂ ^ 2‖ ≤ M ^ 2 := by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg u₂) hu₂ 2
  have hq12 : ‖u₁ * u₂‖ ≤ M ^ 2 := by
    rw [norm_mul, sq]; exact mul_le_mul hu₁ hu₂ (norm_nonneg _) hM
  have hs2 : ‖u₁ ^ 2 + u₁ * u₂ + u₂ ^ 2‖ ≤ 3 * M ^ 2 := by
    linarith [norm_add_le (u₁ ^ 2 + u₁ * u₂) (u₂ ^ 2), norm_add_le (u₁ ^ 2) (u₁ * u₂)]
  have hs3 : ‖(u₁ + u₂) * (u₁ ^ 2 + u₂ ^ 2)‖ ≤ 4 * M ^ 3 := by
    rw [norm_mul, show 4 * M ^ 3 = (2 * M) * (2 * M ^ 2) by ring]
    exact mul_le_mul hs1 (by linarith [norm_add_le (u₁ ^ 2) (u₂ ^ 2)])
      (norm_nonneg _) (by positivity)
  calc ‖d₁ + d₂ * (u₁ + u₂) + d₃ * (u₁ ^ 2 + u₁ * u₂ + u₂ ^ 2) +
          d₄ * ((u₁ + u₂) * (u₁ ^ 2 + u₂ ^ 2))‖
      ≤ ‖d₁‖ + ‖d₂‖ * ‖u₁ + u₂‖ + ‖d₃‖ * ‖u₁ ^ 2 + u₁ * u₂ + u₂ ^ 2‖ +
          ‖d₄‖ * ‖(u₁ + u₂) * (u₁ ^ 2 + u₂ ^ 2)‖ := by
        simp only [← norm_mul]
        linarith [norm_add_le (d₁ + d₂ * (u₁ + u₂) + d₃ * (u₁ ^ 2 + u₁ * u₂ + u₂ ^ 2))
          (d₄ * ((u₁ + u₂) * (u₁ ^ 2 + u₂ ^ 2))),
          norm_add_le (d₁ + d₂ * (u₁ + u₂)) (d₃ * (u₁ ^ 2 + u₁ * u₂ + u₂ ^ 2)),
          norm_add_le d₁ (d₂ * (u₁ + u₂))]
    _ ≤ ‖d₁‖ + ‖d₂‖ * (2 * M) + ‖d₃‖ * (3 * M ^ 2) + ‖d₄‖ * (4 * M ^ 3) := by gcongr
    _ = ‖d₁‖ + 2 * M * ‖d₂‖ + 3 * M ^ 2 * ‖d₃‖ + 4 * M ^ 3 * ‖d₄‖ := by ring

private def blowupNormBound (σ_re β_re β_im : ℝ) (μ₀ μ₁ : ℂ) (s : ℂ) (M b : ℝ) : ℝ :=
  let B : ℂ := (b : ℂ); let c₂ : ℂ := (slAsympLambda2 σ_re β_re β_im μ₀ μ₁ : ℂ)
  let z₀ : ℂ := s * B + c₂ * B ^ 2; let a₁ : ℂ := (slA1 σ_re : ℂ)
  let a₂₀ : ℂ := (slPerturbA2Zero σ_re : ℂ); let a₂₂ : ℂ := (slPerturbA2Two μ₀ μ₁ : ℂ)
  let a₃₂ : ℂ := (slA3Coeff σ_re β_re β_im μ₀ μ₁ : ℂ)
  let d₀ := s * c₂ * (4 * s ^ 2 + 6 * s * c₂ * B + 4 * c₂ ^ 2 * B ^ 2) + c₂ ^ 4 * B ^ 3 +
    a₁ * (3 * s * c₂ ^ 2 + c₂ ^ 3 * B) + a₂₂ * c₂ * (2 * s + c₂ * B)
  let d₁ := 4 * B * (s + c₂ * B) ^ 3 + 3 * a₁ * (s + c₂ * B) ^ 2 + 2 * a₂₀ * c₂ +
    2 * a₂₂ * B * (s + c₂ * B) + a₃₂
  let d₂ := B * (6 * z₀ ^ 2 + 3 * a₁ * z₀ + (a₂₀ + B ^ 2 * a₂₂))
  let d₃ := B ^ 4 * (4 * z₀ + a₁); let d₄ := B ^ 7
  (‖d₀‖ + ‖d₁‖ * M + ‖d₂‖ * M ^ 2 + ‖d₃‖ * M ^ 3 + ‖d₄‖ * M ^ 4) +
    (‖d₁‖ + 2 * M * ‖d₂‖ + 3 * M ^ 2 * ‖d₃‖ + 4 * M ^ 3 * ‖d₄‖)

private lemma isBlowupSelfContraction_of_bound {σ_re β_re β_im : ℝ} (hσ : 0 < σ_re)
    (μ₀ μ₁ : ℂ) {s : ℂ} {b : ℝ}
    (hs_norm : ‖s‖ = ‖slAsympC1Term β_re (slC1 ⟨β_re, β_im⟩ μ₀ μ₁)‖)
    (hP_norm : ‖slPerturbP0 σ_re β_re β_im μ₀ μ₁ s‖ =
      ‖slPerturbP0 σ_re β_re β_im μ₀ μ₁ (slAsympC1Term β_re (slC1 ⟨β_re, β_im⟩ μ₀ μ₁))‖)
    (hw₀_pos : 0 < ‖slAsympC1Term β_re (slC1 ⟨β_re, β_im⟩ μ₀ μ₁)‖)
    (hb_small : |b| * blowupNormBound σ_re β_re β_im μ₀ μ₁ s
        (slRootBoundConst σ_re β_re β_im μ₀ μ₁) b ≤
      4 * σ_re ^ 2 * ‖slAsympC1Term β_re (slC1 ⟨β_re, β_im⟩ μ₀ μ₁)‖) :
    ∃ hmaps : MapsTo (slPerturbContraction σ_re β_re β_im μ₀ μ₁ s b)
        (Metric.closedBall (0 : ℂ) (slRootBoundConst σ_re β_re β_im μ₀ μ₁))
        (Metric.closedBall (0 : ℂ) (slRootBoundConst σ_re β_re β_im μ₀ μ₁)),
      ContractingWith (1 / 2 : ℝ≥0)
        (hmaps.restrict (slPerturbContraction σ_re β_re β_im μ₀ μ₁ s b) _ _) := by
  set M := slRootBoundConst σ_re β_re β_im μ₀ μ₁
  set w₀ := slAsympC1Term β_re (slC1 ⟨β_re, β_im⟩ μ₀ μ₁)
  have hM0 : 0 ≤ M := le_trans zero_le_one (one_le_slRootBoundConst σ_re β_re β_im μ₀ μ₁)
  have hden_pos : 0 < 4 * σ_re ^ 2 * ‖w₀‖ := mul_pos (by positivity) hw₀_pos
  have hden8 : ‖8 * (σ_re : ℂ) ^ 2 * s‖ = 2 * (4 * σ_re ^ 2 * ‖w₀‖) := by
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hσ, hs_norm]; ring
  have hmaps : MapsTo (slPerturbContraction σ_re β_re β_im μ₀ μ₁ s b)
      (Metric.closedBall 0 M) (Metric.closedBall 0 M) := fun u hu ↦ by
    rw [Metric.mem_closedBall, dist_zero_right] at hu ⊢
    rw [slPerturbContraction_apply, norm_div, norm_neg, hden8]
    have hrem : ‖slPerturbBlowupRem σ_re β_re β_im μ₀ μ₁ s b u‖ ≤
        blowupNormBound σ_re β_re β_im μ₀ μ₁ s M b := by
      rw [slPerturbBlowupRem_apply, blowupNormBound]
      exact (quartic_norm_le hu).trans (le_add_of_nonneg_right (by positivity))
    have htri := norm_add_le (slPerturbP0 σ_re β_re β_im μ₀ μ₁ s)
      ((b : ℂ) * slPerturbBlowupRem σ_re β_re β_im μ₀ μ₁ s b u)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hP_norm] at htri
    have hbrem := (mul_le_mul_of_nonneg_left hrem (abs_nonneg b)).trans hb_small
    have hM_eq : ‖slPerturbP0 σ_re β_re β_im μ₀ μ₁ w₀‖ + 4 * σ_re ^ 2 * ‖w₀‖ =
        M * (4 * σ_re ^ 2 * ‖w₀‖) := by
      rw [show M = ‖slPerturbP0 σ_re β_re β_im μ₀ μ₁ w₀‖ / (4 * σ_re ^ 2 * ‖w₀‖) + 1 from
        slRootBoundConst_apply σ_re β_re β_im μ₀ μ₁]; field_simp [hden_pos.ne']
    rw [div_le_iff₀ (by positivity)]; linarith [mul_nonneg hM0 hden_pos.le]
  refine ⟨hmaps, ⟨by norm_num, lipschitzWith_iff_dist_le_mul.mpr fun ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩ ↦ ?_⟩⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hu₁ hu₂
  change dist (slPerturbContraction σ_re β_re β_im μ₀ μ₁ s b u₁)
      (slPerturbContraction σ_re β_re β_im μ₀ μ₁ s b u₂) ≤ (1 / 2 : ℝ) * dist u₁ u₂
  rw [dist_eq_norm, dist_eq_norm, slPerturbContraction_apply, slPerturbContraction_apply,
    show -(slPerturbP0 σ_re β_re β_im μ₀ μ₁ s +
        (b : ℂ) * slPerturbBlowupRem σ_re β_re β_im μ₀ μ₁ s b u₁) / (8 * (σ_re : ℂ) ^ 2 * s) -
      -(slPerturbP0 σ_re β_re β_im μ₀ μ₁ s +
        (b : ℂ) * slPerturbBlowupRem σ_re β_re β_im μ₀ μ₁ s b u₂) / (8 * (σ_re : ℂ) ^ 2 * s) =
      -((b : ℂ) * (slPerturbBlowupRem σ_re β_re β_im μ₀ μ₁ s b u₁ -
        slPerturbBlowupRem σ_re β_re β_im μ₀ μ₁ s b u₂)) / (8 * (σ_re : ℂ) ^ 2 * s) by ring,
    norm_div, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, hden8]
  have hlip : ‖slPerturbBlowupRem σ_re β_re β_im μ₀ μ₁ s b u₁ -
        slPerturbBlowupRem σ_re β_re β_im μ₀ μ₁ s b u₂‖ ≤
      blowupNormBound σ_re β_re β_im μ₀ μ₁ s M b * ‖u₁ - u₂‖ := by
    rw [slPerturbBlowupRem_apply, slPerturbBlowupRem_apply, blowupNormBound]
    exact (quartic_lip_le hM0 hu₁ hu₂).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (norm_nonneg _))
  have hprod : |b| * ‖slPerturbBlowupRem σ_re β_re β_im μ₀ μ₁ s b u₁ -
        slPerturbBlowupRem σ_re β_re β_im μ₀ μ₁ s b u₂‖ ≤
      (4 * σ_re ^ 2 * ‖w₀‖) * ‖u₁ - u₂‖ :=
    calc |b| * ‖slPerturbBlowupRem σ_re β_re β_im μ₀ μ₁ s b u₁ -
            slPerturbBlowupRem σ_re β_re β_im μ₀ μ₁ s b u₂‖
        ≤ (|b| * blowupNormBound σ_re β_re β_im μ₀ μ₁ s M b) * ‖u₁ - u₂‖ := by
          simpa [mul_assoc] using mul_le_mul_of_nonneg_left hlip (abs_nonneg b)
      _ ≤ (4 * σ_re ^ 2 * ‖w₀‖) * ‖u₁ - u₂‖ := mul_le_mul_of_nonneg_right hb_small (norm_nonneg _)
  rw [div_le_iff₀ (by positivity)]; linarith

/-- **Simultaneous `1 / 2`-Banach contraction theorem on `Metric.closedBall 0 M`** for both
branches `s = -w₀` and `s = w₀` when `|b|` is sufficiently small. -/
theorem slPerturb_blowup_contraction_small_b {σ_re β_re β_im : ℝ}
    (hσ : 0 < σ_re) (hβ : β_re ≠ 0) {μ₀ μ₁ : ℂ} (hc1 : slC1 ⟨β_re, β_im⟩ μ₀ μ₁ ≠ 0) :
    let w₀ := slAsympC1Term β_re (slC1 ⟨β_re, β_im⟩ μ₀ μ₁)
    let M := slRootBoundConst σ_re β_re β_im μ₀ μ₁
    ∃ δ > 0, ∀ b : ℝ, |b| < δ →
      (∃ h₃ : MapsTo (slPerturbContraction σ_re β_re β_im μ₀ μ₁ (-w₀) b)
            (Metric.closedBall (0 : ℂ) M) (Metric.closedBall (0 : ℂ) M),
          ContractingWith (1 / 2 : ℝ≥0)
            (h₃.restrict (slPerturbContraction σ_re β_re β_im μ₀ μ₁ (-w₀) b) _ _)) ∧
        (∃ h₄ : MapsTo (slPerturbContraction σ_re β_re β_im μ₀ μ₁ w₀ b)
            (Metric.closedBall (0 : ℂ) M) (Metric.closedBall (0 : ℂ) M),
          ContractingWith (1 / 2 : ℝ≥0)
            (h₄.restrict (slPerturbContraction σ_re β_re β_im μ₀ μ₁ w₀ b) _ _)) := by
  intro w₀ M
  have hw₀_pos : 0 < ‖w₀‖ := norm_pos_iff.mpr (slAsympC1Term_ne_zero hβ hc1)
  have htarget : 0 < 4 * σ_re ^ 2 * ‖w₀‖ := mul_pos (by positivity) hw₀_pos
  let Φ : ℝ → ℝ := fun b ↦ |b| * (blowupNormBound σ_re β_re β_im μ₀ μ₁ (-w₀) M b +
    blowupNormBound σ_re β_re β_im μ₀ μ₁ w₀ M b)
  have hcont : Continuous Φ := by dsimp only [Φ, blowupNormBound]; fun_prop
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp
    (Metric.tendsto_nhds.mp (hcont.tendsto 0) (4 * σ_re ^ 2 * ‖w₀‖) htarget)
  refine ⟨δ, hδ_pos, fun b hb ↦ ?_⟩
  have hΦb := hδ (by simpa [Real.dist_eq] using hb)
  have hΦ0 : Φ 0 = 0 := by simp [Φ]
  rw [hΦ0, Real.dist_eq, sub_zero] at hΦb
  have hle_sum : Φ b ≤ 4 * σ_re ^ 2 * ‖w₀‖ := (le_abs_self (Φ b)).trans hΦb.le
  have hM0 : 0 ≤ M := le_trans zero_le_one (one_le_slRootBoundConst σ_re β_re β_im μ₀ μ₁)
  have hnn_neg : 0 ≤ blowupNormBound σ_re β_re β_im μ₀ μ₁ (-w₀) M b := by
    dsimp only [blowupNormBound]; positivity
  have hnn_pos : 0 ≤ blowupNormBound σ_re β_re β_im μ₀ μ₁ w₀ M b := by
    dsimp only [blowupNormBound]; positivity
  exact ⟨isBlowupSelfContraction_of_bound hσ μ₀ μ₁ (norm_neg w₀) (by rw [slPerturbP0_neg])
      hw₀_pos (by dsimp only [Φ] at hle_sum; nlinarith [abs_nonneg b]),
    isBlowupSelfContraction_of_bound hσ μ₀ μ₁ rfl rfl hw₀_pos
      (by dsimp only [Φ] at hle_sum; nlinarith [abs_nonneg b])⟩

/-- Unique fixed point on `Metric.closedBall (0 : ℂ) M` when `f` is a `1 / 2`-contraction on that
closed ball (and `0` outside the contraction regime). -/
def slRootFixedPt (f : ℂ → ℂ) (M : ℝ) : ℂ :=
  @dite ℂ
    (0 ≤ M ∧ ∃ hmaps : MapsTo f (Metric.closedBall 0 M) (Metric.closedBall 0 M),
      ContractingWith (1 / 2 : ℝ≥0) (hmaps.restrict f _ _))
    (Classical.propDecidable _)
    (fun h ↦ ContractingWith.efixedPoint' f Metric.isClosed_closedBall.isComplete h.2.choose
      h.2.choose_spec 0 (Metric.mem_closedBall_self h.1) (edist_ne_top _ _))
    (fun _ ↦ 0)
/-- Unapplied definitional equality for `slRootFixedPt`. -/
theorem slRootFixedPt_def : slRootFixedPt = fun f M ↦
    @dite ℂ
      (0 ≤ M ∧ ∃ hmaps : MapsTo f (Metric.closedBall 0 M) (Metric.closedBall 0 M),
        ContractingWith (1 / 2 : ℝ≥0) (hmaps.restrict f _ _))
      (Classical.propDecidable _)
      (fun h ↦ ContractingWith.efixedPoint' f Metric.isClosed_closedBall.isComplete h.2.choose
        h.2.choose_spec 0 (Metric.mem_closedBall_self h.1) (edist_ne_top _ _))
      (fun _ ↦ 0) := by rfl

private lemma slRootFixedPt_spec {f : ℂ → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (hc : ∃ hmaps : MapsTo f (Metric.closedBall 0 M) (Metric.closedBall 0 M),
      ContractingWith (1 / 2 : ℝ≥0) (hmaps.restrict f _ _)) :
    slRootFixedPt f M ∈ Metric.closedBall (0 : ℂ) M ∧ f (slRootFixedPt f M) = slRootFixedPt f M ∧
      ∀ v ∈ Metric.closedBall (0 : ℂ) M, f v = v → v = slRootFixedPt f M := by
  have hcond : 0 ≤ M ∧ ∃ hmaps : MapsTo f (Metric.closedBall 0 M) (Metric.closedBall 0 M),
      ContractingWith (1 / 2 : ℝ≥0) (hmaps.restrict f _ _) := ⟨hM, hc⟩
  have hdef : slRootFixedPt f M =
      ContractingWith.efixedPoint' f Metric.isClosed_closedBall.isComplete hcond.2.choose
        hcond.2.choose_spec 0 (Metric.mem_closedBall_self hcond.1) (edist_ne_top _ _) := by
    dsimp only [slRootFixedPt]; exact dite_eq_left_of_eq_true (eq_true hcond)
  have hmem : slRootFixedPt f M ∈ Metric.closedBall (0 : ℂ) M := by
    rw [hdef]; exact ContractingWith.efixedPoint_mem' Metric.isClosed_closedBall.isComplete
      hcond.2.choose hcond.2.choose_spec (Metric.mem_closedBall_self hcond.1) (edist_ne_top _ _)
  have hfix : f (slRootFixedPt f M) = slRootFixedPt f M := by
    rw [hdef]; exact ContractingWith.efixedPoint_isFixedPt' Metric.isClosed_closedBall.isComplete
      hcond.2.choose hcond.2.choose_spec (Metric.mem_closedBall_self hcond.1) (edist_ne_top _ _)
  refine ⟨hmem, hfix, fun v hv hfv ↦ ?_⟩
  exact congrArg Subtype.val (hcond.2.choose_spec.fixedPoint_unique'
    (x := (⟨v, hv⟩ : Metric.closedBall (0 : ℂ) M))
    (y := (⟨slRootFixedPt f M, hmem⟩ : Metric.closedBall (0 : ℂ) M))
    (Subtype.ext hfv) (Subtype.ext hfix))

private lemma slRootFixedPt_star_eq {f g : ℂ → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (hf : ∃ hmaps : MapsTo f (Metric.closedBall 0 M) (Metric.closedBall 0 M),
      ContractingWith (1 / 2 : ℝ≥0) (hmaps.restrict f _ _))
    (hg : ∃ hmaps : MapsTo g (Metric.closedBall 0 M) (Metric.closedBall 0 M),
      ContractingWith (1 / 2 : ℝ≥0) (hmaps.restrict g _ _))
    (hstar : ∀ u : ℂ, star (f u) = g (star u)) :
    slRootFixedPt g M = star (slRootFixedPt f M) := by
  obtain ⟨hmem_f, hfix_f, _⟩ := slRootFixedPt_spec hM hf
  obtain ⟨_, _, huniq_g⟩ := slRootFixedPt_spec hM hg
  have hmem_star : star (slRootFixedPt f M) ∈ Metric.closedBall (0 : ℂ) M := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_star]
    simpa [Metric.mem_closedBall, dist_zero_right] using hmem_f
  exact (huniq_g (star (slRootFixedPt f M)) hmem_star (by rw [← hstar, hfix_f])).symm

/-- First bifurcating root branch `λ₃(b) = b * (-w₀ + c₂ * b + b ^ 2 * u₃(b))` near `0`. -/
def slRootThree (σ_re β_re β_im : ℝ) (μ₀ μ₁ : ℂ) (b : ℝ) : ℂ :=
  let w₀ := slAsympC1Term β_re (slC1 ⟨β_re, β_im⟩ μ₀ μ₁)
  (b : ℂ) * (-w₀ + (slAsympLambda2 σ_re β_re β_im μ₀ μ₁ : ℂ) * (b : ℂ) + (b : ℂ) ^ 2 *
    slRootFixedPt (slPerturbContraction σ_re β_re β_im μ₀ μ₁ (-w₀) b)
      (slRootBoundConst σ_re β_re β_im μ₀ μ₁))
/-- Unapplied definitional equality for `slRootThree`. -/
theorem slRootThree_def : slRootThree = fun σ_re β_re β_im μ₀ μ₁ (b : ℝ) ↦
    let w₀ := slAsympC1Term β_re (slC1 ⟨β_re, β_im⟩ μ₀ μ₁)
    (b : ℂ) * (-w₀ + (slAsympLambda2 σ_re β_re β_im μ₀ μ₁ : ℂ) * (b : ℂ) + (b : ℂ) ^ 2 *
      slRootFixedPt (slPerturbContraction σ_re β_re β_im μ₀ μ₁ (-w₀) b)
        (slRootBoundConst σ_re β_re β_im μ₀ μ₁)) := by rfl
/-- Evaluation of `slRootThree`. -/
theorem slRootThree_apply (σ_re β_re β_im : ℝ) (μ₀ μ₁ : ℂ) (b : ℝ) :
    slRootThree σ_re β_re β_im μ₀ μ₁ b =
      let w₀ := slAsympC1Term β_re (slC1 ⟨β_re, β_im⟩ μ₀ μ₁)
      (b : ℂ) * (-w₀ + (slAsympLambda2 σ_re β_re β_im μ₀ μ₁ : ℂ) * (b : ℂ) + (b : ℂ) ^ 2 *
        slRootFixedPt (slPerturbContraction σ_re β_re β_im μ₀ μ₁ (-w₀) b)
          (slRootBoundConst σ_re β_re β_im μ₀ μ₁)) := by rfl

/-- Second bifurcating root branch `λ₄(b) = b * (w₀ + c₂ * b + b ^ 2 * u₄(b))` near `0`. -/
def slRootFour (σ_re β_re β_im : ℝ) (μ₀ μ₁ : ℂ) (b : ℝ) : ℂ :=
  let w₀ := slAsympC1Term β_re (slC1 ⟨β_re, β_im⟩ μ₀ μ₁)
  (b : ℂ) * (w₀ + (slAsympLambda2 σ_re β_re β_im μ₀ μ₁ : ℂ) * (b : ℂ) + (b : ℂ) ^ 2 *
    slRootFixedPt (slPerturbContraction σ_re β_re β_im μ₀ μ₁ w₀ b)
      (slRootBoundConst σ_re β_re β_im μ₀ μ₁))
/-- Unapplied definitional equality for `slRootFour`. -/
theorem slRootFour_def : slRootFour = fun σ_re β_re β_im μ₀ μ₁ (b : ℝ) ↦
    let w₀ := slAsympC1Term β_re (slC1 ⟨β_re, β_im⟩ μ₀ μ₁)
    (b : ℂ) * (w₀ + (slAsympLambda2 σ_re β_re β_im μ₀ μ₁ : ℂ) * (b : ℂ) + (b : ℂ) ^ 2 *
      slRootFixedPt (slPerturbContraction σ_re β_re β_im μ₀ μ₁ w₀ b)
        (slRootBoundConst σ_re β_re β_im μ₀ μ₁)) := by rfl
/-- Evaluation of `slRootFour`. -/
theorem slRootFour_apply (σ_re β_re β_im : ℝ) (μ₀ μ₁ : ℂ) (b : ℝ) :
    slRootFour σ_re β_re β_im μ₀ μ₁ b =
      let w₀ := slAsympC1Term β_re (slC1 ⟨β_re, β_im⟩ μ₀ μ₁)
      (b : ℂ) * (w₀ + (slAsympLambda2 σ_re β_re β_im μ₀ μ₁ : ℂ) * (b : ℂ) + (b : ℂ) ^ 2 *
        slRootFixedPt (slPerturbContraction σ_re β_re β_im μ₀ μ₁ w₀ b)
          (slRootBoundConst σ_re β_re β_im μ₀ μ₁)) := by rfl

/-- Vanishing of `slRootThree` at `b = 0`. -/
@[simp, grind =] theorem slRootThree_zero (σ_re β_re β_im : ℝ) (μ₀ μ₁ : ℂ) :
    slRootThree σ_re β_re β_im μ₀ μ₁ 0 = 0 := by simp [slRootThree]

/-- Vanishing of `slRootFour` at `b = 0`. -/
@[simp, grind =] theorem slRootFour_zero (σ_re β_re β_im : ℝ) (μ₀ μ₁ : ℂ) :
    slRootFour σ_re β_re β_im μ₀ μ₁ 0 = 0 := by simp [slRootFour]

/-- **Rigorous `O(|b| ^ 3)` root localization**: for `0 < σ_re`, `β_re ≠ 0`, and `slC1 ≠ 0`,
`slRootThree` and `slRootFour` are exact roots of `charpoly` satisfying explicit `M * |b| ^ 3`
error bounds for all `|b| < δ`. -/
theorem slRoot_localization_small_b {σ_re β_re β_im : ℝ}
    (hσ : 0 < σ_re) (hβ : β_re ≠ 0) {μ₀ μ₁ : ℂ} (hc1 : slC1 ⟨β_re, β_im⟩ μ₀ μ₁ ≠ 0) :
    let w₀ := slAsympC1Term β_re (slC1 ⟨β_re, β_im⟩ μ₀ μ₁)
    let c₂ := (slAsympLambda2 σ_re β_re β_im μ₀ μ₁ : ℂ)
    let M := slRootBoundConst σ_re β_re β_im μ₀ μ₁
    ∃ δ > 0, ∀ b : ℝ, |b| < δ →
      aeval (slRootThree σ_re β_re β_im μ₀ μ₁ b)
          (slModeMatrix σ_re β_re β_im μ₀ μ₁ b).charpoly = 0 ∧
        aeval (slRootFour σ_re β_re β_im μ₀ μ₁ b)
          (slModeMatrix σ_re β_re β_im μ₀ μ₁ b).charpoly = 0 ∧
        ‖slRootThree σ_re β_re β_im μ₀ μ₁ b - (-w₀ * (b : ℂ) + c₂ * (b : ℂ) ^ 2)‖ ≤
          M * |b| ^ 3 ∧
        ‖slRootFour σ_re β_re β_im μ₀ μ₁ b - (w₀ * (b : ℂ) + c₂ * (b : ℂ) ^ 2)‖ ≤
          M * |b| ^ 3 := by
  intro w₀ c₂ M
  obtain ⟨δ, hδ_pos, hcontr⟩ := slPerturb_blowup_contraction_small_b hσ hβ hc1
  have hM0 : 0 ≤ M := le_trans zero_le_one (one_le_slRootBoundConst σ_re β_re β_im μ₀ μ₁)
  have hw₀_ne : w₀ ≠ 0 := slAsympC1Term_ne_zero hβ hc1
  have hw₀_sq := slAsympC1Term_sq β_re (slC1 ⟨β_re, β_im⟩ μ₀ μ₁)
  have hnw₀_sq : (-w₀) ^ 2 = ((slC1 ⟨β_re, β_im⟩ μ₀ μ₁ / β_re ^ 2 : ℝ) : ℂ) := by
    rw [neg_sq, hw₀_sq]
  refine ⟨δ, hδ_pos, fun b hb ↦ ?_⟩
  obtain ⟨hc3, hc4⟩ := hcontr b hb
  obtain ⟨hmem3, hfix3, _⟩ := slRootFixedPt_spec hM0 hc3
  obtain ⟨hmem4, hfix4, _⟩ := slRootFixedPt_spec hM0 hc4
  rw [Metric.mem_closedBall, dist_zero_right] at hmem3 hmem4
  refine ⟨slPerturb_aeval_zero_of_fixedPt hσ hβ μ₀ μ₁ (neg_ne_zero.mpr hw₀_ne) hnw₀_sq b hfix3,
    slPerturb_aeval_zero_of_fixedPt hσ hβ μ₀ μ₁ hw₀_ne hw₀_sq b hfix4, ?_, ?_⟩
  · rw [show slRootThree σ_re β_re β_im μ₀ μ₁ b - (-w₀ * (b : ℂ) + c₂ * (b : ℂ) ^ 2) =
        (b : ℂ) ^ 3 * slRootFixedPt (slPerturbContraction σ_re β_re β_im μ₀ μ₁ (-w₀) b) M by
      rw [slRootThree_apply]; dsimp only [w₀, c₂, M]; ring,
      norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right hmem3 (by positivity)
  · rw [show slRootFour σ_re β_re β_im μ₀ μ₁ b - (w₀ * (b : ℂ) + c₂ * (b : ℂ) ^ 2) =
        (b : ℂ) ^ 3 * slRootFixedPt (slPerturbContraction σ_re β_re β_im μ₀ μ₁ w₀ b) M by
      rw [slRootFour_apply]; dsimp only [w₀, c₂, M]; ring,
      norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right hmem4 (by positivity)

/-- **Complex-conjugate regime (`slC1 < 0`)**: `slRootFour = star ∘ slRootThree`, so both
bifurcating roots share the same real part `slAsympLambda2 * b ^ 2 + O(|b| ^ 3)`. -/
theorem slRoot_complex_conjugate_of_slC1_neg {σ_re β_re β_im : ℝ}
    (hσ : 0 < σ_re) (hβ : β_re ≠ 0) {μ₀ μ₁ : ℂ} (hc1 : slC1 ⟨β_re, β_im⟩ μ₀ μ₁ < 0) :
    let M := slRootBoundConst σ_re β_re β_im μ₀ μ₁
    ∃ δ > 0, ∀ b : ℝ, |b| < δ →
      slRootFour σ_re β_re β_im μ₀ μ₁ b = star (slRootThree σ_re β_re β_im μ₀ μ₁ b) ∧
        (slRootThree σ_re β_re β_im μ₀ μ₁ b).re = (slRootFour σ_re β_re β_im μ₀ μ₁ b).re ∧
        |(slRootThree σ_re β_re β_im μ₀ μ₁ b).re -
            slAsympLambda2 σ_re β_re β_im μ₀ μ₁ * b ^ 2| ≤ M * |b| ^ 3 ∧
        |(slRootFour σ_re β_re β_im μ₀ μ₁ b).re -
            slAsympLambda2 σ_re β_re β_im μ₀ μ₁ * b ^ 2| ≤ M * |b| ^ 3 := by
  intro M; set w₀ := slAsympC1Term β_re (slC1 ⟨β_re, β_im⟩ μ₀ μ₁)
  obtain ⟨δ₁, hδ₁, hcontr⟩ := slPerturb_blowup_contraction_small_b hσ hβ hc1.ne
  obtain ⟨δ₂, hδ₂, hloc⟩ := slRoot_localization_small_b hσ hβ hc1.ne
  have hM0 : 0 ≤ M := le_trans zero_le_one (one_le_slRootBoundConst σ_re β_re β_im μ₀ μ₁)
  have hstar_nw0 : star (-w₀) = w₀ := by rw [star_neg, slAsympC1Term_star_of_neg hc1, neg_neg]
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun b hb ↦ ?_⟩
  obtain ⟨hc3, hc4⟩ := hcontr b (lt_of_lt_of_le hb (min_le_left _ _))
  obtain ⟨_, _, herr3, _⟩ := hloc b (lt_of_lt_of_le hb (min_le_right _ _))
  have hu_conj : slRootFixedPt (slPerturbContraction σ_re β_re β_im μ₀ μ₁ w₀ b) M =
      star (slRootFixedPt (slPerturbContraction σ_re β_re β_im μ₀ μ₁ (-w₀) b) M) :=
    slRootFixedPt_star_eq hM0 hc3 hc4 fun u ↦ by rw [slPerturbContraction_star, hstar_nw0]
  have hconj : slRootFour σ_re β_re β_im μ₀ μ₁ b =
      star (slRootThree σ_re β_re β_im μ₀ μ₁ b) := by
    rw [slRootThree_apply, slRootFour_apply]; dsimp only
    rw [show slAsympC1Term β_re (slC1 ⟨β_re, β_im⟩ μ₀ μ₁) = w₀ from rfl,
      show slRootBoundConst σ_re β_re β_im μ₀ μ₁ = M from rfl, hu_conj]
    simp only [Complex.star_def, map_mul, map_add, map_pow, Complex.conj_ofReal]
    simp only [← Complex.star_def, hstar_nw0]
  have hre_eq : (slRootThree σ_re β_re β_im μ₀ μ₁ b).re =
      (slRootFour σ_re β_re β_im μ₀ μ₁ b).re := by rw [hconj, Complex.star_def, Complex.conj_re]
  have hw₀_re : w₀.re = 0 := slAsympC1Term_re_of_neg hc1
  have hre_ansatz : (-w₀ * (b : ℂ) + (slAsympLambda2 σ_re β_re β_im μ₀ μ₁ : ℂ) * (b : ℂ) ^ 2).re =
      slAsympLambda2 σ_re β_re β_im μ₀ μ₁ * b ^ 2 := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul]
    simp only [Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.neg_im,
      Complex.ofReal_re, Complex.ofReal_im, hw₀_re]; ring
  have hre_bound3 : |(slRootThree σ_re β_re β_im μ₀ μ₁ b).re -
      slAsympLambda2 σ_re β_re β_im μ₀ μ₁ * b ^ 2| ≤ M * |b| ^ 3 := by
    rw [← hre_ansatz, ← Complex.sub_re]; exact (Complex.abs_re_le_norm _).trans herr3
  exact ⟨hconj, hre_eq, hre_bound3, hre_eq ▸ hre_bound3⟩

/-- **Sign of bifurcating real parts when `slC1 < 0` and `0 < μ₀.im * μ₁.im`**: both
`(slRootThree ... b).re < 0` and `(slRootFour ... b).re < 0` for `0 < |b| < δ'`. -/
theorem slRoot_re_neg_of_slC1_neg_of_mul_im_pos {σ_re β_re β_im : ℝ}
    (hσ : 0 < σ_re) (hβ : β_re ≠ 0) {μ₀ μ₁ : ℂ}
    (hc1 : slC1 ⟨β_re, β_im⟩ μ₀ μ₁ < 0) (hmim : 0 < μ₀.im * μ₁.im) :
    ∃ δ' > 0, ∀ b : ℝ, 0 < |b| → |b| < δ' →
      (slRootThree σ_re β_re β_im μ₀ μ₁ b).re < 0 ∧
        (slRootFour σ_re β_re β_im μ₀ μ₁ b).re < 0 := by
  obtain ⟨δ, hδ, hconj⟩ := slRoot_complex_conjugate_of_slC1_neg hσ hβ hc1
  set M := slRootBoundConst σ_re β_re β_im μ₀ μ₁
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (one_le_slRootBoundConst σ_re β_re β_im μ₀ μ₁)
  have hlam2_neg := slAsympLambda2_neg_of_mul_im_pos hσ hβ β_im hmim
  let δ' := min δ (-slAsympLambda2 σ_re β_re β_im μ₀ μ₁ / (2 * M))
  refine ⟨δ', lt_min hδ (div_pos (neg_pos.mpr hlam2_neg) (by positivity)), fun b hb0 hb ↦ ?_⟩
  obtain ⟨_, hre_eq, hre3, _⟩ := hconj b (lt_of_lt_of_le hb (min_le_left _ _))
  have hb_rate := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * M)).mp
    (lt_of_lt_of_le hb (min_le_right _ _))
  have hb2_pos : 0 < b ^ 2 := sq_pos_of_ne_zero (abs_pos.mp hb0)
  have hcub : M * |b| ^ 3 < (-slAsympLambda2 σ_re β_re β_im μ₀ μ₁ / 2) * b ^ 2 := by
    rw [show M * |b| ^ 3 = (M * |b|) * |b| ^ 2 by ring, sq_abs]
    exact mul_lt_mul_of_pos_right (by linarith) hb2_pos
  have hneg3 : (slRootThree σ_re β_re β_im μ₀ μ₁ b).re < 0 := by
    linarith [(abs_le.mp hre3).2, mul_neg_of_neg_of_pos hlam2_neg hb2_pos]
  exact ⟨hneg3, hre_eq ▸ hneg3⟩

/-- **Sign of bifurcating real parts when `slC1 < 0` and `μ₀.im * μ₁.im < 0`**: both
`0 < (slRootThree ... b).re` and `0 < (slRootFour ... b).re` for `0 < |b| < δ'`. -/
theorem slRoot_re_pos_of_slC1_neg_of_mul_im_neg {σ_re β_re β_im : ℝ}
    (hσ : 0 < σ_re) (hβ : β_re ≠ 0) {μ₀ μ₁ : ℂ}
    (hc1 : slC1 ⟨β_re, β_im⟩ μ₀ μ₁ < 0) (hmim : μ₀.im * μ₁.im < 0) :
    ∃ δ' > 0, ∀ b : ℝ, 0 < |b| → |b| < δ' →
      0 < (slRootThree σ_re β_re β_im μ₀ μ₁ b).re ∧
        0 < (slRootFour σ_re β_re β_im μ₀ μ₁ b).re := by
  obtain ⟨δ, hδ, hconj⟩ := slRoot_complex_conjugate_of_slC1_neg hσ hβ hc1
  set M := slRootBoundConst σ_re β_re β_im μ₀ μ₁
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (one_le_slRootBoundConst σ_re β_re β_im μ₀ μ₁)
  have hlam2_pos := slAsympLambda2_pos_of_mul_im_neg hσ hβ β_im hmim
  let δ' := min δ (slAsympLambda2 σ_re β_re β_im μ₀ μ₁ / (2 * M))
  refine ⟨δ', lt_min hδ (div_pos hlam2_pos (by positivity)), fun b hb0 hb ↦ ?_⟩
  obtain ⟨_, hre_eq, hre3, _⟩ := hconj b (lt_of_lt_of_le hb (min_le_left _ _))
  have hb_rate := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * M)).mp
    (lt_of_lt_of_le hb (min_le_right _ _))
  have hb2_pos : 0 < b ^ 2 := sq_pos_of_ne_zero (abs_pos.mp hb0)
  have hcub : M * |b| ^ 3 < (slAsympLambda2 σ_re β_re β_im μ₀ μ₁ / 2) * b ^ 2 := by
    rw [show M * |b| ^ 3 = (M * |b|) * |b| ^ 2 by ring, sq_abs]
    exact mul_lt_mul_of_pos_right (by linarith) hb2_pos
  have hpos3 : 0 < (slRootThree σ_re β_re β_im μ₀ μ₁ b).re := by
    linarith [(abs_le.mp hre3).1, mul_pos hlam2_pos hb2_pos]
  exact ⟨hpos3, hre_eq ▸ hpos3⟩

/-- **Real-bifurcation regime (`0 < slC1`)**: both `slRootThree` and `slRootFour` are real for
`|b| < δ'`, and for `0 < b < δ'` (with `0 < β_re`) satisfy `(slRootThree ... b).re < 0 <
(slRootFour ... b).re`. -/
theorem slRoot_real_bifurcation_of_slC1_pos {σ_re β_re β_im : ℝ}
    (hσ : 0 < σ_re) (hβ : 0 < β_re) {μ₀ μ₁ : ℂ} (hc1 : 0 < slC1 ⟨β_re, β_im⟩ μ₀ μ₁) :
    ∃ δ' > 0,
      (∀ b : ℝ, |b| < δ' →
        (slRootThree σ_re β_re β_im μ₀ μ₁ b).im = 0 ∧
          (slRootFour σ_re β_re β_im μ₀ μ₁ b).im = 0 ∧
          (slModeMatrix σ_re β_re β_im μ₀ μ₁ b).charpoly.eval
            (slRootThree σ_re β_re β_im μ₀ μ₁ b).re = 0 ∧
          (slModeMatrix σ_re β_re β_im μ₀ μ₁ b).charpoly.eval
            (slRootFour σ_re β_re β_im μ₀ μ₁ b).re = 0) ∧
      (∀ b : ℝ, 0 < b → b < δ' →
        (slRootThree σ_re β_re β_im μ₀ μ₁ b).re < 0 ∧
          0 < (slRootFour σ_re β_re β_im μ₀ μ₁ b).re) := by
  set w₀ := slAsympC1Term β_re (slC1 ⟨β_re, β_im⟩ μ₀ μ₁)
  set c₂_r := slAsympLambda2 σ_re β_re β_im μ₀ μ₁
  set M := slRootBoundConst σ_re β_re β_im μ₀ μ₁
  obtain ⟨δ₁, hδ₁, hcontr⟩ := slPerturb_blowup_contraction_small_b hσ hβ.ne' hc1.ne'
  obtain ⟨δ₂, hδ₂, hloc⟩ := slRoot_localization_small_b hσ hβ.ne' hc1.ne'
  have hM_ge : 1 ≤ M := one_le_slRootBoundConst σ_re β_re β_im μ₀ μ₁
  have hM0 : 0 ≤ M := le_trans zero_le_one hM_ge
  have hw₀_star : star w₀ = w₀ := slAsympC1Term_star_of_nonneg hc1.le
  have hnw₀_star : star (-w₀) = -w₀ := by rw [star_neg, hw₀_star]
  have hw₀_im : w₀.im = 0 := slAsympC1Term_im_of_nonneg hc1.le
  have hw₀_re_pos : 0 < w₀.re := slAsympC1Term_re_pos hβ hc1
  let δ' := min (min δ₁ δ₂) (min 1 (w₀.re / (2 * (|c₂_r| + M))))
  have hδ'_pos : 0 < δ' :=
    lt_min (lt_min hδ₁ hδ₂) (lt_min zero_lt_one (div_pos hw₀_re_pos (by positivity)))
  refine ⟨δ', hδ'_pos, fun b hb ↦ ?_, fun b hb0 hb ↦ ?_⟩
  · obtain ⟨hc3, hc4⟩ := hcontr b
      (lt_of_lt_of_le hb (le_trans (min_le_left _ _) (min_le_left _ _)))
    obtain ⟨hr3, hr4, _, _⟩ := hloc b
      (lt_of_lt_of_le hb (le_trans (min_le_left _ _) (min_le_right _ _)))
    have hu3_star : slRootFixedPt (slPerturbContraction σ_re β_re β_im μ₀ μ₁ (-w₀) b) M =
        star (slRootFixedPt (slPerturbContraction σ_re β_re β_im μ₀ μ₁ (-w₀) b) M) :=
      slRootFixedPt_star_eq hM0 hc3 hc3 fun u ↦ by rw [slPerturbContraction_star, hnw₀_star]
    have hu4_star : slRootFixedPt (slPerturbContraction σ_re β_re β_im μ₀ μ₁ w₀ b) M =
        star (slRootFixedPt (slPerturbContraction σ_re β_re β_im μ₀ μ₁ w₀ b) M) :=
      slRootFixedPt_star_eq hM0 hc4 hc4 fun u ↦ by rw [slPerturbContraction_star, hw₀_star]
    have hl3_star : star (slRootThree σ_re β_re β_im μ₀ μ₁ b) =
        slRootThree σ_re β_re β_im μ₀ μ₁ b := by
      rw [slRootThree_apply]; dsimp only
      rw [show slAsympC1Term β_re (slC1 ⟨β_re, β_im⟩ μ₀ μ₁) = w₀ from rfl,
        show slRootBoundConst σ_re β_re β_im μ₀ μ₁ = M from rfl]
      simp only [Complex.star_def, map_mul, map_add, map_pow, Complex.conj_ofReal]
      simp only [← Complex.star_def, hnw₀_star, ← hu3_star]
    have hl4_star : star (slRootFour σ_re β_re β_im μ₀ μ₁ b) =
        slRootFour σ_re β_re β_im μ₀ μ₁ b := by
      rw [slRootFour_apply]; dsimp only
      rw [show slAsympC1Term β_re (slC1 ⟨β_re, β_im⟩ μ₀ μ₁) = w₀ from rfl,
        show slRootBoundConst σ_re β_re β_im μ₀ μ₁ = M from rfl]
      simp only [Complex.star_def, map_mul, map_add, map_pow, Complex.conj_ofReal]
      simp only [← Complex.star_def, hw₀_star, ← hu4_star]
    have him3 := Complex.conj_eq_iff_im.mp hl3_star
    have him4 := Complex.conj_eq_iff_im.mp hl4_star
    have eval_re {z : ℂ} (him : z.im = 0)
        (hz : aeval z (slModeMatrix σ_re β_re β_im μ₀ μ₁ b).charpoly = 0) :
        (slModeMatrix σ_re β_re β_im μ₀ μ₁ b).charpoly.eval z.re = 0 := by
      have hz_eq : ((z.re : ℝ) : ℂ) = z := by apply Complex.ext <;> simp [him]
      rw [← hz_eq] at hz
      change aeval (algebraMap ℝ ℂ z.re) _ = 0 at hz
      rwa [Polynomial.aeval_algebraMap_apply, Polynomial.aeval_def, Algebra.algebraMap_self,
        Polynomial.eval₂_id, Complex.coe_algebraMap, Complex.ofReal_eq_zero] at hz
    exact ⟨him3, him4, eval_re him3 hr3, eval_re him4 hr4⟩
  · have habs : |b| = b := abs_of_pos hb0
    have hb2 : |b| < δ₂ := by
      rw [habs]; exact lt_of_lt_of_le hb (le_trans (min_le_left _ _) (min_le_right _ _))
    have hb_le1 : b ≤ 1 :=
      le_of_lt (lt_of_lt_of_le hb (le_trans (min_le_right _ _) (min_le_left _ _)))
    have hb_prod : (|c₂_r| + M) * b < w₀.re / 2 := by
      have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * (|c₂_r| + M))).mp
        (lt_of_lt_of_le hb (le_trans (min_le_right _ _) (min_le_right _ _)))
      linarith
    obtain ⟨_, _, herr3, herr4⟩ := hloc b hb2
    rw [habs] at herr3 herr4
    have hrem_lt : |c₂_r * b ^ 2| + M * b ^ 3 < (w₀.re / 2) * b :=
      calc |c₂_r * b ^ 2| + M * b ^ 3
          ≤ |c₂_r| * b ^ 2 + M * b ^ 2 := add_le_add (by rw [abs_mul, abs_pow, habs])
            (by rw [show M * b ^ 3 = (M * b ^ 2) * b by ring]
                exact mul_le_of_le_one_right (by positivity) hb_le1)
        _ = ((|c₂_r| + M) * b) * b := by ring
        _ < (w₀.re / 2) * b := mul_lt_mul_of_pos_right hb_prod hb0
    have hre3_diff : |(slRootThree σ_re β_re β_im μ₀ μ₁ b).re - (-w₀.re * b + c₂_r * b ^ 2)| ≤
        M * b ^ 3 := by
      rw [← show (-w₀ * (b : ℂ) + (c₂_r : ℂ) * (b : ℂ) ^ 2).re = -w₀.re * b + c₂_r * b ^ 2 by
        rw [← Complex.ofReal_pow, ← Complex.ofReal_mul]
        simp only [Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.neg_im,
          Complex.ofReal_re, Complex.ofReal_im, hw₀_im]; ring, ← Complex.sub_re]
      exact (Complex.abs_re_le_norm _).trans herr3
    have hre4_diff : |(slRootFour σ_re β_re β_im μ₀ μ₁ b).re - (w₀.re * b + c₂_r * b ^ 2)| ≤
        M * b ^ 3 := by
      rw [← show (w₀ * (b : ℂ) + (c₂_r : ℂ) * (b : ℂ) ^ 2).re = w₀.re * b + c₂_r * b ^ 2 by
        rw [← Complex.ofReal_pow, ← Complex.ofReal_mul]
        simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, hw₀_im]
        ring, ← Complex.sub_re]
      exact (Complex.abs_re_le_norm _).trans herr4
    exact ⟨by linarith [(abs_le.mp hre3_diff).2, le_abs_self (c₂_r * b ^ 2),
        mul_pos hw₀_re_pos hb0],
      by linarith [(abs_le.mp hre4_diff).1, neg_abs_le (c₂_r * b ^ 2), mul_pos hw₀_re_pos hb0]⟩

end BlowupContraction

/-! ### 4. Full `4`-Root Factorization Including `λ₁(b), λ₂(b)` Near `-2 * σ_re` -/

section FourRootFactorization

/-- Principal complex square root `√z` with `(slRootComplexSqrt z) ^ 2 = z` and
`‖slRootComplexSqrt z‖ = √‖z‖`. -/
def slRootComplexSqrt (z : ℂ) : ℂ :=
  ⟨Real.sqrt ((‖z‖ + z.re) / 2),
    if 0 ≤ z.im then Real.sqrt ((‖z‖ - z.re) / 2) else -Real.sqrt ((‖z‖ - z.re) / 2)⟩
/-- Unapplied definitional equality for `slRootComplexSqrt`. -/
theorem slRootComplexSqrt_def : slRootComplexSqrt = fun z : ℂ ↦
    ⟨Real.sqrt ((‖z‖ + z.re) / 2),
      if 0 ≤ z.im then Real.sqrt ((‖z‖ - z.re) / 2) else -Real.sqrt ((‖z‖ - z.re) / 2)⟩ := by rfl

/-- Squaring identity `(slRootComplexSqrt z) ^ 2 = z` for all `z : ℂ`. -/
theorem slRootComplexSqrt_sq (z : ℂ) : slRootComplexSqrt z ^ 2 = z := by
  have hre_abs := abs_le.mp (Complex.abs_re_le_norm z)
  have hr1 : 0 ≤ (‖z‖ + z.re) / 2 := by linarith [hre_abs.1]
  have hr2 : 0 ≤ (‖z‖ - z.re) / 2 := by linarith [hre_abs.2]
  have hns : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hprod : Real.sqrt ((‖z‖ + z.re) / 2) * Real.sqrt ((‖z‖ - z.re) / 2) = |z.im| / 2 := by
    rw [← Real.sqrt_mul hr1,
      show (‖z‖ + z.re) / 2 * ((‖z‖ - z.re) / 2) = (z.im / 2) ^ 2 by nlinarith [hns],
      Real.sqrt_sq_eq_abs, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  apply Complex.ext
  · rw [sq, Complex.mul_re]; dsimp only [slRootComplexSqrt]
    split_ifs <;> nlinarith [Real.sq_sqrt hr1, Real.sq_sqrt hr2]
  · rw [sq, Complex.mul_im]; dsimp only [slRootComplexSqrt]
    split_ifs with him
    · rw [show Real.sqrt ((‖z‖ + z.re) / 2) * Real.sqrt ((‖z‖ - z.re) / 2) +
          Real.sqrt ((‖z‖ - z.re) / 2) * Real.sqrt ((‖z‖ + z.re) / 2) =
          2 * (Real.sqrt ((‖z‖ + z.re) / 2) * Real.sqrt ((‖z‖ - z.re) / 2)) by ring,
        hprod, abs_of_nonneg him]; ring
    · rw [show Real.sqrt ((‖z‖ + z.re) / 2) * -Real.sqrt ((‖z‖ - z.re) / 2) +
          -Real.sqrt ((‖z‖ - z.re) / 2) * Real.sqrt ((‖z‖ + z.re) / 2) =
          -2 * (Real.sqrt ((‖z‖ + z.re) / 2) * Real.sqrt ((‖z‖ - z.re) / 2)) by ring,
        hprod, abs_of_neg (not_le.mp him)]; ring

/-- Exact norm `‖slRootComplexSqrt z‖ = √‖z‖`. -/
theorem norm_slRootComplexSqrt (z : ℂ) : ‖slRootComplexSqrt z‖ = Real.sqrt ‖z‖ := by
  have hre_abs := abs_le.mp (Complex.abs_re_le_norm z)
  have hr1 : 0 ≤ (‖z‖ + z.re) / 2 := by linarith [hre_abs.1]
  have hr2 : 0 ≤ (‖z‖ - z.re) / 2 := by linarith [hre_abs.2]
  rw [Complex.norm_def]; congr 1; rw [Complex.normSq_apply]; dsimp only [slRootComplexSqrt]
  split_ifs <;> nlinarith [Real.sq_sqrt hr1, Real.sq_sqrt hr2]

/-- Vanishing of `slRootComplexSqrt` at `0`. -/
@[simp, grind =] theorem slRootComplexSqrt_zero : slRootComplexSqrt 0 = 0 := by
  apply Complex.ext <;> simp [slRootComplexSqrt]

/-- First strongly damped root branch `λ₁(b)` near `-2 * σ_re`. -/
def slRootOne (σ_re β_re β_im : ℝ) (μ₀ μ₁ : ℂ) (b : ℝ) : ℂ :=
  let s₃₄ := slRootThree σ_re β_re β_im μ₀ μ₁ b + slRootFour σ_re β_re β_im μ₀ μ₁ b
  let p₃₄ := slRootThree σ_re β_re β_im μ₀ μ₁ b * slRootFour σ_re β_re β_im μ₀ μ₁ b
  let q₁ := (slA1 σ_re : ℂ) + s₃₄
  let q₀ := (slA2 σ_re μ₀ μ₁ b : ℂ) + q₁ * s₃₄ - p₃₄
  (-q₁ - slRootComplexSqrt (q₁ ^ 2 - 4 * q₀)) / 2
/-- Unapplied definitional equality for `slRootOne`. -/
theorem slRootOne_def : slRootOne = fun σ_re β_re β_im μ₀ μ₁ b ↦
    let s₃₄ := slRootThree σ_re β_re β_im μ₀ μ₁ b + slRootFour σ_re β_re β_im μ₀ μ₁ b
    let p₃₄ := slRootThree σ_re β_re β_im μ₀ μ₁ b * slRootFour σ_re β_re β_im μ₀ μ₁ b
    let q₁ := (slA1 σ_re : ℂ) + s₃₄
    let q₀ := (slA2 σ_re μ₀ μ₁ b : ℂ) + q₁ * s₃₄ - p₃₄
    (-q₁ - slRootComplexSqrt (q₁ ^ 2 - 4 * q₀)) / 2 := by rfl
/-- Evaluation of `slRootOne`. -/
theorem slRootOne_apply (σ_re β_re β_im : ℝ) (μ₀ μ₁ : ℂ) (b : ℝ) :
    slRootOne σ_re β_re β_im μ₀ μ₁ b =
      let s₃₄ := slRootThree σ_re β_re β_im μ₀ μ₁ b + slRootFour σ_re β_re β_im μ₀ μ₁ b
      let p₃₄ := slRootThree σ_re β_re β_im μ₀ μ₁ b * slRootFour σ_re β_re β_im μ₀ μ₁ b
      let q₁ := (slA1 σ_re : ℂ) + s₃₄
      let q₀ := (slA2 σ_re μ₀ μ₁ b : ℂ) + q₁ * s₃₄ - p₃₄
      (-q₁ - slRootComplexSqrt (q₁ ^ 2 - 4 * q₀)) / 2 := by rfl

/-- Second strongly damped root branch `λ₂(b)` near `-2 * σ_re`. -/
def slRootTwo (σ_re β_re β_im : ℝ) (μ₀ μ₁ : ℂ) (b : ℝ) : ℂ :=
  let s₃₄ := slRootThree σ_re β_re β_im μ₀ μ₁ b + slRootFour σ_re β_re β_im μ₀ μ₁ b
  let p₃₄ := slRootThree σ_re β_re β_im μ₀ μ₁ b * slRootFour σ_re β_re β_im μ₀ μ₁ b
  let q₁ := (slA1 σ_re : ℂ) + s₃₄
  let q₀ := (slA2 σ_re μ₀ μ₁ b : ℂ) + q₁ * s₃₄ - p₃₄
  (-q₁ + slRootComplexSqrt (q₁ ^ 2 - 4 * q₀)) / 2
/-- Unapplied definitional equality for `slRootTwo`. -/
theorem slRootTwo_def : slRootTwo = fun σ_re β_re β_im μ₀ μ₁ b ↦
    let s₃₄ := slRootThree σ_re β_re β_im μ₀ μ₁ b + slRootFour σ_re β_re β_im μ₀ μ₁ b
    let p₃₄ := slRootThree σ_re β_re β_im μ₀ μ₁ b * slRootFour σ_re β_re β_im μ₀ μ₁ b
    let q₁ := (slA1 σ_re : ℂ) + s₃₄
    let q₀ := (slA2 σ_re μ₀ μ₁ b : ℂ) + q₁ * s₃₄ - p₃₄
    (-q₁ + slRootComplexSqrt (q₁ ^ 2 - 4 * q₀)) / 2 := by rfl
/-- Evaluation of `slRootTwo`. -/
theorem slRootTwo_apply (σ_re β_re β_im : ℝ) (μ₀ μ₁ : ℂ) (b : ℝ) :
    slRootTwo σ_re β_re β_im μ₀ μ₁ b =
      let s₃₄ := slRootThree σ_re β_re β_im μ₀ μ₁ b + slRootFour σ_re β_re β_im μ₀ μ₁ b
      let p₃₄ := slRootThree σ_re β_re β_im μ₀ μ₁ b * slRootFour σ_re β_re β_im μ₀ μ₁ b
      let q₁ := (slA1 σ_re : ℂ) + s₃₄
      let q₀ := (slA2 σ_re μ₀ μ₁ b : ℂ) + q₁ * s₃₄ - p₃₄
      (-q₁ + slRootComplexSqrt (q₁ ^ 2 - 4 * q₀)) / 2 := by rfl

/-- Exact value `slRootOne ... 0 = -2 * σ_re` at `b = 0`. -/
@[simp, grind =] theorem slRootOne_zero (σ_re β_re β_im : ℝ) (μ₀ μ₁ : ℂ) :
    slRootOne σ_re β_re β_im μ₀ μ₁ 0 = ((-2 * σ_re : ℝ) : ℂ) := by
  rw [slRootOne_apply]; dsimp only
  rw [slRootThree_zero, slRootFour_zero, add_zero, mul_zero, add_zero, mul_zero, add_zero,
    sub_zero, slA1_def, slA2_def, show ((4 * σ_re : ℝ) : ℂ) ^ 2 -
      4 * ((4 * σ_re ^ 2 - 2 * (0 : ℝ) ^ 2 * (μ₀ * μ₁).re : ℝ) : ℂ) = 0 by push_cast; ring,
    slRootComplexSqrt_zero]; push_cast; ring

/-- Exact value `slRootTwo ... 0 = -2 * σ_re` at `b = 0`. -/
@[simp, grind =] theorem slRootTwo_zero (σ_re β_re β_im : ℝ) (μ₀ μ₁ : ℂ) :
    slRootTwo σ_re β_re β_im μ₀ μ₁ 0 = ((-2 * σ_re : ℝ) : ℂ) := by
  rw [slRootTwo_apply]; dsimp only
  rw [slRootThree_zero, slRootFour_zero, add_zero, mul_zero, add_zero, mul_zero, add_zero,
    sub_zero, slA1_def, slA2_def, show ((4 * σ_re : ℝ) : ℂ) ^ 2 -
      4 * ((4 * σ_re ^ 2 - 2 * (0 : ℝ) ^ 2 * (μ₀ * μ₁).re : ℝ) : ℂ) = 0 by push_cast; ring,
    slRootComplexSqrt_zero]; push_cast; ring

private lemma tendsto_slRoot_damped_zero {σ_re β_re β_im : ℝ}
    (hσ : 0 < σ_re) (hβ : β_re ≠ 0) {μ₀ μ₁ : ℂ} (hc1 : slC1 ⟨β_re, β_im⟩ μ₀ μ₁ ≠ 0) :
    Tendsto (slRootOne σ_re β_re β_im μ₀ μ₁) (𝓝 0) (𝓝 ((-2 * σ_re : ℝ) : ℂ)) ∧
      Tendsto (slRootTwo σ_re β_re β_im μ₀ μ₁) (𝓝 0) (𝓝 ((-2 * σ_re : ℝ) : ℂ)) := by
  set w₀ := slAsympC1Term β_re (slC1 ⟨β_re, β_im⟩ μ₀ μ₁)
  set c₂ := (slAsympLambda2 σ_re β_re β_im μ₀ μ₁ : ℂ)
  set M := slRootBoundConst σ_re β_re β_im μ₀ μ₁
  obtain ⟨δ, hδ, hloc⟩ := slRoot_localization_small_b hσ hβ hc1
  have ht3 : Tendsto (slRootThree σ_re β_re β_im μ₀ μ₁) (𝓝 0) (𝓝 0) :=
    squeeze_zero_norm' (a := fun b : ℝ ↦ ‖-w₀ * (b : ℂ) + c₂ * (b : ℂ) ^ 2‖ + M * |b| ^ 3)
      (Metric.eventually_nhds_iff.mpr ⟨δ, hδ, fun {b} hb ↦ by
        obtain ⟨_, _, herr3, _⟩ := hloc b (by simpa [Real.dist_eq] using hb)
        have htri := norm_add_le
          (slRootThree σ_re β_re β_im μ₀ μ₁ b - (-w₀ * (b : ℂ) + c₂ * (b : ℂ) ^ 2))
          (-w₀ * (b : ℂ) + c₂ * (b : ℂ) ^ 2)
        rw [sub_add_cancel] at htri; linarith⟩)
      (Continuous.tendsto' (by fun_prop) 0 0 (by simp))
  have ht4 : Tendsto (slRootFour σ_re β_re β_im μ₀ μ₁) (𝓝 0) (𝓝 0) :=
    squeeze_zero_norm' (a := fun b : ℝ ↦ ‖w₀ * (b : ℂ) + c₂ * (b : ℂ) ^ 2‖ + M * |b| ^ 3)
      (Metric.eventually_nhds_iff.mpr ⟨δ, hδ, fun {b} hb ↦ by
        obtain ⟨_, _, _, herr4⟩ := hloc b (by simpa [Real.dist_eq] using hb)
        have htri := norm_add_le
          (slRootFour σ_re β_re β_im μ₀ μ₁ b - (w₀ * (b : ℂ) + c₂ * (b : ℂ) ^ 2))
          (w₀ * (b : ℂ) + c₂ * (b : ℂ) ^ 2)
        rw [sub_add_cancel] at htri; linarith⟩)
      (Continuous.tendsto' (by fun_prop) 0 0 (by simp))
  let s₃₄ : ℝ → ℂ := fun b ↦
    slRootThree σ_re β_re β_im μ₀ μ₁ b + slRootFour σ_re β_re β_im μ₀ μ₁ b
  let p₃₄ : ℝ → ℂ := fun b ↦
    slRootThree σ_re β_re β_im μ₀ μ₁ b * slRootFour σ_re β_re β_im μ₀ μ₁ b
  let q₁ : ℝ → ℂ := fun b ↦ (slA1 σ_re : ℂ) + s₃₄ b
  let q₀ : ℝ → ℂ := fun b ↦ (slA2 σ_re μ₀ μ₁ b : ℂ) + q₁ b * s₃₄ b - p₃₄ b
  have hs₃₄ : Tendsto s₃₄ (𝓝 0) (𝓝 0) := by simpa [s₃₄] using ht3.add ht4
  have hp₃₄ : Tendsto p₃₄ (𝓝 0) (𝓝 0) := by simpa [p₃₄] using ht3.mul ht4
  have hq₁ : Tendsto q₁ (𝓝 0) (𝓝 (slA1 σ_re : ℂ)) := by
    simpa [q₁] using tendsto_const_nhds.add hs₃₄
  have ha₂ : Tendsto (fun b : ℝ ↦ (slA2 σ_re μ₀ μ₁ b : ℂ)) (𝓝 0) (𝓝 (slA2 σ_re μ₀ μ₁ 0 : ℂ)) :=
    Continuous.tendsto' (by simp only [slA2_def]; fun_prop) 0 _ rfl
  have hq₀ : Tendsto q₀ (𝓝 0) (𝓝 (slA2 σ_re μ₀ μ₁ 0 : ℂ)) := by
    simpa [q₀] using (ha₂.add (hq₁.mul hs₃₄)).sub hp₃₄
  have hdisc : Tendsto (fun b ↦ q₁ b ^ 2 - 4 * q₀ b) (𝓝 0) (𝓝 0) := by
    rw [← show (slA1 σ_re : ℂ) ^ 2 - 4 * (slA2 σ_re μ₀ μ₁ 0 : ℂ) = 0 by
      rw [slA1_def, slA2_def]; push_cast; ring]
    exact (hq₁.pow 2).sub (tendsto_const_nhds.mul hq₀)
  have hd_norm : Tendsto (fun b ↦ ‖q₁ b ^ 2 - 4 * q₀ b‖) (𝓝 0) (𝓝 0) := by
    simpa using hdisc.norm
  have hcsqrt : Tendsto (fun b ↦ slRootComplexSqrt (q₁ b ^ 2 - 4 * q₀ b)) (𝓝 0) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]; simp only [norm_slRootComplexSqrt]
    exact (Real.continuous_sqrt.tendsto' 0 0 Real.sqrt_zero).comp hd_norm
  refine ⟨?_, ?_⟩
  · rw [← show (-(slA1 σ_re : ℂ) - 0) / 2 = ((-2 * σ_re : ℝ) : ℂ) by
      rw [slA1_def]; push_cast; ring]
    exact (hq₁.neg.sub hcsqrt).div_const 2
  · rw [← show (-(slA1 σ_re : ℂ) + 0) / 2 = ((-2 * σ_re : ℝ) : ℂ) by
      rw [slA1_def]; push_cast; ring]
    exact (hq₁.neg.add hcsqrt).div_const 2

/-- **Full `4`-root factorization for small `|b|`**: `slRootOne`, `slRootTwo`, `slRootThree`, and
`slRootFour` factor `(slModeMatrix ... b).charpoly.map (algebraMap ℝ ℂ)` completely, with
`slRootOne ... 0 = slRootTwo ... 0 = -2 * σ_re` and `(slRootOne ... b).re < -σ_re < 0`,
`(slRootTwo ... b).re < -σ_re < 0`. -/
theorem slRoot_four_factor_small_b {σ_re β_re β_im : ℝ}
    (hσ : 0 < σ_re) (hβ : β_re ≠ 0) {μ₀ μ₁ : ℂ} (hc1 : slC1 ⟨β_re, β_im⟩ μ₀ μ₁ ≠ 0) :
    slRootOne σ_re β_re β_im μ₀ μ₁ 0 = ((-2 * σ_re : ℝ) : ℂ) ∧
      slRootTwo σ_re β_re β_im μ₀ μ₁ 0 = ((-2 * σ_re : ℝ) : ℂ) ∧
      ∃ δ'' > 0, ∀ b : ℝ, |b| < δ'' →
        ((slModeMatrix σ_re β_re β_im μ₀ μ₁ b).charpoly).map (algebraMap ℝ ℂ) =
          (X - C (slRootOne σ_re β_re β_im μ₀ μ₁ b)) *
            (X - C (slRootTwo σ_re β_re β_im μ₀ μ₁ b)) *
            (X - C (slRootThree σ_re β_re β_im μ₀ μ₁ b)) *
            (X - C (slRootFour σ_re β_re β_im μ₀ μ₁ b)) ∧
          (slRootOne σ_re β_re β_im μ₀ μ₁ b).re < -σ_re ∧
          (slRootTwo σ_re β_re β_im μ₀ μ₁ b).re < -σ_re ∧
          -σ_re < 0 := by
  refine ⟨slRootOne_zero σ_re β_re β_im μ₀ μ₁, slRootTwo_zero σ_re β_re β_im μ₀ μ₁, ?_⟩
  set w₀ := slAsympC1Term β_re (slC1 ⟨β_re, β_im⟩ μ₀ μ₁)
  set c₂ := (slAsympLambda2 σ_re β_re β_im μ₀ μ₁ : ℂ)
  set M := slRootBoundConst σ_re β_re β_im μ₀ μ₁
  obtain ⟨δ, hδ, hloc⟩ := slRoot_localization_small_b hσ hβ hc1
  obtain ⟨ht1, ht2⟩ := tendsto_slRoot_damped_zero hσ hβ hc1
  have hre1_t : Tendsto (fun b ↦ (slRootOne σ_re β_re β_im μ₀ μ₁ b).re) (𝓝 0) (𝓝 (-2 * σ_re)) :=
    (Complex.continuous_re.tendsto' ((-2 * σ_re : ℝ) : ℂ) (-2 * σ_re)
      (Complex.ofReal_re _)).comp ht1
  have hre2_t : Tendsto (fun b ↦ (slRootTwo σ_re β_re β_im μ₀ μ₁ b).re) (𝓝 0) (𝓝 (-2 * σ_re)) :=
    (Complex.continuous_re.tendsto' ((-2 * σ_re : ℝ) : ℂ) (-2 * σ_re)
      (Complex.ofReal_re _)).comp ht2
  obtain ⟨δ₃, hδ₃, hre12⟩ := Metric.eventually_nhds_iff.mp
    ((hre1_t.eventually (Iio_mem_nhds (show -2 * σ_re < -σ_re by linarith))).and
      (hre2_t.eventually (Iio_mem_nhds (show -2 * σ_re < -σ_re by linarith))))
  have hw₀_pos : 0 < ‖w₀‖ := norm_pos_iff.mpr (slAsympC1Term_ne_zero hβ hc1)
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (one_le_slRootBoundConst σ_re β_re β_im μ₀ μ₁)
  let δ'' := min δ (min δ₃ (Real.sqrt (‖w₀‖ / (2 * M))))
  refine ⟨δ'', lt_min hδ (lt_min hδ₃ (Real.sqrt_pos.mpr (div_pos hw₀_pos (by positivity)))),
    fun b hb ↦ ?_⟩
  obtain ⟨hr3, hr4, herr3, herr4⟩ := hloc b (lt_of_lt_of_le hb (min_le_left _ _))
  obtain ⟨hre1, hre2⟩ := hre12 (by
    simpa [Real.dist_eq] using lt_of_lt_of_le hb (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hb_sep : |b| < Real.sqrt (‖w₀‖ / (2 * M)) :=
    lt_of_lt_of_le hb (le_trans (min_le_right _ _) (min_le_right _ _))
  set r₃ := slRootThree σ_re β_re β_im μ₀ μ₁ b
  set r₄ := slRootFour σ_re β_re β_im μ₀ μ₁ b
  set s₃₄ := r₃ + r₄; set p₃₄ := r₃ * r₄
  set q₁ := (slA1 σ_re : ℂ) + s₃₄; set q₀ := (slA2 σ_re μ₀ μ₁ b : ℂ) + q₁ * s₃₄ - p₃₄
  have hquad_fac : (X - C (slRootOne σ_re β_re β_im μ₀ μ₁ b)) *
      (X - C (slRootTwo σ_re β_re β_im μ₀ μ₁ b)) = X ^ 2 + C q₁ * X + C q₀ := by
    have hsq := slRootComplexSqrt_sq (q₁ ^ 2 - 4 * q₀)
    rw [slRootOne_apply, slRootTwo_apply]
    change (X - C ((-q₁ - slRootComplexSqrt (q₁ ^ 2 - 4 * q₀)) / 2)) *
      (X - C ((-q₁ + slRootComplexSqrt (q₁ ^ 2 - 4 * q₀)) / 2)) = X ^ 2 + C q₁ * X + C q₀
    have hexp : (X - C ((-q₁ - slRootComplexSqrt (q₁ ^ 2 - 4 * q₀)) / 2)) *
        (X - C ((-q₁ + slRootComplexSqrt (q₁ ^ 2 - 4 * q₀)) / 2)) =
        X ^ 2 - C ((-q₁ - slRootComplexSqrt (q₁ ^ 2 - 4 * q₀)) / 2 +
          (-q₁ + slRootComplexSqrt (q₁ ^ 2 - 4 * q₀)) / 2) * X +
          C ((-q₁ - slRootComplexSqrt (q₁ ^ 2 - 4 * q₀)) / 2 *
            ((-q₁ + slRootComplexSqrt (q₁ ^ 2 - 4 * q₀)) / 2)) := by
      simp only [map_add, map_mul]; ring
    rw [hexp, show (-q₁ - slRootComplexSqrt (q₁ ^ 2 - 4 * q₀)) / 2 +
        (-q₁ + slRootComplexSqrt (q₁ ^ 2 - 4 * q₀)) / 2 = -q₁ by ring,
      show (-q₁ - slRootComplexSqrt (q₁ ^ 2 - 4 * q₀)) / 2 *
        ((-q₁ + slRootComplexSqrt (q₁ ^ 2 - 4 * q₀)) / 2) = q₀ by linear_combination -hsq / 4,
      map_neg]; ring
  have hquartic_fac : ((slModeMatrix σ_re β_re β_im μ₀ μ₁ b).charpoly).map (algebraMap ℝ ℂ) =
      (X ^ 2 + C q₁ * X + C q₀) * (X - C r₃) * (X - C r₄) := by
    by_cases hb0 : b = 0
    · subst hb0; rw [slRoot_charpoly_zero_map_complex]
      have hr30 : r₃ = 0 := slRootThree_zero σ_re β_re β_im μ₀ μ₁
      have hr40 : r₄ = 0 := slRootFour_zero σ_re β_re β_im μ₀ μ₁
      have hq10 : q₁ = ((4 * σ_re : ℝ) : ℂ) := by
        dsimp only [q₁, s₃₄]; rw [hr30, hr40, add_zero, add_zero, slA1_def]
      have hq00 : q₀ = ((4 * σ_re ^ 2 : ℝ) : ℂ) := by
        dsimp only [q₀, s₃₄, p₃₄]
        rw [hr30, hr40, add_zero, mul_zero, mul_zero, add_zero, sub_zero, slA2_def]
        push_cast; ring
      rw [hr30, hr40, hq10, hq00]; push_cast
      simp only [map_zero, sub_zero, map_mul, map_neg, map_pow, map_ofNat]; ring
    · have hr34_ne : r₃ ≠ r₄ := fun heq ↦ by
        have hdiff : 2 * w₀ * (b : ℂ) = (r₃ - (-w₀ * (b : ℂ) + c₂ * (b : ℂ) ^ 2)) -
            (r₄ - (w₀ * (b : ℂ) + c₂ * (b : ℂ) ^ 2)) := by rw [heq]; ring
        have hnorm_rhs : 2 * ‖w₀‖ * |b| ≤ 2 * M * |b| ^ 3 := by
          have := norm_sub_le (r₃ - (-w₀ * (b : ℂ) + c₂ * (b : ℂ) ^ 2))
            (r₄ - (w₀ * (b : ℂ) + c₂ * (b : ℂ) ^ 2))
          rw [← hdiff, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
            Real.norm_eq_abs] at this
          linarith
        have hb2_lt : |b| ^ 2 < ‖w₀‖ / (2 * M) := lt_of_lt_of_eq
          (sq_lt_sq' (by linarith [abs_nonneg b, Real.sqrt_nonneg (‖w₀‖ / (2 * M))]) hb_sep)
          (Real.sq_sqrt (div_pos hw₀_pos (by positivity)).le)
        have hM_b2 := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * M)).mp hb2_lt
        have hstrict : 2 * M * |b| ^ 3 < 2 * ‖w₀‖ * |b| := by
          rw [show 2 * M * |b| ^ 3 = (2 * M * |b| ^ 2) * |b| by ring]
          exact mul_lt_mul_of_pos_right (by linarith) (abs_pos.mpr hb0)
        linarith
      let c₁ : ℂ := (slA3 σ_re β_re β_im μ₀ μ₁ b : ℂ) + q₀ * s₃₄ - q₁ * p₃₄
      let c₀ : ℂ := (slA4 σ_re β_re β_im μ₀ μ₁ b : ℂ) - q₀ * p₃₄
      have hrem_poly : ((slModeMatrix σ_re β_re β_im μ₀ μ₁ b).charpoly).map (algebraMap ℝ ℂ) -
          (X ^ 2 + C q₁ * X + C q₀) * (X - C r₃) * (X - C r₄) = C c₁ * X + C c₀ := by
        rw [charpoly_slModeMatrix hβ]
        simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
          Polynomial.map_C, Complex.coe_algebraMap]
        dsimp only [c₁, c₀, q₀, q₁, s₃₄, p₃₄]; simp only [map_add, map_sub, map_mul]; ring
      have heval_r3 : c₁ * r₃ + c₀ = 0 := by
        have h := congrArg (Polynomial.eval r₃) hrem_poly
        rw [Polynomial.eval_sub, Polynomial.eval_map, ← Polynomial.aeval_def, hr3,
          Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
          Polynomial.eval_C, sub_self, mul_zero, zero_mul, sub_zero, Polynomial.eval_add,
          Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_C] at h
        exact h.symm
      have heval_r4 : c₁ * r₄ + c₀ = 0 := by
        have h := congrArg (Polynomial.eval r₄) hrem_poly
        rw [Polynomial.eval_sub, Polynomial.eval_map, ← Polynomial.aeval_def, hr4,
          Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
          sub_self, mul_zero, sub_zero, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_C] at h
        exact h.symm
      have hc1_zero : c₁ = 0 := (mul_eq_zero.mp (show c₁ * (r₃ - r₄) = 0 by
        linear_combination heval_r3 - heval_r4)).resolve_right (sub_ne_zero.mpr hr34_ne)
      have hc0_zero : c₀ = 0 := by rw [hc1_zero, zero_mul, zero_add] at heval_r3; exact heval_r3
      rw [hc1_zero, hc0_zero, map_zero, zero_mul, add_zero] at hrem_poly
      exact sub_eq_zero.mp hrem_poly
  rw [← hquad_fac] at hquartic_fac
  exact ⟨hquartic_fac, hre1, hre2, by linarith⟩

/-- Complete characterization of complex eigenvalues of `slModeMatrix` for small `|b|` as the four
branches `slRootOne`, `slRootTwo`, `slRootThree`, `slRootFour`. -/
theorem slRoot_aeval_charpoly_iff_of_small_b {σ_re β_re β_im : ℝ}
    (hσ : 0 < σ_re) (hβ : β_re ≠ 0) {μ₀ μ₁ : ℂ} (hc1 : slC1 ⟨β_re, β_im⟩ μ₀ μ₁ ≠ 0) :
    ∃ δ'' > 0, ∀ b : ℝ, |b| < δ'' → ∀ z : ℂ,
      aeval z (slModeMatrix σ_re β_re β_im μ₀ μ₁ b).charpoly = 0 ↔
        z = slRootOne σ_re β_re β_im μ₀ μ₁ b ∨ z = slRootTwo σ_re β_re β_im μ₀ μ₁ b ∨
          z = slRootThree σ_re β_re β_im μ₀ μ₁ b ∨ z = slRootFour σ_re β_re β_im μ₀ μ₁ b := by
  obtain ⟨_, _, δ'', hδ'', hfac⟩ := slRoot_four_factor_small_b hσ hβ hc1
  refine ⟨δ'', hδ'', fun b hb z ↦ ?_⟩
  obtain ⟨hp, _, _, _⟩ := hfac b hb
  rw [Polynomial.aeval_def, ← Polynomial.eval_map, hp]
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    mul_eq_zero, sub_eq_zero]; tauto

/-- **Asymptotic Hurwitz-stability proof for small nonzero `b` in the blue region**: combining the
`4`-root factorization (`λ₁, λ₂` near `-2 * σ_re < 0`) with the `O(|b| ^ 3)` complex-conjugate
real-part bound (`λ₃, λ₄` negative real parts) directly yields `IsHurwitzStable`. -/
theorem slRoot_isHurwitzStable_of_slC1_neg_small_b {σ_re β_re β_im : ℝ}
    (hσ : 0 < σ_re) (hβ : β_re ≠ 0) {μ₀ μ₁ : ℂ}
    (hc1 : slC1 ⟨β_re, β_im⟩ μ₀ μ₁ < 0) (hmim : 0 < μ₀.im * μ₁.im) :
    ∃ δ > 0, ∀ b : ℝ, 0 < |b| → |b| < δ →
      (slModeMatrix σ_re β_re β_im μ₀ μ₁ b).IsHurwitzStable := by
  obtain ⟨_, _, δ₁, hδ₁, hfac⟩ := slRoot_four_factor_small_b hσ hβ hc1.ne
  obtain ⟨δ₂, hδ₂, hiff⟩ := slRoot_aeval_charpoly_iff_of_small_b hσ hβ hc1.ne
  obtain ⟨δ₃, hδ₃, hre34⟩ := slRoot_re_neg_of_slC1_neg_of_mul_im_pos hσ hβ hc1 hmim
  refine ⟨min δ₁ (min δ₂ δ₃), lt_min hδ₁ (lt_min hδ₂ hδ₃), fun b hb0 hb ↦ ?_⟩
  obtain ⟨_, hre1, hre2, hnegσ⟩ := hfac b (lt_of_lt_of_le hb (min_le_left _ _))
  obtain ⟨hre3, hre4⟩ := hre34 b hb0
    (lt_of_lt_of_le hb (le_trans (min_le_right _ _) (min_le_right _ _)))
  rw [Matrix.isHurwitzStable_iff]
  intro z hz
  rw [hiff b (lt_of_lt_of_le hb (le_trans (min_le_right _ _) (min_le_left _ _))) z] at hz
  rcases hz with rfl | rfl | rfl | rfl <;> linarith

end FourRootFactorization

end

end Papers.arxiv_2410_15338
