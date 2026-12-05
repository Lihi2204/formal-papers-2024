module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bartosz Sobolewski, "On the behavior of
   binary block-counting functions under addition", arXiv:2412.15851 (v1),
   https://arxiv.org/abs/2412.15851. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_15851.OrderThree
public import Papers.arxiv_2412_15851.SecondMoments
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Data.Matrix.Block
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Gaussian Characteristic Approximations and Cubic Error Bounds
Lemma 7.2 (`vecInfNorm_condCharFunApproxErrVec_le`) and Proposition B
(`gaussianCharFun_sub_sum_condGaussianCharFun`, `norm_charFun_sub_gaussianCharFun_le`,
`norm_charFunApproxErr_le`) from Bartosz Sobolewski, *On the behavior of binary block-counting
functions under addition* (`arXiv:2412.15851v1`), under standard Lean axioms. -/

@[expose] public section
namespace Papers.arxiv_2412_15851
open scoped Matrix

/-! ### 1. Gaussian characteristic approximations, error vectors, and constants -/
/-- Centered Gaussian characteristic approximation `\hat{\gamma}^w_t(θ) = exp(-(v^w_t / 2) θ^2)`. -/
noncomputable def gaussianCharFun (w : List Bool) (t : ℕ) (θ : ℝ) : ℂ :=
  Complex.exp (-((blockVar w t / 2 : ℝ) : ℂ) * (θ : ℂ) ^ 2)
theorem gaussianCharFun_def (w : List Bool) (t : ℕ) (θ : ℝ) :
    gaussianCharFun w t θ = Complex.exp (-((blockVar w t / 2 : ℝ) : ℂ) * (θ : ℂ) ^ 2) := rfl
/-- Unit-disk bound `‖gaussianCharFun w t θ‖ ≤ 1` for all `w`, `t`, and `θ`. -/
theorem norm_gaussianCharFun_le_one (w : List Bool) (t : ℕ) (θ : ℝ) :
    ‖gaussianCharFun w t θ‖ ≤ 1 := by
  have := blockVar_nonneg w t; rw [gaussianCharFun_def, show -((blockVar w t / 2 : ℝ) : ℂ) *
    (θ : ℂ) ^ 2 = ((-(blockVar w t / 2 * θ ^ 2) : ℝ) : ℂ) by push_cast; ring, Complex.norm_exp,
    Complex.ofReal_re]; exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
/-- Continuity of `θ ↦ gaussianCharFun w t θ`. -/
theorem continuous_gaussianCharFun (w : List Bool) (t : ℕ) : Continuous (gaussianCharFun w t) := by
  unfold gaussianCharFun; fun_prop
/-- Characteristic-function error `\widetilde{\gamma}^w_t(θ) = γ^w_t(θ) - \hat{\gamma}^w_t(θ)`. -/
noncomputable def charFunApproxErr (w : List Bool) (t : ℕ) (θ : ℝ) : ℂ :=
  charFun w t θ - gaussianCharFun w t θ
theorem charFunApproxErr_def (w : List Bool) (t : ℕ) (θ : ℝ) :
    charFunApproxErr w t θ = charFun w t θ - gaussianCharFun w t θ := rfl
/-- Residue-conditioned Gaussian approximation `exp(i m^w_{t, j} θ - (u^w_{t, j} / 2) θ^2)`. -/
noncomputable def condGaussianCharFun (w : List Bool) (t j : ℕ) (θ : ℝ) : ℂ :=
  Complex.exp (Complex.I * (condMean w t j : ℂ) * (θ : ℂ) -
    ((condVar w t j / 2 : ℝ) : ℂ) * (θ : ℂ) ^ 2)
theorem condGaussianCharFun_def (w : List Bool) (t j : ℕ) (θ : ℝ) :
    condGaussianCharFun w t j θ = Complex.exp (Complex.I * (condMean w t j : ℂ) * (θ : ℂ) -
      ((condVar w t j / 2 : ℝ) : ℂ) * (θ : ℂ) ^ 2) := rfl
/-- Unit-disk bound `‖condGaussianCharFun w t j θ‖ ≤ 1` when `2 ≤ |w|`. -/
theorem norm_condGaussianCharFun_le_one {w : List Bool} (hw : 2 ≤ w.length) (t j : ℕ) (θ : ℝ) :
    ‖condGaussianCharFun w t j θ‖ ≤ 1 := by
  have := condVar_nonneg hw t j; rw [condGaussianCharFun_def, Complex.norm_exp]
  simp only [sq, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, mul_zero, zero_mul, sub_zero, zero_sub, Real.exp_le_one_iff]
  nlinarith [sq_nonneg θ]
/-- Residue-conditioned error `\widetilde{\gamma}^w_{t, j} = γ^w_{t, j} - \hat{\gamma}^w_{t, j}`. -/
noncomputable def condCharFunApproxErr (w : List Bool) (t j : ℕ) (θ : ℝ) : ℂ :=
  condCharFun w t j θ - condGaussianCharFun w t j θ
theorem condCharFunApproxErr_def (w : List Bool) (t j : ℕ) (θ : ℝ) :
    condCharFunApproxErr w t j θ = condCharFun w t j θ - condGaussianCharFun w t j θ := rfl
/-- State vector `\hat{\Gamma}^w_t(θ)` of residue-conditioned Gaussian approximations. -/
noncomputable def condGaussianCharFunVec (w : List Bool) (t : ℕ) (θ : ℝ) : StateIdx w → ℂ :=
  fun j ↦ condGaussianCharFun w t j.1 θ
theorem condGaussianCharFunVec_def (w : List Bool) (t : ℕ) (θ : ℝ) :
    condGaussianCharFunVec w t θ = fun j ↦ condGaussianCharFun w t j.1 θ := rfl
@[simp, grind =] theorem condGaussianCharFunVec_apply (w : List Bool) (t : ℕ) (θ : ℝ)
    (j : StateIdx w) : condGaussianCharFunVec w t θ j = condGaussianCharFun w t j.1 θ := rfl
/-- State vector `\widetilde{\Gamma}^w_t(θ)` of residue-conditioned approximation errors. -/
noncomputable def condCharFunApproxErrVec (w : List Bool) (t : ℕ) (θ : ℝ) : StateIdx w → ℂ :=
  fun j ↦ condCharFunApproxErr w t j.1 θ
theorem condCharFunApproxErrVec_def (w : List Bool) (t : ℕ) (θ : ℝ) :
    condCharFunApproxErrVec w t θ = fun j ↦ condCharFunApproxErr w t j.1 θ := rfl
@[simp, grind =] theorem condCharFunApproxErrVec_apply (w : List Bool) (t : ℕ) (θ : ℝ)
    (j : StateIdx w) : condCharFunApproxErrVec w t θ j = condCharFunApproxErr w t j.1 θ := rfl
/-- Explicit constant `\mathcal{K}_1(θ₀) = (4 |w| - 1) \mathcal{K}(3, 19, θ₀)` in Lemma 7.2. -/
noncomputable def normalApproxVecConst (w : List Bool) (θ₀ : ℝ) : ℝ :=
  (4 * (w.length : ℝ) - 1) * orderThreeConst 3 19 θ₀
theorem normalApproxVecConst_def (w : List Bool) (θ₀ : ℝ) :
    normalApproxVecConst w θ₀ = (4 * (w.length : ℝ) - 1) * orderThreeConst 3 19 θ₀ := rfl
/-- Explicit constant `K(θ₀) = 4 |w| \mathcal{K}(3, 19, θ₀)` in Proposition B. -/
noncomputable def normalApproxConst (w : List Bool) (θ₀ : ℝ) : ℝ :=
  4 * (w.length : ℝ) * orderThreeConst 3 19 θ₀
theorem normalApproxConst_def (w : List Bool) (θ₀ : ℝ) :
    normalApproxConst w θ₀ = 4 * (w.length : ℝ) * orderThreeConst 3 19 θ₀ := rfl
/-- Explicit closed-form expansion of `normalApproxConst w θ₀`. -/
theorem normalApproxConst_eq_formula (w : List Bool) (θ₀ : ℝ) :
    normalApproxConst w θ₀ = 4 * (w.length : ℝ) * (57 + 19 ^ 2 / 2 * θ₀ +
      (3 + 19 * θ₀) ^ 3 / 6 * Real.exp (3 * θ₀ + 19 * θ₀ ^ 2)) := by
  rw [normalApproxConst_def, orderThreeConst_def]; norm_num
private lemma c319_pos {θ₀ : ℝ} (hθ₀ : 0 < θ₀) : 0 < orderThreeConst 3 19 θ₀ := by
  rw [orderThreeConst_def]; norm_num; positivity
/-- Strict positivity of `normalApproxVecConst w θ₀` for `2 ≤ |w|` and `0 < θ₀`. -/
theorem normalApproxVecConst_pos {w : List Bool} (hw : 2 ≤ w.length) {θ₀ : ℝ} (hθ₀ : 0 < θ₀) :
    0 < normalApproxVecConst w θ₀ :=
  mul_pos (by have : (2 : ℝ) ≤ w.length := mod_cast hw; linarith) (c319_pos hθ₀)
/-- Strict positivity of `normalApproxConst w θ₀` for `2 ≤ |w|` and `0 < θ₀`. -/
theorem normalApproxConst_pos {w : List Bool} (hw : 2 ≤ w.length) {θ₀ : ℝ} (hθ₀ : 0 < θ₀) :
    0 < normalApproxConst w θ₀ :=
  mul_pos (by have : (2 : ℝ) ≤ w.length := mod_cast hw; linarith) (c319_pos hθ₀)

/-! ### 2. One-step recurrence error `X_s` and dyadic shift vanishing -/
private lemma sum_state_const {R : Type*} [Semiring R] (w : List Bool) (c : R) :
    (∑ _ : StateIdx w, c) = (2 : R) ^ (w.length - 1) * c := by simp [nsmul_eq_mul]
private lemma abs_mean_le {w : List Bool} (hw : 2 ≤ w.length) (t j : ℕ) : |condMean w t j| ≤ 1 :=
  (abs_condMean_le hw t j).trans (by linarith [show (0 : ℝ) ≤ 1 / 2 ^ (w.length - 1) by positivity])
private lemma sq_mean_le {w : List Bool} (hw : 2 ≤ w.length) (t j : ℕ) :
    condMean w t j ^ 2 ≤ 1 := by
  have := abs_mean_le hw t j; nlinarith [sq_abs (condMean w t j), abs_nonneg (condMean w t j)]
private lemma rem3_le {a b A B θ₀ θ : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) (hθ₀ : 0 < θ₀)
    (hθ : θ ∈ Set.Icc (-θ₀) θ₀) : ‖expQuadRem3 a b θ‖ ≤ orderThreeConst A B θ₀ * |θ| ^ 3 :=
  (norm_expQuadRem3_le hθ₀ (abs_le.mpr hθ)).trans
    (mul_le_mul_of_nonneg_right (orderThreeConst_mono ha hb hθ₀.le) (by positivity))
private noncomputable def qPoly (a b θ : ℝ) : ℂ :=
  1 + Complex.I * (a : ℂ) * (θ : ℂ) + (((b - a ^ 2 / 2 : ℝ) : ℂ)) * (θ : ℂ) ^ 2
private lemma exp_qPoly (a b θ : ℝ) : Complex.exp (Complex.I * (a : ℂ) * (θ : ℂ) +
    (b : ℂ) * (θ : ℂ) ^ 2) = qPoly a b θ + expQuadRem3 a b θ := by rw [expQuadRem3_def, qPoly]; ring
private lemma errVec_zero (w : List Bool) (θ : ℝ) : condCharFunApproxErrVec w 0 θ = 0 := by
  ext j; simpa [condCharFunApproxErr_def, condGaussianCharFun_def, condMean_zero, condVar_zero,
    sub_eq_zero] using congrFun (charFunVec_zero w θ) j
private noncomputable def gaussPair (w : List Bool) (t : ℕ) (θ : ℝ) : PairIdx w → ℂ :=
  Sum.elim (condGaussianCharFunVec w t θ) (condGaussianCharFunVec w (t + 1) θ)
private noncomputable def errPair (w : List Bool) (t : ℕ) (θ : ℝ) : PairIdx w → ℂ :=
  charLambdaVec w t θ - gaussPair w t θ
private noncomputable def stepPair (w : List Bool) (s : ℕ) (θ : ℝ) : PairIdx w → ℂ :=
  charBlockD w s θ *ᵥ gaussPair w (s / 2) θ - gaussPair w s θ
private noncomputable def stepVec (w : List Bool) (s : ℕ) (θ : ℝ) : StateIdx w → ℂ :=
  if s % 2 = 0 then charMatA w s θ *ᵥ condGaussianCharFunVec w (s / 2) θ -
    condGaussianCharFunVec w s θ
  else charMatB w s θ *ᵥ condGaussianCharFunVec w (s / 2) θ +
    charMatC w s θ *ᵥ condGaussianCharFunVec w (s / 2 + 1) θ - condGaussianCharFunVec w s θ
private lemma errPair_step {w : List Bool} (hw : 2 ≤ w.length) (s : ℕ) (θ : ℝ) :
    errPair w s θ = charBlockD w s θ *ᵥ errPair w (s / 2) θ + stepPair w s θ := by
  rw [errPair, errPair, stepPair, Matrix.mulVec_sub, charLambdaVec_eq_charBlockD_mulVec hw]; abel
private lemma stepPair_eq (w : List Bool) (s : ℕ) (θ : ℝ) :
    stepPair w s θ = Sum.elim (stepVec w s θ) (stepVec w (s + 1) θ) := by
  rcases Nat.even_or_odd' s with ⟨u, rfl | rfl⟩
  · rw [stepPair, show 2 * u / 2 = u by omega, charBlockD_two_mul, gaussPair, gaussPair,
      Matrix.fromBlocks_mulVec]; ext (i | i) <;> simp [stepVec, Nat.mul_mod_right,
      show (2 * u + 1) % 2 = 1 by omega, show (2 * u + 1) / 2 = u by omega]
  · rw [stepPair, show (2 * u + 1) / 2 = u by omega, charBlockD_two_mul_add_one, gaussPair,
      gaussPair, Matrix.fromBlocks_mulVec, show 2 * u + 1 + 1 = 2 * (u + 1) by omega]
    ext (i | i) <;> simp [stepVec, Nat.mul_mod_right, show (2 * u + 1) % 2 = 1 by omega,
      show (2 * u + 1) / 2 = u by omega]
private lemma stepVec_apply {w : List Bool} (hw : 2 ≤ w.length) (s : ℕ) (θ : ℝ) (j : StateIdx w) :
    stepVec w s θ j = (1 / 2 : ℂ) * expI ((stepPhi w s j.1 : ℝ) * θ) *
        condGaussianCharFun w (s / 2 + (s * j.1) % 2) (j.1 / 2) θ +
      (1 / 2 : ℂ) * expI ((stepPhi w s (2 ^ (w.length - 1) + j.1) : ℝ) * θ) *
        condGaussianCharFun w (s / 2 + (s * j.1) % 2) (j.1 / 2 + 2 ^ (w.length - 2)) θ -
      condGaussianCharFun w s j.1 θ := by
  rw [stepVec, Nat.add_comm (2 ^ (w.length - 1)) j.1]; split_ifs with hs
  · simp [show (s * j.1) % 2 = 0 by rw [Nat.mul_mod, hs, zero_mul, Nat.zero_mod],
      charMatA_mulVec_apply hw]
  · rw [show (s * j.1) % 2 = j.1 % 2 by
        rw [Nat.mul_mod, show s % 2 = 1 by omega, one_mul, Nat.mod_mod], Pi.sub_apply,
      Pi.add_apply, charMatB_mulVec_apply, charMatC_mulVec_apply]
    rcases Nat.mod_two_eq_zero_or_one j.1 with hj | hj <;> simp [hj, charMatA_mulVec_apply hw]
private lemma stepVec_le {w : List Bool} (hw : 2 ≤ w.length) (s : ℕ) {θ₀ : ℝ} (hθ₀ : 0 < θ₀)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (-θ₀) θ₀) :
    vecInfNorm (stepVec w s θ) ≤ orderThreeConst 2 12 θ₀ * |θ| ^ 3 := by
  rw [vecInfNorm_le_iff (mul_nonneg (orderThreeConst_nonneg hθ₀.le) (by positivity))]; intro j
  rw [stepVec_apply hw s θ j]; have hm_rec := condMean_recurrence hw s j.1
  have hv_rec := condVar_recurrence hw s j.1; set s' := s / 2 + (s * j.1) % 2; set r₁ := j.1 / 2
  set r₂ := j.1 / 2 + 2 ^ (w.length - 2); set φ₁ := stepPhi w s j.1
  set φ₂ := stepPhi w s (2 ^ (w.length - 1) + j.1); set μ := condMean w s j.1
  set u := condVar w s j.1; set m₁ := condMean w s' r₁; set m₂ := condMean w s' r₂
  set u₁ := condVar w s' r₁; set u₂ := condVar w s' r₂
  set a₁ : ℝ := (φ₁ : ℝ) + m₁ - μ with ha1; set a₂ : ℝ := (φ₂ : ℝ) + m₂ - μ with ha2
  set b₁ := (u - u₁) / 2 with hb1; set b₂ := (u - u₂) / 2 with hb2
  let G := condGaussianCharFun w s j.1 θ; have ha2_eq : a₂ = -a₁ := by linarith
  have hv' : u = (1 / 2 : ℝ) * u₁ + (1 / 2 : ℝ) * u₂ + a₁ ^ 2 := by
    simpa only [show m₁ + (φ₁ : ℝ) - (m₂ + (φ₂ : ℝ)) = 2 * a₁ by linarith,
      show (1 / 4 : ℝ) * (2 * a₁) ^ 2 = a₁ ^ 2 by ring] using hv_rec
  have hpoly2 : qPoly a₁ b₁ θ + qPoly a₂ b₂ θ = 2 := by
    rw [qPoly, qPoly, show b₂ - a₂ ^ 2 / 2 = -(b₁ - a₁ ^ 2 / 2) by
      linarith [show a₂ ^ 2 = a₁ ^ 2 by rw [ha2_eq]; ring], ha2_eq]; push_cast; ring
  have hexp (φ : ℤ) (r : ℕ) : expI ((φ : ℝ) * θ) * condGaussianCharFun w s' r θ =
      G * (qPoly ((φ : ℝ) + condMean w s' r - μ) ((u - condVar w s' r) / 2) θ +
        expQuadRem3 ((φ : ℝ) + condMean w s' r - μ) ((u - condVar w s' r) / 2) θ) := by
    dsimp only [G]; rw [← exp_qPoly, expI_def, condGaussianCharFun_def, condGaussianCharFun_def,
      ← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
  have hrem_eq : (1 / 2 : ℂ) * expI ((φ₁ : ℝ) * θ) * condGaussianCharFun w s' r₁ θ +
      (1 / 2 : ℂ) * expI ((φ₂ : ℝ) * θ) * condGaussianCharFun w s' r₂ θ - G =
      (G / 2) * (expQuadRem3 a₁ b₁ θ + expQuadRem3 a₂ b₂ θ) := by
    rw [mul_assoc (1 / 2 : ℂ), mul_assoc (1 / 2 : ℂ), hexp φ₁ r₁, hexp φ₂ r₂, ← ha1, ← ha2,
      ← hb1, ← hb2]; linear_combination (G / 2) * hpoly2
  have hm1 := abs_le.mp (abs_mean_le hw s' r₁); have hm2 := abs_le.mp (abs_mean_le hw s' r₂)
  have hφ1 := abs_le.mp (show |(φ₁ : ℝ)| ≤ 1 by exact_mod_cast abs_stepPhi_le_one w s j.1)
  have hφ2 := abs_le.mp
    (show |(φ₂ : ℝ)| ≤ 1 by exact_mod_cast abs_stepPhi_le_one w s (2 ^ (w.length - 1) + j.1))
  have ha1_le : |a₁| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have ha2_le : |a₂| ≤ 2 := by rw [ha2_eq, abs_neg]; exact ha1_le
  have ha1_sq : a₁ ^ 2 ≤ 4 := by nlinarith [sq_abs a₁, abs_nonneg a₁]
  have hv_d := abs_le.mp (abs_condSecondMoment_sub_le_all hw s' r₂ r₁)
  have hu12 : u₂ - u₁ = condSecondMoment w s' r₂ - condSecondMoment w s' r₁ + m₁ ^ 2 - m₂ ^ 2 := by
    simp only [u₁, u₂, condVar_def, m₁, m₂]; ring
  have hb1_le : |b₁| ≤ 12 := abs_le.mpr
    ⟨by linarith [sq_nonneg a₁, ha1_sq, sq_mean_le hw s' r₁, sq_mean_le hw s' r₂, sq_nonneg m₁,
          sq_nonneg m₂],
     by linarith [sq_nonneg a₁, ha1_sq, sq_mean_le hw s' r₁, sq_mean_le hw s' r₂, sq_nonneg m₁,
          sq_nonneg m₂]⟩
  have hb2_le : |b₂| ≤ 12 := abs_le.mpr
    ⟨by linarith [sq_nonneg a₁, ha1_sq, sq_mean_le hw s' r₁, sq_mean_le hw s' r₂, sq_nonneg m₁,
          sq_nonneg m₂],
     by linarith [sq_nonneg a₁, ha1_sq, sq_mean_le hw s' r₁, sq_mean_le hw s' r₂, sq_nonneg m₁,
          sq_nonneg m₂]⟩
  have hg_le : ‖G / 2‖ ≤ 1 / 2 := by
    rw [norm_div, Complex.norm_ofNat]
    exact div_le_div_of_nonneg_right (norm_condGaussianCharFun_le_one hw s j.1 θ) (by positivity)
  rw [show condGaussianCharFun w s j.1 θ = G from rfl, hrem_eq, norm_mul]
  have := mul_le_mul hg_le
    (norm_add_le (expQuadRem3 a₁ b₁ θ) (expQuadRem3 a₂ b₂ θ)) (norm_nonneg _) (by positivity)
  linarith [rem3_le ha1_le hb1_le hθ₀ hθ, rem3_le ha2_le hb2_le hθ₀ hθ]
private lemma cGauss_pow {w : List Bool} (hw : 2 ≤ w.length) (u : ℕ) {m : ℕ}
    (hm : 2 * w.length - 2 ≤ m) {j : ℕ} (hj : j < 2 ^ (w.length - 1)) (θ : ℝ) :
    condGaussianCharFun w (2 ^ m * u) j θ = gaussianCharFun w (2 ^ m * u) θ := by
  have hrec : ∀ q, condMean w (q * 2 ^ (w.length - 1)) j = 0 :=
    Nat.rec (by simp [condMean_zero]) fun q ih ↦ by rw [Nat.succ_mul, condMean_periodic_t hw, ih]
  have hm0 : condMean w (2 ^ m * u) j = 0 := by
    rw [show 2 ^ m * u = (2 ^ (m - (w.length - 1)) * u) * 2 ^ (w.length - 1) by
      rw [mul_right_comm, ← pow_add, Nat.sub_add_cancel (by omega)]]; exact hrec _
  have h2 : -(condSecondMoment w (2 ^ m * u) j : ℂ) = -(blockVar w (2 ^ m * u) : ℂ) := by
    rw [← deriv_deriv_condCharFun_zero_eq_neg_condSecondMoment hw,
      ← deriv_deriv_charFun_zero_eq_neg_blockVar hw, funext (condCharFun_two_pow_mul hw u hm hj)]
  rw [condGaussianCharFun_def, gaussianCharFun_def, condVar_def,
    Complex.ofReal_injective (neg_inj.mp h2), hm0]; simp
private lemma stepVec_pow {w : List Bool} (hw : 2 ≤ w.length) (u : ℕ) {h : ℕ}
    (hh : 2 * w.length - 1 ≤ h) (θ : ℝ) : stepVec w (2 ^ h * u) θ = 0 := by
  have hmul : 2 ^ h * u = 2 * (2 ^ (h - 1) * u) := by
    rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel (by omega)]
  have hdvd : 2 ^ w.length ∣ 2 ^ h * u := dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 (by omega)) u
  have hv_eq : blockVar w (2 ^ h * u) = blockVar w (2 ^ (h - 1) * u) := by
    rw [hmul, blockVar_two_mul hw, ← hmul,
      varForcingScalar_of_mod_eq_zero hw (Nat.mod_eq_zero_of_dvd hdvd), add_zero]
  ext j; rw [Pi.zero_apply, stepVec_apply hw (2 ^ h * u) θ j, stepPhi_zero_of_dvd hdvd,
    stepPhi_zero_of_dvd hdvd, show (2 ^ h * u) / 2 + (2 ^ h * u * j.1) % 2 = 2 ^ (h - 1) * u by
      rw [hmul, Nat.mul_div_right _ zero_lt_two, mul_assoc, Nat.mul_mod_right, add_zero],
    cGauss_pow hw u (by omega) (div_two_lt_two_pow_pred j),
    cGauss_pow hw u (by omega) (div_two_add_two_pow_sub_two_lt hw j),
    cGauss_pow hw u (by omega) j.2, gaussianCharFun_def, gaussianCharFun_def, hv_eq]
  simp only [Int.cast_zero, zero_mul, expI_zero, mul_one]; ring

/-! ### 3. Block unrolling along `0^k` and `1^k` -/
private lemma mulVec_sum {n : Type*} [Fintype n] (M : Matrix n n ℂ) {ι : Type*} (s : Finset ι)
    (g : ι → n → ℂ) : M *ᵥ (∑ x ∈ s, g x) = ∑ x ∈ s, M *ᵥ g x := by
  ext i; simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_comm
private lemma errPair_unroll {w : List Bool} (hw : 2 ≤ w.length) (s k : ℕ) (θ : ℝ) :
    errPair w s θ = charLambdaProd w s k θ *ᵥ errPair w (s / 2 ^ k) θ +
      ∑ d ∈ Finset.range k, charLambdaProd w s d θ *ᵥ stepPair w (s / 2 ^ d) θ := by
  induction k generalizing s with
  | zero => simp
  | succ k ih =>
    rw [errPair_step hw s θ, ih (s / 2), Matrix.mulVec_add, Matrix.mulVec_mulVec,
      ← charLambdaProd_succ, show (s / 2) / 2 ^ k = s / 2 ^ (k + 1) by
        rw [pow_succ', Nat.div_div_eq_div_mul], Finset.sum_range_succ', charLambdaProd_zero_steps,
      Matrix.one_mulVec, pow_zero, Nat.div_one, add_assoc, mulVec_sum]; congr 2
    exact Finset.sum_congr rfl fun d _ ↦ by
      rw [Matrix.mulVec_mulVec, ← charLambdaProd_succ, pow_succ', Nat.div_div_eq_div_mul]
private lemma lamProd_le {w : List Bool} (hw : 2 ≤ w.length) (s d : ℕ) (θ : ℝ) :
    matInfNorm (charLambdaProd w s d θ) ≤ 1 := by
  induction d generalizing s with
  | zero => simp [matInfNorm_le_iff zero_le_one, Matrix.one_apply, apply_ite norm]
  | succ d ih =>
    rw [charLambdaProd_succ]
    refine (matInfNorm_mul_le _ _).trans ?_
    rw [matInfNorm_charBlockD hw, one_mul]
    exact ih _
private lemma norm_matA_le (w : List Bool) (s : ℕ) (θ : ℝ) (j k : StateIdx w) :
    ‖charMatA w s θ j k‖ ≤ realMatA w j k := by
  rw [charMatA_def, realMatA_def]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;> split_ifs <;> simp
private lemma snakeFactor_nonneg (w : List Bool) (b : Bool) (j k : StateIdx w) :
    0 ≤ snakeFactor w b j k := by
  cases b <;> [rw [snakeFactor_false, realMatB_def]; rw [snakeFactor_true, realMatC_def]] <;>
    (split_ifs <;> [exact (norm_nonneg _).trans (norm_matA_le w 0 0 j k); norm_num])
private def halfVec {w : List Bool} (b : Bool) (v : StateIdx w → ℂ) : PairIdx w → ℂ :=
  if b then Sum.elim (0 : StateIdx w → ℂ) v else Sum.elim v (0 : StateIdx w → ℂ)
private lemma lamProd_half_le {w : List Bool} (hw : 2 ≤ w.length) (b : Bool) (s : ℕ) {d : ℕ}
    (hd : w.length - 1 ≤ d) (hpar : ∀ r < d, (s / 2 ^ r) % 2 = (!b).toNat) (θ : ℝ)
    (v : StateIdx w → ℂ) : vecInfNorm (charLambdaProd w s d θ *ᵥ halfVec b v) ≤
      (1 / 2 : ℝ) ^ (d - (w.length - 1)) * vecInfNorm v := by
  have hhalf (d s : ℕ) (hp : ∀ r < d, (s / 2 ^ r) % 2 = (!b).toNat) :
      ∃ u : StateIdx w → ℂ, charLambdaProd w s d θ *ᵥ halfVec b v = halfVec b u ∧
        ∀ p : StateIdx w, ‖u p‖ ≤ (∑ q : StateIdx w, (snakeFactor w b ^ d) p q) * vecInfNorm v := by
    induction d generalizing s with
    | zero => exact ⟨v, by simp, fun p ↦ by simp [Matrix.one_apply, norm_le_vecInfNorm v p]⟩
    | succ d ih =>
      obtain ⟨u, hu_eq, hu_bd⟩ := ih (s / 2) fun r hr ↦ by
        rw [Nat.div_div_eq_div_mul, ← pow_succ']
        exact hp (r + 1) (Nat.succ_lt_succ hr)
      have hmod : s % 2 = (!b).toNat := by simpa using hp 0 (Nat.zero_lt_succ d)
      let M := if b then charMatC w (s + 1) θ else charMatB w s θ
      have hstep : charBlockD w s θ *ᵥ halfVec b u = halfVec b (M *ᵥ u) := by
        cases b <;> simp only [Bool.not_false, Bool.not_true, Bool.toNat_true, Bool.toNat_false,
          halfVec, M, Bool.false_eq_true, ↓reduceIte, charBlockD_def] at hmod ⊢
        · rw [ite_eq_right (by omega), Matrix.fromBlocks_mulVec]; simp
        · rw [ite_eq_left hmod, Matrix.fromBlocks_mulVec]; simp
      have hM_le (p r : StateIdx w) : ‖M p r‖ ≤ snakeFactor w b p r := by
        cases b <;> [simp only [M, Bool.false_eq_true, ↓reduceIte, snakeFactor_false, charMatB_def,
          realMatB_def]; simp only [M, ↓reduceIte, snakeFactor_true, charMatC_def, realMatC_def]]
          <;> (split_ifs <;> [exact norm_matA_le _ _ _ _ _; simp])
      refine ⟨M *ᵥ u, by rw [charLambdaProd_succ, ← Matrix.mulVec_mulVec, hu_eq, hstep], fun p ↦ ?_⟩
      rw [Matrix.mulVec, dotProduct]; refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun r _ ↦
        (norm_mul (M p r) (u r)).le.trans (mul_le_mul (hM_le p r) (hu_bd r) (norm_nonneg _)
          (snakeFactor_nonneg w b p r))).trans_eq ?_)
      simp_rw [← mul_assoc]; rw [← Finset.sum_mul]; congr 1
      simp_rw [Finset.mul_sum, pow_succ', Matrix.mul_apply]; exact Finset.sum_comm
  obtain ⟨u, hu_eq, hu_bd⟩ := hhalf d s hpar; set c := (1 / 2 : ℝ) ^ (d - (w.length - 1))
  have hrep : ∀ n, snakeFactor w b ^ n = snakeProd w (List.replicate n b) :=
    Nat.rec (by simp) fun n ih ↦ by rw [pow_succ', List.replicate_succ, snakeProd_cons, ih]
  have hrow (p : StateIdx w) : (∑ q : StateIdx w, (snakeFactor w b ^ d) p q) ≤ c := by
    rw [hrep d]
    refine (Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ) / 2 ^ d) fun q _ ↦ ?_).trans_eq ?_
    · rw [snakeProd_apply_of_le hw (by simp [hd]) p q, List.length_replicate]
      split_ifs <;> [exact le_rfl; positivity]
    · rw [sum_state_const]; conv_rhs => dsimp [c]; rw [one_div, inv_pow]
      rw [show (2 : ℝ) ^ d = (2 : ℝ) ^ (w.length - 1) * (2 : ℝ) ^ (d - (w.length - 1)) by
        rw [← pow_add, Nat.add_sub_cancel' hd]]; field_simp
  have hnn : 0 ≤ c * vecInfNorm v := mul_nonneg (by positivity) (vecInfNorm_nonneg v)
  have hu_le (p : StateIdx w) :=
    (hu_bd p).trans (mul_le_mul_of_nonneg_right (hrow p) (vecInfNorm_nonneg v))
  rw [hu_eq, vecInfNorm_le_iff hnn]; cases b <;> rintro (p | p) <;>
    simp only [halfVec, Bool.false_eq_true, ↓reduceIte, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply,
      norm_zero] <;> [exact hu_le p; exact hnn; exact hnn; exact hu_le p]
private noncomputable def runWt (w : List Bool) (k d : ℕ) : ℝ :=
  if k - 1 - d < 2 * w.length - 2 then 1
  else if d < w.length - 1 then 1 else (1 / 2 : ℝ) ^ (d - (w.length - 1))
private lemma sum_runWt_le {w : List Bool} (hw : 2 ≤ w.length) (k : ℕ) :
    (∑ d ∈ Finset.range k, runWt w k d) ≤ 3 * (w.length : ℝ) - 1 := by
  set M := 2 * w.length - 2; set r := w.length - 1
  let wt (d : ℕ) : ℝ := if d < r then 1 else (1 / 2 : ℝ) ^ (d - r)
  have hwt_nn (d : ℕ) : 0 ≤ wt d := by dsimp [wt]; split_ifs <;> positivity
  have hpt : ∀ d ∈ Finset.range k, runWt w k d ≤ (if k - 1 - d < M then 1 else 0) + wt d :=
    fun d _ ↦ by
      rw [runWt]; change (if _ < M then 1 else wt d) ≤ _; split_ifs <;> linarith [hwt_nn d]
  have hhead : (∑ d ∈ Finset.range k, if k - 1 - d < M then (1 : ℝ) else 0) ≤ (M : ℝ) := by
    rw [Finset.sum_range_reflect (fun m ↦ if m < M then (1 : ℝ) else 0) k, ← Finset.sum_filter]
    exact (Finset.sum_le_sum_of_subset_of_nonneg (s := (Finset.range k).filter (· < M))
      (t := Finset.range M) (fun m hm ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hm).2)
      fun _ _ _ ↦ zero_le_one).trans_eq (by simp)
  have hgeom : ∀ n : ℕ, (∑ j ∈ Finset.range n, (1 / 2 : ℝ) ^ j) = 2 - 2 * (1 / 2 : ℝ) ^ n :=
    Nat.rec (by simp) fun n ih ↦ by rw [Finset.sum_range_succ, ih, pow_succ]; ring
  have hwt1 : (∑ d ∈ Finset.range r, wt d) = (r : ℝ) := by
    rw [Finset.sum_congr rfl fun d hd ↦
      (ite_eq_left (Finset.mem_range.mp hd) : wt d = 1)]
    simp
  have hwt2 : (∑ j ∈ Finset.range k, wt (r + j)) = ∑ j ∈ Finset.range k, (1 / 2 : ℝ) ^ j :=
    Finset.sum_congr rfl fun j _ ↦ by
      dsimp [wt]; rw [ite_eq_right (by omega), Nat.add_sub_cancel_left]
  have htail : (∑ d ∈ Finset.range k, wt d) ≤ (r : ℝ) + 2 := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_add_left k r))
      fun d _ _ ↦ hwt_nn d).trans ?_
    rw [Finset.sum_range_add wt r k, hwt1, hwt2, hgeom k]
    linarith [show (0 : ℝ) ≤ 2 * (1 / 2 : ℝ) ^ k by positivity]
  linarith [(Finset.sum_le_sum hpt).trans_eq Finset.sum_add_distrib,
    show (M : ℝ) + ((r : ℝ) + 2) + 1 = 3 * (w.length : ℝ) by
      exact_mod_cast (show M + (r + 2) + 1 = 3 * w.length by omega)]
private def runStep (b : Bool) (m t : ℕ) : ℕ := if b then 2 ^ m * t else 2 ^ m * t + (2 ^ m - 1)
private lemma runStep_succ (b : Bool) (m t : ℕ) :
    runStep b (m + 1) t = 2 * runStep b m t + (!b).toNat := by
  have := Nat.one_le_two_pow (n := m); cases b <;> simp only [runStep, Bool.false_eq_true,
    Bool.not_false, Bool.not_true, Bool.toNat_true, Bool.toNat_false, ↓reduceIte] <;>
    rw [show 2 ^ (m + 1) = 2 * 2 ^ m from pow_succ' 2 m, mul_assoc] <;> omega
private lemma runStep_div_mod (b : Bool) (m t : ℕ) :
    runStep b (m + 1) t / 2 = runStep b m t ∧ runStep b (m + 1) t % 2 = (!b).toNat := by
  rw [runStep_succ]; cases b <;> simp [Bool.toNat]; omega
private lemma runStep_div (b : Bool) {k r : ℕ} (hr : r ≤ k) (t : ℕ) :
    runStep b k t / 2 ^ r = runStep b (k - r) t := by
  induction r with
  | zero => simp
  | succ r ih => rw [pow_succ, ← Nat.div_div_eq_div_mul, ih (by omega),
      show k - r = (k - (r + 1)) + 1 by omega, (runStep_div_mod b _ t).1]
private lemma errPair_run_le {w : List Bool} (hw : 2 ≤ w.length) (b : Bool) (t k : ℕ) {θ₀ : ℝ}
    (hθ₀ : 0 < θ₀) {θ : ℝ} (hθ : θ ∈ Set.Icc (-θ₀) θ₀) :
    vecInfNorm (errPair w (runStep b k t) θ) ≤ vecInfNorm (errPair w t θ) +
      (2 * (w.length : ℝ) - 1) * orderThreeConst 3 19 θ₀ * |θ| ^ 3 := by
  let r := runStep b k t; have h0 : runStep b 0 t = t := by cases b <;> simp [runStep]
  change vecInfNorm (errPair w r θ) ≤ _
  rw [errPair_unroll hw r k θ, runStep_div b le_rfl t, Nat.sub_self, h0]
  have hhom := (vecInfNorm_mulVec_le (charLambdaProd w r k θ) (errPair w t θ)).trans
    ((mul_le_mul_of_nonneg_right (lamProd_le hw _ k θ) (vecInfNorm_nonneg _)).trans_eq (one_mul _))
  set B := orderThreeConst 2 12 θ₀ * |θ| ^ 3
  have hB_nn : 0 ≤ B := mul_nonneg (orderThreeConst_nonneg hθ₀.le) (by positivity)
  let f (d : ℕ) := charLambdaProd w r d θ *ᵥ stepPair w (r / 2 ^ d) θ
  have hterm : ∀ d ∈ Finset.range k, vecInfNorm (f d) ≤ runWt w k d * B := fun d hd ↦ by
    dsimp only [f, r]; have hd_lt := Finset.mem_range.mp hd; rw [runStep_div b hd_lt.le t]
    by_cases h1 : k - 1 - d < 2 * w.length - 2 ∨ d < w.length - 1
    · rw [show runWt w k d = 1 by rcases h1 with h | h <;> simp [runWt, h], one_mul]
      refine (vecInfNorm_mulVec_le _ _).trans ((mul_le_mul_of_nonneg_right (lamProd_le hw _ d θ)
        (vecInfNorm_nonneg _)).trans ((one_mul _).le.trans ?_))
      rw [stepPair_eq, vecInfNorm_le_iff hB_nn]
      rintro (j | j) <;> exact (norm_le_vecInfNorm _ j).trans (stepVec_le hw _ hθ₀ hθ)
    · have hge1 : ¬ (k - 1 - d < 2 * w.length - 2) := fun h ↦ h1 (Or.inl h)
      have hge2 : ¬ (d < w.length - 1) := fun h ↦ h1 (Or.inr h)
      rw [runWt, ite_eq_right hge1, ite_eq_right hge2]
      have hh : 2 * w.length - 1 ≤ k - d := by omega
      let rk := runStep b (k - d) t; let s := if b then rk + 1 else rk
      have hpair : stepPair w rk θ = halfVec b (stepVec w s θ) := by
        rw [stepPair_eq]; cases b
        · have hsucc : rk + 1 = 2 ^ (k - d) * (t + 1) := by
            dsimp [rk, runStep]; have := Nat.one_le_two_pow (n := k - d); rw [mul_add, mul_one]
            omega
          simp only [halfVec, s, Bool.false_eq_true, ↓reduceIte, hsucc, stepVec_pow hw (t + 1) hh θ]
        · simp only [halfVec, s, rk, runStep, ↓reduceIte, stepVec_pow hw t hh θ]
      have hpar : ∀ q < d, (runStep b k t / 2 ^ q) % 2 = (!b).toNat := fun q hq ↦ by
        rw [runStep_div b (hq.trans hd_lt).le t, show k - q = (k - 1 - q) + 1 by omega]
        exact (runStep_div_mod b _ t).2
      change vecInfNorm (charLambdaProd w (runStep b k t) d θ *ᵥ stepPair w rk θ) ≤ _; rw [hpair]
      exact (lamProd_half_le hw b _ (Nat.le_of_not_lt hge2) hpar θ _).trans
        (mul_le_mul_of_nonneg_left (stepVec_le hw s hθ₀ hθ) (by positivity))
  have hsum_le : vecInfNorm (∑ d ∈ Finset.range k, f d) ≤ (3 * (w.length : ℝ) - 1) * B := by
    refine (vecInfNorm_sum_le _ _).trans ((Finset.sum_le_sum hterm).trans ?_); rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (sum_runWt_le hw k) hB_nn
  have hw_real : (2 : ℝ) ≤ (w.length : ℝ) := mod_cast hw
  have hconst : (3 * (w.length : ℝ) - 1) * orderThreeConst 2 12 θ₀ ≤
      (2 * (w.length : ℝ) - 1) * orderThreeConst 3 19 θ₀ := by
    nlinarith [orderThreeConst_two_twelve_le hθ₀.le,
      orderThreeConst_nonneg (a := 2) (b := 12) hθ₀.le]
  have hB_le := mul_le_mul_of_nonneg_right hconst (by positivity : 0 ≤ |θ| ^ 3)
  exact (vecInfNorm_add_le _ _).trans (add_le_add hhom (hsum_le.trans (by dsimp [B]; linarith)))

/-! ### 4. Base case `t = 1`, Lemma 7.2, and Proposition B -/
private lemma err_bitCompl {w : List Bool} (hw : 2 ≤ w.length) (t : ℕ) {j : ℕ}
    (hj : j < 2 ^ (w.length - 1)) (θ : ℝ) : condCharFunApproxErr w t j θ =
      condCharFunApproxErr w.bitCompl t
        ((2 ^ (w.length - 1) - (j + t + 1) % 2 ^ (w.length - 1)) % 2 ^ (w.length - 1)) (-θ) := by
  have hdens := condBlockDiffDensity_bitCompl hw t hj
  set j' := (2 ^ (w.length - 1) - (j + t + 1) % 2 ^ (w.length - 1)) % 2 ^ (w.length - 1)
  have hchar : condCharFun w t j θ = condCharFun w.bitCompl t j' (-θ) := by
    rw [condCharFun_def, condCharFun_def, ← (Equiv.neg ℤ).tsum_eq]
    exact tsum_congr fun k ↦ by simp [hdens, Equiv.neg_apply, mul_neg]
  have hmean : condMean w t j = -condMean w.bitCompl t j' := by
    rw [condMean_def, condMean_def, ← (Equiv.neg ℤ).tsum_eq, ← tsum_neg]
    exact tsum_congr fun k ↦ by simp [hdens, Equiv.neg_apply]
  have hsec : condSecondMoment w t j = condSecondMoment w.bitCompl t j' := by
    rw [condSecondMoment_def, condSecondMoment_def, ← (Equiv.neg ℤ).tsum_eq]
    exact tsum_congr fun k ↦ by simp [hdens, Equiv.neg_apply]
  rw [condCharFunApproxErr_def, condCharFunApproxErr_def, hchar, condGaussianCharFun_def,
    condGaussianCharFun_def, condVar_def, condVar_def, hmean, hsec]; congr 2; push_cast; ring
private lemma pow_odd {t : ℕ} (ht : 1 ≤ t) : ∃ k u : ℕ, t = 2 ^ k * u ∧ u % 2 = 1 := by
  induction t using Nat.strongRecOn with | ind t ih =>
    rcases Nat.mod_two_eq_zero_or_one t with h0 | h1
    · obtain ⟨k, u, hku, hu⟩ := ih (t / 2) (by omega) (by omega)
      exact ⟨k + 1, u, by rw [pow_succ', mul_assoc, ← hku]; omega, hu⟩
    · exact ⟨0, t, by simp, h1⟩
private lemma trail_ones (n : ℕ) : ∃ s q : ℕ, n = 2 ^ (s + 1) * q + (2 ^ s - 1) := by
  obtain ⟨s, u, hsu, _⟩ := pow_odd (Nat.succ_le_succ (Nat.zero_le n)); refine ⟨s, u / 2, ?_⟩
  have := Nat.one_le_two_pow (n := s)
  rw [show u = 2 * (u / 2) + 1 by omega,
    show 2 ^ s * (2 * (u / 2) + 1) = 2 ^ (s + 1) * (u / 2) + 2 ^ s by rw [pow_succ]; ring] at hsu
  omega
private lemma not_pow_dvd_odd {a b q : ℕ} (hab : a < b) : ¬ (2 ^ b ∣ 2 ^ a * (2 * q + 1)) := by
  intro hdvd
  rw [show b = a + (b - a) by omega, pow_add] at hdvd
  have : 2 ∣ 2 * q + 1 :=
    (dvd_pow_self 2 (by omega : b - a ≠ 0)).trans
      (Nat.dvd_of_mul_dvd_mul_left (Nat.two_pow_pos a) hdvd)
  omega
private lemma abs_diff_one_le {w : List Bool} (hw : 2 ≤ w.length) (heven : binWordVal w % 2 = 0)
    (n : ℕ) (hcase : binWordVal w ≠ 0 ∨ n % 2 ^ (w.length - 1) < 2 ^ (w.length - 1) - 1) :
    |blockDiff w 1 n| ≤ 1 := by
  classical
  obtain ⟨s, q, rfl⟩ := trail_ones n
  have hodd_ne (m : ℕ) (hm : m % 2 = 1) : m % 2 ^ w.length ≠ binWordVal w := fun heq ↦ by
    have hmod2 := congrArg (· % 2) heq
    rw [Nat.mod_mod_of_dvd m (dvd_pow_self 2 (by omega)), hm, heven] at hmod2; omega
  let P (d : ℕ) : Prop := (2 ^ d * (2 * q + 1)) % 2 ^ w.length = binWordVal w
  let x (t : ℕ) : ℕ := 2 ^ (t + 1) * q + (2 ^ t - 1)
  have hx1 (t : ℕ) : x t + 1 = 2 ^ t * (2 * q + 1) := by
    dsimp [x]; rw [Nat.add_assoc, Nat.sub_add_cancel Nat.one_le_two_pow, pow_succ]; ring
  have hind (t : ℕ) : (∀ a b, 1 ≤ a → a < b → b ≤ t → ¬ (P a ∧ P b)) → -1 ≤ blockDiff w 1 (x t) ∧
      blockDiff w 1 (x t) ≤ if ∃ d, 1 ≤ d ∧ d ≤ t ∧ P d then 1 else 0 := by
    induction t with
    | zero =>
      intro _; dsimp only [x]; simp only [zero_add, pow_one, pow_zero, Nat.sub_self, add_zero]
      rw [blockDiff_recurrence hw 1 (2 * q), show 1 / 2 + (1 * (2 * q)) % 2 = 0 by omega,
        blockDiff_zero_left, zero_add, stepPhi_eq_indicator_sub,
        ite_eq_right (hodd_ne (2 * q + 1) (by omega)), zero_sub]; split_ifs <;> omega
    | succ t ih =>
      intro huniq; have := Nat.one_le_two_pow (n := t)
      obtain ⟨ih_lo, ih_hi⟩ := ih (fun a b ha hab hbt ↦ huniq a b ha hab (by omega))
      rw [show x (t + 1) = 2 * x t + 1 by
          dsimp [x]; rw [pow_succ' (2 : ℕ) (t + 1), pow_succ' (2 : ℕ) t, mul_assoc]; omega,
        blockDiff_recurrence hw 1 (2 * x t + 1), show 1 / 2 + (1 * (2 * x t + 1)) % 2 = 1 by omega,
        show (2 * x t + 1) / 2 = x t by omega, stepPhi_eq_indicator_sub,
        ite_eq_right (hodd_ne (2 * x t + 1) (by omega)), sub_zero,
        show 2 * x t + 1 + 1 = 2 ^ (t + 1) * (2 * q + 1) by
          rw [show 2 * x t + 1 + 1 = 2 * (x t + 1) by omega, hx1 t, pow_succ', mul_assoc]]
      by_cases ht1 : P (t + 1)
      · rw [ite_eq_right (fun ⟨d, hd1, _, hPd⟩ ↦ huniq d (t + 1) hd1 (by omega) le_rfl ⟨hPd, ht1⟩)]
          at ih_hi; rw [ite_eq_left ht1, ite_eq_left ⟨t + 1, by omega, le_rfl, ht1⟩]; omega
      · rw [ite_eq_right ht1, add_zero]; refine ⟨ih_lo, ih_hi.trans ?_⟩; split_ifs with h1 h2 <;>
          [omega; (obtain ⟨d, hd1, hdt, hp⟩ := h1; exact (h2 ⟨d, hd1, by omega, hp⟩).elim);
           omega; omega]
  suffices huniq : ∀ a b, 1 ≤ a → a < b → b ≤ s → ¬ (P a ∧ P b) by
    obtain ⟨hlo, hhi⟩ := hind s huniq; rw [abs_le]; exact ⟨hlo, hhi.trans (by split_ifs <;> omega)⟩
  intro a b _ hab hbs ⟨haP, hbP⟩; by_cases hbw : binWordVal w = 0
  · have hmod := hcase.resolve_left (not_not.mpr hbw); have hs_lt : s < w.length - 1 := by
      by_contra! hge; set M := 2 ^ (w.length - 1)
      have : 0 < M := Nat.two_pow_pos _; have := Nat.one_le_two_pow (n := s)
      have hdvd : M ∣ x s + 1 := by rw [hx1 s]; exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 hge) _
      have h0 : (x s % M + 1) % M = 0 := by rw [Nat.mod_add_mod, Nat.mod_eq_zero_of_dvd hdvd]
      rw [Nat.mod_eq_of_lt (by dsimp [x]; omega : x s % M + 1 < M)] at h0; omega
    exact not_pow_dvd_odd (by omega : a < w.length) (Nat.dvd_of_mod_eq_zero (haP.trans hbw))
  · have hb_lt : b < w.length := by by_contra! hge; exact hbw ((Nat.mod_eq_zero_of_dvd
      (dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 hge) _)).symm.trans hbP).symm
    have hm := congrArg (· % 2 ^ b) (haP.trans hbP.symm)
    rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hb_lt.le),
      Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hb_lt.le), Nat.mul_mod_right] at hm
    exact not_pow_dvd_odd hab (Nat.dvd_of_mod_eq_zero hm)
private lemma tsum_3pt {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    (g : ℤ → E) (hg : ∀ k ∉ ({-1, 0, 1} : Finset ℤ), g k = 0) :
    (∑' k : ℤ, g k) = g (-1) + g 0 + g 1 := by
  rw [tsum_eq_sum hg, show ({-1, 0, 1} : Finset ℤ) = insert (-1) (insert 0 {1}) from rfl,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton, add_assoc]
private noncomputable def quadPoly (w : List Bool) (t j : ℕ) (θ : ℝ) : ℂ :=
  1 + Complex.I * (condMean w t j : ℂ) * (θ : ℂ) -
    ((condSecondMoment w t j / 2 : ℝ) : ℂ) * (θ : ℂ) ^ 2
private lemma expI_cGauss (w : List Bool) (t j : ℕ) (φ θ : ℝ) : expI (φ * θ) *
    condGaussianCharFun w t j θ = qPoly (condMean w t j + φ) (-condVar w t j / 2) θ +
      expQuadRem3 (condMean w t j + φ) (-condVar w t j / 2) θ := by
  rw [expI_def, condGaussianCharFun_def, ← Complex.exp_add, ← exp_qPoly]; congr 1; push_cast; ring
private lemma cGauss_quad (w : List Bool) (t j : ℕ) (θ : ℝ) : condGaussianCharFun w t j θ =
    quadPoly w t j θ + expQuadRem3 (condMean w t j) (-condVar w t j / 2) θ := by
  have h := expI_cGauss w t j 0 θ; simp only [zero_mul, expI_zero, one_mul, add_zero] at h
  rw [h, quadPoly, qPoly, condVar_def]; push_cast; ring
private lemma expI_eq_quad (s θ : ℝ) (hs : s ^ 2 = 1) :
    expI (s * θ) = 1 + Complex.I * (s : ℂ) * (θ : ℂ) - (θ : ℂ) ^ 2 / 2 + expQuadRem3 s 0 θ := by
  rw [expI_def, show Complex.I * ((s * θ : ℝ) : ℂ) = Complex.I * (s : ℂ) * (θ : ℂ) +
    ((0 : ℝ) : ℂ) * (θ : ℂ) ^ 2 by push_cast; ring, exp_qPoly, qPoly, hs]; push_cast; ring
private lemma approx_3pt {w : List Bool} (hw : 2 ≤ w.length) (j : ℕ)
    (hsupp : ∀ m : ℕ, |blockDiff w 1 (2 ^ (w.length - 1) * m + j)| ≤ 1) {θ₀ : ℝ} (hθ₀ : 0 < θ₀)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (-θ₀) θ₀) : condSecondMoment w 1 j ≤ 1 ∧
      ‖condCharFun w 1 j θ - quadPoly w 1 j θ‖ ≤ orderThreeConst 1 0 θ₀ * |θ| ^ 3 := by
  let p := condBlockDiffDensity w 1 j; have hnn := condBlockDiffDensity_nonneg w 1 j
  have hzero : ∀ k ∉ ({-1, 0, 1} : Finset ℤ), condBlockDiffDensity w 1 j k = 0 := fun k hk ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    have hempty : condBlockDiffSet w 1 j k = ∅ := by
      ext m; simp only [mem_condBlockDiffSet, Set.mem_empty_iff_false, iff_false]
      intro hm; have habs := hsupp m; rw [hm, abs_le] at habs; omega
    rw [condBlockDiffDensity_def, hempty]; simp
  have hsum1 : p (-1) + p 0 + p 1 = 1 :=
    (tsum_3pt p hzero).symm.trans (tsum_condBlockDiffDensity hw 1 j)
  have hchar : condCharFun w 1 j θ =
      (p (-1) : ℂ) * expI ((-1 : ℝ) * θ) + (p 0 : ℂ) + (p 1 : ℂ) * expI ((1 : ℝ) * θ) := by
    rw [condCharFun_def, tsum_3pt _ (fun k hk ↦ by rw [hzero k hk, Complex.ofReal_zero, zero_mul])]
    simp only [Int.cast_neg, Int.cast_one, Int.cast_zero, zero_mul, expI_zero, mul_one]; rfl
  have hmean : condMean w 1 j = -p (-1) + p 1 := by
    rw [condMean_def, tsum_3pt _ (fun k hk ↦ by rw [hzero k hk, mul_zero])]
    dsimp [p]; ring
  have hsec : condSecondMoment w 1 j = p (-1) + p 1 := by
    rw [condSecondMoment_def, tsum_3pt _ (fun k hk ↦ by rw [hzero k hk, mul_zero])]
    dsimp [p]; ring
  refine ⟨by rw [hsec]; linarith [hnn 0], ?_⟩
  have hdiff : condCharFun w 1 j θ - quadPoly w 1 j θ =
      (p (-1) : ℂ) * expQuadRem3 (-1) 0 θ + (p 1 : ℂ) * expQuadRem3 1 0 θ := by
    rw [hchar, expI_eq_quad (-1) θ (by norm_num), expI_eq_quad 1 θ (by norm_num), quadPoly, hmean,
      hsec, show p 0 = 1 - p (-1) - p 1 by linarith]; push_cast; ring
  have hr1 := rem3_le (by norm_num : |(-1 : ℝ)| ≤ 1) (by norm_num : |(0 : ℝ)| ≤ 0) hθ₀ hθ
  have hr2 := rem3_le (by norm_num : |(1 : ℝ)| ≤ 1) (by norm_num : |(0 : ℝ)| ≤ 0) hθ₀ hθ
  have htri : ‖condCharFun w 1 j θ - quadPoly w 1 j θ‖ ≤
      p (-1) * ‖expQuadRem3 (-1) 0 θ‖ + p 1 * ‖expQuadRem3 1 0 θ‖ := by
    rw [hdiff]; refine (norm_add_le _ _).trans (by rw [norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (hnn (-1)), norm_mul, Complex.norm_real, Real.norm_of_nonneg (hnn 1)])
  have hp_prod := mul_le_mul_of_nonneg_right (by linarith [hnn 0] : p (-1) + p 1 ≤ 1)
    (mul_nonneg (orderThreeConst_nonneg (a := 1) (b := 0) hθ₀.le) (by positivity : 0 ≤ |θ| ^ 3))
  linarith [mul_le_mul_of_nonneg_left hr1 (hnn (-1)), mul_le_mul_of_nonneg_left hr2 (hnn 1)]
private lemma base_const_le {θ₀ : ℝ} (hθ₀ : 0 ≤ θ₀) :
    orderThreeConst 1 0 θ₀ + 2 * orderThreeConst 1 2 θ₀ + orderThreeConst 2 2 θ₀ ≤
      orderThreeConst 3 19 θ₀ := by
  have h10 := orderThreeConst_mono (by norm_num : |(1 : ℝ)| ≤ 1) (by norm_num : |(0 : ℝ)| ≤ 2) hθ₀
  suffices 3 * orderThreeConst 1 2 θ₀ + orderThreeConst 2 2 θ₀ ≤ orderThreeConst 3 19 θ₀ by linarith
  rw [orderThreeConst_def, orderThreeConst_def, orderThreeConst_def]; norm_num
  have hpoly : 3 * ((1 + 2 * θ₀) ^ 3 / 6) + (2 + 2 * θ₀) ^ 3 / 6 ≤ (3 + 19 * θ₀) ^ 3 / 6 := by
    have : (3 + 19 * θ₀) ^ 3 / 6 - (3 * ((1 + 2 * θ₀) ^ 3 / 6) + (2 + 2 * θ₀) ^ 3 / 6) =
        8 / 3 + 157 / 2 * θ₀ + 1063 / 2 * θ₀ ^ 2 + 6827 / 6 * θ₀ ^ 3 := by ring
    linarith [show 0 ≤ 8 / 3 + 157 / 2 * θ₀ + 1063 / 2 * θ₀ ^ 2 + 6827 / 6 * θ₀ ^ 3 by positivity]
  linarith [mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith :
      θ₀ + 2 * θ₀ ^ 2 ≤ 3 * θ₀ + 19 * θ₀ ^ 2)) (by positivity : 0 ≤ (1 + 2 * θ₀) ^ 3 / 6),
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith :
      2 * θ₀ + 2 * θ₀ ^ 2 ≤ 3 * θ₀ + 19 * θ₀ ^ 2)) (by positivity : 0 ≤ (2 + 2 * θ₀) ^ 3 / 6),
    mul_le_mul_of_nonneg_right hpoly (Real.exp_nonneg (3 * θ₀ + 19 * θ₀ ^ 2))]
private lemma err1_last {w : List Bool} (hw : 2 ≤ w.length)
    (hw0 : w = List.replicate w.length false) {θ₀ : ℝ} (hθ₀ : 0 < θ₀) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (-θ₀) θ₀) :
    ‖condCharFunApproxErr w 1 (2 ^ (w.length - 1) - 1) θ‖ ≤ orderThreeConst 3 19 θ₀ * |θ| ^ 3 := by
  set M := 2 ^ (w.length - 1); set N := 2 ^ w.length; set j := M - 1
  set j' := 2 ^ (w.length - 2) - 1; have : 1 ≤ 2 ^ (w.length - 2) := Nat.one_le_two_pow
  have : M = 2 * 2 ^ (w.length - 2) := by
    rw [← pow_succ', show w.length - 2 + 1 = w.length - 1 by omega]
  have : N = 2 * M := by rw [← pow_succ', show w.length - 1 + 1 = w.length by omega]
  obtain ⟨hj_shift, hj_div, hj_add⟩ : 1 / 2 + (1 * j) % 2 = 1 ∧ j / 2 = j' ∧
      j' + 2 ^ (w.length - 2) = j := ⟨by omega, by omega, by omega⟩
  have hbw : binWordVal w = 0 := by rw [hw0, binWordVal_replicate_false]
  have hφ1 : stepPhi w 1 j = 0 := by
    rw [stepPhi_eq_indicator_sub, hbw, show j + 1 = M by omega, Nat.mod_eq_of_lt (by omega : M < N),
      Nat.mod_eq_of_lt (by omega : j < N)]; simp [show M ≠ 0 by omega, show j ≠ 0 by omega]
  have hφ2 : stepPhi w 1 (M + j) = 1 := by
    rw [stepPhi_eq_indicator_sub, hbw, show M + j = N - 1 by omega,
      show (N - 1 + 1) % N = 0 by rw [Nat.sub_add_cancel (by omega), Nat.mod_self],
      Nat.mod_eq_of_lt (by omega : N - 1 < N)]; simp [show N - 1 ≠ 0 by omega]
  have hchar_rec : (2 - expI θ) * condCharFun w 1 j θ = condCharFun w 1 j' θ := by
    have h := condCharFun_recurrence hw 1 j θ; rw [hj_shift, hj_div, hj_add, hφ1, hφ2] at h
    simp only [Int.cast_zero, zero_mul, expI_zero, mul_one, Int.cast_one, one_mul] at h
    linear_combination 2 * h
  have hm_rec : condMean w 1 j = condMean w 1 j' + 1 := by
    have h := condMean_recurrence hw 1 j; rw [hj_shift, hj_div, hj_add, hφ1, hφ2] at h
    push_cast at h; linarith
  have hv_rec : condSecondMoment w 1 j = condSecondMoment w 1 j' + 2 * condMean w 1 j + 1 := by
    have h := condSecondMoment_recurrence hw 1 j; rw [hj_shift, hj_div, hj_add, hφ1, hφ2] at h
    push_cast at h; linarith
  obtain ⟨hsec'_le, hq'_le⟩ := approx_3pt hw j' (fun m ↦ abs_diff_one_le hw (by simp [hbw]) _ <|
    Or.inr <| by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]; omega) hθ₀ hθ
  let μ := condMean w 1 j; let b := -condVar w 1 j / 2; have hg_eq := cGauss_quad w 1 j θ
  have hexp_mul : expI θ * condGaussianCharFun w 1 j θ =
      qPoly (μ + 1) b θ + expQuadRem3 (μ + 1) b θ := by simpa [one_mul] using expI_cGauss w 1 j 1 θ
  have hpoly0 : quadPoly w 1 j' θ - 2 * quadPoly w 1 j θ + qPoly (μ + 1) b θ = 0 := by
    dsimp [μ, b]; rw [quadPoly, quadPoly, qPoly, condVar_def, hv_rec, hm_rec]; push_cast; ring
  have hident : (2 - expI θ) * condCharFunApproxErr w 1 j θ = (condCharFun w 1 j' θ -
      quadPoly w 1 j' θ) - 2 * expQuadRem3 μ b θ + expQuadRem3 (μ + 1) b θ := by
    rw [condCharFunApproxErr_def]; dsimp only [μ, b] at hg_eq hexp_mul hpoly0 ⊢
    linear_combination hchar_rec - 2 * hg_eq + hexp_mul + hpoly0
  have hdenom : 1 ≤ ‖(2 : ℂ) - expI θ‖ := by
    have htri := norm_add_le ((2 : ℂ) - expI θ) (expI θ)
    rw [sub_add_cancel, Complex.norm_ofNat, norm_expI] at htri; linarith
  have hm_le : |μ| ≤ 1 := abs_mean_le hw 1 j
  have hm1_le : |μ + 1| ≤ 2 := by rw [abs_le] at hm_le ⊢; constructor <;> linarith
  have hu_le : |b| ≤ 2 := by
    have := condVar_nonneg hw 1 j; have : condVar w 1 j ≤ 3 := by
      rw [condVar_def, hv_rec, hm_rec]; nlinarith [hsec'_le, sq_nonneg (condMean w 1 j')]
    dsimp [b]; rw [abs_le]; constructor <;> linarith
  have hprod_norm : ‖(2 - expI θ) * condCharFunApproxErr w 1 j θ‖ ≤
      (orderThreeConst 1 0 θ₀ + 2 * orderThreeConst 1 2 θ₀ + orderThreeConst 2 2 θ₀) * |θ| ^ 3 := by
    rw [hident]; refine ((norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)).trans ?_
    rw [norm_mul, Complex.norm_ofNat]
    linarith [rem3_le hm_le hu_le hθ₀ hθ, rem3_le hm1_le hu_le hθ₀ hθ]
  exact (le_mul_of_one_le_left (norm_nonneg _) hdenom).trans ((norm_mul _ _).symm.le.trans
    (hprod_norm.trans (mul_le_mul_of_nonneg_right (base_const_le hθ₀.le) (by positivity))))
private lemma err1_even {w : List Bool} (hw : 2 ≤ w.length) (heven : binWordVal w % 2 = 0) {j : ℕ}
    (hj : j < 2 ^ (w.length - 1)) {θ₀ : ℝ} (hθ₀ : 0 < θ₀) {θ : ℝ} (hθ : θ ∈ Set.Icc (-θ₀) θ₀) :
    ‖condCharFunApproxErr w 1 j θ‖ ≤ orderThreeConst 3 19 θ₀ * |θ| ^ 3 := by
  by_cases hlast : w = List.replicate w.length false ∧ j = 2 ^ (w.length - 1) - 1
  · rw [hlast.2]; exact err1_last hw hlast.1 hθ₀ hθ
  · have hsupp (m : ℕ) : |blockDiff w 1 (2 ^ (w.length - 1) * m + j)| ≤ 1 := by
      refine abs_diff_one_le hw heven _ ?_; by_cases hw0 : w = List.replicate w.length false
      · right; have : j ≠ 2 ^ (w.length - 1) - 1 := fun hj_eq ↦ hlast ⟨hw0, hj_eq⟩
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hj]; omega
      · left; intro hbw0; apply hw0
        rw [← binWordVal_inj_of_length_eq (List.length_replicate.symm)]; simpa using hbw0
    obtain ⟨hsec_le, hq_le⟩ := approx_3pt hw j hsupp hθ₀ hθ
    have hu_le : |-condVar w 1 j / 2| ≤ 2 := abs_le.mpr
      ⟨by linarith [condVar_le_condSecondMoment w 1 j], by linarith [condVar_nonneg hw 1 j]⟩
    have hrem := rem3_le (abs_mean_le hw 1 j) hu_le hθ₀ hθ
    have hc_le : orderThreeConst 1 0 θ₀ + orderThreeConst 1 2 θ₀ ≤ orderThreeConst 3 19 θ₀ := by
      linarith [base_const_le hθ₀.le, orderThreeConst_nonneg (a := 1) (b := 2) hθ₀.le,
        orderThreeConst_nonneg (a := 2) (b := 2) hθ₀.le]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hc_le (by positivity))
    rw [show condCharFunApproxErr w 1 j θ = (condCharFun w 1 j θ - quadPoly w 1 j θ) -
        expQuadRem3 (condMean w 1 j) (-condVar w 1 j / 2) θ by
      rw [condCharFunApproxErr_def, cGauss_quad]; ring]
    linarith [norm_sub_le (condCharFun w 1 j θ - quadPoly w 1 j θ)
      (expQuadRem3 (condMean w 1 j) (-condVar w 1 j / 2) θ)]
private lemma errVec1_le {w : List Bool} (hw : 2 ≤ w.length) {θ₀ : ℝ} (hθ₀ : 0 < θ₀) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (-θ₀) θ₀) :
    vecInfNorm (condCharFunApproxErrVec w 1 θ) ≤ orderThreeConst 3 19 θ₀ * |θ| ^ 3 := by
  rw [vecInfNorm_le_iff (mul_nonneg (orderThreeConst_nonneg hθ₀.le) (by positivity))]
  intro j; rw [condCharFunApproxErrVec_apply]
  rcases Nat.mod_two_eq_zero_or_one (binWordVal w) with heven | hodd
  · exact err1_even hw heven j.2 hθ₀ hθ
  · rw [err_bitCompl hw 1 j.2 θ]
    have hwc_even : binWordVal (List.bitCompl w) % 2 = 0 := by
      rw [binWordVal_bitCompl]; have := binWordVal_lt_two_pow w
      have : 2 ^ w.length = 2 * 2 ^ (w.length - 1) := by
        rw [← pow_succ', show w.length - 1 + 1 = w.length by omega]
      omega
    have hj' : (2 ^ (w.length - 1) - (j.1 + 1 + 1) % 2 ^ (w.length - 1)) % 2 ^ (w.length - 1) <
        2 ^ (w.bitCompl.length - 1) := by
      rw [List.length_bitCompl]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
    have hbd := err1_even (θ := -θ) (by simp [hw]) hwc_even hj' hθ₀
      ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
    rwa [abs_neg] at hbd
private lemma bc01_odd (x : ℕ) : blockCount [false, true] (2 * x + 1) =
    blockCount [false, true] x + if x % 2 = 0 then 1 else 0 := by
  rw [blockCount_recurrence (by decide) (fun h ↦ by nomatch h.1), show (2 * x + 1) / 2 = x by omega]
  exact congrArg (blockCount [false, true] x + ·)
    (if_congr (show (2 * x + 1) % 4 = 1 ↔ x % 2 = 0 by omega) rfl rfl)
private lemma two_run_decomp {s : ℕ} (hs : 1 ≤ s) :
    ∃ k m v : ℕ, 1 ≤ m ∧ v % 2 = 0 ∧ s = 2 ^ k * runStep false m v ∧
      blockCount [false, true] s = blockCount [false, true] v + 1 := by
  obtain ⟨k, u, rfl, hu_odd⟩ := pow_odd hs; obtain ⟨m, q, hq⟩ := trail_ones u
  have hm : 1 ≤ m := by rcases eq_or_ne m 0 with rfl | _ <;> [simp at hq; skip] <;> omega
  have hu_eq : u = runStep false m (2 * q) := by
    simp only [runStep, Bool.false_eq_true, ↓reduceIte]; rw [hq, pow_succ]; ring_nf
  have hpow : ∀ n, blockCount [false, true] (2 ^ n * u) = blockCount [false, true] u :=
    Nat.rec (by simp) fun n ih ↦ by rw [pow_succ', mul_assoc, blockCount_zero_one_two_mul, ih]
  have hrun : ∀ d, blockCount [false, true] (runStep false (d + 1) (2 * q)) =
      blockCount [false, true] (2 * q) + 1 := Nat.rec
    (by rw [runStep_succ, show runStep false 0 (2 * q) = 2 * q by simp [runStep], Bool.not_false,
          Bool.toNat_true, bc01_odd, ite_eq_left (Nat.mul_mod_right 2 q)])
    fun d ih ↦ by
      have hodd : runStep false (d + 1) (2 * q) % 2 ≠ 0 := by
        rw [(runStep_div_mod false d (2 * q)).2]; decide
      rw [runStep_succ false (d + 1), Bool.not_false, Bool.toNat_true, bc01_odd,
        ite_eq_right hodd, add_zero, ih]
  refine ⟨k, m, 2 * q, hm, Nat.mul_mod_right 2 q, congrArg (2 ^ k * ·) hu_eq, ?_⟩
  rw [hpow k, hu_eq, show m = (m - 1) + 1 by omega, hrun]
/-- Uniform `ℓ^∞` bound on the residue-conditioned Gaussian approximation error vector:
for `2 ≤ |w|`, `0 < θ₀`, `t ∈ ℕ`, and `θ ∈ [-θ₀, θ₀]`,
`vecInfNorm (condCharFunApproxErrVec w t θ) ≤ normalApproxVecConst w θ₀ * N^{01}(t) * |θ|^3`. -/
theorem vecInfNorm_condCharFunApproxErrVec_le {w : List Bool} (hw : 2 ≤ w.length) (t : ℕ)
    {θ₀ : ℝ} (hθ₀ : 0 < θ₀) {θ : ℝ} (hθ : θ ∈ Set.Icc (-θ₀) θ₀) :
    vecInfNorm (condCharFunApproxErrVec w t θ) ≤
      normalApproxVecConst w θ₀ * (blockCount [false, true] t : ℝ) * |θ| ^ 3 := by
  rcases eq_or_ne t 0 with rfl | ht0
  · simp [errVec_zero]
  · suffices hpair : ∀ s : ℕ, 1 ≤ s → vecInfNorm (errPair w s θ) ≤
        normalApproxVecConst w θ₀ * (blockCount [false, true] s : ℝ) * |θ| ^ 3 by
      exact le_trans ((vecInfNorm_le_iff (vecInfNorm_nonneg _)).mpr fun j ↦
        norm_le_vecInfNorm (errPair w t θ) (Sum.inl j)) (hpair t (Nat.one_le_iff_ne_zero.mpr ht0))
    intro s hs; induction s using Nat.strongRecOn with | ind s ih =>
      set K₂ := orderThreeConst 3 19 θ₀; set B := K₂ * |θ| ^ 3
      have hB : 0 ≤ B := mul_nonneg (orderThreeConst_nonneg hθ₀.le) (by positivity)
      obtain ⟨k, m, v, hm_pos, _, rfl, hN_eq⟩ := two_run_decomp hs
      have hstep0 := errPair_run_le hw true (runStep false m v) k hθ₀ hθ
      have hstep1 := errPair_run_le hw false v m hθ₀ hθ
      have hv_bd : vecInfNorm (errPair w v θ) ≤
          ((4 * (w.length : ℝ) - 1) * (blockCount [false, true] v : ℝ) + 1) * B := by
        rcases eq_or_ne v 0 with rfl | hv0
        · rw [blockCount_zero_one_zero, Nat.cast_zero, mul_zero, zero_add, one_mul,
            vecInfNorm_le_iff hB]; rintro (j | j)
          · simpa [errPair, charLambdaVec_def, gaussPair, charFunVec_zero, condGaussianCharFun_def,
              condMean_zero, condVar_zero] using hB
          · exact (norm_le_vecInfNorm (condCharFunApproxErrVec w 1 θ) j).trans
              (errVec1_le hw hθ₀ hθ)
        · have h2m := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by omega) hm_pos)
          have hv_u : v < runStep false m v := by
            simp only [runStep, Bool.false_eq_true, ↓reduceIte]
            have := Nat.mul_le_mul_right v h2m; omega
          have hv_lt : v < 2 ^ k * runStep false m v :=
            lt_of_lt_of_le hv_u (by simpa using Nat.mul_le_mul_right _ Nat.one_le_two_pow)
          have hih := ih v hv_lt (Nat.one_le_iff_ne_zero.mpr hv0)
          rw [normalApproxVecConst_def] at hih; dsimp [B, K₂] at hih hB ⊢; linarith
      rw [hN_eq, Nat.cast_add, Nat.cast_one, normalApproxVecConst_def]
      have hid : ((4 * (w.length : ℝ) - 1) * (blockCount [false, true] v : ℝ) + 1) * B +
          2 * ((2 * (w.length : ℝ) - 1) * K₂ * |θ| ^ 3) =
          (4 * (w.length : ℝ) - 1) * ((blockCount [false, true] v : ℝ) + 1) * K₂ * |θ| ^ 3 := by
        dsimp [B]; ring
      dsimp [runStep, K₂] at *; linarith
/-- Exact cubic-remainder decomposition of the difference between `gaussianCharFun w t θ` and the
average of `condGaussianCharFun w t j θ` over `StateIdx w` when `2 ≤ |w|`. -/
theorem gaussianCharFun_sub_sum_condGaussianCharFun {w : List Bool} (hw : 2 ≤ w.length) (t : ℕ)
    (θ : ℝ) : gaussianCharFun w t θ -
      (1 / (2 : ℂ) ^ (w.length - 1)) * ∑ j : StateIdx w, condGaussianCharFun w t j.1 θ =
      -(gaussianCharFun w t θ / (2 : ℂ) ^ (w.length - 1)) * ∑ j : StateIdx w,
        expQuadRem3 (condMean w t j.1) ((blockVar w t - condVar w t j.1) / 2) θ := by
  have hexp_term (j : StateIdx w) : condGaussianCharFun w t j.1 θ =
      gaussianCharFun w t θ * Complex.exp (Complex.I * (condMean w t j.1 : ℂ) * (θ : ℂ) +
        (((blockVar w t - condVar w t j.1) / 2 : ℝ) : ℂ) * (θ : ℂ) ^ 2) := by
    rw [condGaussianCharFun_def, gaussianCharFun_def, ← Complex.exp_add]; congr 1; push_cast; ring
  have hsum_m : (∑ j : StateIdx w, (condMean w t j.1 : ℂ)) = 0 := by
    simpa [Complex.ofReal_sum] using congrArg Complex.ofReal (sum_condMeanVec_eq_zero hw t)
  have hsum_b : (∑ j : StateIdx w,
      ((((blockVar w t - condVar w t j.1) / 2 - condMean w t j.1 ^ 2 / 2 : ℝ) : ℂ))) = 0 := by
    have hterm (j : StateIdx w) : (blockVar w t - condVar w t j.1) / 2 -
        condMean w t j.1 ^ 2 / 2 = (blockVar w t - condSecondMomentVec w t j) / 2 := by
      rw [condVar_def, condSecondMomentVec_apply]; ring
    exact_mod_cast (show (∑ j : StateIdx w, ((blockVar w t - condVar w t j.1) / 2 -
        condMean w t j.1 ^ 2 / 2)) = 0 by
      simp_rw [hterm, ← Finset.sum_div, Finset.sum_sub_distrib, sum_state_const]
      have hne : (2 : ℝ) ^ (w.length - 1) ≠ 0 := by positivity
      rw [show (∑ j : StateIdx w, condSecondMomentVec w t j) =
          (2 : ℝ) ^ (w.length - 1) * blockVar w t by
        rw [blockVar_eq_sum_condSecondMomentVec hw t]; field_simp [hne]]; ring)
  simp_rw [expQuadRem3_def, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
    ← Finset.mul_sum, hsum_m, hsum_b, mul_zero, zero_mul, add_zero, sum_state_const, mul_one,
    hexp_term, ← Finset.mul_sum]
  have hne : (2 : ℂ) ^ (w.length - 1) ≠ 0 := pow_ne_zero _ (by norm_num); field_simp [hne]; ring
/-- Normal-approximation bound for `charFun w t`: for `2 ≤ |w|`, `0 < θ₀`, `t ∈ ℕ`, and
`θ ∈ [-θ₀, θ₀]`,
`‖charFun w t θ - gaussianCharFun w t θ‖ ≤ normalApproxConst w θ₀ * N^{01}(t) * |θ|^3`. -/
theorem norm_charFun_sub_gaussianCharFun_le {w : List Bool} (hw : 2 ≤ w.length) (t : ℕ) {θ₀ : ℝ}
    (hθ₀ : 0 < θ₀) {θ : ℝ} (hθ : θ ∈ Set.Icc (-θ₀) θ₀) :
    ‖charFun w t θ - gaussianCharFun w t θ‖ ≤
      normalApproxConst w θ₀ * (blockCount [false, true] t : ℝ) * |θ| ^ 3 := by
  rcases eq_or_ne t 0 with rfl | ht0
  · simp [charFun_zero w hw θ, gaussianCharFun_def, blockVar_zero]
  · let c : ℂ := 1 / (2 : ℂ) ^ (w.length - 1); let N : ℝ := blockCount [false, true] t
    let E₁ : ℂ := c * ∑ j : StateIdx w, condCharFunApproxErrVec w t θ j
    let E₂ : ℂ := gaussianCharFun w t θ - c * ∑ j : StateIdx w, condGaussianCharFun w t j.1 θ
    have hsplit : charFun w t θ - gaussianCharFun w t θ = E₁ - E₂ := by
      dsimp only [E₁, E₂, c]; rw [charFun_eq_sum_charFunVec hw t θ]
      simp_rw [condCharFunApproxErrVec_apply, condCharFunApproxErr_def, charFunVec_apply,
        Finset.sum_sub_distrib]; ring
    have hpart1 : ‖E₁‖ ≤ normalApproxVecConst w θ₀ * N * |θ| ^ 3 := by
      dsimp only [E₁, c, N]; rw [norm_mul, norm_div, norm_one, norm_pow, Complex.norm_ofNat]
      have hsum := (norm_sum_le (Finset.univ : Finset (StateIdx w))
        (condCharFunApproxErrVec w t θ)).trans (Finset.sum_le_sum fun j _ ↦ norm_le_vecInfNorm _ j)
      refine ((mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq ?_).trans
        (vecInfNorm_condCharFunApproxErrVec_le hw t hθ₀ hθ)
      rw [sum_state_const]; field_simp [show (2 : ℝ) ^ (w.length - 1) ≠ 0 by positivity]
    set K₂ := orderThreeConst 3 19 θ₀; have hpart2 : ‖E₂‖ ≤ K₂ * N * |θ| ^ 3 := by
      dsimp only [E₂, c, N]; rw [gaussianCharFun_sub_sum_condGaussianCharFun hw t θ, norm_mul,
        norm_neg, norm_div, norm_pow, Complex.norm_ofNat]
      have hterm (j : StateIdx w) : ‖expQuadRem3 (condMean w t j.1)
          ((blockVar w t - condVar w t j.1) / 2) θ‖ ≤ K₂ * |θ| ^ 3 := by
        have hb_le : |(blockVar w t - condVar w t j.1) / 2| ≤ 19 := by
          have hv_diff := abs_le.mp (abs_condSecondMoment_sub_blockVar_le hw t j.1)
          rw [condVar_def]
          exact abs_le.mpr ⟨by linarith [sq_mean_le hw t j.1, sq_nonneg (condMean w t j.1)],
            by linarith [sq_mean_le hw t j.1, sq_nonneg (condMean w t j.1)]⟩
        exact rem3_le ((abs_mean_le hw t j.1).trans (by norm_num)) hb_le hθ₀ hθ
      have hsum := (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ ↦ hterm j).trans_eq
        (sum_state_const w (K₂ * |θ| ^ 3)))
      have hg_div := div_le_div_of_nonneg_right (norm_gaussianCharFun_le_one w t θ)
        (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (w.length - 1))
      obtain ⟨_, _, _, _, _, _, hN_pos⟩ := two_run_decomp (Nat.one_le_iff_ne_zero.mpr ht0)
      have h1_le_N : (1 : ℝ) ≤ (blockCount [false, true] t : ℝ) := mod_cast (by omega : 1 ≤ _)
      refine (mul_le_mul hg_div hsum (norm_nonneg _) (by positivity)).trans ?_
      rw [show (1 / (2 : ℝ) ^ (w.length - 1)) * ((2 : ℝ) ^ (w.length - 1) * (K₂ * |θ| ^ 3)) =
        K₂ * 1 * |θ| ^ 3 by field_simp [show (2 : ℝ) ^ (w.length - 1) ≠ 0 by positivity]]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left h1_le_N (orderThreeConst_nonneg hθ₀.le)) (by positivity)
    change ‖_‖ ≤ normalApproxConst w θ₀ * N * |θ| ^ 3
    rw [hsplit]; refine (norm_sub_le _ _).trans ?_
    rw [normalApproxVecConst_def] at hpart1; rw [normalApproxConst_def]; dsimp [K₂] at *; linarith
/-- Bound `‖charFunApproxErr w t θ‖ ≤ normalApproxConst w θ₀ * N^{01}(t) * |θ|^3` on `[-θ₀, θ₀]`
when `2 ≤ |w|` and `0 < θ₀`. -/
theorem norm_charFunApproxErr_le {w : List Bool} (hw : 2 ≤ w.length) (t : ℕ) {θ₀ : ℝ}
    (hθ₀ : 0 < θ₀) {θ : ℝ} (hθ : θ ∈ Set.Icc (-θ₀) θ₀) :
    ‖charFunApproxErr w t θ‖ ≤
      normalApproxConst w θ₀ * (blockCount [false, true] t : ℝ) * |θ| ^ 3 :=
  norm_charFun_sub_gaussianCharFun_le hw t hθ₀ hθ
end Papers.arxiv_2412_15851
