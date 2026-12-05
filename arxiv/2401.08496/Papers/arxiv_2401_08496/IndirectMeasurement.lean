module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Cocconi, Letian Chen, "On the
   efficiency of an autonomous dynamic Szilard engine operating on a single active particle",
   arXiv:2401.08496 (v1), https://arxiv.org/abs/2401.08496v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_08496.DirectMeasurement
public import Papers.arxiv_2401_08496.AuxQMoments
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Indirect Measurement in an Autonomous Dynamic Szilard Engine

This module formalizes Section III (Indirect measurement, Eqs. (14)–(32)) of Luca Cocconi and
Letian Chen, *On the efficiency of an autonomous dynamic Szilard engine operating on a single
active particle* (`arXiv:2401.08496v1`), under standard Lean axioms.

## Main Definitions

* `Papers.arxiv_2401_08496.pecletNumber`: dimensionless Péclet number
  `\mathrm{Pe} \equiv \nu^2 / (\alpha D_x)`.
* `Papers.arxiv_2401_08496.indirectConfidenceParam`,
  `Papers.arxiv_2401_08496.indirectPosteriorProb`, and
  `Papers.arxiv_2401_08496.indirectOptimalForce`: trajectory log-odds confidence parameter
  `\mathfrak{Q}` (Eq. (15)), posterior motility probabilities `P(w = \pm 1 | \mathfrak{Q})`
  (Eq. (16)), and optimal feedback protocol `F_{\rm ext}^*(\mathfrak{Q})` (Eq. (17)).
* `Papers.arxiv_2401_08496.indirectDiffCov`, `Papers.arxiv_2401_08496.indirectDiffCovInv`,
  `Papers.arxiv_2401_08496.indirectOMActionDiff`, and
  `Papers.arxiv_2401_08496.indirectExcessEPR`: joint diffusion covariance matrix `\mathsf{C}`
  and inverse `\mathsf{C}^{-1}`, Stratonovich Onsager–Machlup action difference (Eqs. (18)–(22)),
  and closed-form excess entropy production rate `\dot{S}_{\rm exc}` (Eq. (23)).
* `Papers.arxiv_2401_08496.indirectNaiveForce`, `Papers.arxiv_2401_08496.indirectNaivePower`,
  `Papers.arxiv_2401_08496.indirectLinearizedForce`,
  `Papers.arxiv_2401_08496.indirectLinearizedPower`,
  `Papers.arxiv_2401_08496.indirectLinearizedCritNoise`, and
  `Papers.arxiv_2401_08496.indirectLinearizedEfficiency`: full nonlinear and linearised
  naïve indirect protocols (Eqs. (24)–(27)).
* `Papers.arxiv_2401_08496.indirectBayesianCondProb` and
  `Papers.arxiv_2401_08496.indirectBayesianForce`: Gaussian-convolved posterior motility
  probabilities (Eq. (28)) and Bayesian indirect feedback protocol `F_{\rm ext}^{(b)}(Q)`
  (Eq. (30)).

## Main Results

* `Papers.arxiv_2401_08496.indirectConfidenceParam_indirectPosteriorProb` and
  `Papers.arxiv_2401_08496.abs_indirectOptimalForce_sub_linearized_le`: bijection between
  posterior probabilities and `\mathfrak{Q}`, plus the cubic Taylor remainder bound on
  `F_{\rm ext}^*(\mathfrak{Q})`.
* `Papers.arxiv_2401_08496.indirectDiffCov_mul_inv`,
  `Papers.arxiv_2401_08496.indirectOMActionDiff_dualReversed`, and
  `Papers.arxiv_2401_08496.indirectExcessEPR_from_moments`: exact covariance inversion,
  Onsager–Machlup dual-reversed identity (Eq. (22)), and derivation of `\dot{S}_{\rm exc}`
  (Eq. (23)) with divergence as `D_Q → 0⁺` and non-vanishing limit `2 α` as `D_Q → ∞`.
* `Papers.arxiv_2401_08496.indirectNaivePower_lt_maxExtractablePower`,
  `Papers.arxiv_2401_08496.indirectLinearizedPower_eq`,
  `Papers.arxiv_2401_08496.indirectLinearizedEfficiency_eq`, and
  `Papers.arxiv_2401_08496.tendsto_indirectNaiveEfficiency_unbounded`: closed-form linearised
  power and efficiency, strict sub-optimality of the nonlinear protocol, and unboundedness of
  the nonlinear efficiency at large `\mathrm{Pe}`.
* `Papers.arxiv_2401_08496.indirectBayesianCondProb_sum`,
  `Papers.arxiv_2401_08496.indirectBayesianForce_eq_posterior_diff`, and
  `Papers.arxiv_2401_08496.abs_indirectBayesianForce_le`: normalization of the Gaussian-convolved
  posterior, equivalence of Eq. (30) with the posterior velocity expectation, and uniform force
  bound `|F_{\rm ext}^{(b)}(Q)| ≤ |ν| / 2`.

## Formalization Notes

4. **Linearised naïve efficiency contour maximum (Section III.B, line 404 & Fig. 4 caption,
   line 415)**: In `arXiv:2401.08496v1`, the dimensionless linearised efficiency
   `\eta_{\rm lin}^{(n)}` (Eq. (26)) under the Stokes–Einstein relation `D_x = \beta^{-1}` is
   stated to achieve a positive global maximum `\simeq 0.0794` at `\mathrm{Pe} = 2.159` and
   `D_Q / \alpha = 2.797`. In fact, `\eta_{\rm lin}^{(n)} > 0` holds only when
   `D_Q / \alpha < \mathrm{Pe}(1 - \mathrm{Pe}/4) \le 1`; for all `D_Q / \alpha > 1` and
   `\mathrm{Pe} > 0`, `\eta_{\rm lin}^{(n)} < 0` strictly (`erratum_lin_naive_efficiency_neg`).
-/

public section

noncomputable section

open scoped ENNReal NNReal Real Matrix
open MeasureTheory ProbabilityTheory Filter Topology Set

namespace Papers.arxiv_2401_08496

/-! ### 1. Péclet Number, Confidence Parameter, and Optimal Force (`Eqs. (14)–(17)`) -/

/-- Dimensionless Péclet number `\mathrm{Pe} \equiv \nu^2 / (\alpha D_x)`. -/
def pecletNumber (ν α D_x : ℝ) : ℝ :=
  ν ^ 2 / (α * D_x)

/-- Definitional expansion of `pecletNumber`. -/
theorem pecletNumber_def (ν α D_x : ℝ) :
    pecletNumber ν α D_x = ν ^ 2 / (α * D_x) := by
  simp [pecletNumber]

/-- Pointwise evaluation of `pecletNumber`. -/
@[simp]
theorem pecletNumber_apply (ν α D_x : ℝ) :
    pecletNumber ν α D_x = ν ^ 2 / (α * D_x) := by
  simp [pecletNumber]

/-- Nonnegativity of `pecletNumber` when `0 ≤ α` and `0 ≤ D_x`. -/
theorem pecletNumber_nonneg (ν : ℝ) {α D_x : ℝ} (hα : 0 ≤ α) (hD_x : 0 ≤ D_x) :
    0 ≤ pecletNumber ν α D_x :=
  div_nonneg (sq_nonneg ν) (mul_nonneg hα hD_x)

/-- Strict positivity of `pecletNumber` when `ν ≠ 0`, `0 < α`, and `0 < D_x`. -/
theorem pecletNumber_pos {ν α D_x : ℝ} (hν : ν ≠ 0) (hα : 0 < α) (hD_x : 0 < D_x) :
    0 < pecletNumber ν α D_x :=
  div_pos (sq_pos_of_ne_zero hν) (mul_pos hα hD_x)

/-- Log-odds confidence parameter `\mathfrak{Q} = \ln(P(w = +1 | \{x\}) / P(w = -1 | \{x\}))`
(Eq. (15)). -/
def indirectConfidenceParam (p_plus p_minus : ℝ) : ℝ :=
  Real.log (p_plus / p_minus)

/-- Definitional expansion of `indirectConfidenceParam`. -/
theorem indirectConfidenceParam_def (p_plus p_minus : ℝ) :
    indirectConfidenceParam p_plus p_minus = Real.log (p_plus / p_minus) := by
  simp [indirectConfidenceParam]

/-- Posterior motility probability `P(w = \pm 1 | \mathfrak{Q}) = 1/2 \pm (e^{\mathfrak{Q}} - 1) /
(2(1 + e^{\mathfrak{Q}}))` recovered from the confidence parameter `\mathfrak{Q}` (Eq. (16)). -/
def indirectPosteriorProb (q : ℝ) (w : Bool) : ℝ :=
  (1 / 2 : ℝ) + trapSpin w * ((Real.exp q - 1) / (2 * (1 + Real.exp q)))

/-- Definitional expansion of `indirectPosteriorProb`. -/
theorem indirectPosteriorProb_def (q : ℝ) (w : Bool) :
    indirectPosteriorProb q w =
      (1 / 2 : ℝ) + trapSpin w * ((Real.exp q - 1) / (2 * (1 + Real.exp q))) := by
  simp [indirectPosteriorProb]

/-- Complementary posterior probabilities `P(w = +1 | \mathfrak{Q})` and
`P(w = -1 | \mathfrak{Q})` sum to `1`. -/
theorem indirectPosteriorProb_sum (q : ℝ) :
    indirectPosteriorProb q true + indirectPosteriorProb q false = 1 := by
  simp only [indirectPosteriorProb_def, trapSpin_true, trapSpin_false]
  ring

/-- Strict positivity of `indirectPosteriorProb q w` for every `q : ℝ` and `w : Bool`. -/
theorem indirectPosteriorProb_pos (q : ℝ) (w : Bool) :
    0 < indirectPosteriorProb q w := by
  have hexp : 0 < Real.exp q := Real.exp_pos q
  have hden : 0 < 2 * (1 + Real.exp q) := by linarith
  rw [indirectPosteriorProb_def]
  cases w <;> simp only [trapSpin_true, trapSpin_false]
  · have hnum : (0 : ℝ) < 2 := by norm_num
    have heq : (1 / 2 : ℝ) + -1 * ((Real.exp q - 1) / (2 * (1 + Real.exp q))) =
        2 / (2 * (1 + Real.exp q)) := by
      field_simp [hden.ne']
      ring
    rw [heq]
    exact div_pos hnum hden
  · have hnum : 0 < 2 * Real.exp q := by linarith
    have heq : (1 / 2 : ℝ) + 1 * ((Real.exp q - 1) / (2 * (1 + Real.exp q))) =
        (2 * Real.exp q) / (2 * (1 + Real.exp q)) := by
      field_simp [hden.ne']
      ring
    rw [heq]
    exact div_pos hnum hden

/-- Log-odds inversion identity `indirectConfidenceParam (P(+1 | q)) (P(-1 | q)) = q`,
establishing the bijection between complementary posterior probabilities and `\mathfrak{Q}`. -/
theorem indirectConfidenceParam_indirectPosteriorProb (q : ℝ) :
    indirectConfidenceParam (indirectPosteriorProb q true) (indirectPosteriorProb q false) = q := by
  have hexp : 0 < Real.exp q := Real.exp_pos q
  have hden : 2 * (1 + Real.exp q) ≠ 0 := by linarith
  have hratio : indirectPosteriorProb q true / indirectPosteriorProb q false = Real.exp q := by
    simp only [indirectPosteriorProb_def, trapSpin_true, trapSpin_false]
    have hp : (1 / 2 : ℝ) + 1 * ((Real.exp q - 1) / (2 * (1 + Real.exp q))) =
        Real.exp q / (1 + Real.exp q) := by
      field_simp [hden]
      ring
    have hm : (1 / 2 : ℝ) + -1 * ((Real.exp q - 1) / (2 * (1 + Real.exp q))) =
        1 / (1 + Real.exp q) := by
      field_simp [hden]
      ring
    rw [hp, hm, div_div_div_cancel_right₀ (by linarith : 1 + Real.exp q ≠ 0), div_one]
  rw [indirectConfidenceParam_def, hratio, Real.log_exp]

/-- Optimal feedback force `F_{\rm ext}^*(\mathfrak{Q}) = -\nu \tanh(\mathfrak{Q}/2) / 2`
(Eq. (17)). -/
def indirectOptimalForce (ν q : ℝ) : ℝ :=
  -(ν * Real.tanh (q / 2)) / 2

/-- Definitional expansion of `indirectOptimalForce`. -/
theorem indirectOptimalForce_def (ν q : ℝ) :
    indirectOptimalForce ν q = -(ν * Real.tanh (q / 2)) / 2 := by
  simp [indirectOptimalForce]

/-- Identity `\tanh(q / 2) = (e^q - 1) / (e^q + 1)`. -/
theorem tanh_half_eq_exp_sub_div_add (q : ℝ) :
    Real.tanh (q / 2) = (Real.exp q - 1) / (Real.exp q + 1) := by
  have hexp_half : Real.exp (q / 2) ≠ 0 := Real.exp_ne_zero (q / 2)
  have hsq : Real.exp (q / 2) * Real.exp (q / 2) = Real.exp q := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  have hneg : Real.exp (-(q / 2)) = (Real.exp (q / 2))⁻¹ := Real.exp_neg (q / 2)
  rw [hneg]
  have hden1 : Real.exp (q / 2) + (Real.exp (q / 2))⁻¹ ≠ 0 := by
    have hp : 0 < Real.exp (q / 2) := Real.exp_pos (q / 2)
    positivity
  have hden2 : Real.exp q + 1 ≠ 0 := by linarith [Real.exp_pos q]
  field_simp [hexp_half, hden1, hden2]
  rw [sq, hsq]
  ring

/-- Equivalence of `indirectOptimalForce ν q` with the posterior self-propulsion velocity
expectation `-(\nu / 2)(P(w = +1 | q) - P(w = -1 | q))` (Eq. (17)). -/
theorem indirectOptimalForce_eq_posterior_diff (ν q : ℝ) :
    indirectOptimalForce ν q =
      -(ν / 2) * (indirectPosteriorProb q true - indirectPosteriorProb q false) := by
  rw [indirectOptimalForce_def, tanh_half_eq_exp_sub_div_add,
    indirectPosteriorProb_def, indirectPosteriorProb_def, trapSpin_true, trapSpin_false]
  have hden1 : 1 + Real.exp q ≠ 0 := by linarith [Real.exp_pos q]
  have hden2 : 2 + Real.exp q * 2 ≠ 0 := by linarith [Real.exp_pos q]
  field_simp [hden1, hden2]
  ring

/-- Strict bound `|\tanh x| < 1` for every `x : ℝ`. -/
theorem abs_tanh_lt_one (x : ℝ) : |Real.tanh x| < 1 := by
  rw [abs_lt]
  have hpos : 0 < Real.exp x + Real.exp (-x) := add_pos (Real.exp_pos x) (Real.exp_pos (-x))
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, div_div_div_cancel_right₀ two_ne_zero]
  constructor
  · rw [lt_div_iff₀ hpos]
    linarith [Real.exp_pos x]
  · rw [div_lt_one hpos]
    linarith [Real.exp_pos (-x)]

/-- Cubic Taylor remainder bound `|\tanh x - x| ≤ |x|^3 / 3` on `ℝ`. -/
theorem abs_tanh_sub_le (x : ℝ) : |Real.tanh x - x| ≤ |x| ^ 3 / 3 := by
  suffices hnonneg : ∀ y : ℝ, 0 ≤ y → 0 ≤ y - Real.tanh y ∧ y - Real.tanh y ≤ y ^ 3 / 3 by
    rcases le_total 0 x with hx | hx
    · obtain ⟨h1, h2⟩ := hnonneg x hx
      rw [abs_of_nonneg hx, abs_of_nonpos (by linarith)]
      linarith
    · obtain ⟨h1, h2⟩ := hnonneg (-x) (neg_nonneg.mpr hx)
      rw [Real.tanh_neg] at h1 h2
      rw [abs_of_nonpos hx, abs_of_nonneg (by linarith)]
      linarith
  intro y hy
  have hd_tanh : ∀ t : ℝ, HasDerivAt Real.tanh (1 - Real.tanh t ^ 2) t := fun t ↦ by
    have hc : Real.cosh t ≠ 0 := (Real.cosh_pos t).ne'
    have hdiv := (Real.hasDerivAt_sinh t).div (Real.hasDerivAt_cosh t) hc
    have hfun : Real.sinh / Real.cosh = Real.tanh :=
      funext fun s ↦ (Real.tanh_eq_sinh_div_cosh s).symm
    rw [hfun] at hdiv
    convert hdiv using 1
    rw [Real.tanh_eq_sinh_div_cosh]
    field_simp [hc]
  have hd1 : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ s - Real.tanh s) (Real.tanh t ^ 2) t := fun t ↦
    ((hasDerivAt_id' t).fun_sub (hd_tanh t)).congr_deriv (by ring)
  have h0_mem : (0 : ℝ) ∈ Ici (0 : ℝ) := le_rfl
  have hmono1 : MonotoneOn (fun s : ℝ ↦ s - Real.tanh s) (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ ↦ (hd1 t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hd1 t).differentiableAt.differentiableWithinAt)
      (fun t _ ↦ by rw [(hd1 t).deriv]; exact sq_nonneg _)
  have hge0 : 0 ≤ y - Real.tanh y := by
    have h0 := hmono1 h0_mem hy hy
    simpa using h0
  have hd2 : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ s ^ 3 / 3 - (s - Real.tanh s))
      (t ^ 2 - Real.tanh t ^ 2) t := fun t ↦ by
    have hpow : HasDerivAt (fun s : ℝ ↦ s ^ 3 / 3) (t ^ 2) t := by
      have hp := (hasDerivAt_pow 3 t).div_const (3 : ℝ)
      convert hp using 1
      ring
    exact hpow.sub (hd1 t)
  have hmono2 : MonotoneOn (fun s : ℝ ↦ s ^ 3 / 3 - (s - Real.tanh s)) (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ ↦ (hd2 t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hd2 t).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ ?_)
    rw [(hd2 t).deriv]
    have ht0 : 0 ≤ t := interior_subset ht
    have hle_t : Real.tanh t ≤ t := by
      have h0 := hmono1 h0_mem ht0 ht0
      simp only [sub_self, Real.tanh_zero] at h0
      linarith
    have htanh_nn : 0 ≤ Real.tanh t := by
      rw [Real.tanh_eq_sinh_div_cosh]
      exact div_nonneg (Real.sinh_nonneg_iff.mpr ht0) (Real.cosh_pos t).le
    nlinarith
  have hle3 : y - Real.tanh y ≤ y ^ 3 / 3 := by
    have h0 := hmono2 h0_mem hy hy
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, sub_self,
      Real.tanh_zero] at h0
    linarith
  exact ⟨hge0, hle3⟩

/-- Linearisation approximation bound for the optimal indirect protocol (Eq. (17)):
`|F_{\rm ext}^*(\mathfrak{Q}) - (-\nu \mathfrak{Q} / 4)| ≤ |\nu| |\mathfrak{Q}|^3 / 48`. -/
theorem abs_indirectOptimalForce_sub_linearized_le (ν q : ℝ) :
    |indirectOptimalForce ν q - (-(ν * q) / 4)| ≤ |ν| * |q| ^ 3 / 48 := by
  have hrew : indirectOptimalForce ν q - (-(ν * q) / 4) =
      -(ν / 2) * (Real.tanh (q / 2) - q / 2) := by
    rw [indirectOptimalForce_def]
    ring
  rw [hrew, abs_mul, abs_neg, abs_div, abs_two]
  have h1 := abs_tanh_sub_le (q / 2)
  rw [abs_div, abs_two] at h1
  have h2 : (|q| / 2) ^ 3 / 3 = |q| ^ 3 / 24 := by ring
  rw [h2] at h1
  calc |ν| / 2 * |Real.tanh (q / 2) - q / 2|
      ≤ |ν| / 2 * (|q| ^ 3 / 24) := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = |ν| * |q| ^ 3 / 48 := by ring

/-! ### 2. Section III.A: Diffusion Covariance & Onsager–Machlup Excess EPR (`Eqs. (18)–(23)`) -/

/-- Joint diffusion covariance matrix `\mathsf{C}` of `(x, Q)` (Eq. (20)). -/
def indirectDiffCov (ν D_x D_Q : ℝ) : Matrix Bool Bool ℝ :=
  fun i j ↦
    match i, j with
    | true, true => 2 * D_x
    | true, false => 2 * ν
    | false, true => 2 * ν
    | false, false => 2 * (D_Q + ν ^ 2 / D_x)

/-- Entrywise evaluation of `indirectDiffCov`. -/
@[simp]
theorem indirectDiffCov_apply (ν D_x D_Q : ℝ) (i j : Bool) :
    indirectDiffCov ν D_x D_Q i j =
      match i, j with
      | true, true => 2 * D_x
      | true, false => 2 * ν
      | false, true => 2 * ν
      | false, false => 2 * (D_Q + ν ^ 2 / D_x) := by
  cases i <;> cases j <;> exact rfl

/-- Inverse joint diffusion covariance matrix `\mathsf{C}^{-1}` (Eq. (20)). -/
def indirectDiffCovInv (ν D_x D_Q : ℝ) : Matrix Bool Bool ℝ :=
  fun i j ↦
    match i, j with
    | true, true => (D_Q + ν ^ 2 / D_x) / (2 * D_x * D_Q)
    | true, false => -ν / (2 * D_x * D_Q)
    | false, true => -ν / (2 * D_x * D_Q)
    | false, false => D_x / (2 * D_x * D_Q)

/-- Entrywise evaluation of `indirectDiffCovInv`. -/
@[simp]
theorem indirectDiffCovInv_apply (ν D_x D_Q : ℝ) (i j : Bool) :
    indirectDiffCovInv ν D_x D_Q i j =
      match i, j with
      | true, true => (D_Q + ν ^ 2 / D_x) / (2 * D_x * D_Q)
      | true, false => -ν / (2 * D_x * D_Q)
      | false, true => -ν / (2 * D_x * D_Q)
      | false, false => D_x / (2 * D_x * D_Q) := by
  cases i <;> cases j <;> exact rfl

/-- Determinant of the joint diffusion covariance matrix `\det \mathsf{C} = 4 D_x D_Q`. -/
theorem indirectDiffCov_det {ν D_x D_Q : ℝ} (hD_x : D_x ≠ 0) :
    (indirectDiffCov ν D_x D_Q).det = 4 * D_x * D_Q := by
  have huniv : (Finset.univ : Finset (Equiv.Perm Bool)) = {1, Equiv.swap true false} := by
    ext σ
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    cases h1 : σ true <;> cases h2 : σ false
    · exact absurd (σ.injective (h1.trans h2.symm)) (by decide)
    · right
      ext x
      cases x <;> simp [h1, h2]
    · left
      ext x
      cases x <;> simp [h1, h2]
    · exact absurd (σ.injective (h1.trans h2.symm)) (by decide)
  rw [Matrix.det_apply, huniv,
    Finset.sum_pair (by decide : (1 : Equiv.Perm Bool) ≠ Equiv.swap true false)]
  simp only [Equiv.Perm.sign_one, one_smul,
    Equiv.Perm.sign_swap (by decide : (true : Bool) ≠ false),
    Units.neg_smul, Fintype.prod_bool, Equiv.Perm.coe_one, id_eq, Equiv.swap_apply_left,
    Equiv.swap_apply_right, indirectDiffCov_apply]
  field_simp [hD_x]
  ring

/-- Right inverse identity `\mathsf{C} \mathsf{C}^{-1} = I` for `D_x ≠ 0` and `D_Q ≠ 0`. -/
theorem indirectDiffCov_mul_inv {ν D_x D_Q : ℝ} (hD_x : D_x ≠ 0) (hD_Q : D_Q ≠ 0) :
    indirectDiffCov ν D_x D_Q * indirectDiffCovInv ν D_x D_Q = 1 := by
  ext i j
  cases i <;> cases j <;>
    simp only [Matrix.mul_apply, Fintype.sum_bool, indirectDiffCov_apply,
      indirectDiffCovInv_apply, Matrix.one_apply, Bool.true_eq_false, Bool.false_eq_true,
      ↓reduceIte] <;>
    (field_simp [hD_x, hD_Q]; ring)

/-- Left inverse identity `\mathsf{C}^{-1} \mathsf{C} = I` for `D_x ≠ 0` and `D_Q ≠ 0`. -/
theorem indirectDiffCovInv_mul {ν D_x D_Q : ℝ} (hD_x : D_x ≠ 0) (hD_Q : D_Q ≠ 0) :
    indirectDiffCovInv ν D_x D_Q * indirectDiffCov ν D_x D_Q = 1 := by
  ext i j
  cases i <;> cases j <;>
    simp only [Matrix.mul_apply, Fintype.sum_bool, indirectDiffCov_apply,
      indirectDiffCovInv_apply, Matrix.one_apply, Bool.true_eq_false, Bool.false_eq_true,
      ↓reduceIte] <;>
    (field_simp [hD_x, hD_Q]; ring)

/-- Forward Onsager–Machlup residual vector `\mathbf{U}` (Eq. (19)). -/
def indirectOMForwardVec (ν α D_x : ℝ) (F : ℝ → ℝ) (x_dot Q_dot Q : ℝ) (w : Bool) :
    Bool → ℝ
  | true => x_dot - F Q - ν * trapSpin w
  | false => Q_dot - (ν ^ 2 / D_x) * trapSpin w + 2 * α * Q

/-- Time-reversed Onsager–Machlup residual vector `\mathbf{U}_R` (Eq. (21)). -/
def indirectOMReverseVec (ν α D_x : ℝ) (F_dag : ℝ → ℝ) (x_dot Q_dot Q : ℝ) (w : Bool) :
    Bool → ℝ
  | true => x_dot + F_dag Q + ν * trapSpin w
  | false => Q_dot + (ν ^ 2 / D_x) * trapSpin w - 2 * α * Q

/-- Instantaneous Onsager–Machlup log-likelihood ratio integrand
`\frac{1}{2}(\mathbf{U}_R^T \mathsf{C}^{-1} \mathbf{U}_R - \mathbf{U}^T \mathsf{C}^{-1}
\mathbf{U})`. -/
def indirectOMActionDiff (ν α D_x D_Q : ℝ) (F F_dag : ℝ → ℝ)
    (x_dot Q_dot Q : ℝ) (w : Bool) : ℝ :=
  (1 / 2 : ℝ) *
    (dotProduct (indirectOMReverseVec ν α D_x F_dag x_dot Q_dot Q w)
        (indirectDiffCovInv ν D_x D_Q *ᵥ indirectOMReverseVec ν α D_x F_dag x_dot Q_dot Q w) -
      dotProduct (indirectOMForwardVec ν α D_x F x_dot Q_dot Q w)
        (indirectDiffCovInv ν D_x D_Q *ᵥ indirectOMForwardVec ν α D_x F x_dot Q_dot Q w))

/-- Under the dual-reversed convention `F^\dagger(Q) = -F(Q)`, the Onsager–Machlup action
difference simplifies to Eq. (22):
`\frac{\nu}{D_x}(\dot{x} - F(Q))w + \frac{2\nu\alpha}{D_x D_Q} Q(\dot{x} - F(Q)) -
\frac{2\alpha}{D_Q}\dot{Q} Q`. -/
theorem indirectOMActionDiff_dualReversed {ν α D_x D_Q : ℝ}
    (hD_x : D_x ≠ 0) (hD_Q : D_Q ≠ 0) (F : ℝ → ℝ) (x_dot Q_dot Q : ℝ) (w : Bool) :
    indirectOMActionDiff ν α D_x D_Q F (fun q ↦ -F q) x_dot Q_dot Q w =
      (ν / D_x) * ((x_dot - F Q) * trapSpin w) +
        (2 * ν * α / (D_x * D_Q)) * (Q * (x_dot - F Q)) -
        (2 * α / D_Q) * (Q_dot * Q) := by
  simp only [indirectOMActionDiff, dotProduct, Matrix.mulVec, Fintype.sum_bool,
    indirectOMForwardVec, indirectOMReverseVec, indirectDiffCovInv_apply]
  field_simp [hD_x, hD_Q]
  ring

/-- Closed-form excess entropy production rate `\dot{S}_{\rm exc}` for indirect measurement
(Eq. (23)): `\dot{S}_{\rm exc} = \frac{\alpha^2 \mathrm{Pe}}{D_Q}(2 + \mathrm{Pe}/2) + 2\alpha`. -/
def indirectExcessEPR (α D_Q Pe : ℝ) : ℝ :=
  (α ^ 2 * Pe / D_Q) * (2 + Pe / 2) + 2 * α

/-- Definitional expansion of `indirectExcessEPR`. -/
theorem indirectExcessEPR_def (α D_Q Pe : ℝ) :
    indirectExcessEPR α D_Q Pe = (α ^ 2 * Pe / D_Q) * (2 + Pe / 2) + 2 * α := by
  simp [indirectExcessEPR]

/-- Factored form of `indirectExcessEPR` matching the denominator of Eq. (26):
`\dot{S}_{\rm exc} = 2 \alpha [\frac{\alpha \mathrm{Pe}}{D_Q}(1 + \mathrm{Pe}/4) + 1]`. -/
theorem indirectExcessEPR_eq_factor (α D_Q Pe : ℝ) :
    indirectExcessEPR α D_Q Pe = 2 * α * ((α * Pe / D_Q) * (1 + Pe / 4) + 1) := by
  rw [indirectExcessEPR_def]
  ring

/-- Derivation of Eq. (23) from the Onsager–Machlup expectation (Eq. (22)) plus the Stratonovich
drift-divergence Jacobian contribution `\frac{1}{2}(\nabla \cdot \mathbf{f}_R - \nabla \cdot
\mathbf{f}_F) = 2\alpha` and the steady-state correlations `\langle w Q \rangle = \mathrm{Pe} / 4`
(`auxQ_corr_eq`) and `\langle Q^2 \rangle = D_Q / (2\alpha) + (\mathrm{Pe}/2)(1 + \mathrm{Pe}/4)`
(`auxQ_second_moment_eq`), incorporating the Stratonovich noise-state correlations
`\langle Q \xi_x \rangle = \frac{1}{2} C_{xQ} = \nu` and
`\langle Q \xi_Q \rangle = \frac{1}{2} C_{QQ} = D_Q + \nu^2 / D_x` (where stationarity gives
`\langle \dot{Q} Q \rangle = 0`). -/
theorem indirectExcessEPR_from_moments {ν α D_x D_Q : ℝ}
    (hα : 0 < α) (hD_x : 0 < D_x) (hD_Q : 0 < D_Q) :
    let corr_wQ := ∑ w : Bool, trapSpin w * ∫ Q : ℝ, Q * auxQCondDensity ν α D_x D_Q w Q
    let second_Q := ∫ Q : ℝ, Q ^ 2 * auxQMarginalDensity ν α D_x D_Q Q
    let strat_QQ := (ν ^ 2 / D_x) * corr_wQ - 2 * α * second_Q + (D_Q + ν ^ 2 / D_x)
    (2 * ν * α / (D_x * D_Q)) * (ν * corr_wQ + ν) - (2 * α / D_Q) * strat_QQ + 2 * α =
      indirectExcessEPR α D_Q (pecletNumber ν α D_x) := by
  intro corr_wQ second_Q strat_QQ
  have hcorr : corr_wQ = pecletNumber ν α D_x / 4 :=
    auxQ_corr_eq hα hD_x hD_Q.le (Or.inr hD_Q)
  have hsec : second_Q =
      D_Q / (2 * α) + (pecletNumber ν α D_x / 2) * (1 + pecletNumber ν α D_x / 4) :=
    auxQ_second_moment_eq hα hD_x hD_Q.le (Or.inr hD_Q)
  dsimp only [strat_QQ]
  rw [hcorr, hsec, indirectExcessEPR_def, pecletNumber_apply]
  field_simp [hα.ne', hD_x.ne', hD_Q.ne']
  ring

/-- Strict positivity of `indirectExcessEPR α D_Q Pe` for `0 < α`, `0 < D_Q`, and `0 ≤ Pe`. -/
theorem indirectExcessEPR_pos {α D_Q Pe : ℝ} (hα : 0 < α) (hD_Q : 0 < D_Q) (hPe : 0 ≤ Pe) :
    0 < indirectExcessEPR α D_Q Pe := by
  rw [indirectExcessEPR_def]
  have h1 : 0 ≤ (α ^ 2 * Pe / D_Q) * (2 + Pe / 2) :=
    mul_nonneg (div_nonneg (mul_nonneg (sq_nonneg α) hPe) hD_Q.le) (by linarith)
  linarith

/-- Divergence of `indirectExcessEPR` to `+\infty` as `D_Q → 0⁺` for `0 < α` and `0 < Pe`. -/
theorem tendsto_indirectExcessEPR_nhdsGT_zero {α Pe : ℝ} (hα : 0 < α) (hPe : 0 < Pe) :
    Tendsto (fun D_Q : ℝ ↦ indirectExcessEPR α D_Q Pe) (𝓝[>] (0 : ℝ)) atTop := by
  have hc : 0 < α ^ 2 * Pe * (2 + Pe / 2) :=
    mul_pos (mul_pos (sq_pos_of_ne_zero hα.ne') hPe) (by linarith)
  have hlim : Tendsto (fun D_Q : ℝ ↦ (α ^ 2 * Pe * (2 + Pe / 2)) * D_Q⁻¹ + 2 * α)
      (𝓝[>] (0 : ℝ)) atTop :=
    tendsto_atTop_add_const_right (𝓝[>] (0 : ℝ)) (2 * α)
      (tendsto_inv_nhdsGT_zero.const_mul_atTop hc)
  refine hlim.congr fun D_Q ↦ ?_
  rw [indirectExcessEPR_def]
  ring

/-- Non-vanishing asymptotic limit `\lim_{D_Q \to \infty} \dot{S}_{\rm exc} = 2\alpha`
(Section III.A, line 340). -/
theorem tendsto_indirectExcessEPR_atTop (α Pe : ℝ) :
    Tendsto (fun D_Q : ℝ ↦ indirectExcessEPR α D_Q Pe) atTop (𝓝 (2 * α)) := by
  have hdiv : Tendsto (fun D_Q : ℝ ↦ (α ^ 2 * Pe * (2 + Pe / 2)) / D_Q) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hlim : Tendsto (fun D_Q : ℝ ↦ (α ^ 2 * Pe * (2 + Pe / 2)) / D_Q + 2 * α)
      atTop (𝓝 (0 + 2 * α)) :=
    hdiv.add tendsto_const_nhds
  rw [zero_add] at hlim
  refine hlim.congr fun D_Q ↦ ?_
  rw [indirectExcessEPR_def]
  ring

/-! ### 3. Section III.B: Naïve & Linearised Indirect Protocols (`Eqs. (24)–(27)`) -/

/-- Full nonlinear naïve indirect protocol `F_{\rm ext}^{(n)}(Q) = -\nu \tanh(Q / 2) / 2`
treating `Q` as an exact copy of `\mathfrak{Q}` (Section III.B, line 375). -/
def indirectNaiveForce (ν Q : ℝ) : ℝ :=
  indirectOptimalForce ν Q

/-- Definitional expansion of `indirectNaiveForce`. -/
theorem indirectNaiveForce_def (ν Q : ℝ) :
    indirectNaiveForce ν Q = -(ν * Real.tanh (Q / 2)) / 2 := by
  simp [indirectNaiveForce, indirectOptimalForce]

/-- Steady-state average extracted power `\langle \dot{W}[F_{\rm ext}^{(n)}] \rangle` of the
full nonlinear naïve indirect protocol (Eq. (24)). -/
def indirectNaivePower (ν α D_x D_Q : ℝ) : ℝ :=
  ∑ w : Bool,
    ∫ Q : ℝ,
      auxQCondDensity ν α D_x D_Q w Q *
        (-indirectNaiveForce ν Q * (ν * trapSpin w + indirectNaiveForce ν Q))

/-- Strict sub-optimality of the nonlinear naïve indirect protocol relative to full observability
`\dot{W}_{\rm max} = \nu^2 / 4` for `0 < α`, `0 < D_x`, `0 ≤ D_Q`, and `ν ≠ 0`. -/
theorem indirectNaivePower_lt_maxExtractablePower {ν α D_x D_Q : ℝ}
    (hα : 0 < α) (hD_x : 0 < D_x) (hD_Q : 0 ≤ D_Q) (hν : ν ≠ 0) :
    indirectNaivePower ν α D_x D_Q < maxExtractablePower ν := by
  let gap : Bool → ℝ → ℝ := fun w Q ↦ (indirectNaiveForce ν Q + ν * trapSpin w / 2) ^ 2
  have hdecomp : ∀ (w : Bool) (Q : ℝ),
      -indirectNaiveForce ν Q * (ν * trapSpin w + indirectNaiveForce ν Q) =
        maxExtractablePower ν - gap w Q := by
    intro w Q
    dsimp only [gap]
    rw [maxExtractablePower_apply]
    have hw : trapSpin w ^ 2 = 1 := trapSpin_sq w
    linear_combination (ν ^ 2 / 4) * hw
  have hgap_le : ∀ (w : Bool) (Q : ℝ), gap w Q ≤ ν ^ 2 := by
    intro w Q
    dsimp only [gap]
    have hbound : |indirectNaiveForce ν Q| ≤ |ν| / 2 := by
      rw [indirectNaiveForce_def, abs_div, abs_neg, abs_mul, abs_two]
      exact div_le_div_of_nonneg_right
        (mul_le_of_le_one_right (abs_nonneg ν) (abs_tanh_lt_one (Q / 2)).le) zero_le_two
    have hw_abs : |trapSpin w| = 1 := by cases w <;> simp
    have habs_sum : |indirectNaiveForce ν Q + ν * trapSpin w / 2| ≤ |ν| := by
      calc |indirectNaiveForce ν Q + ν * trapSpin w / 2|
          ≤ |indirectNaiveForce ν Q| + |ν * trapSpin w / 2| := abs_add_le _ _
        _ = |indirectNaiveForce ν Q| + |ν| / 2 := by
            rw [abs_div, abs_mul, hw_abs, mul_one, abs_two]
        _ ≤ |ν| / 2 + |ν| / 2 := by linarith
        _ = |ν| := by ring
    calc (indirectNaiveForce ν Q + ν * trapSpin w / 2) ^ 2
        = |indirectNaiveForce ν Q + ν * trapSpin w / 2| ^ 2 := (sq_abs _).symm
      _ ≤ |ν| ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs_sum 2
      _ = ν ^ 2 := sq_abs ν
  have hint_gap : ∀ w : Bool,
      Integrable (fun Q : ℝ ↦ auxQCondDensity ν α D_x D_Q w Q * gap w Q) := by
    intro w
    have hbase := (integrable_auxQCondDensity hα hD_x hD_Q (Or.inl hν) w).1
    refine (hbase.mul_const (ν ^ 2)).mono' ?_ ?_
    · have hmeas : Measurable (gap w) := by
        dsimp only [gap]
        simp only [indirectNaiveForce, indirectOptimalForce, Real.tanh_eq_sinh_div_cosh]
        fun_prop
      exact hbase.1.mul hmeas.aestronglyMeasurable
    · filter_upwards with Q
      have hdens_nn : 0 ≤ auxQCondDensity ν α D_x D_Q w Q := auxQCondDensity_nonneg hα w Q
      rw [Real.norm_of_nonneg (mul_nonneg hdens_nn (sq_nonneg _))]
      exact mul_le_mul_of_nonneg_left (hgap_le w Q) hdens_nn
  have hgap_pos : ∀ w : Bool,
      0 < ∫ Q : ℝ, auxQCondDensity ν α D_x D_Q w Q * gap w Q := by
    intro w
    let v := Real.toNNReal (auxQVariance ν α D_x D_Q)
    let c₀ := auxQMeanScale ν α D_x
    have hv_pos : 0 < auxQVariance ν α D_x D_Q := auxQVariance_pos hα hD_x hD_Q (Or.inl hν)
    have hv_coe : (v : ℝ) = auxQVariance ν α D_x D_Q := Real.coe_toNNReal _ hv_pos.le
    let g_min : ℝ := (√(2 * Real.pi * (v : ℝ)))⁻¹ *
      Real.exp (-(1 + |c₀|) ^ 2 / (2 * (v : ℝ)))
    have hg_min_pos : 0 < g_min := by positivity
    let d_min : ℝ := g_min / 2
    have hd_on_Icc : ∀ Q ∈ Icc (0 : ℝ) 1, d_min ≤ auxQCondDensity ν α D_x D_Q w Q := by
      intro Q hQ
      have h12 : α / (2 * α) = 1 / 2 := by field_simp [hα.ne']
      rw [auxQCondDensity_def, tucciCondDensity_apply]
      have hnorm_half : (tucciNormConst α (2 * α) / 2) *
          ∫ z in Ioo (-1 : ℝ) 1, tucciBetaWeight (1 / 2) w z = 1 / 2 := by
        rw [integral_tucciBetaWeight (by norm_num) w, tucciNormConst_apply, h12]
        have h1 : 2 * α / (2 * α) = 1 := by field_simp [hα.ne']
        have h21 : 2 * (1 / 2 : ℝ) = 1 := by norm_num
        have hpos : (2 : ℝ) ^ (1 : ℝ) *
            ProbabilityTheory.beta ((1 / 2 : ℝ) + 1) (1 / 2) ≠ 0 :=
          (mul_pos (Real.rpow_pos_of_pos zero_lt_two _)
            (ProbabilityTheory.beta_pos (by norm_num) (by norm_num))).ne'
        rw [h1, h21, div_mul_eq_mul_div, inv_mul_cancel₀ hpos]
      have hgauss_lb : ∀ z ∈ Ioo (-1 : ℝ) 1,
          g_min ≤ ProbabilityTheory.gaussianPDFReal (c₀ * z) v Q := by
        intro z hz
        rw [ProbabilityTheory.gaussianPDFReal]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        have habs_diff : |Q - c₀ * z| ≤ 1 + |c₀| := by
          calc |Q - c₀ * z| ≤ |Q| + |c₀ * z| := abs_sub _ _
            _ = Q + |c₀| * |z| := by rw [abs_of_nonneg hQ.1, abs_mul]
            _ ≤ 1 + |c₀| * 1 := by
                have hz1 : |z| ≤ 1 := by rw [abs_le]; exact ⟨hz.1.le, hz.2.le⟩
                nlinarith [hQ.2, abs_nonneg c₀]
            _ = 1 + |c₀| := by ring
        have hsq_le : (Q - c₀ * z) ^ 2 ≤ (1 + |c₀|) ^ 2 := by
          calc (Q - c₀ * z) ^ 2 = |Q - c₀ * z| ^ 2 := (sq_abs _).symm
            _ ≤ (1 + |c₀|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs_diff 2
        linarith
      have hint_psi : IntegrableOn (tucciBetaWeight (1 / 2) w) (Ioo (-1 : ℝ) 1) :=
        integrableOn_tucciBetaWeight (by norm_num) w
      have hint_lhs : IntegrableOn
          (fun z : ℝ ↦ ProbabilityTheory.gaussianPDFReal (c₀ * z) v Q *
            tucciBetaWeight (1 / 2) w z) (Ioo (-1 : ℝ) 1) := by
        have hM : ∀ z : ℝ, ProbabilityTheory.gaussianPDFReal (c₀ * z) v Q ≤
            (√(2 * Real.pi * (v : ℝ)))⁻¹ := fun z ↦ by
          rw [ProbabilityTheory.gaussianPDFReal]
          exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr
            (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))
        refine (hint_psi.const_mul (√(2 * Real.pi * (v : ℝ)))⁻¹).mono' ?_ ?_
        · have hm : Measurable (fun z : ℝ ↦ ProbabilityTheory.gaussianPDFReal (c₀ * z) v Q) := by
            unfold ProbabilityTheory.gaussianPDFReal
            fun_prop
          exact hm.aestronglyMeasurable.mul hint_psi.1
        · filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
          rw [Real.norm_of_nonneg (mul_nonneg (ProbabilityTheory.gaussianPDFReal_nonneg _ _ _)
            (tucciBetaWeight_pos hz).le)]
          exact mul_le_mul_of_nonneg_right (hM z) (tucciBetaWeight_pos hz).le
      have hset_le : g_min * (∫ z in Ioo (-1 : ℝ) 1, tucciBetaWeight (1 / 2) w z) ≤
          ∫ z in Ioo (-1 : ℝ) 1,
            ProbabilityTheory.gaussianPDFReal (c₀ * z) v Q * tucciBetaWeight (1 / 2) w z := by
        rw [← integral_const_mul]
        refine setIntegral_mono_on (hint_psi.const_mul g_min) hint_lhs measurableSet_Ioo
          fun z hz ↦ mul_le_mul_of_nonneg_right (hgauss_lb z hz)
            (tucciBetaWeight_pos hz).le
      have hint_rew :
          (∫ z in Ioo (-1 : ℝ) 1,
            ProbabilityTheory.gaussianPDFReal (c₀ * z) v Q * tucciBetaWeight (1 / 2) w z) =
          ∫ z in Ioo (-1 : ℝ) 1,
            ProbabilityTheory.gaussianPDFReal (auxQMeanScale ν α D_x * z)
              (Real.toNNReal ((ν ^ 2 / D_x + D_Q) / (2 * α))) Q *
              (1 - trapSpin w * z) ^ (α / (2 * α) - 1) * (1 + trapSpin w * z) ^ (α / (2 * α)) := by
        refine setIntegral_congr_fun measurableSet_Ioo fun z _ ↦ ?_
        rw [h12, tucciBetaWeight_apply]
        dsimp only [c₀, v]
        rw [auxQVariance_apply]
        ring
      calc d_min = g_min * ((tucciNormConst α (2 * α) / 2) *
            ∫ z in Ioo (-1 : ℝ) 1, tucciBetaWeight (1 / 2) w z) := by
            dsimp only [d_min]; rw [hnorm_half]; ring
        _ = (tucciNormConst α (2 * α) / 2) *
            (g_min * ∫ z in Ioo (-1 : ℝ) 1, tucciBetaWeight (1 / 2) w z) := by ring
        _ ≤ (tucciNormConst α (2 * α) / 2) *
            ∫ z in Ioo (-1 : ℝ) 1,
              ProbabilityTheory.gaussianPDFReal (c₀ * z) v Q * tucciBetaWeight (1 / 2) w z :=
            mul_le_mul_of_nonneg_left hset_le
              (div_nonneg (tucciNormConst_pos hα (by linarith)).le zero_le_two)
        _ = (tucciNormConst α (2 * α) / 2) *
            ∫ z in Ioo (-1 : ℝ) 1,
              ProbabilityTheory.gaussianPDFReal (auxQMeanScale ν α D_x * z)
                (Real.toNNReal ((ν ^ 2 / D_x + D_Q) / (2 * α))) Q *
                (1 - trapSpin w * z) ^ (α / (2 * α) - 1) *
                (1 + trapSpin w * z) ^ (α / (2 * α)) := by rw [hint_rew]
    let δ : ℝ := (ν / 2 * (1 - (Real.exp 1 - 1) / (Real.exp 1 + 1))) ^ 2
    have hfrac_lt : (Real.exp 1 - 1) / (Real.exp 1 + 1) < 1 := by
      rw [div_lt_one (by linarith [Real.exp_pos 1])]
      linarith [Real.exp_pos 1]
    have hδ_pos : 0 < δ :=
      sq_pos_of_ne_zero (mul_ne_zero (div_ne_zero hν two_ne_zero) (by linarith))
    have hgap_on_Icc : ∀ Q ∈ Icc (0 : ℝ) 1, δ ≤ gap w Q := by
      intro Q hQ
      dsimp only [gap]
      rw [indirectNaiveForce_def]
      have ht_nonneg : 0 ≤ Real.tanh (Q / 2) := by
        rw [Real.tanh_eq_sinh_div_cosh]
        exact div_nonneg (Real.sinh_nonneg_iff.mpr (by linarith [hQ.1])) (Real.cosh_pos _).le
      have ht_le : Real.tanh (Q / 2) ≤ (Real.exp 1 - 1) / (Real.exp 1 + 1) := by
        rw [tanh_half_eq_exp_sub_div_add]
        have hexp_le : Real.exp Q ≤ Real.exp 1 := Real.exp_le_exp.mpr hQ.2
        have hp1 : 0 < Real.exp Q + 1 := by linarith [Real.exp_pos Q]
        have hp2 : 0 < Real.exp 1 + 1 := by linarith [Real.exp_pos 1]
        rw [div_le_div_iff₀ hp1 hp2]
        nlinarith
      cases w <;> simp only [trapSpin_true, trapSpin_false]
      · have hrew : -(ν * Real.tanh (Q / 2)) / 2 + ν * -1 / 2 =
            -(ν / 2 * (1 + Real.tanh (Q / 2))) := by ring
        rw [hrew, neg_sq]
        have h1 : |ν / 2 * (1 - (Real.exp 1 - 1) / (Real.exp 1 + 1))| ≤
            |ν / 2 * (1 + Real.tanh (Q / 2))| := by
          rw [abs_mul, abs_mul]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
          linarith
        calc δ = |ν / 2 * (1 - (Real.exp 1 - 1) / (Real.exp 1 + 1))| ^ 2 := (sq_abs _).symm
          _ ≤ |ν / 2 * (1 + Real.tanh (Q / 2))| ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
          _ = (ν / 2 * (1 + Real.tanh (Q / 2))) ^ 2 := sq_abs _
      · have hrew : -(ν * Real.tanh (Q / 2)) / 2 + ν * 1 / 2 =
            ν / 2 * (1 - Real.tanh (Q / 2)) := by ring
        rw [hrew]
        have h1 : |ν / 2 * (1 - (Real.exp 1 - 1) / (Real.exp 1 + 1))| ≤
            |ν / 2 * (1 - Real.tanh (Q / 2))| := by
          rw [abs_mul, abs_mul]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
          linarith
        calc δ = |ν / 2 * (1 - (Real.exp 1 - 1) / (Real.exp 1 + 1))| ^ 2 := (sq_abs _).symm
          _ ≤ |ν / 2 * (1 - Real.tanh (Q / 2))| ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
          _ = (ν / 2 * (1 - Real.tanh (Q / 2))) ^ 2 := sq_abs _
    have hset_pos : 0 < ∫ Q in Icc (0 : ℝ) 1, auxQCondDensity ν α D_x D_Q w Q * gap w Q := by
      have hconst_int : IntegrableOn (fun _ : ℝ ↦ d_min * δ) (Icc (0 : ℝ) 1) :=
        integrableOn_const (by simp)
      have hmono := setIntegral_mono_on hconst_int (hint_gap w).integrableOn measurableSet_Icc
        fun Q hQ ↦ mul_le_mul (hd_on_Icc Q hQ) (hgap_on_Icc Q hQ) hδ_pos.le
          (auxQCondDensity_nonneg hα w Q)
      rw [setIntegral_const, Measure.real, Real.volume_Icc] at hmono
      simp only [sub_zero, ENNReal.toReal_ofReal zero_le_one, smul_eq_mul, one_mul] at hmono
      exact (mul_pos (half_pos hg_min_pos) hδ_pos).trans_le hmono
    exact hset_pos.trans_le (setIntegral_le_integral (hint_gap w)
      (ae_of_all _ fun Q ↦ mul_nonneg (auxQCondDensity_nonneg hα w Q) (sq_nonneg _)))
  have hlt_w : ∀ w : Bool,
      (∫ Q : ℝ,
        auxQCondDensity ν α D_x D_Q w Q *
          (-indirectNaiveForce ν Q * (ν * trapSpin w + indirectNaiveForce ν Q))) <
        (1 / 2 : ℝ) * maxExtractablePower ν := by
    intro w
    have hbase := (integrable_auxQCondDensity hα hD_x hD_Q (Or.inl hν) w).1
    have hrew : (fun Q : ℝ ↦
        auxQCondDensity ν α D_x D_Q w Q *
          (-indirectNaiveForce ν Q * (ν * trapSpin w + indirectNaiveForce ν Q))) =
        fun Q : ℝ ↦
          auxQCondDensity ν α D_x D_Q w Q * maxExtractablePower ν -
            auxQCondDensity ν α D_x D_Q w Q * gap w Q := by
      ext Q
      rw [hdecomp w Q]
      ring
    rw [hrew, integral_sub (hbase.mul_const _) (hint_gap w), integral_mul_const,
      integral_auxQCondDensity hα hD_x hD_Q (Or.inl hν) w]
    linarith [hgap_pos w]
  unfold indirectNaivePower
  rw [Fintype.sum_bool]
  linarith [hlt_w true, hlt_w false]

/-- Linearised naïve indirect protocol `F_{\rm ext, lin}^{(n)}(Q) = -\nu Q / 4` (Eq. (25)). -/
def indirectLinearizedForce (ν Q : ℝ) : ℝ :=
  -(ν * Q) / 4

/-- Definitional expansion of `indirectLinearizedForce`. -/
theorem indirectLinearizedForce_def (ν Q : ℝ) :
    indirectLinearizedForce ν Q = -(ν * Q) / 4 := by
  simp [indirectLinearizedForce]

/-- Average extracted power `\langle \dot{W}[F_{\rm ext, lin}^{(n)}] \rangle` of the linearised
naïve indirect protocol. -/
def indirectLinearizedPower (ν α D_x D_Q : ℝ) : ℝ :=
  ∑ w : Bool,
    ∫ Q : ℝ,
      auxQCondDensity ν α D_x D_Q w Q *
        (-indirectLinearizedForce ν Q * (ν * trapSpin w + indirectLinearizedForce ν Q))

/-- Exact closed-form average power of the linearised naïve indirect protocol for all `\mathrm{Pe}`
and `D_Q` (Eq. (25)):
`\langle \dot{W}[F_{\rm ext, lin}^{(n)}] \rangle = \dot{W}_{\rm max}
[\frac{\mathrm{Pe}}{8}(1 - \frac{\mathrm{Pe}}{4}) - \frac{D_Q}{8\alpha}]`. -/
theorem indirectLinearizedPower_eq {ν α D_x D_Q : ℝ}
    (hα : 0 < α) (hD_x : 0 < D_x) (hD_Q : 0 ≤ D_Q) (hne : ν ≠ 0 ∨ 0 < D_Q) :
    indirectLinearizedPower ν α D_x D_Q =
      maxExtractablePower ν *
        ((pecletNumber ν α D_x / 8) * (1 - pecletNumber ν α D_x / 4) - D_Q / (8 * α)) := by
  have hint_w : ∀ w : Bool,
      (∫ Q : ℝ,
        auxQCondDensity ν α D_x D_Q w Q *
          (-indirectLinearizedForce ν Q * (ν * trapSpin w + indirectLinearizedForce ν Q))) =
      (ν ^ 2 / 4) * (trapSpin w * ∫ Q : ℝ, Q * auxQCondDensity ν α D_x D_Q w Q) -
        (ν ^ 2 / 16) * (∫ Q : ℝ, Q ^ 2 * auxQCondDensity ν α D_x D_Q w Q) := by
    intro w
    obtain ⟨_, h1, h2⟩ := integrable_auxQCondDensity hα hD_x hD_Q hne w
    have hrew :
        (fun Q : ℝ ↦
          auxQCondDensity ν α D_x D_Q w Q *
            (-indirectLinearizedForce ν Q * (ν * trapSpin w + indirectLinearizedForce ν Q))) =
        fun Q : ℝ ↦
          ((ν ^ 2 / 4) * trapSpin w) * (Q * auxQCondDensity ν α D_x D_Q w Q) -
            (ν ^ 2 / 16) * (Q ^ 2 * auxQCondDensity ν α D_x D_Q w Q) := by
      ext Q
      rw [indirectLinearizedForce_def]
      ring
    rw [hrew, integral_sub (h1.const_mul _) (h2.const_mul _),
      integral_const_mul, integral_const_mul]
    ring
  unfold indirectLinearizedPower
  rw [Fintype.sum_bool, hint_w true, hint_w false]
  have hcorr := auxQ_corr_eq hα hD_x hD_Q hne
  rw [Fintype.sum_bool] at hcorr
  have hsec := auxQ_second_moment_eq hα hD_x hD_Q hne
  have hsec_split :
      (∫ Q : ℝ, Q ^ 2 * auxQCondDensity ν α D_x D_Q true Q) +
        (∫ Q : ℝ, Q ^ 2 * auxQCondDensity ν α D_x D_Q false Q) =
      ∫ Q : ℝ, Q ^ 2 * auxQMarginalDensity ν α D_x D_Q Q := by
    obtain ⟨_, _, h2T⟩ := integrable_auxQCondDensity hα hD_x hD_Q hne true
    obtain ⟨_, _, h2F⟩ := integrable_auxQCondDensity hα hD_x hD_Q hne false
    rw [← integral_add h2T h2F]
    refine integral_congr_ae (ae_of_all _ fun Q ↦ ?_)
    dsimp only
    rw [auxQMarginalDensity_def]
    ring
  rw [maxExtractablePower_apply, pecletNumber_apply]
  linear_combination (ν ^ 2 / 4) * hcorr - (ν ^ 2 / 16) * (hsec_split.trans hsec)

/-- Critical measurement noise threshold `D_{Q, c} = \alpha \mathrm{Pe}(1 - \mathrm{Pe}/4)` where
the linearised naïve indirect protocol power vanishes (Section III.B, line 396). -/
def indirectLinearizedCritNoise (α Pe : ℝ) : ℝ :=
  α * Pe * (1 - Pe / 4)

/-- Pointwise evaluation of `indirectLinearizedCritNoise`. -/
@[simp]
theorem indirectLinearizedCritNoise_apply (α Pe : ℝ) :
    indirectLinearizedCritNoise α Pe = α * Pe * (1 - Pe / 4) := by
  simp [indirectLinearizedCritNoise]

/-- For `0 < α`, `0 < D_x`, `0 ≤ D_Q`, and `ν ≠ 0`, the linearised naïve indirect protocol extracts
strictly positive average power if and only if `D_Q < indirectLinearizedCritNoise α Pe`. -/
theorem indirectLinearizedPower_pos_iff {ν α D_x D_Q : ℝ}
    (hα : 0 < α) (hD_x : 0 < D_x) (hD_Q : 0 ≤ D_Q) (hν : ν ≠ 0) :
    0 < indirectLinearizedPower ν α D_x D_Q ↔
      D_Q < indirectLinearizedCritNoise α (pecletNumber ν α D_x) := by
  rw [indirectLinearizedPower_eq hα hD_x hD_Q (Or.inl hν),
    mul_pos_iff_of_pos_left (maxExtractablePower_pos hν), indirectLinearizedCritNoise_apply]
  constructor <;> intro h
  · have h1 : D_Q / (8 * α) < pecletNumber ν α D_x / 8 * (1 - pecletNumber ν α D_x / 4) := by
      linarith
    rw [div_lt_iff₀ (by positivity)] at h1
    linarith
  · have h1 : D_Q / (8 * α) < pecletNumber ν α D_x / 8 * (1 - pecletNumber ν α D_x / 4) := by
      rw [div_lt_iff₀ (by positivity)]
      linarith
    linarith

/-- Strict antitonicity of `indirectLinearizedPower ν α D_x` in the measurement noise `D_Q ≥ 0`
when `0 < α`, `0 < D_x`, and `ν ≠ 0`. -/
theorem indirectLinearizedPower_strictAnti_DQ {ν α D_x : ℝ}
    (hα : 0 < α) (hD_x : 0 < D_x) (hν : ν ≠ 0) :
    StrictAntiOn (fun D_Q : ℝ ↦ indirectLinearizedPower ν α D_x D_Q) (Ici 0) := by
  intro D₁ hD₁ D₂ hD₂ hlt
  dsimp only
  rw [indirectLinearizedPower_eq hα hD_x hD₁ (Or.inl hν),
    indirectLinearizedPower_eq hα hD_x hD₂ (Or.inl hν)]
  refine mul_lt_mul_of_pos_left ?_ (maxExtractablePower_pos hν)
  have hdiv : D₁ / (8 * α) < D₂ / (8 * α) := div_lt_div_of_pos_right hlt (by positivity)
  linarith

/-- Closed-form informational efficiency `\eta^{(n)}_{\rm lin}` of the linearised naïve indirect
protocol (Eq. (26)). -/
def indirectLinearizedEfficiency (ν α D_x D_Q β : ℝ) : ℝ :=
  indirectLinearizedPower ν α D_x D_Q /
    (β⁻¹ * indirectExcessEPR α D_Q (pecletNumber ν α D_x))

/-- Explicit closed-form formula for `\eta^{(n)}_{\rm lin}` (Eq. (26)). -/
theorem indirectLinearizedEfficiency_eq {ν α D_x D_Q β : ℝ}
    (hα : 0 < α) (hD_x : 0 < D_x) (hD_Q : 0 < D_Q) :
    indirectLinearizedEfficiency ν α D_x D_Q β =
      (β * maxExtractablePower ν *
        ((pecletNumber ν α D_x / 8) * (1 - pecletNumber ν α D_x / 4) - D_Q / (8 * α))) /
      (2 * α * ((α * pecletNumber ν α D_x / D_Q) * (1 + pecletNumber ν α D_x / 4) + 1)) := by
  unfold indirectLinearizedEfficiency
  rw [indirectLinearizedPower_eq hα hD_x hD_Q.le (Or.inr hD_Q), indirectExcessEPR_eq_factor]
  rcases eq_or_ne β 0 with rfl | hβ
  · simp
  · field_simp [hβ]

/-- Dimensionless Stokes–Einstein reduction (`D_x = \beta^{-1}`, so `\beta \dot{W}_{\rm max} /
\alpha = \mathrm{Pe} / 4`) expressing `\eta^{(n)}_{\rm lin}` solely in terms of `\mathrm{Pe}` and
`r = D_Q / \alpha` (Section III.B, line 404). -/
theorem indirectLinearizedEfficiency_stokesEinstein {ν α D_x D_Q β : ℝ}
    (hα : 0 < α) (hD_x : 0 < D_x) (hD_Q : 0 < D_Q) (hSE : D_x = β⁻¹) :
    let Pe := pecletNumber ν α D_x
    let r := D_Q / α
    indirectLinearizedEfficiency ν α D_x D_Q β =
      ((Pe / 4) * ((Pe / 8) * (1 - Pe / 4) - r / 8)) /
        (2 * ((Pe / r) * (1 + Pe / 4) + 1)) := by
  intro Pe r
  have hβ : β ≠ 0 := by
    intro h0
    rw [h0, inv_zero] at hSE
    linarith
  have hβW : β * maxExtractablePower ν / α = Pe / 4 := by
    dsimp only [Pe]
    rw [maxExtractablePower_apply, pecletNumber_apply, hSE]
    field_simp [hα.ne', hβ]
  rw [indirectLinearizedEfficiency_eq hα hD_x hD_Q]
  dsimp only [Pe, r]
  have hr : α * pecletNumber ν α D_x / D_Q = pecletNumber ν α D_x / (D_Q / α) := by
    field_simp [hα.ne', hD_Q.ne']
  rw [hr]
  calc (β * maxExtractablePower ν *
          ((pecletNumber ν α D_x / 8) * (1 - pecletNumber ν α D_x / 4) - D_Q / (8 * α))) /
        (2 * α * ((pecletNumber ν α D_x / (D_Q / α)) * (1 + pecletNumber ν α D_x / 4) + 1))
      = ((β * maxExtractablePower ν / α) *
          ((pecletNumber ν α D_x / 8) * (1 - pecletNumber ν α D_x / 4) - (D_Q / α) / 8)) /
        (2 * ((pecletNumber ν α D_x / (D_Q / α)) * (1 + pecletNumber ν α D_x / 4) + 1)) := by
        field_simp [hα.ne']
    _ = ((pecletNumber ν α D_x / 4) *
          ((pecletNumber ν α D_x / 8) * (1 - pecletNumber ν α D_x / 4) - (D_Q / α) / 8)) /
        (2 * ((pecletNumber ν α D_x / (D_Q / α)) * (1 + pecletNumber ν α D_x / 4) + 1)) := by
        rw [hβW]

/-- Erratum 4 counterexample: for all `0 < α`, `0 < D_Q`, `0 < D_x`, `0 < β`, and `ν ≠ 0`,
whenever `α < D_Q` (`1 < D_Q / α`), the linearised naïve efficiency `\eta^{(n)}_{\rm lin}` is
strictly negative (in particular, at `\mathrm{Pe} = 2.159` and `D_Q / \alpha = 2.797`, where
`arXiv:2401.08496v1` line 404 & Fig. 4 caption report a positive global maximum `\simeq 0.0794`).
-/
theorem erratum_lin_naive_efficiency_neg {ν α D_x D_Q β : ℝ}
    (hα : 0 < α) (hD_x : 0 < D_x) (hD_Q : 0 < D_Q) (hβ : 0 < β) (hν : ν ≠ 0)
    (hr : α < D_Q) :
    indirectLinearizedEfficiency ν α D_x D_Q β < 0 := by
  have hPe : 0 < pecletNumber ν α D_x := pecletNumber_pos hν hα hD_x
  rw [indirectLinearizedEfficiency_eq hα hD_x hD_Q]
  refine div_neg_of_neg_of_pos ?_ ?_
  · refine mul_neg_of_pos_of_neg (mul_pos hβ (maxExtractablePower_pos hν)) ?_
    have hquad : (pecletNumber ν α D_x / 8) * (1 - pecletNumber ν α D_x / 4) ≤ 1 / 8 := by
      nlinarith [sq_nonneg (pecletNumber ν α D_x - 2)]
    have hgt : (1 / 8 : ℝ) < D_Q / (8 * α) := by
      rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
      linarith
    linarith
  · have hpos1 : 0 < (α * pecletNumber ν α D_x / D_Q) * (1 + pecletNumber ν α D_x / 4) :=
      mul_pos (div_pos (mul_pos hα hPe) hD_Q) (by linarith)
    nlinarith

/-- Unboundedness of the nonlinear naïve indirect efficiency at large `\mathrm{Pe}` under the
Stokes–Einstein relation `D_x = \beta^{-1}` (Eq. (27)): if average extracted power is bounded below
by `c * \dot{W}_{\rm max}` (`0 < c`) along `D_Q = \alpha \mathrm{Pe}^2`, the efficiency diverges to
`+\infty` as `\mathrm{Pe} \to \infty`. -/
theorem tendsto_indirectNaiveEfficiency_unbounded {α β c : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hc : 0 < c)
    (W : ℝ → ℝ) (hW : ∀ Pe : ℝ, 0 < Pe → c * (α * Pe / (4 * β)) ≤ W Pe) :
    Tendsto (fun Pe : ℝ ↦ W Pe / (β⁻¹ * indirectExcessEPR α (α * Pe ^ 2) Pe)) atTop atTop := by
  have hlower : ∀ᶠ Pe : ℝ in atTop,
      (c / 8) * (Pe / (1 / Pe + 1 / 4 + 1)) ≤
        W Pe / (β⁻¹ * indirectExcessEPR α (α * Pe ^ 2) Pe) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with Pe hPe
    have hden_eq : β⁻¹ * indirectExcessEPR α (α * Pe ^ 2) Pe =
        (2 * α / β) * (1 / Pe + 1 / 4 + 1) := by
      rw [indirectExcessEPR_eq_factor]
      field_simp [hα.ne', hβ.ne', hPe.ne']
    have hden_pos : 0 < (2 * α / β) * (1 / Pe + 1 / 4 + 1) := by positivity
    rw [hden_eq, le_div_iff₀ hden_pos]
    have hrhs : (c / 8) * (Pe / (1 / Pe + 1 / 4 + 1)) * ((2 * α / β) * (1 / Pe + 1 / 4 + 1)) =
        c * (α * Pe / (4 * β)) := by
      have hne : 1 / Pe + 1 / 4 + 1 ≠ 0 := by positivity
      field_simp [hne]
      ring
    rw [hrhs]
    exact hW Pe hPe
  have hquot_lb : ∀ᶠ Pe : ℝ in atTop,
      (4 / 9 : ℝ) * Pe ≤ Pe / (1 / Pe + 1 / 4 + 1) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with Pe hPe
    have hinv_le : 1 / Pe ≤ 1 := by
      rw [div_le_one (by linarith)]
      exact hPe
    have hden_le : 1 / Pe + 1 / 4 + 1 ≤ 9 / 4 := by linarith
    have hden_pos : 0 < 1 / Pe + 1 / 4 + 1 := by positivity
    rw [le_div_iff₀ hden_pos]
    nlinarith
  have hlim_quot : Tendsto (fun Pe : ℝ ↦ Pe / (1 / Pe + 1 / 4 + 1)) atTop atTop :=
    tendsto_atTop_mono' atTop hquot_lb (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 4 / 9))
  exact tendsto_atTop_mono' atTop hlower (hlim_quot.const_mul_atTop (by positivity))

/-! ### 4. Section III.C: Bayesian Indirect Protocol (`Eqs. (28)–(32)`) -/

/-- Gaussian-convolved posterior motility probability `P(w = \pm 1 | Q)` computed via Bayes'
theorem with the zero-noise surrogate `P(\mathfrak{Q}) \simeq P(\tilde{Q})` and Ornstein–Uhlenbeck
kernel `\mathcal{N}(Q; \tilde{Q}, D_Q / (2\alpha))` (Eq. (28)). -/
def indirectBayesianCondProb (ν α D_x D_Q : ℝ) (w : Bool) (Q : ℝ) : ℝ :=
  ∫ qT : ℝ,
    indirectPosteriorProb qT w *
      ProbabilityTheory.gaussianPDFReal qT (Real.toNNReal (D_Q / (2 * α))) Q *
      (auxQTildeMarginalDensity ν α D_x qT / auxQMarginalDensity ν α D_x D_Q Q)

private lemma integrable_indirectBayesianCondProb_integrand {ν α D_x D_Q : ℝ}
    (hα : 0 < α) (hD_x : 0 < D_x) (hD_Q : 0 < D_Q) (hν : ν ≠ 0) (w : Bool) (Q : ℝ) :
    Integrable (fun qT : ℝ ↦
      indirectPosteriorProb qT w *
        ProbabilityTheory.gaussianPDFReal qT (Real.toNNReal (D_Q / (2 * α))) Q *
        (auxQTildeMarginalDensity ν α D_x qT / auxQMarginalDensity ν α D_x D_Q Q)) := by
  have hint_base := integrable_gaussianPDFReal_mul_auxQTildeMarginalDensity hα hD_x hD_Q hν Q
  let c : ℝ := (auxQMarginalDensity ν α D_x D_Q Q)⁻¹
  refine (hint_base.const_mul |c|).mono' ?_ ?_
  · have hm1 : Measurable (fun qT : ℝ ↦ indirectPosteriorProb qT w) := by
      unfold indirectPosteriorProb
      fun_prop
    have hm2 : Measurable (fun qT : ℝ ↦
        ProbabilityTheory.gaussianPDFReal qT (Real.toNNReal (D_Q / (2 * α))) Q) := by
      unfold ProbabilityTheory.gaussianPDFReal
      fun_prop
    have hm3 : AEStronglyMeasurable (fun qT : ℝ ↦
        auxQTildeMarginalDensity ν α D_x qT / auxQMarginalDensity ν α D_x D_Q Q) := by
      have hintT := (integrable_auxQCondDensity hα hD_x le_rfl (Or.inl hν) true).1
      have hintF := (integrable_auxQCondDensity hα hD_x le_rfl (Or.inl hν) false).1
      have hint_div : Integrable (fun qT : ℝ ↦
          auxQTildeMarginalDensity ν α D_x qT / auxQMarginalDensity ν α D_x D_Q Q) := by
        have heq : (fun qT : ℝ ↦
            auxQTildeMarginalDensity ν α D_x qT / auxQMarginalDensity ν α D_x D_Q Q) =
            fun qT ↦ auxQCondDensity ν α D_x 0 true qT / auxQMarginalDensity ν α D_x D_Q Q +
              auxQCondDensity ν α D_x 0 false qT / auxQMarginalDensity ν α D_x D_Q Q := by
          ext qT
          rw [auxQTildeMarginalDensity_def, auxQMarginalDensity_def]
          ring
        rw [heq]
        exact (hintT.div_const _).add (hintF.div_const _)
      exact hint_div.1
    exact ((hm1.mul hm2).aestronglyMeasurable.mul hm3)
  · filter_upwards with qT
    have hp_pos : 0 < indirectPosteriorProb qT w := indirectPosteriorProb_pos qT w
    have hp_le : indirectPosteriorProb qT w ≤ 1 := by
      have hsum := indirectPosteriorProb_sum qT
      cases w
      · linarith [indirectPosteriorProb_pos qT true]
      · linarith [indirectPosteriorProb_pos qT false]
    have hg_nn : 0 ≤ ProbabilityTheory.gaussianPDFReal qT (Real.toNNReal (D_Q / (2 * α))) Q :=
      ProbabilityTheory.gaussianPDFReal_nonneg _ _ _
    have hm_nn : 0 ≤ auxQTildeMarginalDensity ν α D_x qT := by
      rw [auxQTildeMarginalDensity_def]
      exact auxQMarginalDensity_nonneg hα qT
    have hden_pos : 0 < auxQMarginalDensity ν α D_x D_Q Q :=
      auxQMarginalDensity_pos hα hD_x hD_Q.le (Or.inl hν) Q
    have hterm_nn : 0 ≤ indirectPosteriorProb qT w *
        ProbabilityTheory.gaussianPDFReal qT (Real.toNNReal (D_Q / (2 * α))) Q *
        (auxQTildeMarginalDensity ν α D_x qT / auxQMarginalDensity ν α D_x D_Q Q) :=
      mul_nonneg (mul_nonneg hp_pos.le hg_nn) (div_nonneg hm_nn hden_pos.le)
    rw [Real.norm_of_nonneg hterm_nn]
    have hc_nn : 0 ≤ c := inv_nonneg.mpr hden_pos.le
    rw [abs_of_nonneg hc_nn]
    calc indirectPosteriorProb qT w *
          ProbabilityTheory.gaussianPDFReal qT (Real.toNNReal (D_Q / (2 * α))) Q *
          (auxQTildeMarginalDensity ν α D_x qT / auxQMarginalDensity ν α D_x D_Q Q)
        = indirectPosteriorProb qT w * (c *
            (ProbabilityTheory.gaussianPDFReal qT (Real.toNNReal (D_Q / (2 * α))) Q *
              auxQTildeMarginalDensity ν α D_x qT)) := by
          dsimp only [c]; ring
      _ ≤ 1 * (c *
            (ProbabilityTheory.gaussianPDFReal qT (Real.toNNReal (D_Q / (2 * α))) Q *
              auxQTildeMarginalDensity ν α D_x qT)) :=
          mul_le_mul_of_nonneg_right hp_le (mul_nonneg hc_nn (mul_nonneg hg_nn hm_nn))
      _ = c * (ProbabilityTheory.gaussianPDFReal qT (Real.toNNReal (D_Q / (2 * α))) Q *
            auxQTildeMarginalDensity ν α D_x qT) := one_mul _

/-- Normalization of the Bayesian posterior probabilities `P(w = +1 | Q) + P(w = -1 | Q) = 1`
for `0 < α`, `0 < D_x`, `0 < D_Q`, and `ν ≠ 0`. -/
theorem indirectBayesianCondProb_sum {ν α D_x D_Q : ℝ}
    (hα : 0 < α) (hD_x : 0 < D_x) (hD_Q : 0 < D_Q) (hν : ν ≠ 0) (Q : ℝ) :
    indirectBayesianCondProb ν α D_x D_Q true Q +
      indirectBayesianCondProb ν α D_x D_Q false Q = 1 := by
  have hint_w : ∀ w : Bool,
      Integrable (fun qT : ℝ ↦
        indirectPosteriorProb qT w *
          ProbabilityTheory.gaussianPDFReal qT (Real.toNNReal (D_Q / (2 * α))) Q *
          (auxQTildeMarginalDensity ν α D_x qT / auxQMarginalDensity ν α D_x D_Q Q)) :=
    fun w ↦ integrable_indirectBayesianCondProb_integrand hα hD_x hD_Q hν w Q
  unfold indirectBayesianCondProb
  rw [← integral_add (hint_w true) (hint_w false)]
  have hsum_fn :
      (fun qT : ℝ ↦
        indirectPosteriorProb qT true *
          ProbabilityTheory.gaussianPDFReal qT (Real.toNNReal (D_Q / (2 * α))) Q *
          (auxQTildeMarginalDensity ν α D_x qT / auxQMarginalDensity ν α D_x D_Q Q) +
        indirectPosteriorProb qT false *
          ProbabilityTheory.gaussianPDFReal qT (Real.toNNReal (D_Q / (2 * α))) Q *
          (auxQTildeMarginalDensity ν α D_x qT / auxQMarginalDensity ν α D_x D_Q Q)) =
      fun qT : ℝ ↦
        (auxQMarginalDensity ν α D_x D_Q Q)⁻¹ *
          (ProbabilityTheory.gaussianPDFReal qT (Real.toNNReal (D_Q / (2 * α))) Q *
            auxQTildeMarginalDensity ν α D_x qT) := by
    ext qT
    have hp := indirectPosteriorProb_sum qT
    calc indirectPosteriorProb qT true *
          ProbabilityTheory.gaussianPDFReal qT (Real.toNNReal (D_Q / (2 * α))) Q *
          (auxQTildeMarginalDensity ν α D_x qT / auxQMarginalDensity ν α D_x D_Q Q) +
        indirectPosteriorProb qT false *
          ProbabilityTheory.gaussianPDFReal qT (Real.toNNReal (D_Q / (2 * α))) Q *
          (auxQTildeMarginalDensity ν α D_x qT / auxQMarginalDensity ν α D_x D_Q Q)
        = (indirectPosteriorProb qT true + indirectPosteriorProb qT false) *
            ((auxQMarginalDensity ν α D_x D_Q Q)⁻¹ *
              (ProbabilityTheory.gaussianPDFReal qT (Real.toNNReal (D_Q / (2 * α))) Q *
                auxQTildeMarginalDensity ν α D_x qT)) := by ring
      _ = (auxQMarginalDensity ν α D_x D_Q Q)⁻¹ *
            (ProbabilityTheory.gaussianPDFReal qT (Real.toNNReal (D_Q / (2 * α))) Q *
              auxQTildeMarginalDensity ν α D_x qT) := by rw [hp, one_mul]
  rw [hsum_fn, integral_const_mul,
    auxQMarginalDensity_eq_conv_gaussian hα hD_x hD_Q hν Q,
    inv_mul_cancel₀ (auxQMarginalDensity_pos hα hD_x hD_Q.le (Or.inl hν) Q).ne']

/-- Bayesian indirect feedback protocol `F_{\rm ext}^{(b)}(Q)` (Eq. (30)):
`F_{\rm ext}^{(b)}(Q) = -\frac{\nu}{2} \int d\tilde{Q}\, \frac{e^{\tilde{Q}} - 1}{e^{\tilde{Q}} + 1}
\mathcal{N}(Q; \tilde{Q}, D_Q / (2\alpha)) \frac{P(\tilde{Q})}{P(Q)}`. -/
def indirectBayesianForce (ν α D_x D_Q Q : ℝ) : ℝ :=
  -(ν / 2) *
    ∫ qT : ℝ,
      ((Real.exp qT - 1) / (Real.exp qT + 1)) *
        ProbabilityTheory.gaussianPDFReal qT (Real.toNNReal (D_Q / (2 * α))) Q *
        (auxQTildeMarginalDensity ν α D_x qT / auxQMarginalDensity ν α D_x D_Q Q)

/-- Equivalence of the Bayesian indirect protocol `F_{\rm ext}^{(b)}(Q)` (Eq. (30)) with
`-\frac{\nu}{2}[P(w = +1 | Q) - P(w = -1 | Q)]`. -/
theorem indirectBayesianForce_eq_posterior_diff {ν α D_x D_Q : ℝ}
    (hα : 0 < α) (hD_x : 0 < D_x) (hD_Q : 0 < D_Q) (hν : ν ≠ 0) (Q : ℝ) :
    indirectBayesianForce ν α D_x D_Q Q =
      -(ν / 2) *
        (indirectBayesianCondProb ν α D_x D_Q true Q -
          indirectBayesianCondProb ν α D_x D_Q false Q) := by
  have hintT := integrable_indirectBayesianCondProb_integrand hα hD_x hD_Q hν true Q
  have hintF := integrable_indirectBayesianCondProb_integrand hα hD_x hD_Q hν false Q
  unfold indirectBayesianForce indirectBayesianCondProb
  rw [← integral_sub hintT hintF]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun qT ↦ ?_)
  dsimp only
  simp only [indirectPosteriorProb_def, trapSpin_true, trapSpin_false]
  have hden : (1 + Real.exp qT) ≠ 0 := by positivity
  field_simp [hden]
  ring

/-- Uniform bound `|F_{\rm ext}^{(b)}(Q)| ≤ |\nu| / 2` for `0 < α`, `0 < D_x`, `0 < D_Q`, and
`ν ≠ 0`. -/
theorem abs_indirectBayesianForce_le {ν α D_x D_Q : ℝ}
    (hα : 0 < α) (hD_x : 0 < D_x) (hD_Q : 0 < D_Q) (hν : ν ≠ 0) (Q : ℝ) :
    |indirectBayesianForce ν α D_x D_Q Q| ≤ |ν| / 2 := by
  have hint_base := integrable_gaussianPDFReal_mul_auxQTildeMarginalDensity hα hD_x hD_Q hν Q
  have hden_pos : 0 < auxQMarginalDensity ν α D_x D_Q Q :=
    auxQMarginalDensity_pos hα hD_x hD_Q.le (Or.inl hν) Q
  let c : ℝ := (auxQMarginalDensity ν α D_x D_Q Q)⁻¹
  have hc_nn : 0 ≤ c := inv_nonneg.mpr hden_pos.le
  have hint_dom : Integrable (fun qT : ℝ ↦
      c * (ProbabilityTheory.gaussianPDFReal qT (Real.toNNReal (D_Q / (2 * α))) Q *
        auxQTildeMarginalDensity ν α D_x qT)) :=
    hint_base.const_mul c
  have hbound_pt : ∀ qT : ℝ,
      ‖((Real.exp qT - 1) / (Real.exp qT + 1)) *
        ProbabilityTheory.gaussianPDFReal qT (Real.toNNReal (D_Q / (2 * α))) Q *
        (auxQTildeMarginalDensity ν α D_x qT / auxQMarginalDensity ν α D_x D_Q Q)‖ ≤
      c * (ProbabilityTheory.gaussianPDFReal qT (Real.toNNReal (D_Q / (2 * α))) Q *
        auxQTildeMarginalDensity ν α D_x qT) := by
    intro qT
    have htanh_le : |(Real.exp qT - 1) / (Real.exp qT + 1)| ≤ 1 := by
      rw [← tanh_half_eq_exp_sub_div_add]
      exact (abs_tanh_lt_one (qT / 2)).le
    have hg_nn : 0 ≤ ProbabilityTheory.gaussianPDFReal qT (Real.toNNReal (D_Q / (2 * α))) Q :=
      ProbabilityTheory.gaussianPDFReal_nonneg _ _ _
    have hm_nn : 0 ≤ auxQTildeMarginalDensity ν α D_x qT := by
      rw [auxQTildeMarginalDensity_def]
      exact auxQMarginalDensity_nonneg hα qT
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hg_nn,
      abs_of_nonneg (div_nonneg hm_nn hden_pos.le)]
    calc |(Real.exp qT - 1) / (Real.exp qT + 1)| *
          ProbabilityTheory.gaussianPDFReal qT (Real.toNNReal (D_Q / (2 * α))) Q *
          (auxQTildeMarginalDensity ν α D_x qT / auxQMarginalDensity ν α D_x D_Q Q)
        ≤ 1 * ProbabilityTheory.gaussianPDFReal qT (Real.toNNReal (D_Q / (2 * α))) Q *
            (auxQTildeMarginalDensity ν α D_x qT / auxQMarginalDensity ν α D_x D_Q Q) := by
          refine mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right htanh_le hg_nn) (div_nonneg hm_nn hden_pos.le)
      _ = c * (ProbabilityTheory.gaussianPDFReal qT (Real.toNNReal (D_Q / (2 * α))) Q *
            auxQTildeMarginalDensity ν α D_x qT) := by
          dsimp only [c]; ring
  have hint_norm := norm_integral_le_of_norm_le hint_dom (ae_of_all _ hbound_pt)
  rw [integral_const_mul, auxQMarginalDensity_eq_conv_gaussian hα hD_x hD_Q hν Q] at hint_norm
  have hc_cancel : c * auxQMarginalDensity ν α D_x D_Q Q = 1 :=
    inv_mul_cancel₀ hden_pos.ne'
  rw [hc_cancel, Real.norm_eq_abs] at hint_norm
  unfold indirectBayesianForce
  rw [abs_mul, abs_neg, abs_div, abs_two]
  calc |ν| / 2 *
        |∫ qT : ℝ, ((Real.exp qT - 1) / (Real.exp qT + 1)) *
          ProbabilityTheory.gaussianPDFReal qT (Real.toNNReal (D_Q / (2 * α))) Q *
          (auxQTildeMarginalDensity ν α D_x qT / auxQMarginalDensity ν α D_x D_Q Q)|
      ≤ |ν| / 2 * 1 := mul_le_mul_of_nonneg_left hint_norm (by positivity)
    _ = |ν| / 2 := mul_one _

end Papers.arxiv_2401_08496

end
