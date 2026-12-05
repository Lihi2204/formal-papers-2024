module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianya Li, Yongpeng Wu, Junyuan Gao, Wenjun
   Zhang, Xiang-Gen Xia, Derrick Wing Kwan Ng, Chengshan Xiao, "Asynchronous MIMO-OFDM Massive
   Unsourced Random Access with Codeword Collisions", arXiv:2405.11883 (v1),
   https://arxiv.org/abs/2405.11883. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Decision.NeymanPearson
public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.Probability.Distributions.ChiSquared.Basic
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.PDF

import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.Chi.Gaussian
import TauCeti.Probability.Distributions.ChiSquared.Quantile
import TauCeti.Probability.Distributions.Gamma.Quantile
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Neyman–Pearson Collision Detection under Complex Gaussian Channel Differences

This module formalizes the Neyman–Pearson binary hypothesis testing model for detecting codeword
collisions from channel-difference matrices $\mathbf{X} \in \mathbb{C}^{K \times M}$, under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Under $\mathcal{H}_0$ (no collision) and $\mathcal{H}_1$ ($n \ge 1$ collided nodes), the
vectorized matrix entries follow centered isotropic proper complex Gaussian distributions with
variances $\sigma_0^2 = 2\hat{\sigma}_e^2$ and $\sigma_1^2 = 2\hat{\sigma}_e^2 + n\sigma_h^2$.
We derive:

- the closed-form complex Gaussian density and log-likelihood ratio in terms of
  $\|\mathbf{X}\|_F^2$ and the effective variance
  $\sigma^2 = \sigma_0^2 \sigma_1^2 / (\sigma_1^2 - \sigma_0^2)$;
- an explicit counterexample showing that the paper's literal threshold expression
  $2KM \sigma^2 \ln(\gamma_0 \sigma_1 / \sigma_0)$ is inequivalent to $L(\mathbf{X}) \ge \gamma_0$
  whenever $\gamma_0 \ne 1$ and $2KM \ne 1$, together with the sharp repaired threshold
  $\sigma^2 \ln \gamma_0 + KM \sigma^2 \ln(\sigma_1^2 / \sigma_0^2)$;
- the exact false-alarm probability $1 - \Gamma_{2KM}(\gamma / \hat{\sigma}_e^2)$ via the scaled
  chi-squared law of $\|\mathbf{X}\|_F^2$ under $\mathcal{H}_0$, and exact level-$\zeta$ size at
  the quantile threshold $\gamma_c = \hat{\sigma}_e^2 \Gamma_{2KM}^{-1}(1 - \zeta)$;
- Neyman–Pearson optimality (`ProbabilityTheory.IsMostPowerfulTest`) of the Frobenius-norm
  threshold test at level $\zeta \in (0, 1)$, obtained from Karlin–Rubin monotone likelihood ratio
  optimality, together with a concrete non-vacuity witness.
-/

public section

namespace Papers.arxiv_2405_11883

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped ComplexOrder Matrix Matrix.Norms.Frobenius ENNReal

/-! ### Variance Parameters and Likelihood Ratio -/

/-- Effective variance $\sigma^2 = \sigma_0^2 \sigma_1^2 / (\sigma_1^2 - \sigma_0^2)$ appearing in
the Gaussian log-likelihood ratio exponent. -/
def npEffectiveVariance (σ₀Sq σ₁Sq : ℝ) : ℝ :=
  (σ₀Sq * σ₁Sq) / (σ₁Sq - σ₀Sq)

/-- Definitional unfolding of `npEffectiveVariance`. -/
lemma npEffectiveVariance_def (σ₀Sq σ₁Sq : ℝ) :
    npEffectiveVariance σ₀Sq σ₁Sq = (σ₀Sq * σ₁Sq) / (σ₁Sq - σ₀Sq) := (rfl)

/-- Closed-form likelihood ratio $L(z) = (\sigma_0 / \sigma_1)^{2KM} \exp(\|z\|_F^2 / \sigma^2)$
for testing $\mathcal{CN}(0, \sigma_0^2 \mathbf{I})$ against $\mathcal{CN}(0, \sigma_1^2
\mathbf{I})$ on $K \times M$ complex matrices. -/
def npLikelihoodRatioFormula (K M : ℕ) (σ₀Sq σ₁Sq : ℝ) (z : Fin K × Fin M → ℂ) : ℝ :=
  (Real.sqrt σ₀Sq / Real.sqrt σ₁Sq) ^ (2 * K * M) *
    Real.exp ((∑ p, ‖z p‖ ^ 2) / npEffectiveVariance σ₀Sq σ₁Sq)

/-- Definitional unfolding of `npLikelihoodRatioFormula`. -/
lemma npLikelihoodRatioFormula_def (K M : ℕ) (σ₀Sq σ₁Sq : ℝ) :
    npLikelihoodRatioFormula K M σ₀Sq σ₁Sq = fun z ↦
      (Real.sqrt σ₀Sq / Real.sqrt σ₁Sq) ^ (2 * K * M) *
        Real.exp ((∑ p, ‖z p‖ ^ 2) / npEffectiveVariance σ₀Sq σ₁Sq) := (rfl)

/-- Pointwise evaluation of `npLikelihoodRatioFormula`. -/
@[simp, grind =]
lemma npLikelihoodRatioFormula_apply (K M : ℕ) (σ₀Sq σ₁Sq : ℝ) (z : Fin K × Fin M → ℂ) :
    npLikelihoodRatioFormula K M σ₀Sq σ₁Sq z =
      (Real.sqrt σ₀Sq / Real.sqrt σ₁Sq) ^ (2 * K * M) *
        Real.exp ((∑ p, ‖z p‖ ^ 2) / npEffectiveVariance σ₀Sq σ₁Sq) := (rfl)

/-- The literal threshold formula $2KM\sigma^2 \ln(\gamma_0 \sigma_1 / \sigma_0)$ written in the
source appendix, which differs from the true equivalent threshold by a factor of $2KM$ on
$\ln \gamma_0$. -/
def npLiteralThreshold (K M : ℕ) (σ₀Sq σ₁Sq γ₀ : ℝ) : ℝ :=
  2 * (K : ℝ) * (M : ℝ) * npEffectiveVariance σ₀Sq σ₁Sq *
    Real.log (γ₀ * Real.sqrt σ₁Sq / Real.sqrt σ₀Sq)

/-- Definitional unfolding of `npLiteralThreshold`. -/
lemma npLiteralThreshold_def (K M : ℕ) (σ₀Sq σ₁Sq γ₀ : ℝ) :
    npLiteralThreshold K M σ₀Sq σ₁Sq γ₀ =
      2 * (K : ℝ) * (M : ℝ) * npEffectiveVariance σ₀Sq σ₁Sq *
        Real.log (γ₀ * Real.sqrt σ₁Sq / Real.sqrt σ₀Sq) := (rfl)

/-- The sharp repaired threshold
$\sigma^2 \ln \gamma_0 + KM \sigma^2 \ln(\sigma_1^2 / \sigma_0^2)$ equivalent to
$L(z) \ge \gamma_0$. -/
def npRepairedThreshold (K M : ℕ) (σ₀Sq σ₁Sq γ₀ : ℝ) : ℝ :=
  npEffectiveVariance σ₀Sq σ₁Sq * Real.log γ₀ +
    (K : ℝ) * (M : ℝ) * npEffectiveVariance σ₀Sq σ₁Sq * Real.log (σ₁Sq / σ₀Sq)

/-- Definitional unfolding of `npRepairedThreshold`. -/
lemma npRepairedThreshold_def (K M : ℕ) (σ₀Sq σ₁Sq γ₀ : ℝ) :
    npRepairedThreshold K M σ₀Sq σ₁Sq γ₀ =
      npEffectiveVariance σ₀Sq σ₁Sq * Real.log γ₀ +
        (K : ℝ) * (M : ℝ) * npEffectiveVariance σ₀Sq σ₁Sq * Real.log (σ₁Sq / σ₀Sq) := (rfl)

/-- Optimal Neyman–Pearson collision-detection threshold
$\gamma_c = \hat{\sigma}_e^2 \Gamma_{2KM}^{-1}(1 - \zeta)$ at false-alarm level $\zeta$. -/
def npCriticalThreshold (K M : ℕ) (σeSq ζ : ℝ) : ℝ :=
  σeSq * (TauCeti.Probability.chiSquaredMeasure ((2 * K * M : ℕ) : ℝ)).quantile (1 - ζ)

/-- Definitional unfolding of `npCriticalThreshold`. -/
lemma npCriticalThreshold_def (K M : ℕ) (σeSq ζ : ℝ) :
    npCriticalThreshold K M σeSq ζ =
      σeSq * (TauCeti.Probability.chiSquaredMeasure ((2 * K * M : ℕ) : ℝ)).quantile (1 - ζ) :=
  (rfl)

/-- Under positive noise variance $\hat{\sigma}_e^2 > 0$, positive channel power $\sigma_h^2 > 0$,
and $n \ge 1$ collided nodes, the alternative variance exceeds the null variance strictly. -/
theorem npVariances_pos_and_lt {σeSq σhSq : ℝ} {n : ℕ}
    (hσe : 0 < σeSq) (hσh : 0 < σhSq) (hn : 0 < n) :
    0 < 2 * σeSq ∧ 2 * σeSq < 2 * σeSq + (n : ℝ) * σhSq := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  exact ⟨by positivity, lt_add_of_pos_right _ (mul_pos hn_pos hσh)⟩

/-- Positivity of the effective variance whenever $0 < \sigma_0^2 < \sigma_1^2$. -/
theorem npEffectiveVariance_pos {σ₀Sq σ₁Sq : ℝ} (h₀ : 0 < σ₀Sq) (h₀₁ : σ₀Sq < σ₁Sq) :
    0 < npEffectiveVariance σ₀Sq σ₁Sq := by
  rw [npEffectiveVariance_def]
  exact div_pos (mul_pos h₀ (h₀.trans h₀₁)) (sub_pos.mpr h₀₁)

/-- Difference of inverse variances equals the inverse of the effective variance. -/
theorem inv_sub_inv_eq_inv_npEffectiveVariance {σ₀Sq σ₁Sq : ℝ}
    (h₀ : σ₀Sq ≠ 0) (h₁ : σ₁Sq ≠ 0) (h₀₁ : σ₁Sq - σ₀Sq ≠ 0) :
    σ₀Sq⁻¹ - σ₁Sq⁻¹ = (npEffectiveVariance σ₀Sq σ₁Sq)⁻¹ := by
  rw [npEffectiveVariance_def]
  field_simp

/-- The squared Frobenius norm of a complex $K \times M$ matrix equals the sum of squared entry
moduli over `Fin K × Fin M`. -/
theorem frobenius_norm_sq_eq_sum_sq {K M : ℕ} (X : Matrix (Fin K) (Fin M) ℂ) :
    ‖X‖ ^ 2 = ∑ p : Fin K × Fin M, ‖X p.1 p.2‖ ^ 2 := by
  rw [Matrix.frobenius_norm_sq_eq_sum_normSq, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Complex.normSq_eq_norm_sq]

/-! ### Complex Gaussian Density and Likelihood Ratio -/

private lemma posDef_ofReal_smul_one {ι : Type*} [DecidableEq ι]
    {v : ℝ} (hv : 0 < v) :
    ((v : ℂ) • (1 : Matrix ι ι ℂ)).PosDef := by
  have hsmul : v • (1 : Matrix ι ι ℂ) = (v : ℂ) • 1 := by
    ext i j
    simp [Complex.real_smul]
  rw [← hsmul]
  exact Matrix.PosDef.one.smul hv

/-- Exact closed-form density of a centered isotropic proper complex Gaussian law with variance
$v > 0$ on `Fin K × Fin M → ℂ`. -/
theorem properComplexGaussianPDFReal_smul_one {K M : ℕ} {v : ℝ} (hv : 0 < v)
    (z : Fin K × Fin M → ℂ) :
    TauCeti.Probability.properComplexGaussianPDFReal 0 ((v : ℂ) • 1) z =
      Real.exp (-((∑ p, ‖z p‖ ^ 2) / v)) / (Real.pi ^ (K * M) * v ^ (K * M)) := by
  let C : Matrix (Fin K × Fin M) (Fin K × Fin M) ℂ := (v : ℂ) • 1
  have hC : C.PosDef := posDef_ofReal_smul_one hv
  have hvC : (v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv.ne'
  have hinv : C⁻¹ = (v : ℂ)⁻¹ • (1 : Matrix (Fin K × Fin M) (Fin K × Fin M) ℂ) := by
    apply Matrix.inv_eq_left_inv
    simp only [C, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
      mul_inv_cancel₀ hvC, one_smul]
  have hquad : (star (z - 0) ⬝ᵥ C⁻¹ *ᵥ (z - 0)).re = (∑ p, ‖z p‖ ^ 2) / v := by
    rw [sub_zero, hinv, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
    have hdot : star z ⬝ᵥ z = ((∑ p, ‖z p‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      simp only [dotProduct, Pi.star_apply, Complex.star_def]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hdot, ← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.ofReal_re, inv_mul_eq_div]
  have hdet : C.det.re = v ^ (K * M) := by
    simp only [C, Matrix.det_smul, Fintype.card_prod, Fintype.card_fin, Matrix.det_one, mul_one]
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
  rw [TauCeti.Probability.properComplexGaussianPDFReal_of_posDef 0 z hC, hquad, hdet]
  simp [Fintype.card_prod, Fintype.card_fin]

/-- Square-root variance ratio identity $(\sqrt{\sigma_0^2} / \sqrt{\sigma_1^2})^{2KM} =
(\sigma_0^2 / \sigma_1^2)^{KM}$ for nonnegative variances. -/
theorem sqrt_div_sqrt_pow_two_mul (K M : ℕ) {σ₀Sq σ₁Sq : ℝ} (h₀ : 0 ≤ σ₀Sq) (h₁ : 0 ≤ σ₁Sq) :
    (Real.sqrt σ₀Sq / Real.sqrt σ₁Sq) ^ (2 * K * M) = (σ₀Sq / σ₁Sq) ^ (K * M) := by
  have hexp : 2 * K * M = 2 * (K * M) := by ring
  rw [hexp, pow_mul, div_pow, Real.sq_sqrt h₀, Real.sq_sqrt h₁]

/-- Closed-form likelihood ratio of the collision-detection Gaussian densities in terms of the
squared Frobenius norm and effective variance. -/
theorem likelihoodRatio_eq_formula (K M : ℕ) {σ₀Sq σ₁Sq : ℝ}
    (h₀ : 0 < σ₀Sq) (h₀₁ : σ₀Sq < σ₁Sq) (z : Fin K × Fin M → ℂ) :
    TauCeti.Probability.properComplexGaussianPDFReal 0 ((σ₁Sq : ℂ) • 1) z /
        TauCeti.Probability.properComplexGaussianPDFReal 0 ((σ₀Sq : ℂ) • 1) z =
      npLikelihoodRatioFormula K M σ₀Sq σ₁Sq z := by
  have h₁ : 0 < σ₁Sq := h₀.trans h₀₁
  rw [properComplexGaussianPDFReal_smul_one h₁, properComplexGaussianPDFReal_smul_one h₀,
    npLikelihoodRatioFormula_apply, sqrt_div_sqrt_pow_two_mul K M h₀.le h₁.le]
  have hpi : Real.pi ^ (K * M) ≠ 0 := pow_ne_zero _ Real.pi_ne_zero
  have hσ₀ : σ₀Sq ^ (K * M) ≠ 0 := pow_ne_zero _ h₀.ne'
  have hσ₁ : σ₁Sq ^ (K * M) ≠ 0 := pow_ne_zero _ h₁.ne'
  have hexp :
      Real.exp (-((∑ p, ‖z p‖ ^ 2) / σ₁Sq)) / Real.exp (-((∑ p, ‖z p‖ ^ 2) / σ₀Sq)) =
        Real.exp ((∑ p, ‖z p‖ ^ 2) / npEffectiveVariance σ₀Sq σ₁Sq) := by
    rw [← Real.exp_sub]
    congr 1
    have hinv := inv_sub_inv_eq_inv_npEffectiveVariance h₀.ne' h₁.ne' (sub_pos.mpr h₀₁).ne'
    calc
      -((∑ p, ‖z p‖ ^ 2) / σ₁Sq) - -((∑ p, ‖z p‖ ^ 2) / σ₀Sq)
          = (∑ p, ‖z p‖ ^ 2) * (σ₀Sq⁻¹ - σ₁Sq⁻¹) := by ring
      _ = (∑ p, ‖z p‖ ^ 2) * (npEffectiveVariance σ₀Sq σ₁Sq)⁻¹ := by rw [hinv]
      _ = (∑ p, ‖z p‖ ^ 2) / npEffectiveVariance σ₀Sq σ₁Sq := div_eq_mul_inv _ _ |>.symm
  calc
    (Real.exp (-((∑ p, ‖z p‖ ^ 2) / σ₁Sq)) / (Real.pi ^ (K * M) * σ₁Sq ^ (K * M))) /
        (Real.exp (-((∑ p, ‖z p‖ ^ 2) / σ₀Sq)) / (Real.pi ^ (K * M) * σ₀Sq ^ (K * M)))
        = (σ₀Sq / σ₁Sq) ^ (K * M) *
            (Real.exp (-((∑ p, ‖z p‖ ^ 2) / σ₁Sq)) / Real.exp (-((∑ p, ‖z p‖ ^ 2) / σ₀Sq))) := by
          rw [div_pow]
          field_simp
    _ = (σ₀Sq / σ₁Sq) ^ (K * M) *
          Real.exp ((∑ p, ‖z p‖ ^ 2) / npEffectiveVariance σ₀Sq σ₁Sq) := by rw [hexp]

/-- Explicit power-and-exponential form of the Gaussian likelihood ratio without square roots. -/
theorem likelihoodRatio_eq_explicit (K M : ℕ) {σ₀Sq σ₁Sq : ℝ}
    (h₀ : 0 < σ₀Sq) (h₀₁ : σ₀Sq < σ₁Sq) (z : Fin K × Fin M → ℂ) :
    TauCeti.Probability.properComplexGaussianPDFReal 0 ((σ₁Sq : ℂ) • 1) z /
        TauCeti.Probability.properComplexGaussianPDFReal 0 ((σ₀Sq : ℂ) • 1) z =
      (σ₀Sq / σ₁Sq) ^ (K * M) *
        Real.exp ((∑ p, ‖z p‖ ^ 2) / npEffectiveVariance σ₀Sq σ₁Sq) := by
  rw [likelihoodRatio_eq_formula K M h₀ h₀₁ z, npLikelihoodRatioFormula_apply,
    sqrt_div_sqrt_pow_two_mul K M h₀.le (h₀.trans h₀₁).le]

/-! ### Threshold Equivalence and Erratum Repair -/

/-- Equivalence between `npRepairedThreshold` expressed with variance ratios and with standard
deviation ratios. -/
theorem npRepairedThreshold_eq_sqrt (K M : ℕ) {σ₀Sq σ₁Sq : ℝ}
    (h₀ : 0 < σ₀Sq) (h₁ : 0 < σ₁Sq) (γ₀ : ℝ) :
    npRepairedThreshold K M σ₀Sq σ₁Sq γ₀ =
      npEffectiveVariance σ₀Sq σ₁Sq * Real.log γ₀ +
        2 * (K : ℝ) * (M : ℝ) * npEffectiveVariance σ₀Sq σ₁Sq *
          Real.log (Real.sqrt σ₁Sq / Real.sqrt σ₀Sq) := by
  have hlog : Real.log (σ₁Sq / σ₀Sq) = 2 * Real.log (Real.sqrt σ₁Sq / Real.sqrt σ₀Sq) := by
    have hsq : σ₁Sq / σ₀Sq = (Real.sqrt σ₁Sq / Real.sqrt σ₀Sq) ^ 2 := by
      rw [div_pow, Real.sq_sqrt h₁.le, Real.sq_sqrt h₀.le]
    rw [hsq, Real.log_pow]
    norm_num
  rw [npRepairedThreshold_def, hlog]
  ring

/-- Counterexample refuting the literal threshold formula $2KM\sigma^2 \ln(\gamma_0 \sigma_1 /
\sigma_0)$ at $K = 1, M = 1, \sigma_0^2 = 1, \sigma_1^2 = 2, \gamma_0 = e$ (realized by
$\hat{\sigma}_e^2 = 1/2, \sigma_h^2 = 1, n = 1$): the literal threshold evaluates to
$4 + 2\ln 2$, whereas the true equivalent threshold is $2 + 2\ln 2$. -/
theorem equ_app_2_3_literal_counterexample :
    ¬ (∀ z : Fin 1 × Fin 1 → ℂ,
      Real.exp 1 ≤ npLikelihoodRatioFormula 1 1 1 2 z ↔
        npLiteralThreshold 1 1 1 2 (Real.exp 1) ≤ ∑ p, ‖z p‖ ^ 2) := by
  intro hall
  let S : ℝ := 3 + 2 * Real.log 2
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hS_pos : 0 ≤ S := by dsimp [S]; linarith
  let z : Fin 1 × Fin 1 → ℂ := fun _ ↦ (Real.sqrt S : ℂ)
  have hz_sum : ∑ p : Fin 1 × Fin 1, ‖z p‖ ^ 2 = S := by
    simp [z, Real.sq_sqrt hS_pos]
  have hσ : npEffectiveVariance 1 2 = 2 := by
    rw [npEffectiveVariance_def]
    norm_num
  have hL : npLikelihoodRatioFormula 1 1 1 2 z = Real.exp (3 / 2) := by
    rw [npLikelihoodRatioFormula_apply, sqrt_div_sqrt_pow_two_mul 1 1 zero_le_one (by norm_num),
      hz_sum, hσ]
    simp only [mul_one, pow_one, S]
    have hhalf : (1 / 2 : ℝ) = Real.exp (-Real.log 2) := by
      rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]
    calc
      (1 / 2 : ℝ) * Real.exp ((3 + 2 * Real.log 2) / 2)
          = Real.exp (-Real.log 2) * Real.exp (3 / 2 + Real.log 2) := by
            rw [hhalf]; congr 2; ring
      _ = Real.exp (-Real.log 2 + (3 / 2 + Real.log 2)) := (Real.exp_add _ _).symm
      _ = Real.exp (3 / 2) := by congr 1; ring
  have hLHS : Real.exp 1 ≤ npLikelihoodRatioFormula 1 1 1 2 z := by
    rw [hL]
    exact Real.exp_le_exp.mpr (by norm_num)
  have hγ_lit : npLiteralThreshold 1 1 1 2 (Real.exp 1) = 4 + 2 * Real.log 2 := by
    rw [npLiteralThreshold_def, hσ]
    simp only [Nat.cast_one, Real.sqrt_one, div_one, mul_one]
    rw [Real.log_mul (Real.exp_pos 1).ne' (Real.sqrt_ne_zero'.mpr (by norm_num)), Real.log_exp]
    have hlog_sqrt : Real.log (Real.sqrt 2) = Real.log 2 / 2 := by
      rw [Real.sqrt_eq_rpow, Real.log_rpow (by norm_num)]
      ring
    rw [hlog_sqrt]
    ring
  have hRHS := (hall z).mp hLHS
  rw [hz_sum, hγ_lit] at hRHS
  dsimp [S] at hRHS
  linarith

/-- Sharp repaired threshold equivalence: for $0 < \sigma_0^2 < \sigma_1^2$ and $\gamma_0 > 0$,
$L(z) \ge \gamma_0$ holds if and only if $\|z\|_F^2 \ge \gamma_{\mathrm{rep}}$. -/
theorem equ_app_2_3_repaired (K M : ℕ) {σ₀Sq σ₁Sq γ₀ : ℝ}
    (h₀ : 0 < σ₀Sq) (h₀₁ : σ₀Sq < σ₁Sq) (hγ₀ : 0 < γ₀) (z : Fin K × Fin M → ℂ) :
    γ₀ ≤ npLikelihoodRatioFormula K M σ₀Sq σ₁Sq z ↔
      npRepairedThreshold K M σ₀Sq σ₁Sq γ₀ ≤ ∑ p, ‖z p‖ ^ 2 := by
  have h₁ : 0 < σ₁Sq := h₀.trans h₀₁
  have hσ_pos : 0 < npEffectiveVariance σ₀Sq σ₁Sq := npEffectiveVariance_pos h₀ h₀₁
  have hratio_pos : 0 < (σ₀Sq / σ₁Sq) ^ (K * M) := pow_pos (div_pos h₀ h₁) _
  rw [npLikelihoodRatioFormula_apply, sqrt_div_sqrt_pow_two_mul K M h₀.le h₁.le,
    npRepairedThreshold_def]
  have hmul :
      γ₀ ≤ (σ₀Sq / σ₁Sq) ^ (K * M) *
          Real.exp ((∑ p, ‖z p‖ ^ 2) / npEffectiveVariance σ₀Sq σ₁Sq) ↔
        γ₀ * (σ₁Sq / σ₀Sq) ^ (K * M) ≤
          Real.exp ((∑ p, ‖z p‖ ^ 2) / npEffectiveVariance σ₀Sq σ₁Sq) := by
    have hinv : ((σ₀Sq / σ₁Sq) ^ (K * M))⁻¹ = (σ₁Sq / σ₀Sq) ^ (K * M) := by
      rw [← inv_pow, inv_div]
    rw [← div_le_iff₀' hratio_pos, div_eq_mul_inv, hinv]
  have hlog :
      Real.log (γ₀ * (σ₁Sq / σ₀Sq) ^ (K * M)) =
        Real.log γ₀ + (K : ℝ) * (M : ℝ) * Real.log (σ₁Sq / σ₀Sq) := by
    rw [Real.log_mul hγ₀.ne' (pow_ne_zero _ (div_pos h₁ h₀).ne'), Real.log_pow]
    push_cast
    ring
  rw [hmul, ← Real.log_le_log_iff (mul_pos hγ₀ (pow_pos (div_pos h₁ h₀) _)) (Real.exp_pos _),
    Real.log_exp, hlog, le_div_iff₀ hσ_pos]
  constructor <;> intro h <;> linarith

/-! ### Chi-Squared Distribution of Squared Frobenius Norm and False-Alarm Probability -/

/-- Under a centered isotropic proper complex Gaussian law with coordinate variance $v \ge 0$ on
`Fin K × Fin M → ℂ`, the squared Frobenius norm $\sum_p \|z_p\|^2$ follows the chi-squared law
with $2KM$ degrees of freedom scaled by $v / 2$. -/
theorem map_sum_norm_sq_properComplexGaussianMeasure (K M : ℕ) {v : ℝ} (hv : 0 ≤ v) :
    (TauCeti.Probability.properComplexGaussianMeasure (0 : Fin K × Fin M → ℂ) ((v : ℂ) • 1)).map
        (fun z ↦ ∑ p, ‖z p‖ ^ 2) =
      (TauCeti.Probability.chiSquaredMeasure ((2 * K * M : ℕ) : ℝ)).map ((v / 2) * ·) := by
  let ι := Fin K × Fin M
  have hvsmul : (v : ℂ) • (1 : Matrix ι ι ℂ) = v • (1 : Matrix ι ι ℂ) := by
    ext i j
    simp [Complex.real_smul]
  have hcov :
      TauCeti.Probability.complexGaussianRealCovariance ((v : ℂ) • (1 : Matrix ι ι ℂ)) =
        (v / 2) • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) := by
    rw [TauCeti.Probability.complexGaussianRealCovariance_def, hvsmul,
      Matrix.realify_smul, Matrix.realify_one, smul_smul, div_eq_inv_mul]
  have hmult :
      multivariateGaussian (0 : EuclideanSpace ℝ (ι ⊕ ι))
          ((v / 2) • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)) =
        (stdGaussian (EuclideanSpace ℝ (ι ⊕ ι))).map (fun y ↦ Real.sqrt (v / 2) • y) := by
    have h := TauCeti.Probability.map_add_smul_multivariateGaussian
      (0 : EuclideanSpace ℝ (ι ⊕ ι)) (Matrix.PosSemidef.one) (0 : EuclideanSpace ℝ (ι ⊕ ι))
      (Real.sqrt (v / 2))
    simp only [zero_add, smul_zero, Real.sq_sqrt (by positivity : 0 ≤ v / 2),
      multivariateGaussian_zero_one] at h
    exact h.symm
  have hgauss :
      TauCeti.Probability.properComplexGaussianMeasure (0 : ι → ℂ) ((v : ℂ) • 1) =
        (stdGaussian (EuclideanSpace ℝ (ι ⊕ ι))).map
          (fun y ↦ (TauCeti.complexToRealEuclidean ι).symm (Real.sqrt (v / 2) • y)) := by
    rw [TauCeti.Probability.properComplexGaussianMeasure_def, map_zero, hcov, hmult,
      Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  have hcomp_norm (y : EuclideanSpace ℝ (ι ⊕ ι)) :
      ∑ p : ι, ‖(TauCeti.complexToRealEuclidean ι).symm (Real.sqrt (v / 2) • y) p‖ ^ 2 =
        (v / 2) * ‖y‖ ^ 2 := by
    have hinner :
        ∑ p : ι, ‖(TauCeti.complexToRealEuclidean ι).symm (Real.sqrt (v / 2) • y) p‖ ^ 2 =
          ‖Real.sqrt (v / 2) • y‖ ^ 2 := by
      have hre := TauCeti.inner_complexToRealEuclidean ι
        ((TauCeti.complexToRealEuclidean ι).symm (Real.sqrt (v / 2) • y))
        ((TauCeti.complexToRealEuclidean ι).symm (Real.sqrt (v / 2) • y))
      rw [ContinuousLinearEquiv.apply_symm_apply, real_inner_self_eq_norm_sq] at hre
      rw [hre]
      simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.re_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    rw [hinner, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt (by positivity : 0 ≤ v / 2)]
  have hstd := TauCeti.Probability.stdGaussian_map_norm_sq (EuclideanSpace ℝ (ι ⊕ ι))
  have hfinrank :
      (Module.finrank ℝ (EuclideanSpace ℝ (ι ⊕ ι)) : ℝ) = ((2 * K * M : ℕ) : ℝ) := by
    rw [finrank_euclideanSpace, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin]
    have hnat : K * M + K * M = 2 * K * M := by ring
    rw [hnat]
  rw [hgauss, Measure.map_map (by fun_prop) (by fun_prop)]
  have hfun :
      (fun z : ι → ℂ ↦ ∑ p, ‖z p‖ ^ 2) ∘
          (fun y : EuclideanSpace ℝ (ι ⊕ ι) ↦
            (TauCeti.complexToRealEuclidean ι).symm (Real.sqrt (v / 2) • y)) =
        ((v / 2) * ·) ∘ (fun y : EuclideanSpace ℝ (ι ⊕ ι) ↦ ‖y‖ ^ 2) :=
    funext hcomp_norm
  rw [hfun, ← Measure.map_map (by fun_prop) (by fun_prop), hstd, hfinrank]

private lemma measure_sum_norm_sq_eq_zero {K M : ℕ} (hK : 0 < K) (hM : 0 < M)
    {v : ℝ} (hv : 0 < v) (γ : ℝ) :
    TauCeti.Probability.properComplexGaussianMeasure (0 : Fin K × Fin M → ℂ) ((v : ℂ) • 1)
        {z | ∑ p, ‖z p‖ ^ 2 = γ} = 0 := by
  let P := TauCeti.Probability.properComplexGaussianMeasure
    (0 : Fin K × Fin M → ℂ) ((v : ℂ) • 1)
  let T : (Fin K × Fin M → ℂ) → ℝ := fun z ↦ ∑ p, ‖z p‖ ^ 2
  have hT : Measurable T := by fun_prop
  have hk_pos : (0 : ℝ) < ((2 * K * M : ℕ) : ℝ) := by
    exact_mod_cast (by positivity : 0 < 2 * K * M)
  have hmap : P.map T =
      (TauCeti.Probability.chiSquaredMeasure ((2 * K * M : ℕ) : ℝ)).map ((v / 2) * ·) :=
    map_sum_norm_sq_properComplexGaussianMeasure K M hv.le
  have hpre : {z | T z = γ} = T ⁻¹' {γ} := rfl
  rw [hpre, ← Measure.map_apply hT (measurableSet_singleton γ), hmap,
    Measure.map_apply (by fun_prop) (measurableSet_singleton γ)]
  have hpre2 : ((v / 2) * ·) ⁻¹' ({γ} : Set ℝ) = {γ / (v / 2)} := by
    ext x
    simp only [mem_preimage, mem_singleton_iff]
    rw [eq_comm, mul_comm, eq_div_iff (half_pos hv).ne', eq_comm]
  rw [hpre2]
  exact TauCeti.Probability.chiSquaredMeasure_singleton hk_pos (γ / (v / 2))

/-- Exact false-alarm probability on the strict region $\{\|z\|_F^2 > \gamma\}$ under
$\mathcal{H}_0$: $P_0(\|z\|_F^2 > \gamma) = 1 - \Gamma_{2KM}(\gamma / \hat{\sigma}_e^2)$. -/
theorem falseAlarmProb_Ioi_eq {K M : ℕ} (hK : 0 < K) (hM : 0 < M)
    {σeSq : ℝ} (hσe : 0 < σeSq) (γ : ℝ) :
    (TauCeti.Probability.properComplexGaussianMeasure
        (0 : Fin K × Fin M → ℂ) ((2 * σeSq : ℂ) • 1)).real {z | γ < ∑ p, ‖z p‖ ^ 2} =
      1 - cdf (TauCeti.Probability.chiSquaredMeasure ((2 * K * M : ℕ) : ℝ)) (γ / σeSq) := by
  let P₀ := TauCeti.Probability.properComplexGaussianMeasure
    (0 : Fin K × Fin M → ℂ) ((2 * σeSq : ℂ) • 1)
  let T : (Fin K × Fin M → ℂ) → ℝ := fun z ↦ ∑ p, ‖z p‖ ^ 2
  have hT : Measurable T := by fun_prop
  have hk_nonneg : (0 : ℝ) ≤ ((2 * K * M : ℕ) : ℝ) := by positivity
  let _ : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure ((2 * K * M : ℕ) : ℝ)) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure hk_nonneg
  have hmap : P₀.map T =
      (TauCeti.Probability.chiSquaredMeasure ((2 * K * M : ℕ) : ℝ)).map (σeSq * ·) := by
    have h0 := map_sum_norm_sq_properComplexGaussianMeasure K M (v := 2 * σeSq) (by positivity)
    have hvc : ((2 * σeSq : ℝ) : ℂ) = (2 * σeSq : ℂ) := by push_cast; rfl
    have hv2 : (2 * σeSq) / 2 = σeSq := by ring
    rwa [hvc, hv2] at h0
  have hpre : {z | γ < T z} = T ⁻¹' Ioi γ := rfl
  have hpre2 : (σeSq * ·) ⁻¹' Ioi γ = Ioi (γ / σeSq) := by
    ext x
    simp only [mem_preimage, mem_Ioi, div_lt_iff₀' hσe]
  rw [hpre, ← map_measureReal_apply hT measurableSet_Ioi, hmap,
    map_measureReal_apply (by fun_prop) measurableSet_Ioi, hpre2,
    Measure.measureReal_Ioi_eq_one_sub_cdf]

/-- Exact false-alarm probability on the closed region $\{\|z\|_F^2 \ge \gamma\}$ under
$\mathcal{H}_0$: $P_0(\|z\|_F^2 \ge \gamma) = 1 - \Gamma_{2KM}(\gamma / \hat{\sigma}_e^2)$. -/
theorem falseAlarmProb_Ici_eq {K M : ℕ} (hK : 0 < K) (hM : 0 < M)
    {σeSq : ℝ} (hσe : 0 < σeSq) (γ : ℝ) :
    (TauCeti.Probability.properComplexGaussianMeasure
        (0 : Fin K × Fin M → ℂ) ((2 * σeSq : ℂ) • 1)).real {z | γ ≤ ∑ p, ‖z p‖ ^ 2} =
      1 - cdf (TauCeti.Probability.chiSquaredMeasure ((2 * K * M : ℕ) : ℝ)) (γ / σeSq) := by
  let P₀ := TauCeti.Probability.properComplexGaussianMeasure
    (0 : Fin K × Fin M → ℂ) ((2 * σeSq : ℂ) • 1)
  have hnull : P₀ {z | ∑ p, ‖z p‖ ^ 2 = γ} = 0 := by
    have h0 := measure_sum_norm_sq_eq_zero hK hM (by positivity : 0 < 2 * σeSq) γ
    have hvc : ((2 * σeSq : ℝ) : ℂ) = (2 * σeSq : ℂ) := by push_cast; rfl
    rwa [hvc] at h0
  have hsplit :
      {z : Fin K × Fin M → ℂ | γ ≤ ∑ p, ‖z p‖ ^ 2} =
        {z | γ < ∑ p, ‖z p‖ ^ 2} ∪ {z | ∑ p, ‖z p‖ ^ 2 = γ} := by
    ext z
    simp only [mem_ofPred_eq, mem_union, le_iff_lt_or_eq, eq_comm]
  have hdisj : Disjoint {z : Fin K × Fin M → ℂ | γ < ∑ p, ‖z p‖ ^ 2}
      {z | ∑ p, ‖z p‖ ^ 2 = γ} := by
    rw [Set.disjoint_left]
    intro z hlt heq
    exact hlt.ne' heq
  have hm₂ : MeasurableSet {z : Fin K × Fin M → ℂ | ∑ p, ‖z p‖ ^ 2 = γ} :=
    measurableSet_eq_fun (by fun_prop) measurable_const
  dsimp only [P₀] at hnull
  rw [hsplit, measureReal_union hdisj hm₂]
  simp only [measureReal_def, hnull, ENNReal.toReal_zero, add_zero]
  exact falseAlarmProb_Ioi_eq hK hM hσe γ

/-- Strict positivity of the critical Neyman–Pearson threshold $\gamma_c$ for every significance
level $\zeta \in (0, 1)$. -/
theorem npCriticalThreshold_pos {K M : ℕ} (hK : 0 < K) (hM : 0 < M)
    {σeSq ζ : ℝ} (hσe : 0 < σeSq) (hζ : ζ ∈ Ioo (0 : ℝ) 1) :
    0 < npCriticalThreshold K M σeSq ζ := by
  have hk_nonneg : (0 : ℝ) ≤ ((2 * K * M : ℕ) : ℝ) := by positivity
  have h1ζ : 1 - ζ ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hζ.2, sub_lt_self 1 hζ.1⟩
  rw [npCriticalThreshold_def, TauCeti.Probability.quantile_chiSquaredMeasure hk_nonneg h1ζ]
  have hs : (0 : ℝ) < ((2 * K * M : ℕ) : ℝ) / 2 := by
    exact div_pos (by exact_mod_cast (by positivity : 0 < 2 * K * M)) two_pos
  have hq : 0 < TauCeti.inverseRegularizedGamma (((2 * K * M : ℕ) : ℝ) / 2) (1 - ζ) :=
    TauCeti.inverseRegularizedGamma_pos hs h1ζ
  positivity

/-- At the critical threshold $\gamma_c = \hat{\sigma}_e^2 \Gamma_{2KM}^{-1}(1 - \zeta)$, the
false-alarm probability on $\{\|z\|_F^2 > \gamma_c\}$ equals $\zeta$. -/
theorem falseAlarmProb_npCriticalThreshold_Ioi {K M : ℕ} (hK : 0 < K) (hM : 0 < M)
    {σeSq ζ : ℝ} (hσe : 0 < σeSq) (hζ : ζ ∈ Ioo (0 : ℝ) 1) :
    (TauCeti.Probability.properComplexGaussianMeasure
        (0 : Fin K × Fin M → ℂ) ((2 * σeSq : ℂ) • 1)).real
        {z | npCriticalThreshold K M σeSq ζ < ∑ p, ‖z p‖ ^ 2} = ζ := by
  have hk_pos : (0 : ℝ) < ((2 * K * M : ℕ) : ℝ) := by
    exact_mod_cast (by positivity : 0 < 2 * K * M)
  let _ : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure ((2 * K * M : ℕ) : ℝ)) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure hk_pos.le
  let _ : NullSingletonClass (TauCeti.Probability.chiSquaredMeasure ((2 * K * M : ℕ) : ℝ)) :=
    TauCeti.Probability.nullSingletonClass_chiSquaredMeasure hk_pos
  rw [falseAlarmProb_Ioi_eq hK hM hσe, npCriticalThreshold_def,
    mul_div_cancel_left₀ _ hσe.ne',
    Measure.cdf_quantile_of_noAtoms _ (sub_pos.mpr hζ.2) (sub_lt_self 1 hζ.1)]
  ring

/-- At the critical threshold $\gamma_c = \hat{\sigma}_e^2 \Gamma_{2KM}^{-1}(1 - \zeta)$, the
false-alarm probability on $\{\|z\|_F^2 \ge \gamma_c\}$ also equals $\zeta$. -/
theorem falseAlarmProb_npCriticalThreshold_Ici {K M : ℕ} (hK : 0 < K) (hM : 0 < M)
    {σeSq ζ : ℝ} (hσe : 0 < σeSq) (hζ : ζ ∈ Ioo (0 : ℝ) 1) :
    (TauCeti.Probability.properComplexGaussianMeasure
        (0 : Fin K × Fin M → ℂ) ((2 * σeSq : ℂ) • 1)).real
        {z | npCriticalThreshold K M σeSq ζ ≤ ∑ p, ‖z p‖ ^ 2} = ζ := by
  rw [falseAlarmProb_Ici_eq hK hM hσe, ← falseAlarmProb_Ioi_eq hK hM hσe]
  exact falseAlarmProb_npCriticalThreshold_Ioi hK hM hσe hζ

/-! ### Neyman–Pearson Optimality -/

/-- Exact level-$\zeta$ size and Neyman–Pearson optimality (`IsMostPowerfulTest`) of any
statistic-threshold test on $\|z\|_F^2$ at threshold $\gamma_c$ with arbitrary tie-breaking weight
$w \in [0, 1]$, for testing $\mathcal{H}_0$ against $\mathcal{H}_1$. -/
theorem isMostPowerfulTest_statThresholdTest {K M n : ℕ} (hK : 0 < K) (hM : 0 < M)
    (hn : 0 < n) {σeSq σhSq ζ w : ℝ} (hσe : 0 < σeSq) (hσh : 0 < σhSq)
    (hζ : ζ ∈ Ioo (0 : ℝ) 1) (hw : w ∈ Icc (0 : ℝ) 1) :
    let P₀ := TauCeti.Probability.properComplexGaussianMeasure
      (0 : Fin K × Fin M → ℂ) ((2 * σeSq : ℂ) • 1)
    let P₁ := TauCeti.Probability.properComplexGaussianMeasure
      (0 : Fin K × Fin M → ℂ) (((2 * σeSq + (n : ℝ) * σhSq) : ℂ) • 1)
    let T : (Fin K × Fin M → ℂ) → ℝ := fun z ↦ ∑ p, ‖z p‖ ^ 2
    let γc := npCriticalThreshold K M σeSq ζ
    testPower (statThresholdTest T γc w) P₀ = ζ ∧
      IsMostPowerfulTest P₀ P₁ ζ (statThresholdTest T γc w) := by
  intro P₀ P₁ T γc
  have hvar := npVariances_pos_and_lt hσe hσh hn
  have h₀ : 0 < 2 * σeSq := hvar.1
  have h₀₁ : 2 * σeSq < 2 * σeSq + (n : ℝ) * σhSq := hvar.2
  have h₁ : 0 < 2 * σeSq + (n : ℝ) * σhSq := h₀.trans h₀₁
  let f : Bool → (Fin K × Fin M → ℂ) → ℝ := fun b ↦
    TauCeti.Probability.properComplexGaussianPDFReal 0
      (((if b then 2 * σeSq + (n : ℝ) * σhSq else 2 * σeSq : ℝ) : ℂ) • 1)
  have hf_meas : ∀ b, Measurable (f b) := fun b ↦
    TauCeti.Probability.measurable_properComplexGaussianPDFReal 0 _
  have hf_nonneg : ∀ b z, 0 ≤ f b z := fun b z ↦
    TauCeti.Probability.properComplexGaussianPDFReal_nonneg 0 _ z
  have hf_int : ∀ b, Integrable (f b) volume := fun b ↦
    TauCeti.Probability.integrable_properComplexGaussianPDFReal 0 _
  have hP₀_eq : P₀ = volume.withDensity (fun z ↦ ENNReal.ofReal (f false z)) := by
    have hvc : ((2 * σeSq : ℝ) : ℂ) = (2 * σeSq : ℂ) := by push_cast; rfl
    dsimp only [P₀]
    rw [← hvc, TauCeti.Probability.properComplexGaussianMeasure_eq_withDensity 0
      (posDef_ofReal_smul_one h₀), TauCeti.Probability.properComplexGaussianPDF_eq_ofReal]
    rfl
  have hP₁_eq : P₁ = volume.withDensity (fun z ↦ ENNReal.ofReal (f true z)) := by
    have hvc : ((2 * σeSq + (n : ℝ) * σhSq : ℝ) : ℂ) =
        (2 * σeSq + (n : ℝ) * σhSq : ℂ) := by
      push_cast; rfl
    dsimp only [P₁]
    rw [← hvc, TauCeti.Probability.properComplexGaussianMeasure_eq_withDensity 0
      (posDef_ofReal_smul_one h₁), TauCeti.Probability.properComplexGaussianPDF_eq_ofReal]
    rfl
  have hprob : ∀ b, IsProbabilityMeasure (volume.withDensity fun z ↦ ENNReal.ofReal (f b z)) := by
    intro b
    cases b
    · rw [← hP₀_eq]; infer_instance
    · rw [← hP₁_eq]; infer_instance
  have hT : Measurable T := by fun_prop
  have hmlr : HasMonotoneLikelihoodRatio volume T f := by
    rw [hasMonotoneLikelihoodRatio_iff]
    intro b₀ b₁ hb
    cases b₀ <;> cases b₁
    · refine ⟨fun _ ↦ 1, monotone_const, fun _ ↦ zero_le_one,
        Filter.Eventually.of_forall fun z ↦ (one_mul _).symm⟩
    · refine ⟨fun u ↦ (2 * σeSq / (2 * σeSq + (n : ℝ) * σhSq)) ^ (K * M) *
          Real.exp (u / npEffectiveVariance (2 * σeSq) (2 * σeSq + (n : ℝ) * σhSq)), ?_, ?_, ?_⟩
      · intro u₁ u₂ hu
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
        exact div_le_div_of_nonneg_right hu (npEffectiveVariance_pos h₀ h₀₁).le
      · intro u; positivity
      · refine Filter.Eventually.of_forall fun z ↦ ?_
        have hf0_pos : 0 < f false z :=
          TauCeti.Probability.properComplexGaussianPDFReal_pos 0 z (posDef_ofReal_smul_one h₀)
        have hrat := likelihoodRatio_eq_explicit K M h₀ h₀₁ z
        change f true z / f false z = _ at hrat
        rw [div_eq_iff hf0_pos.ne'] at hrat
        exact hrat
    · exact absurd hb (by decide)
    · refine ⟨fun _ ↦ 1, monotone_const, fun _ ↦ zero_le_one,
        Filter.Eventually.of_forall fun z ↦ (one_mul _).symm⟩
  have hpow : testPower (statThresholdTest T γc w) P₀ = ζ := by
    let ψ := statThresholdTest T γc w
    let ψ₀ := ({z : Fin K × Fin M → ℂ | γc < T z}).indicator (1 : (Fin K × Fin M → ℂ) → ℝ)
    have hψ_ae : ψ =ᵐ[P₀] ψ₀ := by
      have hnull : P₀ {z | T z = γc} = 0 := by
        have h0' := measure_sum_norm_sq_eq_zero hK hM h₀ γc
        have hvc : ((2 * σeSq : ℝ) : ℂ) = (2 * σeSq : ℂ) := by push_cast; rfl
        dsimp only [P₀, T]
        rwa [hvc] at h0'
      filter_upwards [compl_mem_ae_iff.mpr hnull] with z hz
      change z ∉ {z | T z = γc} at hz
      rw [mem_ofPred_eq] at hz
      change statThresholdTest T γc w z = ψ₀ z
      rw [statThresholdTest_apply]
      by_cases hgt : γc < T z
      · simp [ψ₀, hgt]
      · simp [ψ₀, hgt, hz]
    have hm_gt : MeasurableSet {z : Fin K × Fin M → ℂ | γc < T z} :=
      measurableSet_lt measurable_const hT
    calc
      testPower ψ P₀ = ∫ z, ψ z ∂P₀ := testPower_def ψ P₀
      _ = ∫ z, ψ₀ z ∂P₀ := integral_congr_ae hψ_ae
      _ = testPower ψ₀ P₀ := (testPower_def ψ₀ P₀).symm
      _ = P₀.real {z | γc < T z} := testPower_indicator_one hm_gt P₀
      _ = ζ := falseAlarmProb_npCriticalThreshold_Ioi hK hM hσe hζ
  have hUMP := isUMPTest_statThresholdTest_withDensity hT hf_meas hf_nonneg hf_int
    hmlr false γc hw
  rw [← hP₀_eq, hpow] at hUMP
  refine ⟨hpow, ?_⟩
  rw [isMostPowerfulTest_iff]
  rw [isUMPTest_iff] at hUMP
  refine ⟨hUMP.1, ?_, fun φ hφ hφ_size ↦ ?_⟩
  · have hle0 := hUMP.2.1 false (show false ≤ false from le_rfl)
    rwa [← hP₀_eq] at hle0
  · have hφ_all : ∀ b ∈ ({b : Bool | b ≤ false} : Set Bool),
        testPower φ (volume.withDensity fun x ↦ ENNReal.ofReal (f b x)) ≤ ζ := by
      intro b hb
      cases b
      · rwa [← hP₀_eq]
      · exact absurd hb (by decide)
    have hres := hUMP.2.2 φ hφ hφ_all true (Bool.false_le true)
    rwa [← hP₁_eq] at hres

/-- Neyman–Pearson optimality of the strict threshold collision detector
$\varphi_c(z) = \mathbf{1}\{\|z\|_F^2 > \gamma_c\}$ at false-alarm level $\zeta \in (0, 1)$. -/
theorem isMostPowerfulTest_npDetection_lt {K M n : ℕ} (hK : 0 < K) (hM : 0 < M)
    (hn : 0 < n) {σeSq σhSq ζ : ℝ} (hσe : 0 < σeSq) (hσh : 0 < σhSq)
    (hζ : ζ ∈ Ioo (0 : ℝ) 1) :
    let P₀ := TauCeti.Probability.properComplexGaussianMeasure
      (0 : Fin K × Fin M → ℂ) ((2 * σeSq : ℂ) • 1)
    let P₁ := TauCeti.Probability.properComplexGaussianMeasure
      (0 : Fin K × Fin M → ℂ) (((2 * σeSq + (n : ℝ) * σhSq) : ℂ) • 1)
    let γc := npCriticalThreshold K M σeSq ζ
    let φc : (Fin K × Fin M → ℂ) → ℝ := fun z ↦ if γc < ∑ p, ‖z p‖ ^ 2 then 1 else 0
    testPower φc P₀ = ζ ∧ IsMostPowerfulTest P₀ P₁ ζ φc := by
  intro P₀ P₁ γc φc
  have hmain := isMostPowerfulTest_statThresholdTest hK hM hn hσe hσh hζ
    (w := 0) ⟨le_rfl, zero_le_one⟩
  dsimp only at hmain
  have heq : statThresholdTest (fun z : Fin K × Fin M → ℂ ↦ ∑ p, ‖z p‖ ^ 2) γc 0 = φc := by
    funext z
    rw [statThresholdTest_apply]
    dsimp only [φc]
    split_ifs <;> rfl
  dsimp only [P₀, P₁]
  rw [← heq]
  exact hmain

/-- Neyman–Pearson optimality of the closed threshold collision detector
$\varphi_c^{\ge}(z) = \mathbf{1}\{\|z\|_F^2 \ge \gamma_c\}$ at false-alarm level $\zeta \in (0,
1)$. -/
theorem isMostPowerfulTest_npDetection_le {K M n : ℕ} (hK : 0 < K) (hM : 0 < M)
    (hn : 0 < n) {σeSq σhSq ζ : ℝ} (hσe : 0 < σeSq) (hσh : 0 < σhSq)
    (hζ : ζ ∈ Ioo (0 : ℝ) 1) :
    let P₀ := TauCeti.Probability.properComplexGaussianMeasure
      (0 : Fin K × Fin M → ℂ) ((2 * σeSq : ℂ) • 1)
    let P₁ := TauCeti.Probability.properComplexGaussianMeasure
      (0 : Fin K × Fin M → ℂ) (((2 * σeSq + (n : ℝ) * σhSq) : ℂ) • 1)
    let γc := npCriticalThreshold K M σeSq ζ
    let φc : (Fin K × Fin M → ℂ) → ℝ := fun z ↦ if γc ≤ ∑ p, ‖z p‖ ^ 2 then 1 else 0
    testPower φc P₀ = ζ ∧ IsMostPowerfulTest P₀ P₁ ζ φc := by
  intro P₀ P₁ γc φc
  have hmain := isMostPowerfulTest_statThresholdTest hK hM hn hσe hσh hζ
    (w := 1) ⟨zero_le_one, le_rfl⟩
  dsimp only at hmain
  have heq : statThresholdTest (fun z : Fin K × Fin M → ℂ ↦ ∑ p, ‖z p‖ ^ 2) γc 1 = φc := by
    funext z
    rw [statThresholdTest_apply]
    by_cases hgt : γc < ∑ p, ‖z p‖ ^ 2
    · simp [φc, hgt, hgt.le]
    · by_cases heq' : ∑ p, ‖z p‖ ^ 2 = γc
      · simp [φc, heq']
      · have hnot : ¬ γc ≤ ∑ p, ‖z p‖ ^ 2 := fun hle ↦ heq' (le_antisymm (not_lt.mp hgt) hle)
        simp [φc, hgt, heq', hnot]
  dsimp only [P₀, P₁]
  rw [← heq]
  exact hmain

/-- The likelihood-ratio test $\mathbf{1}\{L(z) \ge \gamma_0\}$ at the matched critical ratio
$\gamma_0 = (\sigma_0^2 / \sigma_1^2)^{KM} \exp(\gamma_c / \sigma^2)$ coincides pointwise with
$\mathbf{1}\{\|z\|_F^2 \ge \gamma_c\}$ and is most powerful at level $\zeta$. -/
theorem isMostPowerfulTest_npLikelihoodRatioTest {K M n : ℕ} (hK : 0 < K) (hM : 0 < M)
    (hn : 0 < n) {σeSq σhSq ζ : ℝ} (hσe : 0 < σeSq) (hσh : 0 < σhSq)
    (hζ : ζ ∈ Ioo (0 : ℝ) 1) :
    let σ₀Sq := 2 * σeSq
    let σ₁Sq := 2 * σeSq + (n : ℝ) * σhSq
    let γc := npCriticalThreshold K M σeSq ζ
    let γ₀ := (σ₀Sq / σ₁Sq) ^ (K * M) * Real.exp (γc / npEffectiveVariance σ₀Sq σ₁Sq)
    let P₀ := TauCeti.Probability.properComplexGaussianMeasure
      (0 : Fin K × Fin M → ℂ) ((σ₀Sq : ℂ) • 1)
    let P₁ := TauCeti.Probability.properComplexGaussianMeasure
      (0 : Fin K × Fin M → ℂ) ((σ₁Sq : ℂ) • 1)
    let φL : (Fin K × Fin M → ℂ) → ℝ :=
      fun z ↦ if γ₀ ≤ npLikelihoodRatioFormula K M σ₀Sq σ₁Sq z then 1 else 0
    0 < γ₀ ∧ npRepairedThreshold K M σ₀Sq σ₁Sq γ₀ = γc ∧
      testPower φL P₀ = ζ ∧ IsMostPowerfulTest P₀ P₁ ζ φL := by
  intro σ₀Sq σ₁Sq γc γ₀ P₀ P₁ φL
  have hvar := npVariances_pos_and_lt hσe hσh hn
  have h₀ : 0 < σ₀Sq := hvar.1
  have h₀₁ : σ₀Sq < σ₁Sq := hvar.2
  have h₁ : 0 < σ₁Sq := h₀.trans h₀₁
  have hσ_pos : 0 < npEffectiveVariance σ₀Sq σ₁Sq := npEffectiveVariance_pos h₀ h₀₁
  have hγ₀_pos : 0 < γ₀ := mul_pos (pow_pos (div_pos h₀ h₁) _) (Real.exp_pos _)
  have hrep : npRepairedThreshold K M σ₀Sq σ₁Sq γ₀ = γc := by
    rw [npRepairedThreshold_def]
    have hlog_γ₀ : Real.log γ₀ =
        (K : ℝ) * (M : ℝ) * Real.log (σ₀Sq / σ₁Sq) + γc / npEffectiveVariance σ₀Sq σ₁Sq := by
      dsimp [γ₀]
      rw [Real.log_mul (pow_ne_zero _ (div_pos h₀ h₁).ne') (Real.exp_pos _).ne',
        Real.log_pow, Real.log_exp]
      push_cast
      rfl
    have hlog_inv : Real.log (σ₀Sq / σ₁Sq) + Real.log (σ₁Sq / σ₀Sq) = 0 := by
      rw [← Real.log_mul (div_pos h₀ h₁).ne' (div_pos h₁ h₀).ne', div_mul_div_cancel₀ h₁.ne',
        div_self h₀.ne', Real.log_one]
    rw [hlog_γ₀]
    calc
      npEffectiveVariance σ₀Sq σ₁Sq *
            ((K : ℝ) * (M : ℝ) * Real.log (σ₀Sq / σ₁Sq) + γc / npEffectiveVariance σ₀Sq σ₁Sq) +
          (K : ℝ) * (M : ℝ) * npEffectiveVariance σ₀Sq σ₁Sq * Real.log (σ₁Sq / σ₀Sq)
          = (K : ℝ) * (M : ℝ) * npEffectiveVariance σ₀Sq σ₁Sq *
              (Real.log (σ₀Sq / σ₁Sq) + Real.log (σ₁Sq / σ₀Sq)) +
            npEffectiveVariance σ₀Sq σ₁Sq * (γc / npEffectiveVariance σ₀Sq σ₁Sq) := by ring
      _ = γc := by rw [hlog_inv, mul_zero, zero_add, mul_div_cancel₀ _ hσ_pos.ne']
  have heq : φL = fun z ↦ if γc ≤ ∑ p, ‖z p‖ ^ 2 then 1 else 0 := by
    funext z
    dsimp [φL]
    have hiff := equ_app_2_3_repaired K M h₀ h₀₁ hγ₀_pos z
    rw [hrep] at hiff
    simp only [hiff]
  have hle := isMostPowerfulTest_npDetection_le hK hM hn hσe hσh hζ
  dsimp only at hle
  have hP₀_cast : P₀ = TauCeti.Probability.properComplexGaussianMeasure
      (0 : Fin K × Fin M → ℂ) ((2 * σeSq : ℂ) • 1) := by
    dsimp only [P₀, σ₀Sq]; push_cast; rfl
  have hP₁_cast : P₁ = TauCeti.Probability.properComplexGaussianMeasure
      (0 : Fin K × Fin M → ℂ) (((2 * σeSq + (n : ℝ) * σhSq) : ℂ) • 1) := by
    dsimp only [P₁, σ₁Sq]; push_cast; rfl
  rw [heq, hP₀_cast, hP₁_cast]
  exact ⟨hγ₀_pos, hrep, hle.1, hle.2⟩

/-! ### Non-Vacuity Witness -/

/-- Concrete joint non-vacuity witness at $K = 1, M = 1, \hat{\sigma}_e^2 = 1, \sigma_h^2 = 1,
n = 1, \zeta = 1/10$: the critical threshold is positive, the false-alarm probability equals
$1/10$, and the threshold test is Neyman–Pearson most powerful at level $1/10$. -/
theorem npDetection_nonvacuity :
    let P₀ := TauCeti.Probability.properComplexGaussianMeasure
      (0 : Fin 1 × Fin 1 → ℂ) ((2 * (1 : ℝ) : ℂ) • 1)
    let P₁ := TauCeti.Probability.properComplexGaussianMeasure
      (0 : Fin 1 × Fin 1 → ℂ) (((2 * (1 : ℝ) + ((1 : ℕ) : ℝ) * (1 : ℝ)) : ℂ) • 1)
    let γc := npCriticalThreshold 1 1 1 (1 / 10)
    0 < γc ∧
      P₀.real {z | γc ≤ ∑ p, ‖z p‖ ^ 2} = 1 / 10 ∧
      IsMostPowerfulTest P₀ P₁ (1 / 10) (fun z ↦ if γc < ∑ p, ‖z p‖ ^ 2 then 1 else 0) := by
  have hζ : (1 / 10 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have hpos := npCriticalThreshold_pos (K := 1) (M := 1) one_pos one_pos zero_lt_one hζ
  have hfa := falseAlarmProb_npCriticalThreshold_Ici (K := 1) (M := 1) one_pos one_pos
    zero_lt_one hζ
  have hmp := (isMostPowerfulTest_npDetection_lt (K := 1) (M := 1) (n := 1)
    one_pos one_pos one_pos zero_lt_one zero_lt_one hζ).2
  exact ⟨hpos, hfa, hmp⟩

end

end Papers.arxiv_2405_11883
