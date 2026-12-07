/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Umut Şimşekli, Mert Gürbüzbalaban, Sinan
   Yıldırım, Lingjiong Zhu, "Privacy of SGD under Gaussian or Heavy-Tailed Noise: Guarantees
   without Gradient Clipping", arXiv:2403.02051 (v2), https://arxiv.org/abs/2403.02051. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_02051.GDPrivacy
public import Papers.arxiv_2403_02051.StochasticGradientDescent

import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Witness Counterexamples for Source Discrepancies in `arXiv:2403.02051v2`

Provides self-contained Lean witnesses under standard Lean axioms (`[propext, Classical.choice,
Quot.sound]`) documenting the mathematical discrepancies in
`main.tex` detailed in `Papers/arxiv-2403.02051/README.md`
(`## Formalization Notes`), in addition to `lem_erg_new_p_linear_sigma_counterexample` in
`GDContraction.lean` and the refutation of `HasUniversalStablePoint` in
`thm_dp_gd_withoutasmp_d2_nonvacuity` in `GDPrivacy.lean`.

## Main declarations

* `Papers.«arxiv-2403.02051».erratum_vnorm_cond_covariance_mismatch`: refutes the unscaled
  $\phi \sigma^2 I_d$ subordination covariance in Lemma 15 (`main.tex` lines 847–848), verifying
  that covariance $2 \phi \sigma^2 I_d$ (`mvnStep`) is needed to match `scaledNoiseLaw` (Eq. (10)).
* `Papers.«arxiv-2403.02051».erratum_vnorm_cond_kl_half`: evaluates the Gaussian KL divergence
  at unit separation and unit variance, refuting the missing $1 / 2$ factor on `main.tex` line 891.
* `Papers.«arxiv-2403.02051».erratum_large_p_young_b1_b2_algebra`: verifies the exact Young
  exponent repair in `gdLargePB1` (Lemma 9 proof, `main.tex` lines 1348–1350).
* `Papers.«arxiv-2403.02051».erratum_withoutasmp_contraction_gt_one`: witnesses
  $(1 - 2\eta m + \eta^2 K_1^2)^{p/2} > 1$ when $\eta > 2m / K_1^2$ (Lemma 11 proof,
  `main.tex` line 1494).
* `Papers.«arxiv-2403.02051».erratum_fraclap_sign_opposite`: exhibits
  `fracLaplacianGenerator (3 / 2) (lyapunovV 0 (5 / 4)) 0 > 0` while
  `TauCeti.RealFracSobolev.fracLaplacianPointwise ((3 / 2) / 2) (lyapunovV 0 (5 / 4)) 0 < 0`
  (Eq. (45), `main.tex` line 1162).
* `Papers.«arxiv-2403.02051».erratum_sgd_powerset_empty_of_gt`: exhibits
  `Finset.powersetCard b Finset.univ = ∅` when $b > n$ (Lemma 20, `main.tex` line 1608).

## Source correspondence

`main.tex` (`arXiv:2403.02051v2`), lines 847–848, 891, 1162,
1348–1350, 1494, and 1608.
-/

public section

noncomputable section

open InformationTheory MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace Papers.arxiv_2403_02051

/-- Refutes the missing factor of $2$ in Lemma 15 (`main.tex` lines 847–848):
for $d = 1$, $\alpha = 3 / 2$, $\sigma = 1$, binding `stableSubMeasure (3 / 2) 1` against
$\mathcal{N}(0, \phi I_1)$ produces characteristic value $\exp(-(1 / 2)^{3 / 4}) \ne \exp(-1)$ at
the unit vector, whereas `scaledNoiseLaw 1 (3 / 2) 1` has characteristic value $\exp(-1)$. -/
theorem erratum_vnorm_cond_covariance_mismatch :
    (stableSubMeasure (3 / 2) 1).bind
        (fun φ : ℝ ↦ multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1))
          (φ • (1 : Matrix (Fin 1) (Fin 1) ℝ))) ≠
      scaledNoiseLaw 1 (3 / 2) 1 := by
  intro hEq
  let u : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
  have hu : ‖u‖ = 1 := by simp [u]
  let κ : ℝ → Measure (EuclideanSpace ℝ (Fin 1)) := fun φ ↦
    multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1)) (φ • (1 : Matrix (Fin 1) (Fin 1) ℝ))
  have _ : IsProbabilityMeasure (stableSubMeasure (3 / 2) 1) :=
    isProbabilityMeasure_stableSubMeasure (by norm_num) (by norm_num) 1
  have hmeas : Measurable κ :=
    measurable_multivariateGaussian.comp (measurable_const.prodMk (by fun_prop))
  have _ : IsProbabilityMeasure ((stableSubMeasure (3 / 2) 1).bind κ) := ⟨by
    rw [Measure.bind_apply .univ hmeas.aemeasurable]; simp [κ, measure_univ]⟩
  have hcf := congrArg (fun μ : Measure (EuclideanSpace ℝ (Fin 1)) ↦ charFun μ u) hEq
  have hae : ∀ᵐ φ ∂(stableSubMeasure (3 / 2) 1), 0 ≤ φ := by
    rw [ae_iff]
    convert stableSubMeasure_Iio_zero (α := 3 / 2) (by norm_num) (by norm_num) 1 using 2
    ext φ; simp [not_le]
  have hdot : ∀ φ : ℝ,
      u.ofLp ⬝ᵥ (φ • (1 : Matrix (Fin 1) (Fin 1) ℝ)).mulVec u.ofLp = φ := fun φ ↦ by
    have hu0 : u.ofLp 0 = 1 := by simp [u]
    simp [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct, hu0]
  have hcongr : (fun φ : ℝ ↦ ∫ x, Complex.exp (((⟪x, u⟫ : ℝ) : ℂ) * Complex.I) ∂(κ φ)) =ᵐ[
      stableSubMeasure (3 / 2) 1] fun φ ↦ ((Real.exp (-(1 / 2 * φ)) : ℝ) : ℂ) := by
    filter_upwards [hae] with φ hφ
    rw [← charFun_apply, charFun_multivariateGaussian
      (Matrix.PosDef.one.posSemidef.smul hφ) u, hdot φ, Complex.ofReal_exp]
    simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub]
    congr 2; push_cast; ring
  have hint_bnd : Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦
      Complex.exp (((⟪x, u⟫ : ℝ) : ℂ) * Complex.I)) ((stableSubMeasure (3 / 2) 1).bind κ) :=
    Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun _ ↦ by
      rw [Complex.norm_exp_ofReal_mul_I])
  have hlhs : charFun ((stableSubMeasure (3 / 2) 1).bind κ) u =
      ((Real.exp (-((1 / 2 : ℝ) ^ ((3 / 2 : ℝ) / 2))) : ℝ) : ℂ) := by
    rw [charFun_apply, Measure.integral_bind hmeas.aemeasurable hint_bnd,
      integral_congr_ae hcongr, integral_complex_ofReal,
      integral_stableSubMeasure_eq_setIntegral (by norm_num) (by norm_num) one_pos,
      laplace_stableSubDensity (by norm_num) (by norm_num) one_pos (by norm_num), one_mul]
  have hrhs : charFun (scaledNoiseLaw 1 (3 / 2) 1) u = ((Real.exp (-1) : ℝ) : ℂ) := by
    rw [scaledNoiseLaw_def, charFun_apply, integral_map (by fun_prop) (by fun_prop)]
    simp only [one_smul, ← charFun_apply]
    rw [charFun_isotropicStableLaw 1 (by norm_num) (by norm_num) one_pos u, hu, one_mul,
      Real.one_rpow, Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_one]
  change charFun ((stableSubMeasure (3 / 2) 1).bind κ) u =
      charFun (scaledNoiseLaw 1 (3 / 2) 1) u at hcf
  rw [hlhs, hrhs] at hcf
  have hreal : Real.exp (-((1 / 2 : ℝ) ^ ((3 / 2 : ℝ) / 2))) = Real.exp (-1) :=
    Complex.ofReal_injective hcf
  have hexp := Real.exp_injective hreal
  have hpow_lt : (1 / 2 : ℝ) ^ ((3 / 2 : ℝ) / 2) < 1 :=
    Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)
  linarith

/-- Verifies the missing $1 / 2$ factor on `main.tex` line 891: at $d = 1$, unit mean shift
$m_2 - m_1 = e_0$, and covariance $I_1$ ($\phi = 1, \sigma = 1$), the Gaussian KL divergence equals
$1 / 2$ rather than $1$. -/
theorem erratum_vnorm_cond_kl_half :
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
    (klDiv (multivariateGaussian 0 ((1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)))
        (multivariateGaussian e₀ ((1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)))).toReal =
      1 / 2 ∧
      (klDiv (multivariateGaussian 0 ((1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)))
          (multivariateGaussian e₀ ((1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)))).toReal ≠
        ‖e₀ - 0‖ ^ 2 / (1 * (1 : ℝ) ^ 2) := by
  intro e₀
  have hS : ((1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosDef := Matrix.PosDef.one.smul one_pos
  have he : ‖e₀‖ = 1 := by simp [e₀]
  have hid : (1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin e₀ = e₀ := by ext i; simp
  have hkl : (klDiv (multivariateGaussian 0 ((1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)))
      (multivariateGaussian e₀ ((1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)))).toReal = 1 / 2 := by
    rw [toReal_klDiv_multivariateGaussian_same_cov 0 e₀ hS]
    simp only [one_smul, inv_one, sub_zero, hid, real_inner_self_eq_norm_sq, he, one_pow, mul_one]
    norm_num
  exact ⟨hkl, by rw [hkl, sub_zero, he]; norm_num⟩

/-- Verifies the Young-inequality exponent discrepancy on `main.tex` lines 1348–1350: at
$m = 1$, $p = 3 / 2$, $\|\theta - \vartheta_\star\| = 1$, the printed $\mathsf{B}_2 = m p / 4$
gives $(\mathsf{B}_2^{p - 1})^{p / (p - 1)} / (p / (p - 1)) = (3 / 8)^{3 / 2} / 3 \ne 1 / 8$,
whereas `gdLargePB1` uses $(4 / (m p))^{(p - 1) / p}$ so Young's inequality holds with exact
remainder $\frac{m (p - 1)}{4} \|\theta - \vartheta_\star\|^p$. -/
theorem erratum_large_p_young_b1_b2_algebra :
    let m : ℝ := 1; let p : ℝ := 3 / 2
    let B₂_printed : ℝ := m * p / 4
    (B₂_printed ^ (p - 1)) ^ (p / (p - 1)) / (p / (p - 1)) ≠ m * (p - 1) / 4 ∧
      ((4 / (m * p)) ^ ((p - 1) / p)) ^ p = (4 / (m * p)) ^ (p - 1) := by
  intro m p B₂_printed
  constructor
  · have hlhs : (B₂_printed ^ (p - 1)) ^ (p / (p - 1)) / (p / (p - 1)) =
        (3 / 8 : ℝ) ^ (3 / 2 : ℝ) / 3 := by
      dsimp only [B₂_printed, m, p]
      rw [← Real.rpow_mul (by norm_num)]
      norm_num
    have hlt : (3 / 8 : ℝ) ^ (3 / 2 : ℝ) < (3 / 8 : ℝ) ^ (1 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_gt (by norm_num) (by norm_num) (by norm_num)
    rw [Real.rpow_one] at hlt
    rw [hlhs]; linarith
  · dsimp only [m, p]
    rw [← Real.rpow_mul (by norm_num)]
    norm_num

/-- Witnesses that $(1 - 2 \eta m + \eta^2 K_1^2)^{p / 2} > 1$ is possible when $\eta > 2 m /
K_1^2$ (`main.tex` line 1494), justifying the `max 1 ...` guard in `gdGammaWithoutInterpC7`. -/
theorem erratum_withoutasmp_contraction_gt_one :
    let m : ℝ := 1; let K₁ : ℝ := 2; let η : ℝ := 1; let p : ℝ := 1 / 2
    0 < m ∧ m ≤ K₁ ∧ 0 < η ∧ 1 < (1 - 2 * η * m + η ^ 2 * K₁ ^ 2) ^ (p / 2) := by
  refine ⟨one_pos, by norm_num, one_pos, ?_⟩
  norm_num
  exact Real.one_lt_rpow (by norm_num) (by norm_num)

/-- Witnesses the sign difference between `fracLaplacianGenerator` (Eq. (45),
`main.tex` line 1162) and `TauCeti.RealFracSobolev.fracLaplacianPointwise`: at $d = 1$, $\alpha =
3 / 2$, $p = 5 / 4$, the minimum $0$ of $V_p$ gives `fracLaplacianGenerator (3 / 2) (lyapunovV 0 (5
/ 4)) 0 > 0` and `TauCeti.RealFracSobolev.fracLaplacianPointwise ((3 / 2) / 2) (lyapunovV 0 (5 / 4))
0 < 0`. -/
theorem erratum_fraclap_sign_opposite :
    0 < fracLaplacianGenerator (3 / 2) (lyapunovV (0 : EuclideanSpace ℝ (Fin 1)) (5 / 4)) 0 ∧
      TauCeti.RealFracSobolev.fracLaplacianPointwise ((3 / 2) / 2)
        (lyapunovV (0 : EuclideanSpace ℝ (Fin 1)) (5 / 4)) 0 < 0 := by
  have hint := integrable_second_diff_lyapunovV (d := 1) le_rfl (α := 3 / 2) (p := 5 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) 0 0
  let g : EuclideanSpace ℝ (Fin 1) → ℝ := fun y ↦
    (lyapunovV 0 (5 / 4) (0 + y) + lyapunovV 0 (5 / 4) (0 - y) -
      2 * lyapunovV (0 : EuclideanSpace ℝ (Fin 1)) (5 / 4) 0) / ‖y‖ ^ (((1 : ℕ) : ℝ) + 3 / 2)
  have hpos_pt : ∀ y : EuclideanSpace ℝ (Fin 1), y ≠ 0 → 0 < g y := fun y hy ↦ by
    have hV : (1 : ℝ) < lyapunovV (0 : EuclideanSpace ℝ (Fin 1)) (5 / 4) y := by
      rw [lyapunovV_def, sub_zero]
      exact Real.one_lt_rpow (by linarith [sq_pos_of_pos (norm_pos_iff.mpr hy)]) (by norm_num)
    have hV_neg : lyapunovV (0 : EuclideanSpace ℝ (Fin 1)) (5 / 4) (-y) =
        lyapunovV (0 : EuclideanSpace ℝ (Fin 1)) (5 / 4) y := by
      simp [lyapunovV_def]
    have hV0 : lyapunovV (0 : EuclideanSpace ℝ (Fin 1)) (5 / 4) 0 = 1 := by simp [lyapunovV_def]
    dsimp only [g]
    rw [zero_add, zero_sub, hV_neg, hV0]
    exact div_pos (by linarith) (Real.rpow_pos_of_pos (norm_pos_iff.mpr hy) _)
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
  have hsub_ball : Metric.ball e₀ (1 / 2) ⊆ Function.support g := fun y hy ↦ by
    have hy0 : y ≠ 0 := by
      intro h0; subst h0
      rw [Metric.mem_ball, dist_zero_left] at hy
      have he₀ : ‖e₀‖ = 1 := by simp [e₀]
      linarith
    exact (hpos_pt y hy0).ne'
  have hball_pos : 0 < volume (Metric.ball e₀ (1 / 2)) :=
    Metric.measure_ball_pos volume e₀ (by norm_num)
  have hint_pos : 0 < ∫ y, g y := by
    rw [integral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun y ↦ by
      by_cases hy : y = 0
      · subst hy; dsimp only [Pi.zero_apply]; rw [add_zero, sub_zero, two_mul, sub_self, zero_div]
      · exact (hpos_pt y hy).le) hint]
    exact lt_of_lt_of_le hball_pos (measure_mono hsub_ball)
  have hkc : 0 < MeasureTheory.fractionalKernelConst 1 (3 / 2) :=
    MeasureTheory.fractionalKernelConst_pos 1 (by norm_num) (by norm_num)
  have hgen_pos : 0 < fracLaplacianGenerator (3 / 2)
      (lyapunovV (0 : EuclideanSpace ℝ (Fin 1)) (5 / 4)) 0 := by
    rw [fracLaplacianGenerator_eq_integral]
    exact mul_pos (half_pos hkc) hint_pos
  exact ⟨hgen_pos, by rw [fracLaplacianGenerator_def] at hgen_pos; linarith⟩

/-- Witnesses that the size-$b$ minibatch index family `Finset.powersetCard b Finset.univ` is empty
whenever $b > n$ (Lemma 20, `main.tex` line 1608). -/
theorem erratum_sgd_powerset_empty_of_gt {n b : ℕ} (hbn : n < b) :
    Finset.powersetCard b (Finset.univ : Finset (Fin n)) = ∅ :=
  Finset.eq_empty_of_forall_notMem fun Ω hΩ ↦ by
    have hle := Finset.card_le_univ Ω
    rw [Fintype.card_fin] at hle
    simp only [Finset.mem_powersetCard] at hΩ
    have hcard : Ω.card = b := hΩ.2
    omega

end Papers.arxiv_2403_02051

end
