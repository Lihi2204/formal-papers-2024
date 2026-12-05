module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import CslibFrontier.Foundations.MeasureTheory.Integral.PiUpdate
import CslibFrontier.Foundations.Probability.Gaussian.HermiteExpansion
import CslibFrontier.Foundations.Probability.Gaussian.NoiseSmooth
import CslibFrontier.Foundations.Probability.Gaussian.Stein
import CslibFrontier.Foundations.RingTheory.Polynomial.Hermite
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Probability.Distributions.Gaussian.Fernique
import PaperLib.Probability.LogSobolev.Gaussian

/-!
# Gaussian Correlated Interpolation, Overlap Correlation, Regularity, and Concentration

Paper-local support module for `Papers.arxiv_2412_03511` providing correlated Gaussian
interpolation, overlap correlation functions, Gaussian integration by parts, regularity
(continuity, antitonicity, $L^2$-Lipschitzness), sub-Gaussian concentration, and the
unit-scale concentration counterexample.
-/

public section

noncomputable section

namespace Papers.arxiv_2412_03511

open Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### Correlated Gaussian interpolation and overlap correlation -/

/-- Correlated Gaussian interpolation
$\mathbf{G}_\tau = (1 - \tau)\mathbf{G} + \sqrt{1 - (1 - \tau)^2}\,\mathbf{G}'$. -/
def gaussianCorrInterp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (τ : ℝ) (G G' : E) : E :=
  (1 - τ) • G + Real.sqrt (1 - (1 - τ) ^ 2) • G'

theorem gaussianCorrInterp_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (τ : ℝ) (G G' : E) :
    gaussianCorrInterp τ G G' = (1 - τ) • G + Real.sqrt (1 - (1 - τ) ^ 2) • G' := by
  rw [gaussianCorrInterp]

@[simp]
theorem gaussianCorrInterp_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G G' : E) : gaussianCorrInterp 0 G G' = G := by
  simp [gaussianCorrInterp]

@[simp]
theorem gaussianCorrInterp_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G G' : E) : gaussianCorrInterp 1 G G' = G' := by
  simp [gaussianCorrInterp]

theorem continuous_gaussianCorrInterp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (τ : ℝ) : Continuous (fun p : E × E ↦ gaussianCorrInterp τ p.1 p.2) := by
  unfold gaussianCorrInterp; fun_prop

theorem measurable_gaussianCorrInterp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] (τ : ℝ) :
    Measurable (fun p : E × E ↦ gaussianCorrInterp τ p.1 p.2) :=
  (continuous_gaussianCorrInterp τ).measurable

theorem map_gaussianCorrInterp_stdGaussian {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    ((stdGaussian E).prod (stdGaussian E)).map
      (fun p : E × E ↦ gaussianCorrInterp τ p.1 p.2) = stdGaussian E := by
  have h1 : 0 ≤ 1 - (1 - τ) ^ 2 := by nlinarith [hτ.1, hτ.2]
  have hsq : (1 - τ) ^ 2 + (Real.sqrt (1 - (1 - τ) ^ 2)) ^ 2 = 1 := by
    rw [Real.sq_sqrt h1]; ring
  set a : ℝ := 1 - τ
  set b : ℝ := Real.sqrt (1 - (1 - τ) ^ 2)
  apply Measure.ext_of_charFun (E := E)
  ext t
  rw [charFun_apply, integral_map (measurable_gaussianCorrInterp τ).aemeasurable
    (by fun_prop : Continuous fun x : E ↦
      Complex.exp (↑⟪x, t⟫ * Complex.I)).aestronglyMeasurable]
  have hsplit : (fun p : E × E ↦
        Complex.exp (↑⟪gaussianCorrInterp τ p.1 p.2, t⟫ * Complex.I)) =
      fun p : E × E ↦ Complex.exp (↑⟪p.1, a • t⟫ * Complex.I) *
        Complex.exp (↑⟪p.2, b • t⟫ * Complex.I) := by
    funext ⟨x, y⟩
    rw [gaussianCorrInterp_def, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      ← real_inner_smul_right x t a, ← real_inner_smul_right y t b, ← Complex.exp_add]
    push_cast; ring_nf
  rw [hsplit]
  have hmul := integral_prod_mul (μ := stdGaussian E) (ν := stdGaussian E)
    (fun x : E ↦ Complex.exp (↑⟪x, a • t⟫ * Complex.I))
    (fun y : E ↦ Complex.exp (↑⟪y, b • t⟫ * Complex.I))
  rw [hmul]
  change charFun (stdGaussian E) (a • t) * charFun (stdGaussian E) (b • t) =
    charFun (stdGaussian E) t
  rw [charFun_stdGaussian, charFun_stdGaussian, charFun_stdGaussian, ← Complex.exp_add]
  congr 1
  have hreal : -(‖a • t‖ ^ 2 / 2 + ‖b • t‖ ^ 2 / 2) = -(‖t‖ ^ 2 / 2) := by
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow,
      sq_abs, sq_abs]
    linear_combination -(‖t‖ ^ 2 / 2) * hsq
  calc -(↑‖a • t‖ ^ 2 : ℂ) / 2 + -(↑‖b • t‖ ^ 2 : ℂ) / 2
      = ((-(‖a • t‖ ^ 2 / 2 + ‖b • t‖ ^ 2 / 2) : ℝ) : ℂ) := by push_cast; ring
    _ = ((-(‖t‖ ^ 2 / 2) : ℝ) : ℂ) := by rw [hreal]
    _ = -(↑‖t‖ ^ 2 : ℂ) / 2 := by push_cast; ring

/-- Unnormalized Gaussian overlap correlation
$\mathbb{E}\langle f(\mathbf{G}), f(\mathbf{G}_\tau)\rangle$. -/
def gaussianOverlapCorr {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (f : E → F) (τ : ℝ) : ℝ :=
  ∫ p : E × E, ⟪f p.1, f (gaussianCorrInterp τ p.1 p.2)⟫
    ∂((stdGaussian E).prod (stdGaussian E))

theorem gaussianOverlapCorr_def {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (f : E → F) (τ : ℝ) :
    gaussianOverlapCorr f τ =
      ∫ p : E × E, ⟪f p.1, f (gaussianCorrInterp τ p.1 p.2)⟫
        ∂((stdGaussian E).prod (stdGaussian E)) := by
  rw [gaussianOverlapCorr]

/-- Normalized Gaussian overlap correlation
$\chi_N(\tau) = N^{-1}\mathbb{E}\langle f(\mathbf{G}), f(\mathbf{G}_\tau)\rangle$. -/
def normalizedGaussianOverlapCorr {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {N : ℕ} (f : E → EuclideanSpace ℝ (Fin N)) (τ : ℝ) : ℝ :=
  (N : ℝ)⁻¹ * gaussianOverlapCorr f τ

theorem normalizedGaussianOverlapCorr_def {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {N : ℕ} (f : E → EuclideanSpace ℝ (Fin N)) (τ : ℝ) :
    normalizedGaussianOverlapCorr f τ = (N : ℝ)⁻¹ * gaussianOverlapCorr f τ := by
  rw [normalizedGaussianOverlapCorr]

theorem normalizedGaussianOverlapCorr_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {N : ℕ} (f : E → EuclideanSpace ℝ (Fin N)) :
    normalizedGaussianOverlapCorr f 0 = (N : ℝ)⁻¹ * ∫ G, ‖f G‖ ^ 2 ∂stdGaussian E := by
  rw [normalizedGaussianOverlapCorr_def, gaussianOverlapCorr_def]
  congr 1
  simp_rw [gaussianCorrInterp_zero, real_inner_self_eq_norm_sq]
  by_cases hint : Integrable (fun G : E ↦ ‖f G‖ ^ 2) (stdGaussian E)
  · rw [integral_prod _ (hint.comp_fst (stdGaussian E))]
    simp [integral_const, probReal_univ]
  · have hnot : ¬ Integrable (fun p : E × E ↦ ‖f p.1‖ ^ 2)
        ((stdGaussian E).prod (stdGaussian E)) := by
      intro hprod
      have hfst := hprod.integral_prod_left
      have heq : (fun x : E ↦ ∫ _y : E, ‖f x‖ ^ 2 ∂stdGaussian E) =
          fun x ↦ ‖f x‖ ^ 2 := by
        funext x; simp [integral_const, probReal_univ]
      rw [heq] at hfst
      exact hint hfst
    rw [integral_undef hnot, integral_undef hint]

/-! ### Integrability of Lipschitz maps under `stdGaussian` -/

theorem integrable_of_lipschitzWith_stdGaussian
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {L : ℝ≥0} {f : E → F} (hf : LipschitzWith L f) :
    Integrable f (stdGaussian E) := by
  have hid : Integrable (fun x : E ↦ ‖x‖) (stdGaussian E) :=
    (IsGaussian.integrable_id (μ := stdGaussian E)).norm
  refine ((integrable_const ‖f 0‖).add (hid.const_mul (L : ℝ))).mono'
    hf.continuous.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  have hlip : ‖f x - f 0‖ ≤ (L : ℝ) * ‖x‖ := by
    simpa only [dist_eq_norm, sub_zero] using hf.dist_le_mul x 0
  calc ‖f x‖ = ‖f 0 + (f x - f 0)‖ := by rw [add_sub_cancel]
    _ ≤ ‖f 0‖ + ‖f x - f 0‖ := norm_add_le _ _
    _ ≤ ‖f 0‖ + (L : ℝ) * ‖x‖ := add_le_add_right hlip _

theorem integrable_norm_sq_of_lipschitzWith
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {L : ℝ≥0} {f : E → F} (hf : LipschitzWith L f) :
    Integrable (fun G : E ↦ ‖f G‖ ^ 2) (stdGaussian E) := by
  have hsq : Integrable (fun x : E ↦ ‖x‖ ^ 2) (stdGaussian E) :=
    (IsGaussian.memLp_two_id (μ := stdGaussian E)).norm.integrable_sq
  refine ((integrable_const (2 * ‖f 0‖ ^ 2)).add (hsq.const_mul (2 * (L : ℝ) ^ 2))).mono'
    (hf.continuous.norm.pow 2).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have hlip : ‖f x - f 0‖ ≤ (L : ℝ) * ‖x‖ := by
    simpa only [dist_eq_norm, sub_zero] using hf.dist_le_mul x 0
  have h1 : ‖f x‖ ≤ ‖f 0‖ + (L : ℝ) * ‖x‖ := by
    calc ‖f x‖ = ‖f 0 + (f x - f 0)‖ := by rw [add_sub_cancel]
      _ ≤ ‖f 0‖ + ‖f x - f 0‖ := norm_add_le _ _
      _ ≤ ‖f 0‖ + (L : ℝ) * ‖x‖ := add_le_add_right hlip _
  dsimp only [Pi.add_apply]
  nlinarith [norm_nonneg (f x), norm_nonneg (f 0), norm_nonneg x,
    sq_nonneg (‖f 0‖ - (L : ℝ) * ‖x‖)]

theorem integrable_inner_comp_gaussianCorrInterp_of_lipschitzWith
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {L : ℝ≥0} {f : E → F} (hf : LipschitzWith L f) (τ : ℝ) :
    Integrable (fun p : E × E ↦ ⟪f p.1, f (gaussianCorrInterp τ p.1 p.2)⟫)
      ((stdGaussian E).prod (stdGaussian E)) := by
  have hsq : Integrable (fun x : E ↦ ‖x‖ ^ 2) (stdGaussian E) :=
    (IsGaussian.memLp_two_id (μ := stdGaussian E)).norm.integrable_sq
  have hfst_sq := hsq.comp_fst (stdGaussian E)
  have hsnd_sq := hsq.comp_snd (stdGaussian E)
  set a : ℝ := |1 - τ|
  set b : ℝ := Real.sqrt (1 - (1 - τ) ^ 2)
  set C0 : ℝ := 2 * ‖f 0‖ ^ 2 + 2 * ‖f 0‖ ^ 2
  set C1 : ℝ := (L : ℝ) ^ 2 + 2 * (L : ℝ) ^ 2 * a ^ 2
  set C2 : ℝ := 2 * (L : ℝ) ^ 2 * b ^ 2
  have hdom : Integrable (fun p : E × E ↦ C0 + C1 * ‖p.1‖ ^ 2 + C2 * ‖p.2‖ ^ 2)
      ((stdGaussian E).prod (stdGaussian E)) :=
    ((integrable_const C0).add (hfst_sq.const_mul C1)).add (hsnd_sq.const_mul C2)
  have hcont : Continuous (fun p : E × E ↦ ⟪f p.1, f (gaussianCorrInterp τ p.1 p.2)⟫) :=
    (hf.continuous.comp continuous_fst).inner
      (hf.continuous.comp (continuous_gaussianCorrInterp τ))
  refine hdom.mono' hcont.aestronglyMeasurable (ae_of_all _ fun ⟨x, y⟩ ↦ ?_)
  rw [Real.norm_eq_abs]
  have hlip1 : ‖f x‖ ≤ ‖f 0‖ + (L : ℝ) * ‖x‖ := by
    have h : ‖f x - f 0‖ ≤ (L : ℝ) * ‖x‖ := by
      simpa only [dist_eq_norm, sub_zero] using hf.dist_le_mul x 0
    have htri := norm_add_le (f 0) (f x - f 0)
    rw [add_sub_cancel] at htri
    linarith
  have hinterp_norm : ‖gaussianCorrInterp τ x y‖ ≤ a * ‖x‖ + b * ‖y‖ := by
    rw [gaussianCorrInterp_def]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _)]
  have hlip2 : ‖f (gaussianCorrInterp τ x y)‖ ≤
      ‖f 0‖ + (L : ℝ) * (a * ‖x‖ + b * ‖y‖) := by
    have h : ‖f (gaussianCorrInterp τ x y) - f 0‖ ≤
        (L : ℝ) * ‖gaussianCorrInterp τ x y‖ := by
      simpa only [dist_eq_norm, sub_zero] using hf.dist_le_mul (gaussianCorrInterp τ x y) 0
    have htri := norm_add_le (f 0) (f (gaussianCorrInterp τ x y) - f 0)
    rw [add_sub_cancel] at htri
    have h2 := mul_le_mul_of_nonneg_left hinterp_norm L.coe_nonneg
    linarith
  have hcs : |⟪f x, f (gaussianCorrInterp τ x y)⟫| ≤
      (‖f x‖ ^ 2 + ‖f (gaussianCorrInterp τ x y)‖ ^ 2) / 2 := by
    have h := abs_real_inner_le_norm (f x) (f (gaussianCorrInterp τ x y))
    nlinarith [sq_nonneg (‖f x‖ - ‖f (gaussianCorrInterp τ x y)‖)]
  have hsq1 : ‖f x‖ ^ 2 ≤ 2 * ‖f 0‖ ^ 2 + 2 * (L : ℝ) ^ 2 * ‖x‖ ^ 2 := by
    nlinarith [norm_nonneg (f x), norm_nonneg (f 0), norm_nonneg x,
      sq_nonneg (‖f 0‖ - (L : ℝ) * ‖x‖)]
  have hsq2 : ‖f (gaussianCorrInterp τ x y)‖ ^ 2 ≤
      2 * ‖f 0‖ ^ 2 + 4 * (L : ℝ) ^ 2 * a ^ 2 * ‖x‖ ^ 2 +
        4 * (L : ℝ) ^ 2 * b ^ 2 * ‖y‖ ^ 2 := by
    have hsq_ab : (a * ‖x‖ + b * ‖y‖) ^ 2 ≤
        2 * a ^ 2 * ‖x‖ ^ 2 + 2 * b ^ 2 * ‖y‖ ^ 2 := by
      nlinarith [sq_nonneg (a * ‖x‖ - b * ‖y‖)]
    nlinarith [norm_nonneg (f (gaussianCorrInterp τ x y)), norm_nonneg (f 0),
      mul_nonneg (abs_nonneg (1 - τ)) (norm_nonneg x),
      mul_nonneg (Real.sqrt_nonneg (1 - (1 - τ) ^ 2)) (norm_nonneg y),
      sq_nonneg (‖f 0‖ - (L : ℝ) * (a * ‖x‖ + b * ‖y‖)),
      mul_le_mul_of_nonneg_left hsq_ab (sq_nonneg (L : ℝ))]
  dsimp only [C0, C1, C2]
  nlinarith [sq_nonneg ‖f 0‖]

/-! ### Gaussian integration by parts on `EuclideanSpace` -/

private lemma toLp_update_eq_add_smul_single {ι : Type*} [DecidableEq ι]
    (z : ι → ℝ) (c : ι) (t : ℝ) :
    (WithLp.toLp 2 (Function.update z c t) : EuclideanSpace ℝ ι) =
      WithLp.toLp 2 (Function.update z c 0) + t • EuclideanSpace.single c (1 : ℝ) := by
  ext i
  by_cases hi : i = c
  · subst hi; simp [EuclideanSpace.single]
  · simp [EuclideanSpace.single, hi]

private lemma hasDerivAt_comp_toLp_update {ι : Type*} [Finite ι] [DecidableEq ι]
    {u : EuclideanSpace ℝ ι → ℝ} (hu : Differentiable ℝ u)
    (z : ι → ℝ) (c : ι) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ u (WithLp.toLp 2 (Function.update z c s)))
      (fderiv ℝ u (WithLp.toLp 2 (Function.update z c t))
        (EuclideanSpace.single c (1 : ℝ))) t := by
  let _ := Fintype.ofFinite ι
  have hline : HasDerivAt (fun s : ℝ ↦
      (WithLp.toLp 2 (Function.update z c s) : EuclideanSpace ℝ ι))
      (EuclideanSpace.single c (1 : ℝ)) t := by
    have heq : (fun s : ℝ ↦ (WithLp.toLp 2 (Function.update z c s) : EuclideanSpace ℝ ι)) =
        fun s : ℝ ↦ WithLp.toLp 2 (Function.update z c 0) +
          s • EuclideanSpace.single c (1 : ℝ) :=
      funext (toLp_update_eq_add_smul_single z c)
    rw [heq]
    simpa using ((hasDerivAt_id t).smul_const (EuclideanSpace.single c (1 : ℝ))).const_add
      (WithLp.toLp 2 (Function.update z c 0))
  exact (hu (WithLp.toLp 2 (Function.update z c t))).hasFDerivAt.comp_hasDerivAt t hline

theorem integral_coord_mul_eq_integral_partial_stdGaussian
    {ι : Type*} [Fintype ι] [DecidableEq ι] {u : EuclideanSpace ℝ ι → ℝ}
    {A B : ℝ} (hu_c1 : ContDiff ℝ 1 u) (hu_bdd : ∀ x, |u x| ≤ A)
    (hdu_bdd : ∀ x, ‖fderiv ℝ u x‖ ≤ B) (c : ι) :
    ∫ G : EuclideanSpace ℝ ι, G c * u G ∂stdGaussian (EuclideanSpace ℝ ι) =
      ∫ G : EuclideanSpace ℝ ι, fderiv ℝ u G (EuclideanSpace.single c 1)
        ∂stdGaussian (EuclideanSpace ℝ ι) := by
  set γ : Measure (ι → ℝ) := Measure.pi (fun _ : ι ↦ gaussianReal 0 1)
  have hmap := map_pi_eq_stdGaussian (ι := ι)
  have htoLp_meas : Measurable (WithLp.toLp 2 : (ι → ℝ) → EuclideanSpace ℝ ι) :=
    (PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ)).measurable
  have hcont1 : Continuous (fun G : EuclideanSpace ℝ ι ↦ G c * u G) :=
    (PiLp.continuous_apply 2 _ c).mul hu_c1.continuous
  have hcont2 : Continuous (fun G : EuclideanSpace ℝ ι ↦
      fderiv ℝ u G (EuclideanSpace.single c 1)) :=
    (hu_c1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  rw [← hmap, integral_map htoLp_meas.aemeasurable hcont1.aestronglyMeasurable,
    integral_map htoLp_meas.aemeasurable hcont2.aestronglyMeasurable]
  have hint_z : Integrable (fun z : ι → ℝ ↦ ‖WithLp.toLp 2 z‖) γ := by
    have h1 : Integrable (fun G : EuclideanSpace ℝ ι ↦ ‖G‖)
        (stdGaussian (EuclideanSpace ℝ ι)) :=
      (IsGaussian.integrable_id (μ := stdGaussian (EuclideanSpace ℝ ι))).norm
    rw [← hmap] at h1
    exact h1.comp_measurable htoLp_meas
  have hint1 : Integrable (fun z : ι → ℝ ↦ z c * u (WithLp.toLp 2 z)) γ := by
    refine (hint_z.const_mul (max A 0)).mono'
      (hcont1.comp (PiLp.continuous_toLp 2 _)).aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have hzc : |z c| ≤ ‖(WithLp.toLp 2 z : EuclideanSpace ℝ ι)‖ :=
      PiLp.norm_apply_le (WithLp.toLp 2 z) c
    calc |z c| * |u (WithLp.toLp 2 z)|
        ≤ ‖(WithLp.toLp 2 z : EuclideanSpace ℝ ι)‖ * max A 0 :=
          mul_le_mul hzc ((hu_bdd _).trans (le_max_left _ _)) (abs_nonneg _) (norm_nonneg _)
      _ = max A 0 * ‖(WithLp.toLp 2 z : EuclideanSpace ℝ ι)‖ := mul_comm _ _
  have h1norm : ‖(EuclideanSpace.single c (1 : ℝ) : EuclideanSpace ℝ ι)‖ = 1 := by
    simp [EuclideanSpace.single, PiLp.norm_single]
  have hpart_le (x : EuclideanSpace ℝ ι) :
      ‖fderiv ℝ u x (EuclideanSpace.single c 1)‖ ≤ max B 0 :=
    calc ‖fderiv ℝ u x (EuclideanSpace.single c 1)‖
        ≤ ‖fderiv ℝ u x‖ *
            ‖(EuclideanSpace.single c (1 : ℝ) : EuclideanSpace ℝ ι)‖ :=
          ContinuousLinearMap.le_opNorm (fderiv ℝ u x) (EuclideanSpace.single c (1 : ℝ))
      _ ≤ max B 0 * 1 := by
          rw [h1norm]
          exact mul_le_mul_of_nonneg_right ((hdu_bdd x).trans (le_max_left _ _)) zero_le_one
      _ = max B 0 := mul_one _
  have hint2 : Integrable (fun z : ι → ℝ ↦
      fderiv ℝ u (WithLp.toLp 2 z) (EuclideanSpace.single c 1)) γ :=
    (integrable_const (max B 0)).mono'
      (hcont2.comp (PiLp.continuous_toLp 2 _)).aestronglyMeasurable
      (ae_of_all _ fun z ↦ hpart_le _)
  have hF1 : ∫ z, z c * u (WithLp.toLp 2 z) ∂γ =
      ∫ z, ∫ t, t * u (WithLp.toLp 2 (Function.update z c t)) ∂gaussianReal 0 1 ∂γ := by
    have h := (integral_integral_update (fun _ : ι ↦ gaussianReal 0 1) hint1 c).symm
    simpa only [Function.update_self] using h
  have hF2 : ∫ z, fderiv ℝ u (WithLp.toLp 2 z) (EuclideanSpace.single c 1) ∂γ =
      ∫ z, ∫ t, fderiv ℝ u (WithLp.toLp 2 (Function.update z c t))
        (EuclideanSpace.single c 1) ∂gaussianReal 0 1 ∂γ :=
    (integral_integral_update (fun _ : ι ↦ gaussianReal 0 1) hint2 c).symm
  change ∫ z, z c * u (WithLp.toLp 2 z) ∂γ =
    ∫ z, fderiv ℝ u (WithLp.toLp 2 z) (EuclideanSpace.single c 1) ∂γ
  rw [hF1, hF2]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  have hf_int : Integrable (fun t : ℝ ↦ u (WithLp.toLp 2 (Function.update z c t)))
      (gaussianReal 0 1) :=
    (integrable_const (max A 0)).mono'
      (hu_c1.continuous.comp ((PiLp.continuous_toLp 2 _).comp
        (continuous_const.update c continuous_id))).aestronglyMeasurable
      (ae_of_all _ fun t ↦ by rw [Real.norm_eq_abs]; exact (hu_bdd _).trans (le_max_left _ _))
  have hxf_int : Integrable (fun t : ℝ ↦ (t - 0) * u (WithLp.toLp 2 (Function.update z c t)))
      (gaussianReal 0 1) := by
    refine ((IsGaussian.integrable_id (μ := gaussianReal 0 1)).norm.const_mul (max A 0)).mono'
      ((continuous_id.sub continuous_const).mul (hu_c1.continuous.comp
        ((PiLp.continuous_toLp 2 _).comp
          (continuous_const.update c continuous_id)))).aestronglyMeasurable
      (ae_of_all _ fun t ↦ ?_)
    rw [sub_zero, Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    calc |t| * |u (WithLp.toLp 2 (Function.update z c t))|
        ≤ |t| * max A 0 := mul_le_mul_of_nonneg_left ((hu_bdd _).trans (le_max_left _ _))
          (abs_nonneg t)
      _ = max A 0 * |t| := mul_comm _ _
  have hdf_int : Integrable (fun t : ℝ ↦
      fderiv ℝ u (WithLp.toLp 2 (Function.update z c t)) (EuclideanSpace.single c 1))
      (gaussianReal 0 1) :=
    (integrable_const (max B 0)).mono'
      (hcont2.comp ((PiLp.continuous_toLp 2 _).comp
        (continuous_const.update c continuous_id))).aestronglyMeasurable
      (ae_of_all _ fun t ↦ hpart_le _)
  have hstein := integral_sub_mul_gaussianReal (μ := 0) (v := 1)
    (fun t ↦ hasDerivAt_comp_toLp_update (hu_c1.differentiable one_ne_zero) z c t)
    hf_int hxf_int hdf_int
  simpa only [sub_zero, NNReal.coe_one, one_mul] using hstein

/-! ### Regularity of `normalizedGaussianOverlapCorr` via Hermite expansion -/

private lemma memLp_two_of_lipschitzWith_pi {ι : Type*} [Fintype ι] {L : ℝ≥0}
    {g : (ι → ℝ) → ℝ} (hg : LipschitzWith L (fun x : EuclideanSpace ℝ ι ↦ g x.ofLp)) :
    MemLp g 2 (Measure.pi (fun _ : ι ↦ gaussianReal 0 1)) := by
  have hmap := map_pi_eq_stdGaussian (ι := ι)
  have htoLp_meas : Measurable (WithLp.toLp 2 : (ι → ℝ) → EuclideanSpace ℝ ι) :=
    (PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ)).measurable
  have hsq_std : Integrable (fun x : EuclideanSpace ℝ ι ↦ ‖g x.ofLp‖ ^ 2)
      (stdGaussian (EuclideanSpace ℝ ι)) := integrable_norm_sq_of_lipschitzWith hg
  rw [← hmap] at hsq_std
  have hsq : Integrable (fun z : ι → ℝ ↦ ‖g z‖ ^ 2)
      (Measure.pi (fun _ : ι ↦ gaussianReal 0 1)) := hsq_std.comp_measurable htoLp_meas
  have hcont : Continuous g := hg.continuous.comp (PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ))
  exact (memLp_two_iff_integrable_sq hcont.aestronglyMeasurable).2 (by
    simpa only [Real.norm_eq_abs, sq_abs] using hsq)

private lemma lipschitzWith_gaussianNoiseOp {ι : Type*} [Fintype ι] {L : ℝ≥0}
    {g : (ι → ℝ) → ℝ} (hg : LipschitzWith L (fun x : EuclideanSpace ℝ ι ↦ g x.ofLp))
    {r : ℝ} (hr : |r| < 1) :
    LipschitzWith L (fun x : EuclideanSpace ℝ ι ↦ gaussianNoiseOp r g x.ofLp) := by
  set γ : Measure (ι → ℝ) := Measure.pi (fun _ : ι ↦ gaussianReal 0 1)
  have hint_noisy (x : EuclideanSpace ℝ ι) :
      Integrable (fun w : ι → ℝ ↦
        g (fun i ↦ r * x i + Real.sqrt (1 - r ^ 2) * w i)) γ := by
    have hmap := map_pi_eq_stdGaussian (ι := ι)
    have htoLp_meas : Measurable (WithLp.toLp 2 : (ι → ℝ) → EuclideanSpace ℝ ι) :=
      (PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ)).measurable
    have hnorm_w : Integrable
        (fun w : ι → ℝ ↦ ‖(WithLp.toLp 2 w : EuclideanSpace ℝ ι)‖) γ := by
      have h1 : Integrable (fun G : EuclideanSpace ℝ ι ↦ ‖G‖)
          (stdGaussian (EuclideanSpace ℝ ι)) :=
        (IsGaussian.integrable_id (μ := stdGaussian (EuclideanSpace ℝ ι))).norm
      rw [← hmap] at h1
      exact h1.comp_measurable htoLp_meas
    have hcont : Continuous (fun w : ι → ℝ ↦
        g (fun i ↦ r * x i + Real.sqrt (1 - r ^ 2) * w i)) :=
      (hg.continuous.comp (PiLp.continuous_toLp 2 _)).comp (by fun_prop)
    refine ((integrable_const (|g 0| + (L : ℝ) * (|r| * ‖x‖))).add
      (hnorm_w.const_mul ((L : ℝ) * Real.sqrt (1 - r ^ 2)))).mono'
      hcont.aestronglyMeasurable (ae_of_all _ fun w ↦ ?_)
    set y : EuclideanSpace ℝ ι := r • x + Real.sqrt (1 - r ^ 2) • WithLp.toLp 2 w
    have hy : y.ofLp = fun i ↦ r * x i + Real.sqrt (1 - r ^ 2) * w i := rfl
    rw [← hy, Real.norm_eq_abs]
    have hlip : |g y.ofLp - g 0| ≤ (L : ℝ) * ‖y‖ := by
      simpa only [Real.dist_eq, dist_zero_right, WithLp.ofLp_zero] using hg.dist_le_mul y 0
    have hynorm : ‖y‖ ≤ |r| * ‖x‖ + Real.sqrt (1 - r ^ 2) * ‖(WithLp.toLp 2 w :
        EuclideanSpace ℝ ι)‖ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _)]
    have hmul := mul_le_mul_of_nonneg_left hynorm L.coe_nonneg
    have htri : |g y.ofLp| ≤ |g 0| + |g y.ofLp - g 0| := by
      linarith [abs_sub_abs_le_abs_sub (g y.ofLp) (g 0)]
    dsimp only [Pi.add_apply]; linarith
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq, gaussianNoiseOp, gaussianNoiseOp,
    ← integral_sub (hint_noisy x) (hint_noisy y)]
  calc |∫ w, (g (fun i ↦ r * x i + Real.sqrt (1 - r ^ 2) * w i) -
          g (fun i ↦ r * y i + Real.sqrt (1 - r ^ 2) * w i)) ∂γ|
      ≤ ∫ w, |g (fun i ↦ r * x i + Real.sqrt (1 - r ^ 2) * w i) -
          g (fun i ↦ r * y i + Real.sqrt (1 - r ^ 2) * w i)| ∂γ := by
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
          (fun w : ι → ℝ ↦ g (fun i ↦ r * x i + Real.sqrt (1 - r ^ 2) * w i) -
            g (fun i ↦ r * y i + Real.sqrt (1 - r ^ 2) * w i))
    _ ≤ ∫ _w, (L : ℝ) * dist x y ∂γ := by
        refine integral_mono ((hint_noisy x).sub (hint_noisy y)).norm (integrable_const _)
          fun w ↦ ?_
        set px : EuclideanSpace ℝ ι := r • x + Real.sqrt (1 - r ^ 2) • WithLp.toLp 2 w
        set py : EuclideanSpace ℝ ι := r • y + Real.sqrt (1 - r ^ 2) • WithLp.toLp 2 w
        have hlip : |g px.ofLp - g py.ofLp| ≤ (L : ℝ) * ‖px - py‖ := by
          simpa only [Real.dist_eq, dist_eq_norm, Real.norm_eq_abs] using hg.dist_le_mul px py
        have hsub : px - py = r • (x - y) := by simp only [px, py]; module
        rw [hsub, norm_smul, Real.norm_eq_abs] at hlip
        have hr1 : |r| * ‖x - y‖ ≤ ‖x - y‖ := mul_le_of_le_one_left (norm_nonneg _) hr.le
        calc |g px.ofLp - g py.ofLp| ≤ (L : ℝ) * (|r| * ‖x - y‖) := hlip
          _ ≤ (L : ℝ) * ‖x - y‖ := mul_le_mul_of_nonneg_left hr1 L.coe_nonneg
          _ = (L : ℝ) * dist x y := by rw [dist_eq_norm]
    _ = (L : ℝ) * dist x y := by simp [integral_const, probReal_univ]

private lemma sum_sq_partial_deriv_le_of_lipschitzWith {ι : Type*} [Fintype ι] [DecidableEq ι]
    {L : ℝ≥0} {h : (ι → ℝ) → ℝ}
    (hh_diff : Differentiable ℝ (fun x : EuclideanSpace ℝ ι ↦ h x.ofLp))
    (hh_lip : LipschitzWith L (fun x : EuclideanSpace ℝ ι ↦ h x.ofLp)) (z : ι → ℝ) :
    ∑ i : ι, (deriv (fun t : ℝ ↦ h (Function.update z i t)) (z i)) ^ 2 ≤
      (L : ℝ) ^ 2 := by
  let u : EuclideanSpace ℝ ι → ℝ := fun x ↦ h x.ofLp
  let x : EuclideanSpace ℝ ι := WithLp.toLp 2 z
  let D : EuclideanSpace ℝ ι →L[ℝ] ℝ := fderiv ℝ u x
  have hderiv_eq (i : ι) :
      deriv (fun t : ℝ ↦ h (Function.update z i t)) (z i) =
        D (EuclideanSpace.single i (1 : ℝ)) := by
    have h1 := hasDerivAt_comp_toLp_update hh_diff z i (z i)
    rw [Function.update_eq_self] at h1
    exact h1.deriv
  simp_rw [hderiv_eq]
  let v : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun i ↦ D (EuclideanSpace.single i (1 : ℝ)))
  have hv_sq : ‖v‖ ^ 2 = ∑ i : ι, (D (EuclideanSpace.single i (1 : ℝ))) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
  have hDv : D v = ‖v‖ ^ 2 := by
    have hv_sum : v = ∑ i : ι, (D (EuclideanSpace.single i (1 : ℝ))) •
        EuclideanSpace.single i (1 : ℝ) := by
      ext j; simp [v, EuclideanSpace.single, Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hv_sum]
    rw [map_sum]; simp_rw [map_smul, smul_eq_mul, ← sq, ← hv_sq]
  have hD_norm : ‖D‖ ≤ (L : ℝ) := by
    refine ContinuousLinearMap.opNorm_le_bound D L.coe_nonneg fun w ↦ ?_
    have hline : HasDerivAt (fun t : ℝ ↦ u (x + t • w)) (D w) 0 := by
      have h1 : HasDerivAt (fun t : ℝ ↦ x + t • w) w 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add x
      have hf : HasFDerivAt u D (x + (0 : ℝ) • w) := by
        simpa only [zero_smul, add_zero] using (hh_diff x).hasFDerivAt
      exact hf.comp_hasDerivAt 0 h1
    have htend : Tendsto (fun t : ℝ ↦ ‖t⁻¹ • (u (x + t • w) - u x)‖)
        (𝓝[≠] (0 : ℝ)) (𝓝 ‖D w‖) := by
      simpa only [zero_add, zero_smul, add_zero] using hline.tendsto_slope_zero.norm
    have hle : ∀ᶠ t : ℝ in 𝓝[≠] (0 : ℝ),
        ‖t⁻¹ • (u (x + t • w) - u x)‖ ≤ (L : ℝ) * ‖w‖ := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht' : t ≠ 0 := ht
      rw [smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv]
      have hlip : |u (x + t • w) - u x| ≤ (L : ℝ) * ‖t • w‖ := by
        simpa only [u, Real.dist_eq, dist_eq_norm, Real.norm_eq_abs, add_sub_cancel_left] using
          hh_lip.dist_le_mul (x + t • w) x
      rw [norm_smul, Real.norm_eq_abs] at hlip
      calc |t|⁻¹ * |u (x + t • w) - u x|
          ≤ |t|⁻¹ * ((L : ℝ) * (|t| * ‖w‖)) :=
            mul_le_mul_of_nonneg_left hlip (inv_nonneg.mpr (abs_nonneg t))
        _ = (L : ℝ) * ‖w‖ := by field_simp [abs_ne_zero.mpr ht']
    exact le_of_tendsto htend hle
  have hnorm_v_le : ‖v‖ ≤ (L : ℝ) := by
    by_cases hv0 : ‖v‖ = 0
    · rw [hv0]; exact L.coe_nonneg
    · have hle : ‖v‖ ^ 2 ≤ (L : ℝ) * ‖v‖ := by
        calc ‖v‖ ^ 2 = |D v| := by rw [hDv, abs_of_nonneg (sq_nonneg _)]
          _ ≤ ‖D‖ * ‖v‖ := by simpa only [Real.norm_eq_abs] using D.le_opNorm v
          _ ≤ (L : ℝ) * ‖v‖ := mul_le_mul_of_nonneg_right hD_norm (norm_nonneg v)
      have hv_pos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv0)
      nlinarith
  rw [← hv_sq]
  exact pow_le_pow_left₀ (norm_nonneg v) hnorm_v_le 2

private lemma x_mul_normalizedHermite_sub_deriv (k : ℕ) (x : ℝ) :
    x * normalizedHermite k x - deriv (normalizedHermite k) x =
      Real.sqrt ((k + 1 : ℕ) : ℝ) * normalizedHermite (k + 1) x := by
  have hsucc := congrArg (Polynomial.aeval x) (Polynomial.hermite_succ k)
  simp only [map_sub, map_mul, Polynomial.aeval_X] at hsucc
  have hderiv : deriv (normalizedHermite k) x =
      Polynomial.aeval x (Polynomial.derivative (Polynomial.hermite k)) *
        (Real.sqrt (Nat.factorial k : ℝ))⁻¹ := by
    have heq : normalizedHermite k = fun t : ℝ ↦
        Polynomial.aeval t (Polynomial.hermite k) * (Real.sqrt (Nat.factorial k : ℝ))⁻¹ := by
      funext t; rw [normalizedHermite_def, div_eq_mul_inv]
    rw [heq, deriv_mul_const (Polynomial.differentiable_aeval _ x), Polynomial.deriv_aeval]
  rw [normalizedHermite_def, normalizedHermite_def, hderiv, hsucc]
  have hfac : (Nat.factorial (k + 1) : ℝ) = ((k + 1 : ℕ) : ℝ) * (Nat.factorial k : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul]
  rw [hfac, Real.sqrt_mul (Nat.cast_nonneg _)]
  have h1 : 0 < Real.sqrt ((k + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
  have h2 : 0 < Real.sqrt (Nat.factorial k : ℝ) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos k))
  field_simp [h1.ne', h2.ne']

private lemma deriv_normalizedHermite_eq (k : ℕ) (x : ℝ) :
    deriv (normalizedHermite k) x =
      if k = 0 then 0 else Real.sqrt (k : ℝ) * normalizedHermite (k - 1) x := by
  cases k with
  | zero =>
    simp only [↓reduceIte]
    have h0 : normalizedHermite 0 = fun _ : ℝ ↦ (1 : ℝ) := funext normalizedHermite_zero
    rw [h0, deriv_const]
  | succ m =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    have heq : normalizedHermite (m + 1) = fun t : ℝ ↦
        Polynomial.aeval t (Polynomial.hermite (m + 1)) *
          (Real.sqrt (Nat.factorial (m + 1) : ℝ))⁻¹ := by
      funext t; rw [normalizedHermite_def, div_eq_mul_inv]
    rw [heq, deriv_mul_const (Polynomial.differentiable_aeval _ x), Polynomial.deriv_aeval,
      Polynomial.derivative_hermite_succ, map_mul, map_add, map_natCast, map_one,
      normalizedHermite_def]
    have hfac : (Nat.factorial (m + 1) : ℝ) =
        ((m + 1 : ℕ) : ℝ) * (Nat.factorial m : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
    rw [hfac, Real.sqrt_mul (Nat.cast_nonneg _)]
    have h1 : 0 < Real.sqrt ((m + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
    have h2 : 0 < Real.sqrt (Nat.factorial m : ℝ) :=
      Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos m))
    have hsq : Real.sqrt ((m + 1 : ℕ) : ℝ) ^ 2 = ((m + 1 : ℕ) : ℝ) :=
      Real.sq_sqrt (Nat.cast_nonneg _)
    push_cast at hsq ⊢
    field_simp [h1.ne', h2.ne']
    rw [hsq]; ring

private lemma hermiteCoeff_partial_deriv {ι : Type*} [Fintype ι] [DecidableEq ι] {L : ℝ≥0}
    {h : (ι → ℝ) → ℝ}
    (hh_c1 : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ ι ↦ h x.ofLp))
    (hh_lip : LipschitzWith L (fun x : EuclideanSpace ℝ ι ↦ h x.ofLp))
    (i : ι) (α : ι → ℕ) :
    hermiteCoeff (fun z ↦ deriv (fun t : ℝ ↦ h (Function.update z i t)) (z i)) α =
      Real.sqrt ((α i + 1 : ℕ) : ℝ) * hermiteCoeff h (Function.update α i (α i + 1)) := by
  set γ : Measure (ι → ℝ) := Measure.pi (fun _ : ι ↦ gaussianReal 0 1)
  let dh : (ι → ℝ) → ℝ := fun z ↦ deriv (fun t : ℝ ↦ h (Function.update z i t)) (z i)
  have hdh_eq (z : ι → ℝ) : dh z =
      fderiv ℝ (fun x : EuclideanSpace ℝ ι ↦ h x.ofLp) (WithLp.toLp 2 z)
        (EuclideanSpace.single i (1 : ℝ)) := by
    have h1 := hasDerivAt_comp_toLp_update (hh_c1.differentiable one_ne_zero) z i (z i)
    rw [Function.update_eq_self] at h1; exact h1.deriv
  have hdh_cont : Continuous dh := by
    have : dh = fun z ↦ fderiv ℝ (fun x : EuclideanSpace ℝ ι ↦ h x.ofLp)
        (WithLp.toLp 2 z) (EuclideanSpace.single i (1 : ℝ)) := funext hdh_eq
    rw [this]
    exact ((hh_c1.continuous_fderiv one_ne_zero).comp
      (PiLp.continuous_toLp 2 _)).clm_apply continuous_const
  have hdh_bdd (z : ι → ℝ) : |dh z| ≤ (L : ℝ) := by
    have hsq := sum_sq_partial_deriv_le_of_lipschitzWith
      (hh_c1.differentiable one_ne_zero) hh_lip z
    have hle : (dh z) ^ 2 ≤ (L : ℝ) ^ 2 :=
      (Finset.single_le_sum (f := fun j ↦ (deriv (fun t ↦ h (Function.update z j t)) (z j)) ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)).trans hsq
    nlinarith [abs_nonneg (dh z), L.coe_nonneg, sq_abs (dh z)]
  have hdh_lp : MemLp dh 2 γ :=
    MemLp.of_bound hdh_cont.aestronglyMeasurable (L : ℝ) (ae_of_all _ fun z ↦ by
      rw [Real.norm_eq_abs]; exact hdh_bdd z)
  have hh_lp : MemLp h 2 γ := memLp_two_of_lipschitzWith_pi hh_lip
  have h1_int : Integrable (fun z ↦ dh z * multiHermite α z) γ :=
    hdh_lp.integrable_mul (memLp_multiHermite α)
  have h2_int : Integrable (fun z ↦ Real.sqrt ((α i + 1 : ℕ) : ℝ) *
      (h z * multiHermite (Function.update α i (α i + 1)) z)) γ :=
    (hh_lp.integrable_mul (memLp_multiHermite (Function.update α i (α i + 1)))).const_mul _
  have h3_int : Integrable (fun z ↦ h z * multiHermite α z) γ :=
    hh_lp.integrable_mul (memLp_multiHermite α)
  have h4_int : Integrable (fun z ↦ h z *
      (deriv (normalizedHermite (α i)) (z i) *
        ∏ j ∈ Finset.univ.erase i, normalizedHermite (α j) (z j))) γ := by
    by_cases hα0 : α i = 0
    · have hzero : (fun z : ι → ℝ ↦ h z *
          (deriv (normalizedHermite (α i)) (z i) *
            ∏ j ∈ Finset.univ.erase i, normalizedHermite (α j) (z j))) = 0 := by
        funext z; simp [deriv_normalizedHermite_eq, hα0]
      rw [hzero]; exact integrable_zero _ _ _
    · have heq : (fun z : ι → ℝ ↦ h z *
          (deriv (normalizedHermite (α i)) (z i) *
            ∏ j ∈ Finset.univ.erase i, normalizedHermite (α j) (z j))) =
          fun z ↦ Real.sqrt ((α i : ℕ) : ℝ) *
            (h z * multiHermite (Function.update α i (α i - 1)) z) := by
        funext z
        rw [deriv_normalizedHermite_eq]; simp only [hα0, ↓reduceIte]
        rw [multiHermite_def, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
          Function.update_self]
        have hprod : ∏ j ∈ Finset.univ.erase i,
            normalizedHermite (Function.update α i (α i - 1) j) (z j) =
            ∏ j ∈ Finset.univ.erase i, normalizedHermite (α j) (z j) :=
          Finset.prod_congr rfl fun j hj ↦ by
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
        rw [hprod]; ring
      rw [heq]
      exact (hh_lp.integrable_mul
        (memLp_multiHermite (Function.update α i (α i - 1)))).const_mul _
  have h5_int : Integrable (fun z ↦ z i * (h z * multiHermite α z)) γ := by
    have heq : (fun z : ι → ℝ ↦ z i * (h z * multiHermite α z)) =
        fun z ↦ Real.sqrt ((α i + 1 : ℕ) : ℝ) *
          (h z * multiHermite (Function.update α i (α i + 1)) z) +
          h z * (deriv (normalizedHermite (α i)) (z i) *
            ∏ j ∈ Finset.univ.erase i, normalizedHermite (α j) (z j)) := by
      funext z
      rw [multiHermite_def, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
        multiHermite_def, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self]
      have hprod : ∏ j ∈ Finset.univ.erase i,
          normalizedHermite (Function.update α i (α i + 1) j) (z j) =
          ∏ j ∈ Finset.univ.erase i, normalizedHermite (α j) (z j) :=
        Finset.prod_congr rfl fun j hj ↦ by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      rw [hprod]
      linear_combination (h z * ∏ j ∈ Finset.univ.erase i, normalizedHermite (α j) (z j)) *
        x_mul_normalizedHermite_sub_deriv (α i) (z i)
    rw [heq]; exact h2_int.add h4_int
  rw [hermiteCoeff_def, hermiteCoeff_def, ← integral_const_mul,
    ← integral_integral_update (fun _ : ι ↦ gaussianReal 0 1) h1_int i,
    ← integral_integral_update (fun _ : ι ↦ gaussianReal 0 1) h2_int i]
  refine integral_congr_ae ?_
  filter_upwards [ae_integrable_update (fun _ : ι ↦ gaussianReal 0 1) h1_int i,
    ae_integrable_update (fun _ : ι ↦ gaussianReal 0 1) h3_int i,
    ae_integrable_update (fun _ : ι ↦ gaussianReal 0 1) h4_int i,
    ae_integrable_update (fun _ : ι ↦ gaussianReal 0 1) h5_int i] with z hz1 hz3 hz4 hz5
  set P : ℝ := ∏ j ∈ Finset.univ.erase i, normalizedHermite (α j) (z j)
  have hprod_upd (β : ι → ℕ) (t : ℝ) :
      multiHermite β (Function.update z i t) =
        normalizedHermite (β i) t *
          ∏ j ∈ Finset.univ.erase i, normalizedHermite (β j) (z j) := by
    rw [multiHermite_def, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self]
    congr 1
    exact Finset.prod_congr rfl fun j hj ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  have hprod_eq : ∏ j ∈ Finset.univ.erase i,
      normalizedHermite (Function.update α i (α i + 1) j) (z j) = P :=
    Finset.prod_congr rfl fun j hj ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  have hdh_upd (t : ℝ) : dh (Function.update z i t) =
      deriv (fun s : ℝ ↦ h (Function.update z i s)) t := by
    dsimp only [dh]; simp_rw [Function.update_idem, Function.update_self]
  have h_hasDeriv (t : ℝ) :
      HasDerivAt
        (fun s : ℝ ↦ h (Function.update z i s) * multiHermite α (Function.update z i s))
        (dh (Function.update z i t) * multiHermite α (Function.update z i t) +
          h (Function.update z i t) * (deriv (normalizedHermite (α i)) t * P)) t := by
    have hline : HasDerivAt (fun s : ℝ ↦ h (Function.update z i s))
        (dh (Function.update z i t)) t := by
      rw [hdh_upd]
      exact (hasDerivAt_comp_toLp_update (hh_c1.differentiable one_ne_zero) z i t).congr_deriv
        (by rw [← hdh_upd, hdh_eq])
    have hpoly : HasDerivAt (fun s : ℝ ↦ multiHermite α (Function.update z i s))
        (deriv (normalizedHermite (α i)) t * P) t := by
      rw [show (fun s : ℝ ↦ multiHermite α (Function.update z i s)) =
          fun s : ℝ ↦ normalizedHermite (α i) s * P from funext (hprod_upd α)]
      have hdiff : DifferentiableAt ℝ (normalizedHermite (α i)) t := by
        rw [show normalizedHermite (α i) = fun s : ℝ ↦
            Polynomial.aeval s (Polynomial.hermite (α i)) *
              (Real.sqrt (Nat.factorial (α i) : ℝ))⁻¹ from
          funext fun s ↦ by rw [normalizedHermite_def, div_eq_mul_inv]]
        exact (Polynomial.differentiable_aeval _ t).mul_const _
      exact hdiff.hasDerivAt.mul_const P
    exact hline.mul hpoly
  have hz4' : Integrable (fun t : ℝ ↦
      h (Function.update z i t) * (deriv (normalizedHermite (α i)) t * P)) (gaussianReal 0 1) :=
    hz4.congr (ae_of_all _ fun t ↦ by
      simp only [Function.update_self]
      congr 2
      exact Finset.prod_congr rfl fun j hj ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)])
  have hz5' : Integrable (fun t : ℝ ↦
      (t - 0) * (h (Function.update z i t) * multiHermite α (Function.update z i t)))
      (gaussianReal 0 1) :=
    hz5.congr (ae_of_all _ fun t ↦ by simp only [sub_zero, Function.update_self])
  have hstein := integral_sub_mul_gaussianReal (μ := 0) (v := 1) h_hasDeriv hz3 hz5' (hz1.add hz4')
  simp only [sub_zero, NNReal.coe_one, one_mul] at hstein
  rw [integral_add hz1 hz4'] at hstein
  have hrhs : ∫ t, Real.sqrt ((α i + 1 : ℕ) : ℝ) *
        (h (Function.update z i t) *
          multiHermite (Function.update α i (α i + 1)) (Function.update z i t))
        ∂gaussianReal 0 1 =
      ∫ t, (t * (h (Function.update z i t) * multiHermite α (Function.update z i t)) -
        h (Function.update z i t) * (deriv (normalizedHermite (α i)) t * P))
        ∂gaussianReal 0 1 := by
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    dsimp only
    rw [hprod_upd, hprod_upd, Function.update_self, hprod_eq]
    linear_combination -(h (Function.update z i t) * P) *
      x_mul_normalizedHermite_sub_deriv (α i) t
  rw [hrhs, integral_sub (by simpa only [sub_zero] using hz5') hz4', hstein, add_sub_cancel_right]

private lemma tendsto_sum_atTop {α : Type*} (S : Finset α)
    (f : α → ℕ → ℝ) (l : α → ℝ) (hf : ∀ a ∈ S, Tendsto (f a) atTop (𝓝 (l a))) :
    Tendsto (fun n ↦ ∑ a ∈ S, f a n) atTop (𝓝 (∑ a ∈ S, l a)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma sum_deg_mul_hermiteCoeff_sq_le {ι : Type*} [Fintype ι] {L : ℝ≥0}
    {g : (ι → ℝ) → ℝ} (hg : LipschitzWith L (fun x : EuclideanSpace ℝ ι ↦ g x.ofLp))
    (S : Finset (ι → ℕ)) :
    ∑ β ∈ S, ((∑ i : ι, β i : ℕ) : ℝ) * hermiteCoeff g β ^ 2 ≤ (L : ℝ) ^ 2 := by
  classical
  set γ : Measure (ι → ℝ) := Measure.pi (fun _ : ι ↦ gaussianReal 0 1)
  have hg_lp : MemLp g 2 γ := memLp_two_of_lipschitzWith_pi hg
  have hfor_r (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) :
      ∑ β ∈ S, ((∑ i : ι, β i : ℕ) : ℝ) * (r ^ (∑ i : ι, β i)) ^ 2 *
        hermiteCoeff g β ^ 2 ≤ (L : ℝ) ^ 2 := by
    have hr_abs : |r| < 1 := abs_lt.mpr ⟨by linarith [hr.1], hr.2⟩
    let h : (ι → ℝ) → ℝ := gaussianNoiseOp r g
    have hh_cinf : ContDiff ℝ (⊤ : ℕ∞) h :=
      contDiff_gaussianNoiseOp hr_abs (hg_lp.integrable one_le_two)
    have hh_c1 : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ ι ↦ h x.ofLp) :=
      (hh_cinf.of_le (by simp)).comp
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ↦ ℝ)).contDiff
    have hh_lip : LipschitzWith L (fun x : EuclideanSpace ℝ ι ↦ h x.ofLp) :=
      lipschitzWith_gaussianNoiseOp hg hr_abs
    have hdh_cont (i : ι) : Continuous (fun z : ι → ℝ ↦
        deriv (fun t : ℝ ↦ h (Function.update z i t)) (z i)) := by
      have heq : (fun z : ι → ℝ ↦
            deriv (fun t : ℝ ↦ h (Function.update z i t)) (z i)) =
          fun z ↦ fderiv ℝ (fun x : EuclideanSpace ℝ ι ↦ h x.ofLp)
            (WithLp.toLp 2 z) (EuclideanSpace.single i (1 : ℝ)) := by
        funext z
        have h1 := hasDerivAt_comp_toLp_update (hh_c1.differentiable one_ne_zero) z i (z i)
        rw [Function.update_eq_self] at h1; exact h1.deriv
      rw [heq]
      exact ((hh_c1.continuous_fderiv one_ne_zero).comp
        (PiLp.continuous_toLp 2 _)).clm_apply continuous_const
    have hdh_int (i : ι) : Integrable
        (fun z : ι → ℝ ↦
          (deriv (fun t : ℝ ↦ h (Function.update z i t)) (z i)) ^ 2) γ := by
      refine (integrable_const ((L : ℝ) ^ 2)).mono'
        ((hdh_cont i).pow 2).aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact (Finset.single_le_sum
        (f := fun j ↦ (deriv (fun t ↦ h (Function.update z j t)) (z j)) ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)).trans
        (sum_sq_partial_deriv_le_of_lipschitzWith (hh_c1.differentiable one_ne_zero) hh_lip z)
    have hcoord (i : ι) : ∑ β ∈ S, (β i : ℝ) * hermiteCoeff h β ^ 2 ≤
        ∫ z, (deriv (fun t : ℝ ↦ h (Function.update z i t)) (z i)) ^ 2 ∂γ := by
      let dh : (ι → ℝ) → ℝ :=
        fun z ↦ deriv (fun t : ℝ ↦ h (Function.update z i t)) (z i)
      have hparseval := hasSum_hermiteCoeff_sq
        ((memLp_two_iff_integrable_sq (hdh_cont i).aestronglyMeasurable).2 (hdh_int i))
      let Spos : Finset (ι → ℕ) := S.filter (fun β ↦ 0 < β i)
      let T : Finset (ι → ℕ) := Spos.image (fun β ↦ Function.update β i (β i - 1))
      have hsum_eq : ∑ β ∈ S, (β i : ℝ) * hermiteCoeff h β ^ 2 =
          ∑ α ∈ T, hermiteCoeff dh α ^ 2 := by
        rw [← Finset.sum_filter_ne_zero]
        have hfilt : S.filter (fun β ↦ (β i : ℝ) * hermiteCoeff h β ^ 2 ≠ 0) ⊆ Spos := by
          intro β hβ
          simp only [Finset.mem_filter, Spos] at hβ ⊢
          exact ⟨hβ.1, Nat.pos_of_ne_zero fun h0 ↦ hβ.2 (by simp [h0])⟩
        have h1 : ∑ β ∈ S.filter (fun β ↦ (β i : ℝ) * hermiteCoeff h β ^ 2 ≠ 0),
            (β i : ℝ) * hermiteCoeff h β ^ 2 =
            ∑ β ∈ Spos, (β i : ℝ) * hermiteCoeff h β ^ 2 :=
          Finset.sum_subset hfilt fun β hβ hnot ↦ by
            simp only [Finset.mem_filter, Spos, not_and, not_not] at hβ hnot; exact hnot hβ.1
        rw [h1]
        refine Finset.sum_nbij (fun β ↦ Function.update β i (β i - 1))
          (fun _ hβ ↦ Finset.mem_image_of_mem _ hβ) ?_ ?_ ?_
        · intro β₁ hβ₁ β₂ hβ₂ heq
          have hp1 : 0 < β₁ i := (Finset.mem_filter.mp hβ₁).2
          have hp2 : 0 < β₂ i := (Finset.mem_filter.mp hβ₂).2
          funext j
          by_cases hj : j = i
          · subst hj; have h := congrFun heq j; simp only [Function.update_self] at h; omega
          · simpa only [Function.update_of_ne hj] using congrFun heq j
        · intro α hα
          obtain ⟨β, hβ, rfl⟩ := Finset.mem_image.mp hα
          exact ⟨β, hβ, rfl⟩
        · intro β hβ
          have hp : 0 < β i := (Finset.mem_filter.mp hβ).2
          rw [hermiteCoeff_partial_deriv hh_c1 hh_lip i]
          simp only [Function.update_self, Function.update_idem]
          rw [Nat.sub_add_cancel hp, Function.update_eq_self, mul_pow,
            Real.sq_sqrt (Nat.cast_nonneg _)]
      rw [hsum_eq]
      exact sum_le_hasSum T (fun _ _ ↦ sq_nonneg _) hparseval
    have hsum_all : ∑ β ∈ S, ((∑ i : ι, β i : ℕ) : ℝ) * hermiteCoeff h β ^ 2 ≤
        (L : ℝ) ^ 2 := by
      calc ∑ β ∈ S, ((∑ i : ι, β i : ℕ) : ℝ) * hermiteCoeff h β ^ 2
          = ∑ i : ι, ∑ β ∈ S, (β i : ℝ) * hermiteCoeff h β ^ 2 := by
            simp_rw [Nat.cast_sum, Finset.sum_mul]; exact Finset.sum_comm
        _ ≤ ∑ i : ι, ∫ z,
              (deriv (fun t : ℝ ↦ h (Function.update z i t)) (z i)) ^ 2 ∂γ :=
            Finset.sum_le_sum fun i _ ↦ hcoord i
        _ = ∫ z, ∑ i : ι,
              (deriv (fun t : ℝ ↦ h (Function.update z i t)) (z i)) ^ 2 ∂γ :=
            (integral_finsetSum Finset.univ fun i _ ↦ hdh_int i).symm
        _ ≤ ∫ _z, (L : ℝ) ^ 2 ∂γ :=
            integral_mono (integrable_finsetSum Finset.univ fun i _ ↦ hdh_int i)
              (integrable_const _) fun z ↦
              sum_sq_partial_deriv_le_of_lipschitzWith (hh_c1.differentiable one_ne_zero) hh_lip z
        _ = (L : ℝ) ^ 2 := by simp [integral_const, probReal_univ]
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun β _ ↦ ?_)) hsum_all
    rw [hermiteCoeff_gaussianNoiseOp hr_abs.le hg_lp β, mul_pow]; ring
  let seq : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
  have hseq_mem (n : ℕ) : seq n ∈ Ioo (0 : ℝ) 1 := by
    dsimp only [seq]
    have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    exact ⟨by rw [sub_pos, div_lt_one hpos]; linarith, by rw [sub_lt_self_iff]; positivity⟩
  have hseq_tendsto : Tendsto seq atTop (𝓝 (1 : ℝ)) := by
    have h0 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa only [sub_zero] using tendsto_const_nhds.sub h0
  have hsum_tendsto : Tendsto
      (fun n : ℕ ↦ ∑ β ∈ S,
        ((∑ i : ι, β i : ℕ) : ℝ) * (seq n ^ (∑ i : ι, β i)) ^ 2 * hermiteCoeff g β ^ 2)
      atTop (𝓝 (∑ β ∈ S, ((∑ i : ι, β i : ℕ) : ℝ) * hermiteCoeff g β ^ 2)) := by
    refine tendsto_sum_atTop S _ _ fun β _ ↦ ?_
    have h1 : Tendsto (fun n : ℕ ↦ (seq n ^ (∑ i : ι, β i)) ^ 2)
        atTop (𝓝 (1 : ℝ)) := by
      simpa only [one_pow] using (hseq_tendsto.pow (∑ i : ι, β i)).pow 2
    simpa only [mul_one] using (tendsto_const_nhds.mul h1).mul tendsto_const_nhds
  exact le_of_tendsto hsum_tendsto (Eventually.of_forall fun n ↦ hfor_r (seq n) (hseq_mem n))

private lemma pow_sub_pow_le_mul {a b : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) (ha : a ≤ 1)
    (m : ℕ) :
    0 ≤ a ^ m - b ^ m ∧ a ^ m - b ^ m ≤ (m : ℝ) * (a - b) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hbm : b ^ m ≤ 1 := pow_le_one₀ hb (hba.trans ha)
    have hsplit : a ^ (m + 1) - b ^ (m + 1) = a * (a ^ m - b ^ m) + (a - b) * b ^ m := by ring
    constructor
    · rw [hsplit]
      exact add_nonneg (mul_nonneg (hb.trans hba) ih.1)
        (mul_nonneg (sub_nonneg.mpr hba) (pow_nonneg hb m))
    · rw [hsplit, Nat.cast_add, Nat.cast_one]
      have h1 : a * (a ^ m - b ^ m) ≤ 1 * ((m : ℝ) * (a - b)) :=
        mul_le_mul ha ih.2 ih.1 zero_le_one
      have h2 : (a - b) * b ^ m ≤ (a - b) * 1 :=
        mul_le_mul_of_nonneg_left hbm (sub_nonneg.mpr hba)
      linarith

private lemma gaussianNoiseStability_sub_mem_Icc {ι : Type*} [Fintype ι]
    {L : ℝ≥0} {g : (ι → ℝ) → ℝ}
    (hg : LipschitzWith L (fun x : EuclideanSpace ℝ ι ↦ g x.ofLp))
    {ρ₁ ρ₂ : ℝ} (hρ₂ : 0 ≤ ρ₂) (hρ : ρ₂ ≤ ρ₁) (hρ₁ : ρ₁ ≤ 1) :
    gaussianNoiseStability ρ₁ g - gaussianNoiseStability ρ₂ g ∈
      Icc (0 : ℝ) ((L : ℝ) ^ 2 * (ρ₁ - ρ₂)) := by
  have hg_lp := memLp_two_of_lipschitzWith_pi hg
  have h1 := hasSum_gaussianNoiseStability (abs_le.mpr ⟨by linarith, hρ₁⟩) hg_lp
  have h2 := hasSum_gaussianNoiseStability (abs_le.mpr ⟨by linarith, hρ.trans hρ₁⟩) hg_lp
  have hdiff : HasSum
      (fun β : ι → ℕ ↦
        (ρ₁ ^ (∑ i : ι, β i) - ρ₂ ^ (∑ i : ι, β i)) * hermiteCoeff g β ^ 2)
      (gaussianNoiseStability ρ₁ g - gaussianNoiseStability ρ₂ g) := by
    simpa only [sub_mul] using h1.sub h2
  constructor
  · exact ge_of_tendsto hdiff (Eventually.of_forall fun S ↦
      Finset.sum_nonneg fun β _ ↦
        mul_nonneg (pow_sub_pow_le_mul hρ₂ hρ hρ₁ (∑ i : ι, β i)).1 (sq_nonneg _))
  · refine le_of_tendsto hdiff (Eventually.of_forall fun S ↦ ?_)
    calc ∑ β ∈ S,
          (ρ₁ ^ (∑ i : ι, β i) - ρ₂ ^ (∑ i : ι, β i)) * hermiteCoeff g β ^ 2
        ≤ ∑ β ∈ S,
          (((∑ i : ι, β i : ℕ) : ℝ) * (ρ₁ - ρ₂)) * hermiteCoeff g β ^ 2 :=
          Finset.sum_le_sum fun β _ ↦ mul_le_mul_of_nonneg_right
            (pow_sub_pow_le_mul hρ₂ hρ hρ₁ _).2 (sq_nonneg _)
      _ = (ρ₁ - ρ₂) *
          ∑ β ∈ S, ((∑ i : ι, β i : ℕ) : ℝ) * hermiteCoeff g β ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun β _ ↦ by ring
      _ ≤ (ρ₁ - ρ₂) * (L : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left (sum_deg_mul_hermiteCoeff_sq_le hg S) (sub_nonneg.mpr hρ)
      _ = (L : ℝ) ^ 2 * (ρ₁ - ρ₂) := mul_comm _ _

private lemma lipschitzWith_coord_of_lipschitzWith {ι : Type*} [Fintype ι] {N : ℕ} {L : ℝ≥0}
    {f : EuclideanSpace ℝ ι → EuclideanSpace ℝ (Fin N)}
    (hf : LipschitzWith L f) (j : Fin N) :
    LipschitzWith L (fun x : EuclideanSpace ℝ ι ↦ (f x).ofLp j) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq, dist_eq_norm]
  calc |(f x).ofLp j - (f y).ofLp j|
      = ‖(f x - f y).ofLp j‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖f x - f y‖ := PiLp.norm_apply_le (f x - f y) j
    _ ≤ (L : ℝ) * ‖x - y‖ := by simpa only [dist_eq_norm] using hf.dist_le_mul x y

private lemma gaussianOverlapCorr_eq_sum_noiseStability {ι : Type*} [Fintype ι] {N : ℕ}
    {L : ℝ≥0} {f : EuclideanSpace ℝ ι → EuclideanSpace ℝ (Fin N)}
    (hf : LipschitzWith L f) (τ : ℝ) :
    gaussianOverlapCorr f τ =
      ∑ j : Fin N,
        gaussianNoiseStability (1 - τ) (fun z : ι → ℝ ↦ f (WithLp.toLp 2 z) j) := by
  set γ : Measure (ι → ℝ) := Measure.pi (fun _ : ι ↦ gaussianReal 0 1)
  have hmap := map_pi_eq_stdGaussian (ι := ι)
  have htoLp_meas : Measurable (WithLp.toLp 2 : (ι → ℝ) → EuclideanSpace ℝ ι) :=
    (PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ)).measurable
  have hprod_map : (γ.prod γ).map (Prod.map (WithLp.toLp 2) (WithLp.toLp 2)) =
      (stdGaussian (EuclideanSpace ℝ ι)).prod (stdGaussian (EuclideanSpace ℝ ι)) := by
    rw [← Measure.map_prod_map _ _ htoLp_meas htoLp_meas, hmap]
  rw [gaussianOverlapCorr_def, ← hprod_map,
    integral_map (htoLp_meas.prodMap htoLp_meas).aemeasurable
    ((hf.continuous.comp continuous_fst).inner
      (hf.continuous.comp (continuous_gaussianCorrInterp τ))).aestronglyMeasurable]
  have hinner : (fun p : (ι → ℝ) × (ι → ℝ) ↦
      ⟪f (WithLp.toLp 2 p.1),
        f (gaussianCorrInterp τ (WithLp.toLp 2 p.1) (WithLp.toLp 2 p.2))⟫) =
      fun p ↦ ∑ j : Fin N, f (WithLp.toLp 2 p.1) j *
        f (WithLp.toLp 2
          (fun i ↦ (1 - τ) * p.1 i + Real.sqrt (1 - (1 - τ) ^ 2) * p.2 i)) j := by
    funext ⟨x, y⟩
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [RCLike.inner_apply, conj_trivial]; rw [mul_comm]; rfl
  change ∫ p : (ι → ℝ) × (ι → ℝ),
      ⟪f (WithLp.toLp 2 p.1),
        f (gaussianCorrInterp τ (WithLp.toLp 2 p.1) (WithLp.toLp 2 p.2))⟫ ∂(γ.prod γ) = _
  rw [hinner]
  have hcoord_lip (j : Fin N) := lipschitzWith_coord_of_lipschitzWith hf j
  have hcoord_int (j : Fin N) : Integrable (fun p : (ι → ℝ) × (ι → ℝ) ↦
      f (WithLp.toLp 2 p.1) j *
        f (WithLp.toLp 2 (fun i ↦ (1 - τ) * p.1 i + Real.sqrt (1 - (1 - τ) ^ 2) * p.2 i)) j)
      (γ.prod γ) := by
    have h1 := integrable_inner_comp_gaussianCorrInterp_of_lipschitzWith (hcoord_lip j) τ
    rw [← hprod_map] at h1
    refine (h1.comp_measurable (htoLp_meas.prodMap htoLp_meas)).congr
      (ae_of_all _ fun ⟨x, y⟩ ↦ ?_)
    simp only [Function.comp_apply, Prod.map_apply, RCLike.inner_apply, conj_trivial]
    rw [mul_comm]; rfl
  rw [integral_finsetSum Finset.univ fun j _ ↦ hcoord_int j]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hmeas_prod : AEStronglyMeasurable
      (fun p : (ι → ℝ) × (ι → ℝ) ↦
        (f (WithLp.toLp 2 p.1)).ofLp j * (f (WithLp.toLp 2 p.2)).ofLp j)
      ((γ.prod γ).map fun q : (ι → ℝ) × (ι → ℝ) ↦
        (q.1, fun i ↦ (1 - τ) * q.1 i + Real.sqrt (1 - (1 - τ) ^ 2) * q.2 i)) :=
    ((((hcoord_lip j).continuous.comp (PiLp.continuous_toLp 2 _)).comp continuous_fst).mul
      (((hcoord_lip j).continuous.comp (PiLp.continuous_toLp 2 _)).comp
        continuous_snd)).aestronglyMeasurable
  rw [gaussianNoiseStability, correlatedGaussianPi_eq_map,
    integral_map (by fun_prop) hmeas_prod]

theorem normalizedGaussianOverlapCorr_sub_mem_Icc {ι : Type*} [Fintype ι] {N : ℕ} {L : ℝ≥0}
    {f : EuclideanSpace ℝ ι → EuclideanSpace ℝ (Fin N)} (hf : LipschitzWith L f)
    {τ₁ τ₂ : ℝ} (hτ₁ : 0 ≤ τ₁) (hτ₁₂ : τ₁ ≤ τ₂)
    (hτ₂ : τ₂ ≤ 1) :
    normalizedGaussianOverlapCorr f τ₁ - normalizedGaussianOverlapCorr f τ₂ ∈
      Icc (0 : ℝ) ((L : ℝ) ^ 2 * (τ₂ - τ₁)) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [normalizedGaussianOverlapCorr, mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hτ₁₂)]
  rw [normalizedGaussianOverlapCorr_def, normalizedGaussianOverlapCorr_def, ← mul_sub,
    gaussianOverlapCorr_eq_sum_noiseStability hf τ₁,
    gaussianOverlapCorr_eq_sum_noiseStability hf τ₂, ← Finset.sum_sub_distrib]
  have hcoord (j : Fin N) :
      gaussianNoiseStability (1 - τ₁) (fun z : ι → ℝ ↦ f (WithLp.toLp 2 z) j) -
        gaussianNoiseStability (1 - τ₂) (fun z : ι → ℝ ↦ f (WithLp.toLp 2 z) j) ∈
        Icc (0 : ℝ) ((L : ℝ) ^ 2 * (τ₂ - τ₁)) := by
    let gj : (ι → ℝ) → ℝ := fun z ↦ (f (WithLp.toLp 2 z)).ofLp j
    have hlip_j : LipschitzWith L (fun x : EuclideanSpace ℝ ι ↦ gj x.ofLp) :=
      lipschitzWith_coord_of_lipschitzWith hf j
    have h := gaussianNoiseStability_sub_mem_Icc (g := gj) hlip_j
      (by linarith : 0 ≤ 1 - τ₂) (by linarith : 1 - τ₂ ≤ 1 - τ₁)
      (by linarith : 1 - τ₁ ≤ 1)
    simpa only [show (1 - τ₁) - (1 - τ₂) = τ₂ - τ₁ by ring] using h
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  constructor
  · exact mul_nonneg (inv_nonneg.mpr hNpos.le) (Finset.sum_nonneg fun j _ ↦ (hcoord j).1)
  · calc (N : ℝ)⁻¹ * ∑ j : Fin N,
          (gaussianNoiseStability (1 - τ₁) (fun z : ι → ℝ ↦ f (WithLp.toLp 2 z) j) -
            gaussianNoiseStability (1 - τ₂) (fun z : ι → ℝ ↦ f (WithLp.toLp 2 z) j))
        ≤ (N : ℝ)⁻¹ * ∑ _j : Fin N, (L : ℝ) ^ 2 * (τ₂ - τ₁) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ (hcoord j).2)
            (inv_nonneg.mpr hNpos.le)
      _ = (L : ℝ) ^ 2 * (τ₂ - τ₁) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hNpos.ne']

theorem antitoneOn_normalizedGaussianOverlapCorr {ι : Type*} [Fintype ι] {N : ℕ} {L : ℝ≥0}
    {f : EuclideanSpace ℝ ι → EuclideanSpace ℝ (Fin N)} (hf : LipschitzWith L f) :
    AntitoneOn (normalizedGaussianOverlapCorr f) (Icc (0 : ℝ) 1) := by
  intro τ₁ hτ₁ τ₂ hτ₂ hle
  linarith [(normalizedGaussianOverlapCorr_sub_mem_Icc hf hτ₁.1 hle hτ₂.2).1]

theorem lipschitzOnWith_normalizedGaussianOverlapCorr {ι : Type*} [Fintype ι]
    {N : ℕ} {L : ℝ≥0} {f : EuclideanSpace ℝ ι → EuclideanSpace ℝ (Fin N)}
    (hf : LipschitzWith L f) :
    LipschitzOnWith (L ^ 2) (normalizedGaussianOverlapCorr f) (Icc (0 : ℝ) 1) := by
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro τ₁ hτ₁ τ₂ hτ₂
  rcases le_total τ₁ τ₂ with hle | hle
  · have h := normalizedGaussianOverlapCorr_sub_mem_Icc hf hτ₁.1 hle hτ₂.2
    rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg h.1, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr hle)]
    simpa only [NNReal.coe_pow] using h.2
  · have h := normalizedGaussianOverlapCorr_sub_mem_Icc hf hτ₂.1 hle hτ₁.2
    rw [Real.dist_eq, Real.dist_eq, abs_sub_comm, abs_of_nonneg h.1,
      abs_of_nonneg (sub_nonneg.mpr hle)]
    simpa only [NNReal.coe_pow] using h.2

theorem continuousOn_normalizedGaussianOverlapCorr {ι : Type*} [Fintype ι] {N : ℕ} {L : ℝ≥0}
    {f : EuclideanSpace ℝ ι → EuclideanSpace ℝ (Fin N)} (hf : LipschitzWith L f) :
    ContinuousOn (normalizedGaussianOverlapCorr f) (Icc (0 : ℝ) 1) :=
  (lipschitzOnWith_normalizedGaussianOverlapCorr hf).continuousOn

/-! ### Concentration of the empirical overlap around `normalizedGaussianOverlapCorr` -/

private lemma map_stdGaussian_withLp_prod {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    (stdGaussian (WithLp 2 (E × E))).map (WithLp.ofLp : WithLp 2 (E × E) → E × E) =
      (stdGaussian E).prod (stdGaussian E) := by
  have htoLp_meas : Measurable (WithLp.toLp 2 : E × E → WithLp 2 (E × E)) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ E E).symm.continuous.measurable
  have hofLp_meas : Measurable (WithLp.ofLp : WithLp 2 (E × E) → E × E) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ E E).continuous.measurable
  suffices h : ((stdGaussian E).prod (stdGaussian E)).map (WithLp.toLp 2) =
      stdGaussian (WithLp 2 (E × E)) by
    rw [← h, Measure.map_map hofLp_meas htoLp_meas]
    exact Measure.map_id
  apply Measure.ext_of_charFun (E := WithLp 2 (E × E))
  ext t
  rw [charFun_apply, integral_map htoLp_meas.aemeasurable
    (by fun_prop : Continuous fun x : WithLp 2 (E × E) ↦
      Complex.exp (↑⟪x, t⟫ * Complex.I)).aestronglyMeasurable]
  have hsplit : (fun p : E × E ↦ Complex.exp (↑⟪WithLp.toLp 2 p, t⟫ * Complex.I)) =
      fun p : E × E ↦ Complex.exp (↑⟪p.1, t.ofLp.1⟫ * Complex.I) *
        Complex.exp (↑⟪p.2, t.ofLp.2⟫ * Complex.I) := by
    funext ⟨x, y⟩
    rw [WithLp.prod_inner_apply, ← Complex.exp_add]; push_cast; ring_nf
  rw [hsplit]
  have hmul := integral_prod_mul (μ := stdGaussian E) (ν := stdGaussian E)
    (fun x : E ↦ Complex.exp (↑⟪x, t.ofLp.1⟫ * Complex.I))
    (fun y : E ↦ Complex.exp (↑⟪y, t.ofLp.2⟫ * Complex.I))
  rw [hmul]
  change charFun (stdGaussian E) t.ofLp.1 * charFun (stdGaussian E) t.ofLp.2 =
    charFun (stdGaussian (WithLp 2 (E × E))) t
  rw [charFun_stdGaussian, charFun_stdGaussian, charFun_stdGaussian, ← Complex.exp_add]
  congr 1
  have hnorm : ‖t‖ ^ 2 = ‖t.ofLp.1‖ ^ 2 + ‖t.ofLp.2‖ ^ 2 :=
    WithLp.prod_norm_sq_eq_of_L2 t
  calc -(↑‖t.ofLp.1‖ ^ 2 : ℂ) / 2 + -(↑‖t.ofLp.2‖ ^ 2 : ℂ) / 2
      = ((-((‖t.ofLp.1‖ ^ 2 + ‖t.ofLp.2‖ ^ 2) / 2) : ℝ) : ℂ) := by push_cast; ring
    _ = ((-(‖t‖ ^ 2 / 2) : ℝ) : ℂ) := by rw [← hnorm]
    _ = -(↑‖t‖ ^ 2 : ℂ) / 2 := by push_cast; ring

theorem measureReal_abs_normalizedInner_sub_corr_ge_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {N : ℕ} (hN : 1 ≤ N) {L : ℝ≥0} (hL : 0 < (L : ℝ)) {B : ℝ} (hB : 0 < B)
    {mA : E → EuclideanSpace ℝ (Fin N)} (hmA : LipschitzWith L mA)
    (hbound : ∀ G : E, ‖mA G‖ ≤ Real.sqrt (B * (N : ℝ)))
    {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) {t : ℝ} (ht : 0 ≤ t) :
    ((stdGaussian E).prod (stdGaussian E)).real
        {p : E × E |
          t ≤ |(N : ℝ)⁻¹ * ⟪mA p.1, mA (gaussianCorrInterp τ p.1 p.2)⟫ -
                normalizedGaussianOverlapCorr mA τ|} ≤
      2 * Real.exp (-((N : ℝ) * t ^ 2 / (8 * B * (L : ℝ) ^ 2))) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let g : E × E → ℝ :=
    fun p ↦ (N : ℝ)⁻¹ * ⟪mA p.1, mA (gaussianCorrInterp τ p.1 p.2)⟫
  let φ : WithLp 2 (E × E) → ℝ := fun q ↦ g q.ofLp
  set Kval : ℝ := 2 * (L : ℝ) * Real.sqrt (B / (N : ℝ))
  let K : ℝ≥0 := ⟨Kval, by positivity⟩
  have hφ_lip : LipschitzWith K φ := by
    refine LipschitzWith.of_dist_le_mul fun p q ↦ ?_
    rw [Real.dist_eq, dist_eq_norm]
    dsimp only [φ, g, K]
    rw [← mul_sub, abs_mul, abs_of_nonneg (inv_nonneg.mpr hNpos.le)]
    set p1 : E := p.ofLp.1
    set p2 : E := p.ofLp.2
    set q1 : E := q.ofLp.1
    set q2 : E := q.ofLp.2
    set z₁ : E := gaussianCorrInterp τ p1 p2
    set z₂ : E := gaussianCorrInterp τ q1 q2
    have hinner : |⟪mA p1, mA z₁⟫ - ⟪mA q1, mA z₂⟫| ≤
        Real.sqrt (B * (N : ℝ)) * (L : ℝ) * (‖p1 - q1‖ + ‖z₁ - z₂‖) := by
      have hsplit : ⟪mA p1, mA z₁⟫ - ⟪mA q1, mA z₂⟫ =
          ⟪mA p1 - mA q1, mA z₁⟫ + ⟪mA q1, mA z₁ - mA z₂⟫ := by
        rw [inner_sub_left, inner_sub_right]; ring
      rw [hsplit]
      have h1 : |⟪mA p1 - mA q1, mA z₁⟫| ≤
          Real.sqrt (B * (N : ℝ)) * ((L : ℝ) * ‖p1 - q1‖) := by
        calc |⟪mA p1 - mA q1, mA z₁⟫|
            ≤ ‖mA p1 - mA q1‖ * ‖mA z₁‖ := abs_real_inner_le_norm _ _
          _ ≤ ((L : ℝ) * ‖p1 - q1‖) * Real.sqrt (B * (N : ℝ)) :=
              mul_le_mul (by simpa only [dist_eq_norm] using hmA.dist_le_mul p1 q1)
                (hbound z₁) (norm_nonneg _) (by positivity)
          _ = Real.sqrt (B * (N : ℝ)) * ((L : ℝ) * ‖p1 - q1‖) := mul_comm _ _
      have h2 : |⟪mA q1, mA z₁ - mA z₂⟫| ≤
          Real.sqrt (B * (N : ℝ)) * ((L : ℝ) * ‖z₁ - z₂‖) := by
        calc |⟪mA q1, mA z₁ - mA z₂⟫|
            ≤ ‖mA q1‖ * ‖mA z₁ - mA z₂‖ := abs_real_inner_le_norm _ _
          _ ≤ Real.sqrt (B * (N : ℝ)) * ((L : ℝ) * ‖z₁ - z₂‖) :=
              mul_le_mul (hbound q1)
                (by simpa only [dist_eq_norm] using hmA.dist_le_mul z₁ z₂)
                (norm_nonneg _) (Real.sqrt_nonneg _)
      calc |⟪mA p1 - mA q1, mA z₁⟫ + ⟪mA q1, mA z₁ - mA z₂⟫|
          ≤ |⟪mA p1 - mA q1, mA z₁⟫| + |⟪mA q1, mA z₁ - mA z₂⟫| := abs_add_le _ _
        _ ≤ Real.sqrt (B * (N : ℝ)) * ((L : ℝ) * ‖p1 - q1‖) +
            Real.sqrt (B * (N : ℝ)) * ((L : ℝ) * ‖z₁ - z₂‖) := add_le_add h1 h2
        _ = Real.sqrt (B * (N : ℝ)) * (L : ℝ) * (‖p1 - q1‖ + ‖z₁ - z₂‖) := by ring
    have hnorm_sq : ‖p - q‖ ^ 2 = ‖p1 - q1‖ ^ 2 + ‖p2 - q2‖ ^ 2 :=
      WithLp.prod_norm_sq_eq_of_L2 (p - q)
    have hfst_le : ‖p1 - q1‖ ≤ ‖p - q‖ := by
      nlinarith [norm_nonneg (p1 - q1), norm_nonneg (p - q), sq_nonneg ‖p2 - q2‖, hnorm_sq]
    have hz_le : ‖z₁ - z₂‖ ≤ ‖p - q‖ := by
      have h1 : 0 ≤ 1 - (1 - τ) ^ 2 := by nlinarith [hτ.1, hτ.2]
      have hsq : (1 - τ) ^ 2 + (Real.sqrt (1 - (1 - τ) ^ 2)) ^ 2 = 1 := by
        rw [Real.sq_sqrt h1]; ring
      have hsub : z₁ - z₂ = (1 - τ) • (p1 - q1) +
          Real.sqrt (1 - (1 - τ) ^ 2) • (p2 - q2) := by
        simp only [z₁, z₂, gaussianCorrInterp_def]; module
      have htri : ‖z₁ - z₂‖ ≤ |1 - τ| * ‖p1 - q1‖ +
          Real.sqrt (1 - (1 - τ) ^ 2) * ‖p2 - q2‖ := by
        rw [hsub]
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (Real.sqrt_nonneg _)]
      have hcs : (|1 - τ| * ‖p1 - q1‖ +
          Real.sqrt (1 - (1 - τ) ^ 2) * ‖p2 - q2‖) ^ 2 ≤ ‖p - q‖ ^ 2 := by
        have h := sq_nonneg
          (|1 - τ| * ‖p2 - q2‖ - Real.sqrt (1 - (1 - τ) ^ 2) * ‖p1 - q1‖)
        rw [hnorm_sq]; nlinarith [sq_abs (1 - τ), hsq]
      nlinarith [norm_nonneg (z₁ - z₂), norm_nonneg (p - q),
        mul_nonneg (abs_nonneg (1 - τ)) (norm_nonneg (p1 - q1)),
        mul_nonneg (Real.sqrt_nonneg (1 - (1 - τ) ^ 2)) (norm_nonneg (p2 - q2))]
    have hcoeff : (N : ℝ)⁻¹ * (Real.sqrt (B * (N : ℝ)) * (L : ℝ) * 2) = Kval := by
      dsimp only [Kval]
      rw [Real.sqrt_mul hB.le, Real.sqrt_div hB.le]
      have hsqrtN : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNpos
      have hsqN : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) :=
        Real.mul_self_sqrt hNpos.le
      field_simp [hNpos.ne', hsqrtN.ne']; nlinarith [hsqN]
    calc (N : ℝ)⁻¹ * |⟪mA p1, mA z₁⟫ - ⟪mA q1, mA z₂⟫|
        ≤ (N : ℝ)⁻¹ * (Real.sqrt (B * (N : ℝ)) * (L : ℝ) * (2 * ‖p - q‖)) := by
          refine mul_le_mul_of_nonneg_left (hinner.trans ?_) (inv_nonneg.mpr hNpos.le)
          exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = (N : ℝ)⁻¹ * (Real.sqrt (B * (N : ℝ)) * (L : ℝ) * 2) * ‖p - q‖ := by ring
      _ = Kval * ‖p - q‖ := by rw [hcoeff]
  have hofLp_meas : Measurable (WithLp.ofLp : WithLp 2 (E × E) → E × E) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ E E).continuous.measurable
  have hg_cont : Continuous g :=
    continuous_const.mul ((hmA.continuous.comp continuous_fst).inner
      (hmA.continuous.comp (continuous_gaussianCorrInterp τ)))
  have hmean : ∫ q, φ q ∂stdGaussian (WithLp 2 (E × E)) =
      normalizedGaussianOverlapCorr mA τ := by
    dsimp only [φ]
    rw [← integral_map hofLp_meas.aemeasurable
      (by rw [map_stdGaussian_withLp_prod]; exact hg_cont.aestronglyMeasurable),
      map_stdGaussian_withLp_prod, normalizedGaussianOverlapCorr_def, gaussianOverlapCorr_def,
      ← integral_const_mul]
  have hset_meas : MeasurableSet {p : E × E | t ≤ |g p - normalizedGaussianOverlapCorr mA τ|} :=
    measurableSet_le measurable_const ((hg_cont.sub continuous_const).abs.measurable)
  have hprob : ((stdGaussian E).prod (stdGaussian E)).real
      {p : E × E | t ≤ |g p - normalizedGaussianOverlapCorr mA τ|} =
      (stdGaussian (WithLp 2 (E × E))).real
        {q : WithLp 2 (E × E) |
          t ≤ |φ q - ∫ y, φ y ∂stdGaussian (WithLp 2 (E × E))|} := by
    rw [hmean, ← map_stdGaussian_withLp_prod, map_measureReal_apply hofLp_meas hset_meas]; rfl
  rw [show {p : E × E | t ≤ |(N : ℝ)⁻¹ * ⟪mA p.1, mA (gaussianCorrInterp τ p.1 p.2)⟫ -
        normalizedGaussianOverlapCorr mA τ|} =
      {p : E × E | t ≤ |g p - normalizedGaussianOverlapCorr mA τ|} from rfl, hprob]
  refine (measureReal_stdGaussian_abs_sub_integral_ge_le_of_lipschitzWith hφ_lip ht).trans_eq ?_
  congr 2
  have hKsq : 2 * (K : ℝ) ^ 2 = 8 * B * (L : ℝ) ^ 2 / (N : ℝ) := by
    change 2 * Kval ^ 2 = _
    dsimp only [Kval]; rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
  rw [hKsq]
  have hden : 8 * B * (L : ℝ) ^ 2 ≠ 0 := by positivity
  field_simp [hNpos.ne', hden]

/-! ### Counterexample to unit-scale ($B$-independent) concentration -/

theorem exists_oneLipschitz_violating_unitScale_concentration
    {ι : Type*} [Fintype ι] [Nonempty ι] {N : ℕ} (hN : 1 ≤ N) :
    ∃ mA : EuclideanSpace ℝ ι → EuclideanSpace ℝ (Fin N),
      LipschitzWith 1 mA ∧
      (∀ G : EuclideanSpace ℝ ι, ‖mA G‖ ≤ Real.sqrt (100 * (N : ℝ))) ∧
      2 * Real.exp (-((N : ℝ) * (8 / Real.sqrt N) ^ 2 / (8 * (1 : ℝ) ^ 2))) <
        ((stdGaussian (EuclideanSpace ℝ ι)).prod (stdGaussian (EuclideanSpace ℝ ι))).real
          {p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι |
            8 / Real.sqrt N ≤
              |(N : ℝ)⁻¹ * ⟪mA p.1, mA (gaussianCorrInterp 0 p.1 p.2)⟫ -
                normalizedGaussianOverlapCorr mA 0|} := by
  let i₀ : ι := Classical.arbitrary ι
  let j₀ : Fin N := ⟨0, hN⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  set s : ℝ := Real.sqrt (N : ℝ)
  have hs_ge1 : 1 ≤ s := by
    have h1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt h1
  have hs_pos : 0 < s := by linarith
  have hs_sq : s ^ 2 = (N : ℝ) := Real.sq_sqrt hNpos.le
  let c : ℝ → ℝ := fun x ↦ max (-s) (min s x)
  let h : ℝ → ℝ := fun x ↦ 9 * s + c x
  let e : EuclideanSpace ℝ (Fin N) := EuclideanSpace.single j₀ (1 : ℝ)
  have he_norm : ‖e‖ = 1 := by simp [e, EuclideanSpace.single, PiLp.norm_single]
  let mA : EuclideanSpace ℝ ι → EuclideanSpace ℝ (Fin N) := fun G ↦ h (G i₀) • e
  have hc_lip : LipschitzWith 1 c := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul]
    dsimp only [c]
    have hmin : |min s x - min s y| ≤ |x - y| := by
      rcases le_total s x with hx | hx <;> rcases le_total s y with hy | hy
      · rw [min_eq_left hx, min_eq_left hy, sub_self, abs_zero]; exact abs_nonneg _
      · rw [min_eq_left hx, min_eq_right hy, abs_of_nonneg (by linarith),
          abs_of_nonneg (by linarith)]; linarith
      · rw [min_eq_right hx, min_eq_left hy, abs_of_nonpos (by linarith),
          abs_of_nonpos (by linarith)]; linarith
      · rw [min_eq_right hx, min_eq_right hy]
    rw [max_comm (-s) (min s x), max_comm (-s) (min s y)]
    exact (abs_max_sub_max_le_abs (min s x) (min s y) (-s)).trans hmin
  have hmA_lip : LipschitzWith 1 mA := by
    refine LipschitzWith.of_dist_le_mul fun G₁ G₂ ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul]
    dsimp only [mA]
    rw [← sub_smul, norm_smul, he_norm, mul_one, Real.norm_eq_abs]
    dsimp only [h]
    rw [add_sub_add_left_eq_sub]
    have h1 : |c (G₁ i₀) - c (G₂ i₀)| ≤ |G₁ i₀ - G₂ i₀| := by
      simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using
        hc_lip.dist_le_mul (G₁ i₀) (G₂ i₀)
    have h2 : |G₁ i₀ - G₂ i₀| ≤ ‖G₁ - G₂‖ := by
      rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le (G₁ - G₂) i₀
    exact h1.trans h2
  have hc_abs_le_s (x : ℝ) : |c x| ≤ s := by
    rw [abs_le]; dsimp only [c]
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hmA_bound (G : EuclideanSpace ℝ ι) : ‖mA G‖ ≤ Real.sqrt (100 * (N : ℝ)) := by
    dsimp only [mA]
    rw [norm_smul, he_norm, mul_one, Real.norm_eq_abs]
    have hc_le : |c (G i₀)| ≤ s := hc_abs_le_s (G i₀)
    rw [abs_of_nonneg (by dsimp only [h]; linarith [(abs_le.mp hc_le).1])]
    have h10 : 10 * s = Real.sqrt (100 * (N : ℝ)) := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 100), show Real.sqrt 100 = 10 by
        rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    rw [← h10]; dsimp only [h]; linarith [(abs_le.mp hc_le).2]
  refine ⟨mA, hmA_lip, hmA_bound, ?_⟩
  have hcoord_law : (stdGaussian (EuclideanSpace ℝ ι)).map
      (fun G : EuclideanSpace ℝ ι ↦ G i₀) = gaussianReal 0 1 := by
    rw [← map_pi_eq_stdGaussian, Measure.map_map (PiLp.continuous_apply 2 _ i₀).measurable
      (PiLp.continuous_toLp 2 _).measurable]
    exact (MeasureTheory.measurePreserving_eval (fun _ : ι ↦ gaussianReal 0 1) i₀).map_eq
  have hchi0_eq : normalizedGaussianOverlapCorr mA 0 =
      (N : ℝ)⁻¹ * ∫ x : ℝ, (h x) ^ 2 ∂gaussianReal 0 1 := by
    rw [normalizedGaussianOverlapCorr_zero]
    congr 1
    have hnorm_sq (G : EuclideanSpace ℝ ι) : ‖mA G‖ ^ 2 = (h (G i₀)) ^ 2 := by
      dsimp only [mA]; rw [norm_smul, he_norm, mul_one, Real.norm_eq_abs, sq_abs]
    simp_rw [hnorm_sq]
    have hcont_hsq : Continuous (fun x : ℝ ↦ (h x) ^ 2) :=
      (continuous_const.add hc_lip.continuous).pow 2
    have hmap_int := integral_map (μ := stdGaussian (EuclideanSpace ℝ ι))
      (f := fun x : ℝ ↦ (h x) ^ 2)
      (PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) i₀).measurable.aemeasurable
      hcont_hsq.aestronglyMeasurable
    rw [hcoord_law] at hmap_int
    exact hmap_int.symm
  have hc_odd (x : ℝ) : c (-x) = -c x := by
    dsimp only [c]
    rcases le_total s x with h1 | h1
    · have hL : max (-s) (min s (-x)) = -s := by
        rw [min_eq_right (by linarith), max_eq_left (by linarith)]
      have hR : max (-s) (min s x) = s := by
        rw [min_eq_left h1, max_eq_right (by linarith)]
      rw [hL, hR]
    · rcases le_total (-s) x with h2 | h2
      · have hL : max (-s) (min s (-x)) = -x := by
          rw [min_eq_right (by linarith), max_eq_right (by linarith)]
        have hR : max (-s) (min s x) = x := by
          rw [min_eq_right h1, max_eq_right h2]
        rw [hL, hR]
      · have hL : max (-s) (min s (-x)) = s := by
          rw [min_eq_left (by linarith), max_eq_right (by linarith)]
        have hR : max (-s) (min s x) = -s := by
          rw [min_eq_right h1, max_eq_left h2]
        rw [hL, hR, neg_neg]
  have hc_int : Integrable c (gaussianReal 0 1) :=
    (integrable_const s).mono' hc_lip.continuous.aestronglyMeasurable
      (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hc_abs_le_s x)
  have hint_c : ∫ x : ℝ, c x ∂gaussianReal 0 1 = 0 := by
    have hneg : (gaussianReal 0 1).map (fun x : ℝ ↦ -x) = gaussianReal 0 1 := by
      simpa using gaussianReal_map_neg (μ := 0) (v := 1)
    have heq : ∫ x : ℝ, c x ∂gaussianReal 0 1 = ∫ x : ℝ, -c x ∂gaussianReal 0 1 := by
      conv_lhs => rw [← hneg]
      rw [integral_map measurable_neg.aemeasurable hc_lip.continuous.aestronglyMeasurable]
      exact integral_congr_ae (ae_of_all _ hc_odd)
    rw [integral_neg] at heq; linarith
  have hc_sq_le (x : ℝ) : (c x) ^ 2 ≤ x ^ 2 := by
    have h1 : |c x| ≤ |x| := by
      have h0 : c 0 = 0 := by
        dsimp only [c]; rw [min_eq_right hs_pos.le, max_eq_right (by linarith)]
      simpa only [Real.dist_eq, sub_zero, h0, NNReal.coe_one, one_mul] using
        hc_lip.dist_le_mul x 0
    rw [← sq_abs (c x), ← sq_abs x]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have hcsq_int : Integrable (fun x : ℝ ↦ (c x) ^ 2) (gaussianReal 0 1) :=
    (integrable_const (s ^ 2)).mono' (hc_lip.continuous.pow 2).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs (c x)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hc_abs_le_s x) 2)
  have hint_xsq : ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 1 = 1 := by
    have hvar := variance_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_integral measurable_id.aemeasurable] at hvar
    simpa only [id_eq, integral_id_gaussianReal, sub_zero, NNReal.coe_one] using hvar
  have hint_csq_le : ∫ x : ℝ, (c x) ^ 2 ∂gaussianReal 0 1 ≤ 1 := by
    rw [← hint_xsq]
    exact integral_mono hcsq_int
      (by simpa only [Real.norm_eq_abs, sq_abs, id_eq] using
        (IsGaussian.memLp_two_id (μ := gaussianReal 0 1)).norm.integrable_sq)
      hc_sq_le
  have hchi0_le : normalizedGaussianOverlapCorr mA 0 ≤ 81 + (N : ℝ)⁻¹ := by
    rw [hchi0_eq]
    have hexp : (fun x : ℝ ↦ (h x) ^ 2) =
        fun x ↦ (81 * (N : ℝ) + 18 * s * c x) + (c x) ^ 2 := by
      funext x; dsimp only [h]; nlinarith [hs_sq]
    have h1_int : Integrable (fun x : ℝ ↦ 81 * (N : ℝ) + 18 * s * c x) (gaussianReal 0 1) :=
      (integrable_const (81 * (N : ℝ))).add (hc_int.const_mul (18 * s))
    rw [hexp, integral_add h1_int hcsq_int,
      integral_add (integrable_const _) (hc_int.const_mul _),
      integral_const, probReal_univ, smul_eq_mul, one_mul,
      integral_const_mul, hint_c, mul_zero, add_zero]
    calc (N : ℝ)⁻¹ * (81 * (N : ℝ) + ∫ x : ℝ, (c x) ^ 2 ∂gaussianReal 0 1)
        ≤ (N : ℝ)⁻¹ * (81 * (N : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hNpos.le)
      _ = 81 + (N : ℝ)⁻¹ := by field_simp [hNpos.ne']
  have hlhs_eq : (N : ℝ) * (8 / s) ^ 2 / (8 * (1 : ℝ) ^ 2) = 8 := by
    rw [div_pow, hs_sq]; field_simp [hNpos.ne']
  rw [hlhs_eq]
  let E_good : Set (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :=
    {p | p.1 i₀ ∈ Icc (1 : ℝ) 2}
  have hsub : E_good ⊆ {p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι |
      8 / s ≤ |(N : ℝ)⁻¹ * ⟪mA p.1, mA (gaussianCorrInterp 0 p.1 p.2)⟫ -
        normalizedGaussianOverlapCorr mA 0|} := by
    rintro ⟨G, G'⟩ ⟨hG1, _⟩
    simp only [Set.mem_ofPred_eq, gaussianCorrInterp_zero, real_inner_self_eq_norm_sq]
    have hnorm_sq : ‖mA G‖ ^ 2 = (h (G i₀)) ^ 2 := by
      dsimp only [mA]; rw [norm_smul, he_norm, mul_one, Real.norm_eq_abs, sq_abs]
    rw [hnorm_sq]
    have hc_ge1 : 1 ≤ c (G i₀) := by
      dsimp only [c]; exact le_max_of_le_right (le_min hs_ge1 hG1)
    have hval_ge : 81 + 18 / s + (N : ℝ)⁻¹ ≤ (N : ℝ)⁻¹ * (h (G i₀)) ^ 2 := by
      have hexp : (h (G i₀)) ^ 2 = 81 * (N : ℝ) + 18 * s * c (G i₀) + (c (G i₀)) ^ 2 := by
        dsimp only [h]; nlinarith [hs_sq]
      rw [hexp]
      have hcsq1 : 1 ≤ (c (G i₀)) ^ 2 := by nlinarith
      have hterm1 : 18 * s ≤ 18 * s * c (G i₀) := by nlinarith
      have h1 : 81 * (N : ℝ) + 18 * s + 1 ≤
          81 * (N : ℝ) + 18 * s * c (G i₀) + (c (G i₀)) ^ 2 := by linarith
      calc 81 + 18 / s + (N : ℝ)⁻¹
          = (N : ℝ)⁻¹ * (81 * (N : ℝ) + 18 * s + 1) := by
            field_simp [hNpos.ne', hs_pos.ne']; nlinarith [hs_sq]
        _ ≤ (N : ℝ)⁻¹ * (81 * (N : ℝ) + 18 * s * c (G i₀) + (c (G i₀)) ^ 2) :=
            mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hNpos.le)
    refine le_trans ?_ (le_abs_self _)
    have h18 : 8 / s ≤ 18 / s := div_le_div_of_nonneg_right (by norm_num) hs_pos.le
    linarith
  have hE_prob :
      ((stdGaussian (EuclideanSpace ℝ ι)).prod (stdGaussian (EuclideanSpace ℝ ι))).real
        E_good = (gaussianReal 0 1).real (Icc (1 : ℝ) 2) := by
    have hmeas_map :
        Measurable (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ p.1 i₀) :=
      ((PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) i₀).comp continuous_fst).measurable
    have hmap_eq : ((stdGaussian (EuclideanSpace ℝ ι)).prod
        (stdGaussian (EuclideanSpace ℝ ι))).map
        (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ p.1 i₀) =
        gaussianReal 0 1 := by
      calc ((stdGaussian (EuclideanSpace ℝ ι)).prod
              (stdGaussian (EuclideanSpace ℝ ι))).map
              ((fun f : EuclideanSpace ℝ ι ↦ f i₀) ∘ Prod.fst)
          = (((stdGaussian (EuclideanSpace ℝ ι)).prod
              (stdGaussian (EuclideanSpace ℝ ι))).map Prod.fst).map
              (fun f : EuclideanSpace ℝ ι ↦ f i₀) :=
            (Measure.map_map (PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) i₀).measurable
              measurable_fst).symm
        _ = (stdGaussian (EuclideanSpace ℝ ι)).map (fun f : EuclideanSpace ℝ ι ↦ f i₀) := by
            rw [Measure.map_fst_prod, measure_univ, one_smul]
        _ = gaussianReal 0 1 := hcoord_law
    rw [← hmap_eq, map_measureReal_apply hmeas_map measurableSet_Icc]; rfl
  refine lt_of_lt_of_le ?_ (measureReal_mono hsub (measure_ne_top _ _))
  rw [hE_prob, gaussianReal_of_var_ne_zero 0 one_ne_zero, Measure.real_def,
    withDensity_apply _ measurableSet_Icc]
  have hpdf_le (x : ℝ) (hx : x ∈ Icc (1 : ℝ) 2) :
      gaussianPDFReal 0 1 2 ≤ gaussianPDFReal 0 1 x := by
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    have hsq : x ^ 2 ≤ 2 ^ 2 := by nlinarith [hx.1, hx.2]
    linarith
  have hlint_ge : ENNReal.ofReal (gaussianPDFReal 0 1 2) ≤
      ∫⁻ x in Icc (1 : ℝ) 2, gaussianPDF 0 1 x := by
    calc ENNReal.ofReal (gaussianPDFReal 0 1 2)
        = ∫⁻ _x in Icc (1 : ℝ) 2, ENNReal.ofReal (gaussianPDFReal 0 1 2) := by
          simp [Real.volume_Icc]; norm_num
      _ ≤ ∫⁻ x in Icc (1 : ℝ) 2, gaussianPDF 0 1 x :=
          setLIntegral_mono' measurableSet_Icc fun x hx ↦ ENNReal.ofReal_le_ofReal (hpdf_le x hx)
  have hreal_ge : gaussianPDFReal 0 1 2 ≤
      (∫⁻ x in Icc (1 : ℝ) 2, gaussianPDF 0 1 x).toReal := by
    have hfin : (∫⁻ x in Icc (1 : ℝ) 2, gaussianPDF 0 1 x) ≠ ⊤ := by
      rw [← withDensity_apply _ measurableSet_Icc, ← gaussianReal_of_var_ne_zero 0 one_ne_zero]
      exact measure_ne_top _ _
    have := ENNReal.toReal_mono hfin hlint_ge
    rwa [ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _)] at this
  refine lt_of_lt_of_le ?_ hreal_ge
  rw [gaussianPDFReal_def]
  simp only [NNReal.coe_one, mul_one, sub_zero]
  rw [show -(2 : ℝ) ^ 2 / 2 = -2 by norm_num]
  have hsqrt_lt : Real.sqrt (2 * Real.pi) < 3 := by
    rw [Real.sqrt_lt' (by norm_num)]; linarith [Real.pi_lt_four]
  have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hexp6 : (6 : ℝ) < Real.exp 6 := by
    have h2 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
    have h3 : (3 : ℝ) ^ 3 ≤ (Real.exp 2) ^ 3 := pow_le_pow_left₀ (by norm_num) h2 3
    rw [← Real.exp_nat_mul] at h3; norm_num at h3; linarith
  have hprod : 2 * Real.sqrt (2 * Real.pi) < Real.exp 6 := by linarith
  have hexp_split : Real.exp (-8 : ℝ) = Real.exp (-6 : ℝ) * Real.exp (-2 : ℝ) := by
    rw [← Real.exp_add]; norm_num
  rw [hexp_split, Real.exp_neg 6, ← mul_assoc]
  refine mul_lt_mul_of_pos_right ?_ (Real.exp_pos _)
  rw [mul_inv_lt_iff₀ (Real.exp_pos _), inv_mul_eq_div, lt_div_iff₀ hsqrt_pos]
  linarith

end Papers.arxiv_2412_03511
