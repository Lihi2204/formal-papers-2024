module

public import Papers.arxiv_2401_02877.Defs
public import Papers.arxiv_2401_02877.KernelCalculus
public import Papers.arxiv_2401_02877.LandauEstimate

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.Gradient

/-!
# Kernel, Moment, and Directional-Temperature Estimates for the LFD Operator

Formalization of the Section 4 singular-kernel bounds (`\eqref{aa4}`),
moment-integrated LFD cross-term identities (`\eqref{prin1lfd}`, `\eqref{prin2lfd}`,
`\eqref{rew_lfd}`), and directional-temperature coercivity (`\eqref{conddplfd}`) of Laurent
Desvillettes,
*Some remarks about the Link between the Fisher information and Landau or Landau-Fermi-Dirac
entropy dissipation* (`arXiv:2401.02877`):

1. **Second-moment singular kernel functional** and bound `\eqref{aa4}`:
   `Papers.arxiv_2401_02877.lfdSigmaKernel`, `Papers.arxiv_2401_02877.lfdSigmaKernel_def`,
   `Papers.arxiv_2401_02877.lfdSigmaKernel_nonneg`,
   `Papers.arxiv_2401_02877.integrable_lfdSigmaKernel`,
   `Papers.arxiv_2401_02877.lfdSigmaKernel_le`.
2. **Logarithmic integral bound** `|K| ≤ κ₀⁻¹`:
   `Papers.arxiv_2401_02877.abs_lfdLogIntegral_le`.
3. **Moment-integrated LFD cross-term identities** `\eqref{prin1lfd}`, `\eqref{prin2lfd}`,
   `\eqref{rew_lfd}`:
   `Papers.arxiv_2401_02877.integral_mul_lfdCrossTerm`,
   `Papers.arxiv_2401_02877.integral_coord_mul_lfdCrossTerm`.
4. **Directional temperature difference, log-moment bound, and Proposition 2** (`\eqref{conddplfd}`,
   `\eqref{rlfd_LFD}`):
   `Papers.arxiv_2401_02877.lfd_dirTemp_sub_eq_double_integral`,
   `Papers.arxiv_2401_02877.lfd_abs_dirTemp_sub_le`,
   `Papers.arxiv_2401_02877.lfd_dirTemp_sub_one_sq_le`,
   `Papers.arxiv_2401_02877.lfd_half_le_dirTemp_of_le`.

## Source correspondence & errata

- `main.tex` (`arXiv:2401.02877`), Section 4.
- Source discrepancies: None.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real Set Filter
open scoped Gradient InnerProductSpace RealInnerProductSpace Topology

namespace Papers.arxiv_2401_02877

local notation "E3" => EuclideanSpace ℝ (Fin 3)

private lemma aem_coord_grad (f : E3 → ℝ) (l : Fin 3) :
    AEStronglyMeasurable (fun w : E3 ↦ ∇ f w l) volume :=
  ((EuclideanSpace.proj (𝕜 := ℝ) l).continuous.measurable.comp
    (TauCeti.measurable_gradient f)).aestronglyMeasurable

private lemma grad_coord_eq_fderiv (g : E3 → ℝ) (w : E3) (j : Fin 3) :
    ∇ g w j = fderiv ℝ g w (EuclideanSpace.single j 1) := by
  rw [← inner_gradient_left, EuclideanSpace.inner_single_right, one_mul,
    starRingEnd_apply, star_trivial]

private lemma grad_coord_proj (k l : Fin 3) {w : E3} :
    (∇ (fun u : E3 ↦ u.ofLp k) w).ofLp l = if l = k then 1 else 0 := by
  have h : (fun u : E3 ↦ u.ofLp k) = (EuclideanSpace.proj (𝕜 := ℝ) k : E3 →L[ℝ] ℝ) := rfl
  rw [grad_coord_eq_fderiv, h, ContinuousLinearMap.fderiv, EuclideanSpace.coe_proj]
  simp [PiLp.single_apply, eq_comm]

/-! ### 1. Second-Moment Singular Kernel Functional (`\eqref{aa4}`) & Log-Integral Bound -/

section LfdKernelAndLogBounds

/-- Second-moment singular kernel functional:
`Σ_γ(f) = ∬ f(v) * f(w) * ‖v - w‖ ^ (-γ) * ‖w‖ ^ 2 dv dw`. -/
def lfdSigmaKernel (γ : ℝ) (f : E3 → ℝ) : ℝ :=
  ∫ p : E3 × E3, f p.1 * f p.2 * ‖p.1 - p.2‖ ^ (-γ) * ‖p.2‖ ^ 2 ∂(volume.prod volume)

/-- Unfolding lemma for `lfdSigmaKernel`. -/
theorem lfdSigmaKernel_def (γ : ℝ) (f : E3 → ℝ) :
    lfdSigmaKernel γ f =
      ∫ p : E3 × E3, f p.1 * f p.2 * ‖p.1 - p.2‖ ^ (-γ) * ‖p.2‖ ^ 2
        ∂(volume.prod volume) := rfl

/-- Nonnegativity of `lfdSigmaKernel` when `f ≥ 0`. -/
theorem lfdSigmaKernel_nonneg {γ : ℝ} {f : E3 → ℝ} (hf0 : ∀ v, 0 ≤ f v) :
    0 ≤ lfdSigmaKernel γ f := by
  rw [lfdSigmaKernel_def]
  exact integral_nonneg fun p ↦ mul_nonneg (mul_nonneg (mul_nonneg (hf0 p.1) (hf0 p.2))
    (Real.rpow_nonneg (norm_nonneg _) _)) (sq_nonneg _)

private lemma integrable_norm_sq_mul_integral_rpow_neg {γ : ℝ} (hγ : γ ∈ Icc (0 : ℝ) 1)
    {f : E3 → ℝ} (hf : IsNormalizedDensity f) (hf0 : ∀ v, 0 ≤ f v) (hf_L2 : MemLp f 2 volume) :
    Integrable (fun w : E3 ↦ (f w * ‖w‖ ^ 2) * ∫ v : E3, f v * ‖v - w‖ ^ (-γ)) volume := by
  have hf_meas := hf.integrable.aestronglyMeasurable
  have hmeas_inner : AEStronglyMeasurable
      (fun p : E3 × E3 ↦ (f p.1 * ‖p.1‖ ^ 2) * (f p.2 * ‖p.2 - p.1‖ ^ (-γ)))
      (volume.prod volume) :=
    (((hf_meas.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).mul
      (continuous_fst.norm.aestronglyMeasurable.pow 2)).mul
      ((hf_meas.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd).mul
        ((continuous_snd.sub continuous_fst).norm.measurable.pow_const (-γ)).aestronglyMeasurable))
  have hf2_int : Integrable (fun w : E3 ↦ f w * ‖w‖ ^ 2) volume :=
    hf.integrable_norm_sq.congr (ae_of_all _ fun w ↦ by dsimp only; ring)
  refine (hf2_int.const_mul (1 + 2 * √Real.pi * (eLpNorm f 2 volume).toReal)).mono'
    ((AEStronglyMeasurable.integral_prod_right' hmeas_inner).congr
      (ae_of_all _ fun w ↦ by dsimp only; rw [integral_const_mul])) (ae_of_all _ fun w ↦ ?_)
  have hbd := integral_mul_norm_sub_rpow_neg_le hγ hf0 hf.integrable hf_L2 w
  rw [hf.1] at hbd
  have hrev : ∫ v : E3, f v * ‖v - w‖ ^ (-γ) = ∫ v : E3, f v * ‖w - v‖ ^ (-γ) := by
    congr 1; funext v; rw [norm_sub_rev]
  have hint_nn : 0 ≤ ∫ v : E3, f v * ‖w - v‖ ^ (-γ) :=
    integral_nonneg fun v ↦ mul_nonneg (hf0 v) (Real.rpow_nonneg (norm_nonneg _) _)
  have hw_nn : 0 ≤ f w * ‖w‖ ^ 2 := mul_nonneg (hf0 w) (sq_nonneg _)
  rw [hrev, Real.norm_of_nonneg (mul_nonneg hw_nn hint_nn)]
  exact (mul_le_mul_of_nonneg_left hbd hw_nn).trans_eq (by ring)

/-- Product-space integrability of `p ↦ f p.1 * f p.2 * ‖p.1 - p.2‖ ^ (-γ) * ‖p.2‖ ^ 2`
for `γ ∈ [0, 1]`. -/
theorem integrable_lfdSigmaKernel {γ : ℝ} (hγ : γ ∈ Icc (0 : ℝ) 1) {f : E3 → ℝ}
    (hf : IsNormalizedDensity f) (hf0 : ∀ v, 0 ≤ f v) (hf_L2 : MemLp f 2 volume) :
    Integrable (fun p : E3 × E3 ↦ f p.1 * f p.2 * ‖p.1 - p.2‖ ^ (-γ) * ‖p.2‖ ^ 2)
      (volume.prod volume) := by
  have hf_meas := hf.integrable.aestronglyMeasurable
  have hmeas_swap : AEStronglyMeasurable
      (fun p : E3 × E3 ↦ f p.2 * f p.1 * ‖p.2 - p.1‖ ^ (-γ) * ‖p.1‖ ^ 2)
      (volume.prod volume) :=
    (((hf_meas.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd).mul
      (hf_meas.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst)).mul
      ((continuous_snd.sub continuous_fst).norm.measurable.pow_const (-γ)).aestronglyMeasurable).mul
      (continuous_fst.norm.aestronglyMeasurable.pow 2)
  have hint_swap : Integrable
      (fun p : E3 × E3 ↦ f p.2 * f p.1 * ‖p.2 - p.1‖ ^ (-γ) * ‖p.1‖ ^ 2)
      (volume.prod volume) := by
    rw [integrable_prod_iff hmeas_swap]
    refine ⟨ae_of_all _ fun v ↦ ?_,
      (integrable_norm_sq_mul_integral_rpow_neg hγ hf hf0 hf_L2).congr (ae_of_all _ fun v ↦ ?_)⟩
    · refine ((integrable_mul_norm_sub_rpow_neg hγ hf.integrable hf_L2 v).const_mul
        (f v * ‖v‖ ^ 2)).congr (ae_of_all _ fun w ↦ ?_)
      dsimp only; rw [norm_sub_rev]; ring
    · dsimp only
      rw [show (fun w : E3 ↦ ‖f w * f v * ‖w - v‖ ^ (-γ) * ‖v‖ ^ 2‖) =
          fun w ↦ (f v * ‖v‖ ^ 2) * (f w * ‖w - v‖ ^ (-γ)) by
        funext w
        rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (hf0 w) (hf0 v))
          (Real.rpow_nonneg (norm_nonneg _) _)) (sq_nonneg _))]
        ring, integral_const_mul]
  exact (Measure.measurePreserving_swap.integrable_comp_emb
    MeasurableEquiv.prodComm.measurableEmbedding).mp hint_swap

/-- Estimate `\eqref{aa4}`: `Σ_γ(f) ≤ 3 * (1 + 2 √π ‖f‖_{L²(ℝ³)})` for `γ ∈ [0, 1]`. -/
theorem lfdSigmaKernel_le {γ : ℝ} (hγ : γ ∈ Icc (0 : ℝ) 1) {f : E3 → ℝ}
    (hf : IsNormalizedDensity f) (hf0 : ∀ v, 0 ≤ f v) (hf_L2 : MemLp f 2 volume) :
    lfdSigmaKernel γ f ≤ 3 * (1 + 2 * √Real.pi * (eLpNorm f 2 volume).toReal) := by
  have hint_prod := integrable_lfdSigmaKernel hγ hf hf0 hf_L2
  have hswap : lfdSigmaKernel γ f =
      ∫ p : E3 × E3, f p.2 * f p.1 * ‖p.2 - p.1‖ ^ (-γ) * ‖p.1‖ ^ 2 ∂(volume.prod volume) := by
    rw [lfdSigmaKernel_def, ← Measure.measurePreserving_swap.integral_comp
      MeasurableEquiv.prodComm.measurableEmbedding]
    rfl
  have hint_swap : Integrable
      (fun p : E3 × E3 ↦ f p.2 * f p.1 * ‖p.2 - p.1‖ ^ (-γ) * ‖p.1‖ ^ 2) (volume.prod volume) :=
    Measure.measurePreserving_swap.integrable_comp_emb
      MeasurableEquiv.prodComm.measurableEmbedding |>.mpr hint_prod
  rw [hswap, integral_prod _ hint_swap,
    show (fun v : E3 ↦ ∫ w : E3, f w * f v * ‖w - v‖ ^ (-γ) * ‖v‖ ^ 2) =
        fun v ↦ (f v * ‖v‖ ^ 2) * ∫ w : E3, f w * ‖w - v‖ ^ (-γ) by
      funext v; rw [show (fun w : E3 ↦ f w * f v * ‖w - v‖ ^ (-γ) * ‖v‖ ^ 2) =
        fun w ↦ (f v * ‖v‖ ^ 2) * (f w * ‖w - v‖ ^ (-γ)) by funext w; ring,
        integral_const_mul],
    show (3 : ℝ) * (1 + 2 * √Real.pi * (eLpNorm f 2 volume).toReal) =
      (∫ v : E3, f v * ‖v‖ ^ 2) * (1 + 2 * √Real.pi * (eLpNorm f 2 volume).toReal) by
      have hf2_eq : ∫ w : E3, f w * ‖w‖ ^ 2 = 3 := by simpa [mul_comm] using hf.2.2
      rw [hf2_eq],
    show (∫ v : E3, f v * ‖v‖ ^ 2) * (1 + 2 * √Real.pi * (eLpNorm f 2 volume).toReal) =
      (1 + 2 * √Real.pi * (eLpNorm f 2 volume).toReal) * ∫ v : E3, f v * ‖v‖ ^ 2 by ring,
    ← integral_const_mul]
  have hf2_int : Integrable (fun w : E3 ↦ f w * ‖w‖ ^ 2) volume :=
    hf.integrable_norm_sq.congr (ae_of_all _ fun w ↦ by dsimp only; ring)
  refine integral_mono (integrable_norm_sq_mul_integral_rpow_neg hγ hf hf0 hf_L2)
    (hf2_int.const_mul _) fun v ↦ ?_
  have hbd : ∫ w, f w * ‖w - v‖ ^ (-γ) ≤ 1 + 2 * √Real.pi * (eLpNorm f 2 volume).toReal := by
    simpa only [norm_sub_rev, hf.1] using
      integral_mul_norm_sub_rpow_neg_le hγ hf0 hf.integrable hf_L2 v
  calc f v * ‖v‖ ^ 2 * ∫ w, f w * ‖w - v‖ ^ (-γ)
      ≤ f v * ‖v‖ ^ 2 * (1 + 2 * √Real.pi * (eLpNorm f 2 volume).toReal) :=
        mul_le_mul_of_nonneg_left hbd (mul_nonneg (hf0 v) (sq_nonneg ‖v‖))
    _ = (1 + 2 * √Real.pi * (eLpNorm f 2 volume).toReal) * (f v * ‖v‖ ^ 2) := by ring

private lemma neg_log_one_sub_bounds {ε κ₀ : ℝ} (hε : 0 < ε) (hκ₀ : 0 < κ₀)
    {f : E3 → ℝ} (hf0 : ∀ v, 0 ≤ f v) (hkap : ∀ v, κ₀ ≤ 1 - ε * f v) (v : E3) :
    0 ≤ -Real.log (1 - ε * f v) ∧ -Real.log (1 - ε * f v) ≤ ε * κ₀⁻¹ * f v := by
  have hy_pos : 0 < 1 - ε * f v := hκ₀.trans_le (hkap v)
  have hy_le1 : 1 - ε * f v ≤ 1 := by nlinarith [hf0 v]
  have hlog_nonpos : Real.log (1 - ε * f v) ≤ 0 := Real.log_nonpos hy_pos.le hy_le1
  have h1 := Real.one_sub_inv_le_log_of_pos hy_pos
  have hinv_le : (1 - ε * f v)⁻¹ ≤ κ₀⁻¹ := inv_anti₀ hκ₀ (hkap v)
  have hdiff_le : 1 - (1 - ε * f v)⁻¹ ≥ -(ε * κ₀⁻¹ * f v) := by
    have h1' : (1 - ε * f v)⁻¹ - 1 = (ε * f v) * (1 - ε * f v)⁻¹ := by
      field_simp [hy_pos.ne']; ring
    have h2' : (ε * f v) * (1 - ε * f v)⁻¹ ≤ (ε * f v) * κ₀⁻¹ :=
      mul_le_mul_of_nonneg_left hinv_le (mul_nonneg hε.le (hf0 v))
    linarith
  exact ⟨neg_nonneg.mpr hlog_nonpos, by linarith⟩

/-- Uniform bound `|K| ≤ κ₀⁻¹` on `K = ε⁻¹ * ∫ v, Real.log (1 - ε * f v)`. -/
theorem abs_lfdLogIntegral_le {ε κ₀ : ℝ} (hε : 0 < ε) (hκ₀ : 0 < κ₀) {f : E3 → ℝ}
    (hf : IsNormalizedDensity f) (hf0 : ∀ v, 0 ≤ f v) (hkap : ∀ v, κ₀ ≤ 1 - ε * f v) :
    |lfdLogIntegral ε f| ≤ κ₀⁻¹ := by
  have hf_meas := hf.integrable.aestronglyMeasurable
  have hlog_meas : AEStronglyMeasurable (fun v : E3 ↦ Real.log (1 - ε * f v)) volume :=
    (Real.measurable_log.comp_aemeasurable
      ((aestronglyMeasurable_const (b := (1 : ℝ))).sub
        (hf_meas.const_mul ε)).aemeasurable).aestronglyMeasurable
  have hlog_int : Integrable (fun v : E3 ↦ Real.log (1 - ε * f v)) volume := by
    refine (hf.integrable.const_mul (ε * κ₀⁻¹)).mono' hlog_meas (ae_of_all _ fun v ↦ ?_)
    obtain ⟨h0, h1⟩ := neg_log_one_sub_bounds hε hκ₀ hf0 hkap v
    rw [Real.norm_eq_abs, ← abs_neg, abs_of_nonneg h0]
    exact h1
  have hneg_le : -∫ v, Real.log (1 - ε * f v) ≤ ε * κ₀⁻¹ := by
    rw [← integral_neg]
    refine (integral_mono hlog_int.neg (hf.integrable.const_mul (ε * κ₀⁻¹))
      (fun v ↦ (neg_log_one_sub_bounds hε hκ₀ hf0 hkap v).2)).trans_eq ?_
    rw [integral_const_mul, hf.1, mul_one]
  have hneg_nn : 0 ≤ -∫ v, Real.log (1 - ε * f v) := by
    rw [← integral_neg]
    exact integral_nonneg fun v ↦ (neg_log_one_sub_bounds hε hκ₀ hf0 hkap v).1
  rw [lfdLogIntegral_def, abs_mul, abs_of_pos (inv_pos.mpr hε)]
  have habs_int : |∫ v, Real.log (1 - ε * f v)| = -∫ v, Real.log (1 - ε * f v) := by
    rw [← abs_neg, abs_of_nonneg hneg_nn]
  rw [habs_int]
  calc ε⁻¹ * (-∫ v, Real.log (1 - ε * f v))
      ≤ ε⁻¹ * (ε * κ₀⁻¹) := mul_le_mul_of_nonneg_left hneg_le (inv_nonneg.mpr hε.le)
    _ = κ₀⁻¹ := by field_simp [hε.ne']

end LfdKernelAndLogBounds

/-! ### 2. Moment-Integrated LFD Cross-Term Identities (`\eqref{prin1lfd}`, `\eqref{prin2lfd}`,
`\eqref{rew_lfd}`) -/

section LfdCrossTermMoments

/-- Auxiliary Fermi-Dirac entropy density `-ε⁻¹ log(1 - ε f(w))`. -/
def negInvLogOneSub (ε : ℝ) (f : E3 → ℝ) (w : E3) : ℝ :=
  -ε⁻¹ * Real.log (1 - ε * f w)

/-- Unfolding lemma for `negInvLogOneSub`. -/
theorem negInvLogOneSub_def (ε : ℝ) (f : E3 → ℝ) (w : E3) :
    negInvLogOneSub ε f w = -ε⁻¹ * Real.log (1 - ε * f w) := rfl

/-- `C¹` regularity of `-ε⁻¹ log(1 - ε f)` when `1 - ε f ≥ κ₀ > 0`. -/
lemma contDiff_negInvLogOneSub {ε κ₀ : ℝ} (hκ₀ : 0 < κ₀) {f : E3 → ℝ}
    (hf_cd : ContDiff ℝ 1 f) (hkap : ∀ w, κ₀ ≤ 1 - ε * f w) :
    ContDiff ℝ 1 (negInvLogOneSub ε f) := by
  unfold negInvLogOneSub
  refine contDiff_const.mul (contDiff_iff_contDiffAt.mpr fun w ↦ ?_)
  exact ((Real.contDiffAt_log (n := 1)).2 (hκ₀.trans_le (hkap w)).ne').comp w
    ((contDiff_const (c := (1 : ℝ))).sub (contDiff_const.mul hf_cd)).contDiffAt

/-- Partial derivatives of `-ε⁻¹ log(1 - ε f)` equal `∂_k f / (1 - ε f)`. -/
lemma grad_negInvLogOneSub {ε κ₀ : ℝ} (hε : 0 < ε) (hκ₀ : 0 < κ₀) {f : E3 → ℝ}
    (hf_cd : ContDiff ℝ 1 f) (hkap : ∀ w, κ₀ ≤ 1 - ε * f w) (w : E3) (k : Fin 3) :
    ∇ (negInvLogOneSub ε f) w k = ∇ f w k / (1 - ε * f w) := by
  have hy_pos : 0 < 1 - ε * f w := hκ₀.trans_le (hkap w)
  rw [grad_coord_eq_fderiv, grad_coord_eq_fderiv]
  unfold negInvLogOneSub
  have h1 : HasFDerivAt (fun u : E3 ↦ 1 - ε * f u) ((-ε) • fderiv ℝ f w) w := by
    have hsub : ((fun _ : E3 ↦ (1 : ℝ)) - fun y ↦ ε * f y) = fun u ↦ 1 - ε * f u := rfl
    rw [← hsub]
    simpa [neg_smul] using
      (hasFDerivAt_const (1 : ℝ) w).sub
        ((hf_cd.differentiable one_ne_zero w).hasFDerivAt.const_mul ε)
  have h2 := (_root_.HasFDerivAt.log h1 hy_pos.ne').const_mul (-ε⁻¹)
  rw [h2.fderiv]
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  field_simp [hε.ne', hy_pos.ne']

/-- Integrability of `-ε⁻¹ log(1 - ε f)` on `ℝ³` under normalized density and `1 - ε f ≥ κ₀ > 0`. -/
lemma integrable_negInvLogOneSub {ε κ₀ : ℝ} (hε : 0 < ε) (hκ₀ : 0 < κ₀) {f : E3 → ℝ}
    (hf : IsNormalizedDensity f) (hf0 : ∀ w, 0 ≤ f w) (hkap : ∀ w, κ₀ ≤ 1 - ε * f w) :
    Integrable (negInvLogOneSub ε f) volume := by
  have hf_meas := hf.integrable.aestronglyMeasurable
  have hmeas : AEStronglyMeasurable (negInvLogOneSub ε f) volume :=
    aestronglyMeasurable_const.mul (Real.measurable_log.comp_aemeasurable
      ((aestronglyMeasurable_const (b := (1 : ℝ))).sub
        (hf_meas.const_mul ε)).aemeasurable).aestronglyMeasurable
  refine (hf.integrable.const_mul κ₀⁻¹).mono' hmeas (ae_of_all _ fun w ↦ ?_)
  obtain ⟨h0, h1⟩ := neg_log_one_sub_bounds hε hκ₀ hf0 hkap w
  have hnn : 0 ≤ negInvLogOneSub ε f w := by
    unfold negInvLogOneSub; nlinarith [inv_pos.mpr hε]
  rw [Real.norm_of_nonneg hnn]
  unfold negInvLogOneSub
  calc -ε⁻¹ * Real.log (1 - ε * f w)
      = ε⁻¹ * (-Real.log (1 - ε * f w)) := by ring
    _ ≤ ε⁻¹ * (ε * κ₀⁻¹ * f w) := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hε.le)
    _ = κ₀⁻¹ * f w := by field_simp [hε.ne']

private lemma integrable_coord_mul_negInvLogOneSub {ε κ₀ : ℝ} (hε : 0 < ε) (hκ₀ : 0 < κ₀)
    {f : E3 → ℝ} (hf : IsNormalizedDensity f) (hf0 : ∀ w, 0 ≤ f w)
    (hkap : ∀ w, κ₀ ≤ 1 - ε * f w) (i : Fin 3) :
    Integrable (fun w : E3 ↦ w i * negInvLogOneSub ε f w) volume := by
  have hL := integrable_negInvLogOneSub hε hκ₀ hf hf0 hkap
  have hmeas : AEStronglyMeasurable (fun w : E3 ↦ w i * negInvLogOneSub ε f w) volume :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.aestronglyMeasurable.mul hL.aestronglyMeasurable
  refine ((hf.integrable_coord_mul hf0 i).norm.const_mul κ₀⁻¹).mono' hmeas (ae_of_all _ fun w ↦ ?_)
  obtain ⟨h0, h1⟩ := neg_log_one_sub_bounds hε hκ₀ hf0 hkap w
  have hnn : 0 ≤ negInvLogOneSub ε f w := by unfold negInvLogOneSub; nlinarith [inv_pos.mpr hε]
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn, Real.norm_eq_abs,
    abs_mul, abs_of_nonneg (hf0 w)]
  have hL_le : negInvLogOneSub ε f w ≤ κ₀⁻¹ * f w := by
    unfold negInvLogOneSub
    calc -ε⁻¹ * Real.log (1 - ε * f w)
        = ε⁻¹ * (-Real.log (1 - ε * f w)) := by ring
      _ ≤ ε⁻¹ * (ε * κ₀⁻¹ * f w) := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hε.le)
      _ = κ₀⁻¹ * f w := by field_simp [hε.ne']
  calc |w i| * negInvLogOneSub ε f w
      ≤ |w i| * (κ₀⁻¹ * f w) := mul_le_mul_of_nonneg_left hL_le (abs_nonneg _)
    _ = κ₀⁻¹ * (|w i| * f w) := by ring

private lemma integrable_norm_pow_mul_grad {f : E3 → ℝ}
    (hd : Integrable (fun w ↦ ‖∇ f w‖) volume)
    (hv3d : Integrable (fun w ↦ ‖w‖ ^ 3 * ‖∇ f w‖) volume) (k : ℕ) (hk : k ≤ 3) :
    Integrable (fun w ↦ ‖w‖ ^ k * ‖∇ f w‖) volume := by
  refine (hd.add hv3d).mono'
    ((continuous_norm.aestronglyMeasurable.pow k).mul hd.aestronglyMeasurable)
    (ae_of_all _ fun w ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity), Pi.add_apply]
  have hwk : ‖w‖ ^ k ≤ 1 + ‖w‖ ^ 3 := by
    rcases le_or_gt ‖w‖ 1 with h1 | h1
    · have hk1 : ‖w‖ ^ k ≤ 1 := pow_le_one₀ (norm_nonneg w) h1
      have hk3 : 0 ≤ ‖w‖ ^ 3 := pow_nonneg (norm_nonneg w) 3
      linarith
    · have hk3 : ‖w‖ ^ k ≤ ‖w‖ ^ 3 := pow_le_pow_right₀ h1.le hk
      linarith
  exact (mul_le_mul_of_nonneg_right hwk (norm_nonneg (∇ f w))).trans_eq (by ring)

/-- Integrability of partial derivatives of `-ε⁻¹ log(1 - ε f)` on `ℝ³`. -/
lemma integrable_grad_negInvLogOneSub {ε κ₀ : ℝ} (hε : 0 < ε) (hκ₀ : 0 < κ₀)
    {f : E3 → ℝ} (hf_cd : ContDiff ℝ 1 f) (hkap : ∀ w, κ₀ ≤ 1 - ε * f w)
    (hd : Integrable (fun w ↦ ‖∇ f w‖) volume) (l : Fin 3) :
    Integrable (fun w ↦ ∇ (negInvLogOneSub ε f) w l) volume := by
  refine (hd.const_mul κ₀⁻¹).mono' (aem_coord_grad _ l) (ae_of_all _ fun w ↦ ?_)
  rw [grad_negInvLogOneSub hε hκ₀ hf_cd hkap, Real.norm_eq_abs, abs_div,
    abs_of_pos (hκ₀.trans_le (hkap w)), div_eq_mul_inv, mul_comm]
  exact mul_le_mul (inv_anti₀ hκ₀ (hkap w)) (PiLp.norm_apply_le (∇ f w) l)
    (abs_nonneg _) (inv_nonneg.mpr hκ₀.le)

private lemma integrable_coord_mul_grad_negInvLogOneSub {ε κ₀ : ℝ} (hε : 0 < ε) (hκ₀ : 0 < κ₀)
    {f : E3 → ℝ} (hf_cd : ContDiff ℝ 1 f) (hkap : ∀ w, κ₀ ≤ 1 - ε * f w)
    (hvd : Integrable (fun w ↦ ‖w‖ * ‖∇ f w‖) volume) (k l : Fin 3) :
    Integrable (fun w ↦ w k * ∇ (negInvLogOneSub ε f) w l) volume := by
  refine (hvd.const_mul κ₀⁻¹).mono'
    ((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.aestronglyMeasurable.mul
      (aem_coord_grad _ l)) (ae_of_all _ fun w ↦ ?_)
  rw [grad_negInvLogOneSub hε hκ₀ hf_cd hkap, Real.norm_eq_abs, abs_mul, abs_div,
    abs_of_pos (hκ₀.trans_le (hkap w)), ← Real.norm_eq_abs, div_eq_mul_inv]
  have h1 := mul_le_mul (PiLp.norm_apply_le w k) (PiLp.norm_apply_le (∇ f w) l)
    (norm_nonneg _) (norm_nonneg _)
  have h2 := mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr hκ₀.le)
  calc |w k| * (|∇ f w l| * (1 - ε * f w)⁻¹)
      ≤ |w k| * (|∇ f w l| * κ₀⁻¹) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (inv_anti₀ hκ₀ (hkap w))
          (abs_nonneg _)) (abs_nonneg _)
    _ = (|w k| * |∇ f w l|) * κ₀⁻¹ := by ring
    _ ≤ (‖w‖ * ‖∇ f w‖) * κ₀⁻¹ := h2
    _ = κ₀⁻¹ * (‖w‖ * ‖∇ f w‖) := by ring

private lemma integrable_coord_sq_mul_grad_negInvLogOneSub {ε κ₀ : ℝ} (hε : 0 < ε) (hκ₀ : 0 < κ₀)
    {f : E3 → ℝ} (hf_cd : ContDiff ℝ 1 f) (hkap : ∀ w, κ₀ ≤ 1 - ε * f w)
    (hv2d : Integrable (fun w ↦ ‖w‖ ^ 2 * ‖∇ f w‖) volume) (a b c : Fin 3) :
    Integrable (fun w ↦ w a * w b * ∇ (negInvLogOneSub ε f) w c) volume := by
  refine (hv2d.const_mul κ₀⁻¹).mono'
    ((((EuclideanSpace.proj (𝕜 := ℝ) a).continuous.aestronglyMeasurable.mul
      (EuclideanSpace.proj (𝕜 := ℝ) b).continuous.aestronglyMeasurable).mul
      (aem_coord_grad _ c))) (ae_of_all _ fun w ↦ ?_)
  rw [grad_negInvLogOneSub hε hκ₀ hf_cd hkap, Real.norm_eq_abs, abs_mul, abs_mul, abs_div,
    abs_of_pos (hκ₀.trans_le (hkap w)), ← Real.norm_eq_abs, ← Real.norm_eq_abs, div_eq_mul_inv]
  have h1 := mul_le_mul (mul_le_mul (PiLp.norm_apply_le w a) (PiLp.norm_apply_le w b)
    (norm_nonneg _) (norm_nonneg _)) (PiLp.norm_apply_le (∇ f w) c) (norm_nonneg _) (by positivity)
  have h2 := mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr hκ₀.le)
  calc |w a| * |w b| * (|∇ f w c| * (1 - ε * f w)⁻¹)
      ≤ |w a| * |w b| * (|∇ f w c| * κ₀⁻¹) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (inv_anti₀ hκ₀ (hkap w))
          (abs_nonneg _)) (by positivity)
    _ = (|w a| * |w b| * |∇ f w c|) * κ₀⁻¹ := by ring
    _ ≤ (‖w‖ * ‖w‖ * ‖∇ f w‖) * κ₀⁻¹ := h2
    _ = κ₀⁻¹ * (‖w‖ ^ 2 * ‖∇ f w‖) := by ring

/-- Identity `\eqref{prin1lfd}`: for `i ≠ j` and `0 < f`, `0 < κ₀ ≤ 1 - ε * f`,
`v_i * (∂_j f / (f * (1 - ε * f)))(v) - v_j * (∂_i f / (f * (1 - ε * f)))(v) =
∫ w, f(w) * r_{i,j}^f(v, w)`. -/
theorem integral_mul_lfdCrossTerm {ε κ₀ : ℝ} (hε : 0 < ε) (hκ₀ : 0 < κ₀) {f : E3 → ℝ}
    (hf : IsNormalizedDensity f) (hf_pos : ∀ w, 0 < f w) (hf_cd : ContDiff ℝ 1 f)
    (hkap : ∀ w, κ₀ ≤ 1 - ε * f w)
    (hd : Integrable (fun w ↦ ‖∇ f w‖) volume)
    (hv3d : Integrable (fun w ↦ ‖w‖ ^ 3 * ‖∇ f w‖) volume)
    {i j : Fin 3} (hij : i ≠ j) (v : E3) :
    v i * (∇ f v j / (f v * (1 - ε * f v))) - v j * (∇ f v i / (f v * (1 - ε * f v))) =
      ∫ w, f w * lfdCrossTerm ε f i j v w := by
  have hf0 : ∀ w, 0 ≤ f w := fun w ↦ (hf_pos w).le
  have hvd : Integrable (fun w ↦ ‖w‖ * ‖∇ f w‖) volume := by
    simpa using integrable_norm_pow_mul_grad hd hv3d 1 (by decide)
  have hL_cd := contDiff_negInvLogOneSub hκ₀ hf_cd hkap
  have hL_int := integrable_negInvLogOneSub hε hκ₀ hf hf0 hkap
  have hdL := integrable_grad_negInvLogOneSub hε hκ₀ hf_cd hkap hd
  have hvdL := integrable_coord_mul_grad_negInvLogOneSub hε hκ₀ hf_cd hkap hvd
  let c₀ : ℝ :=
    v i * (∇ f v j / (f v * (1 - ε * f v))) - v j * (∇ f v i / (f v * (1 - ε * f v)))
  have h0 : Integrable (fun w : E3 ↦ c₀ * f w) volume := hf.integrable.const_mul c₀
  have h1a : Integrable (fun w : E3 ↦
      -(∇ f v j / (f v * (1 - ε * f v))) * (w i * f w)) volume :=
    (hf.integrable_coord_mul hf0 i).const_mul _
  have h1b : Integrable (fun w : E3 ↦
      (∇ f v i / (f v * (1 - ε * f v))) * (w j * f w)) volume :=
    (hf.integrable_coord_mul hf0 j).const_mul _
  have h1 : Integrable (fun w : E3 ↦
      -(∇ f v j / (f v * (1 - ε * f v))) * (w i * f w) +
      (∇ f v i / (f v * (1 - ε * f v))) * (w j * f w)) volume := h1a.add h1b
  have h2a : Integrable (fun w : E3 ↦ (-v i) * ∇ (negInvLogOneSub ε f) w j) volume :=
    (hdL j).const_mul (-v i)
  have h2b : Integrable (fun w : E3 ↦ v j * ∇ (negInvLogOneSub ε f) w i) volume :=
    (hdL i).const_mul (v j)
  have h2 : Integrable (fun w : E3 ↦
      (-v i) * ∇ (negInvLogOneSub ε f) w j + v j * ∇ (negInvLogOneSub ε f) w i) volume :=
    h2a.add h2b
  have h3 : Integrable (fun w : E3 ↦
      w i * ∇ (negInvLogOneSub ε f) w j - w j * ∇ (negInvLogOneSub ε f) w i) volume :=
    (hvdL i j).sub (hvdL j i)
  have h01 : Integrable (fun w : E3 ↦
      c₀ * f w +
      (-(∇ f v j / (f v * (1 - ε * f v))) * (w i * f w) +
        (∇ f v i / (f v * (1 - ε * f v))) * (w j * f w))) volume := h0.add h1
  have h012 : Integrable (fun w : E3 ↦
      c₀ * f w +
      (-(∇ f v j / (f v * (1 - ε * f v))) * (w i * f w) +
        (∇ f v i / (f v * (1 - ε * f v))) * (w j * f w)) +
      ((-v i) * ∇ (negInvLogOneSub ε f) w j + v j * ∇ (negInvLogOneSub ε f) w i)) volume :=
    h01.add h2
  rw [show (fun w : E3 ↦ f w * lfdCrossTerm ε f i j v w) =
      fun w ↦ c₀ * f w +
        (-(∇ f v j / (f v * (1 - ε * f v))) * (w i * f w) +
          (∇ f v i / (f v * (1 - ε * f v))) * (w j * f w)) +
        ((-v i) * ∇ (negInvLogOneSub ε f) w j + v j * ∇ (negInvLogOneSub ε f) w i) +
        (w i * ∇ (negInvLogOneSub ε f) w j - w j * ∇ (negInvLogOneSub ε f) w i) by
      funext w
      rw [lfdCrossTerm_def, grad_negInvLogOneSub hε hκ₀ hf_cd hkap,
        grad_negInvLogOneSub hε hκ₀ hf_cd hkap]
      dsimp only [c₀]
      field_simp [(hf_pos w).ne', (hκ₀.trans_le (hkap w)).ne']; ring,
    integral_add h012 h3, integral_add h01 h2, integral_add h0 h1,
    integral_add h1a h1b, integral_add h2a h2b, integral_sub (hvdL i j) (hvdL j i),
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul, hf.1, hf.integral_coord_eq_zero hf0 i, hf.integral_coord_eq_zero hf0 j,
    integral_coord_grad_eq_zero hL_cd hL_int j (hdL j),
    integral_coord_grad_eq_zero hL_cd hL_int i (hdL i),
    integral_mul_coord_grad_eq_neg (φ := fun u : E3 ↦ u i)
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff hL_cd j
      (integrable_coord_mul_negInvLogOneSub hε hκ₀ hf hf0 hkap i)
      (by simp_rw [grad_coord_proj, ite_eq_right hij.symm, zero_mul]
          exact integrable_zero E3 ℝ volume)
      (hvdL i j),
    integral_mul_coord_grad_eq_neg (φ := fun u : E3 ↦ u j)
      (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff hL_cd i
      (integrable_coord_mul_negInvLogOneSub hε hκ₀ hf hf0 hkap j)
      (by simp_rw [grad_coord_proj, ite_eq_right hij, zero_mul]
          exact integrable_zero E3 ℝ volume)
      (hvdL j i)]
  simp [c₀, grad_coord_proj, hij, hij.symm]

/-- Identities `\eqref{prin2lfd}` and `\eqref{rew_lfd}`: for `i ≠ j` and vanishing off-diagonal
covariance `∫ w, f(w) * w_i * w_j = 0`,
`I_i(f) * (∂_j f / (f * (1 - ε * f))(v) - K * v_j) = -(I_i(f) - 1) * K * v_j -
  ε⁻¹ * ∫ w, log (1 - ε * f(w)) * w_j - ∫ w, w_i * f(w) * r_{i,j}^f(v, w)`. -/
theorem integral_coord_mul_lfdCrossTerm {ε κ₀ : ℝ} (hε : 0 < ε) (hκ₀ : 0 < κ₀) {f : E3 → ℝ}
    (hf : IsNormalizedDensity f) (hf_pos : ∀ w, 0 < f w) (hf_cd : ContDiff ℝ 1 f)
    (hkap : ∀ w, κ₀ ≤ 1 - ε * f w)
    (hoff : ∀ a b : Fin 3, a ≠ b → ∫ w, f w * w a * w b = 0)
    (hd : Integrable (fun w ↦ ‖∇ f w‖) volume)
    (hv3d : Integrable (fun w ↦ ‖w‖ ^ 3 * ‖∇ f w‖) volume)
    {i j : Fin 3} (hij : i ≠ j) (v : E3) :
    dirTemp f i * (∇ f v j / (f v * (1 - ε * f v)) - lfdLogIntegral ε f * v j) =
      -(dirTemp f i - 1) * lfdLogIntegral ε f * v j -
        (ε⁻¹ * ∫ w, Real.log (1 - ε * f w) * w j) -
        ∫ w, w i * f w * lfdCrossTerm ε f i j v w := by
  have hf0 : ∀ w, 0 ≤ f w := fun w ↦ (hf_pos w).le
  have hvd : Integrable (fun w ↦ ‖w‖ * ‖∇ f w‖) volume := by
    simpa using integrable_norm_pow_mul_grad hd hv3d 1 (by decide)
  have hv2d := integrable_norm_pow_mul_grad hd hv3d 2 (by decide)
  have hL_cd := contDiff_negInvLogOneSub hκ₀ hf_cd hkap
  have hL_int := integrable_negInvLogOneSub hε hκ₀ hf hf0 hkap
  have hvdL := integrable_coord_mul_grad_negInvLogOneSub hε hκ₀ hf_cd hkap hvd
  have hv2dL := integrable_coord_sq_mul_grad_negInvLogOneSub hε hκ₀ hf_cd hkap hv2d
  let qj : ℝ := ∇ f v j / (f v * (1 - ε * f v))
  let qi : ℝ := ∇ f v i / (f v * (1 - ε * f v))
  let c₀ : ℝ := v i * qj - v j * qi
  have hi2 : Integrable (fun w : E3 ↦ f w * (w i) ^ 2) volume :=
    (hf.integrable_coord_mul_coord hf0 i i).congr (ae_of_all _ fun w ↦ by dsimp only; ring)
  have hwi2dL : Integrable (fun w : E3 ↦ (w i) ^ 2 * ∇ (negInvLogOneSub ε f) w j) volume :=
    (hv2dL i i j).congr (ae_of_all _ fun w ↦ by dsimp only; ring)
  have h0a : Integrable (fun w : E3 ↦ c₀ * (w i * f w)) volume :=
    (hf.integrable_coord_mul hf0 i).const_mul c₀
  have h0b : Integrable (fun w : E3 ↦ (-qj) * (f w * (w i) ^ 2)) volume :=
    hi2.const_mul (-qj)
  have h0 : Integrable (fun w : E3 ↦ c₀ * (w i * f w) + (-qj) * (f w * (w i) ^ 2)) volume :=
    h0a.add h0b
  have h1 : Integrable (fun w : E3 ↦ qi * (f w * w i * w j)) volume :=
    (hf.integrable_coord_mul_coord hf0 i j).const_mul qi
  have h2a : Integrable (fun w : E3 ↦ (-v i) * (w i * ∇ (negInvLogOneSub ε f) w j)) volume :=
    (hvdL i j).const_mul (-v i)
  have h2b : Integrable (fun w : E3 ↦ v j * (w i * ∇ (negInvLogOneSub ε f) w i)) volume :=
    (hvdL i i).const_mul (v j)
  have h2 : Integrable (fun w : E3 ↦
      (-v i) * (w i * ∇ (negInvLogOneSub ε f) w j) +
      v j * (w i * ∇ (negInvLogOneSub ε f) w i)) volume := h2a.add h2b
  have h3 : Integrable (fun w : E3 ↦
      (w i) ^ 2 * ∇ (negInvLogOneSub ε f) w j - w i * w j * ∇ (negInvLogOneSub ε f) w i) volume :=
    hwi2dL.sub (hv2dL i j i)
  have h01 : Integrable (fun w : E3 ↦
      (c₀ * (w i * f w) + (-qj) * (f w * (w i) ^ 2)) + qi * (f w * w i * w j)) volume :=
    h0.add h1
  have h012 : Integrable (fun w : E3 ↦
      (c₀ * (w i * f w) + (-qj) * (f w * (w i) ^ 2)) + qi * (f w * w i * w j) +
      ((-v i) * (w i * ∇ (negInvLogOneSub ε f) w j) +
        v j * (w i * ∇ (negInvLogOneSub ε f) w i))) volume := h01.add h2
  have ibp_ii : ∫ w, w i * ∇ (negInvLogOneSub ε f) w i = lfdLogIntegral ε f := by
    rw [integral_mul_coord_grad_eq_neg (φ := fun u : E3 ↦ u i)
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff hL_cd i
      (integrable_coord_mul_negInvLogOneSub hε hκ₀ hf hf0 hkap i)
      (by simpa [grad_coord_proj] using hL_int) (hvdL i i)]
    simp only [grad_coord_proj, ↓reduceIte, one_mul]
    rw [lfdLogIntegral_def, ← integral_neg, ← integral_const_mul]
    congr 1; funext w; unfold negInvLogOneSub; ring
  have ibp_ij : ∫ w, w i * ∇ (negInvLogOneSub ε f) w j = 0 := by
    rw [integral_mul_coord_grad_eq_neg (φ := fun u : E3 ↦ u i)
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff hL_cd j
      (integrable_coord_mul_negInvLogOneSub hε hκ₀ hf hf0 hkap i)
      (by simp_rw [grad_coord_proj, ite_eq_right hij.symm, zero_mul]
          exact integrable_zero E3 ℝ volume)
      (hvdL i j)]
    simp [grad_coord_proj, hij.symm]
  have h_int_w2L : ∀ a b : Fin 3,
      Integrable (fun w : E3 ↦ w a * w b * negInvLogOneSub ε f w) volume := by
    intro a b
    refine (hf.integrable_norm_sq.const_mul κ₀⁻¹).mono'
      (((EuclideanSpace.proj (𝕜 := ℝ) a).continuous.aestronglyMeasurable.mul
        (EuclideanSpace.proj (𝕜 := ℝ) b).continuous.aestronglyMeasurable).mul
        hL_int.aestronglyMeasurable) (ae_of_all _ fun w ↦ ?_)
    obtain ⟨_, h1'⟩ := neg_log_one_sub_bounds hε hκ₀ hf0 hkap w
    have hnn : 0 ≤ negInvLogOneSub ε f w := by unfold negInvLogOneSub; nlinarith [inv_pos.mpr hε]
    have hL_le : negInvLogOneSub ε f w ≤ κ₀⁻¹ * f w := by
      unfold negInvLogOneSub
      calc -ε⁻¹ * Real.log (1 - ε * f w) = ε⁻¹ * (-Real.log (1 - ε * f w)) := by ring
        _ ≤ ε⁻¹ * (ε * κ₀⁻¹ * f w) := mul_le_mul_of_nonneg_left h1' (inv_nonneg.mpr hε.le)
        _ = κ₀⁻¹ * f w := by field_simp [hε.ne']
    have hwa : |w a| ≤ ‖w‖ := by rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le w a
    have hwb : |w b| ≤ ‖w‖ := by rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le w b
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hnn]
    calc |w a| * |w b| * negInvLogOneSub ε f w
        ≤ (‖w‖ * ‖w‖) * (κ₀⁻¹ * f w) :=
          mul_le_mul (mul_le_mul hwa hwb (abs_nonneg _) (norm_nonneg _)) hL_le hnn (by positivity)
      _ = κ₀⁻¹ * (‖w‖ ^ 2 * f w) := by ring
  have ibp_wi2j : ∫ w, (w i) ^ 2 * ∇ (negInvLogOneSub ε f) w j = 0 := by
    have hdφ : ∀ w : E3, ∇ (fun u : E3 ↦ (u i) ^ 2) w j = 0 := fun w ↦ by
      rw [grad_coord_eq_fderiv]
      change (fderiv ℝ (fun u : E3 ↦ (EuclideanSpace.proj (𝕜 := ℝ) i u) ^ 2) w)
        (EuclideanSpace.single j 1) = 0
      rw [(((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt (x := w)).pow 2).fderiv]; simp [hij]
    rw [integral_mul_coord_grad_eq_neg (φ := fun u : E3 ↦ (u i) ^ 2)
      ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.pow 2) hL_cd j
      ((h_int_w2L i i).congr (ae_of_all _ fun w ↦ by dsimp only; ring))
      (by simp_rw [hdφ, zero_mul]; exact integrable_zero E3 ℝ volume) hwi2dL]
    simp [hdφ]
  have ibp_wiwj_i : ∫ w, w i * w j * ∇ (negInvLogOneSub ε f) w i =
      ε⁻¹ * ∫ w, Real.log (1 - ε * f w) * w j := by
    have hdφ : ∀ w : E3, ∇ (fun u : E3 ↦ u i * u j) w i = w j := fun w ↦ by
      rw [grad_coord_eq_fderiv]
      change (fderiv ℝ ((fun u : E3 ↦ EuclideanSpace.proj (𝕜 := ℝ) i u) *
        (fun u : E3 ↦ EuclideanSpace.proj (𝕜 := ℝ) j u)) w) (EuclideanSpace.single i 1) = w j
      rw [(((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt (x := w)).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt (x := w))).fderiv]; simp [hij.symm]
    rw [integral_mul_coord_grad_eq_neg (φ := fun u : E3 ↦ u i * u j)
      ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.mul (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff)
      hL_cd i (h_int_w2L i j)
      (by simp_rw [hdφ]; exact integrable_coord_mul_negInvLogOneSub hε hκ₀ hf hf0 hkap j)
      (hv2dL i j i)]
    simp_rw [hdφ]
    rw [← integral_neg, ← integral_const_mul]
    congr 1; funext w; unfold negInvLogOneSub; ring
  have hint_eq : ∫ w, w i * f w * lfdCrossTerm ε f i j v w =
      -dirTemp f i * qj + lfdLogIntegral ε f * v j - ε⁻¹ * ∫ w, Real.log (1 - ε * f w) * w j := by
    rw [show (fun w : E3 ↦ w i * f w * lfdCrossTerm ε f i j v w) =
        fun w ↦ (c₀ * (w i * f w) + (-qj) * (f w * (w i) ^ 2)) + qi * (f w * w i * w j) +
          ((-v i) * (w i * ∇ (negInvLogOneSub ε f) w j) +
            v j * (w i * ∇ (negInvLogOneSub ε f) w i)) +
          ((w i) ^ 2 * ∇ (negInvLogOneSub ε f) w j - w i * w j * ∇ (negInvLogOneSub ε f) w i) by
        funext w
        rw [lfdCrossTerm_def, grad_negInvLogOneSub hε hκ₀ hf_cd hkap,
          grad_negInvLogOneSub hε hκ₀ hf_cd hkap]
        dsimp only [c₀, qj, qi]
        field_simp [(hf_pos w).ne', (hκ₀.trans_le (hkap w)).ne']; ring,
      integral_add h012 h3, integral_add h01 h2, integral_add h0 h1,
      integral_add h0a h0b, integral_add h2a h2b, integral_sub hwi2dL (hv2dL i j i),
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
      integral_const_mul, hf.integral_coord_eq_zero hf0 i, ← dirTemp_def, hoff i j hij,
      ibp_ij, ibp_ii, ibp_wi2j, ibp_wiwj_i]
    ring
  have h1 : dirTemp f i * (∇ f v j / (f v * (1 - ε * f v)) - lfdLogIntegral ε f * v j) =
      -(dirTemp f i - 1) * lfdLogIntegral ε f * v j -
        (ε⁻¹ * ∫ w, Real.log (1 - ε * f w) * w j) -
        (-dirTemp f i * qj + lfdLogIntegral ε f * v j -
          (ε⁻¹ * ∫ w, Real.log (1 - ε * f w) * w j)) := by
    dsimp only [qj]; ring
  rw [h1, ← hint_eq]

end LfdCrossTermMoments

/-! ### 3. Directional Temperature Difference, Log-Moment Bound & Proposition 2 (`\label{main2}`,
`\eqref{rlfd_LFD}`) -/

section PropositionTwo

private lemma integrable_coord_cube_mul_grad {f : E3 → ℝ}
    (hv3d : Integrable (fun v ↦ ‖v‖ ^ 3 * ‖∇ f v‖) volume) (a b c d : Fin 3) :
    Integrable (fun v ↦ v a * v b * v c * ∇ f v d) volume :=
  hv3d.mono' (((((EuclideanSpace.proj (𝕜 := ℝ) a).continuous.aestronglyMeasurable.mul
    (EuclideanSpace.proj (𝕜 := ℝ) b).continuous.aestronglyMeasurable).mul
    (EuclideanSpace.proj (𝕜 := ℝ) c).continuous.aestronglyMeasurable).mul
    (aem_coord_grad f d))) (ae_of_all _ fun v ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, ← Real.norm_eq_abs, ← Real.norm_eq_abs,
        ← Real.norm_eq_abs, ← Real.norm_eq_abs,
        show ‖v‖ ^ 3 * ‖∇ f v‖ = ((‖v‖ * ‖v‖) * ‖v‖) * ‖∇ f v‖ by ring]
      exact mul_le_mul (mul_le_mul (mul_le_mul (PiLp.norm_apply_le v a) (PiLp.norm_apply_le v b)
        (norm_nonneg _) (norm_nonneg _)) (PiLp.norm_apply_le v c) (norm_nonneg _) (by positivity))
        (PiLp.norm_apply_le (∇ f v) d) (norm_nonneg _) (by positivity))

private lemma coord_sq_mul_coord_sq_le_third_norm_pow_four (v : E3) {i j : Fin 3} (hij : i ≠ j) :
    (v i) ^ 2 * (v j) ^ 2 ≤ (1 / 3 : ℝ) * ‖v‖ ^ 4 := by
  have hsum : (v i) ^ 2 + (v j) ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp only [Real.norm_eq_abs, sq_abs, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> simp_all <;>
      nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
  have h1 : 4 * ((v i) ^ 2 * (v j) ^ 2) ≤ ((v i) ^ 2 + (v j) ^ 2) ^ 2 := by
    nlinarith [sq_nonneg ((v i) ^ 2 - (v j) ^ 2)]
  have h2 : ((v i) ^ 2 + (v j) ^ 2) ^ 2 ≤ (‖v‖ ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) hsum 2
  rw [show ‖v‖ ^ 4 = (‖v‖ ^ 2) ^ 2 by ring]; nlinarith [sq_nonneg (‖v‖ ^ 2)]

/-- Product-space `AEStronglyMeasurable` for `lfdCrossTerm`. -/
theorem aestronglyMeasurable_lfdCrossTerm (ε : ℝ) {f : E3 → ℝ}
    (hf_meas : AEStronglyMeasurable f volume) (i j : Fin 3) :
    AEStronglyMeasurable (fun p : E3 × E3 ↦ lfdCrossTerm ε f i j p.1 p.2)
      (volume.prod volume) := by
  have hg_meas : AEStronglyMeasurable (fun v : E3 ↦ f v * (1 - ε * f v)) volume :=
    hf_meas.mul (aestronglyMeasurable_const.sub (hf_meas.const_mul ε))
  have hg1 := hg_meas.comp_quasiMeasurePreserving
    (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure E3)) (ν := (volume : Measure E3)))
  have hg2 := hg_meas.comp_quasiMeasurePreserving
    (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure E3)) (ν := (volume : Measure E3)))
  have hgr1 : ∀ k : Fin 3, AEStronglyMeasurable (fun p : E3 × E3 ↦ ∇ f p.1 k)
      (volume.prod volume) := fun k ↦
    (aem_coord_grad f k).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
  have hgr2 : ∀ k : Fin 3, AEStronglyMeasurable (fun p : E3 × E3 ↦ ∇ f p.2 k)
      (volume.prod volume) := fun k ↦
    (aem_coord_grad f k).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
  have hp1 : ∀ k : Fin 3, AEStronglyMeasurable (fun p : E3 × E3 ↦ p.1 k)
      (volume.prod volume) := fun k ↦
    ((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp continuous_fst).aestronglyMeasurable
  have hp2 : ∀ k : Fin 3, AEStronglyMeasurable (fun p : E3 × E3 ↦ p.2 k)
      (volume.prod volume) := fun k ↦
    ((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp continuous_snd).aestronglyMeasurable
  simp_rw [lfdCrossTerm_def]
  exact (((hp1 i).sub (hp2 i)).mul
      (((hgr1 j).aemeasurable.div hg1.aemeasurable).aestronglyMeasurable.sub
        ((hgr2 j).aemeasurable.div hg2.aemeasurable).aestronglyMeasurable)).sub
    (((hp1 j).sub (hp2 j)).mul
      (((hgr1 i).aemeasurable.div hg1.aemeasurable).aestronglyMeasurable.sub
        ((hgr2 i).aemeasurable.div hg2.aemeasurable).aestronglyMeasurable))

/-- Weighted Cauchy--Schwarz inequality with complementary `r ^ γ` and `r ^ (-γ)` weights. -/
theorem sq_integral_mul_le_of_rpow_split {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {γ : ℝ} {f : α → ℝ} (hf_meas : AEStronglyMeasurable f μ)
    (hf0 : ∀ x, 0 ≤ f x) {r A B : α → ℝ}
    (hr_meas : AEStronglyMeasurable r μ) (hr0 : ∀ x, 0 ≤ r x) (hr_pos : ∀ x, A x ≠ 0 → 0 < r x)
    (hA_meas : AEStronglyMeasurable A μ) (hB_meas : AEStronglyMeasurable B μ)
    (hA : Integrable (fun x ↦ f x * r x ^ γ * A x ^ 2) μ)
    (hB : Integrable (fun x ↦ f x * r x ^ (-γ) * B x ^ 2) μ) :
    Integrable (fun x ↦ f x * A x * B x) μ ∧
      |∫ x, f x * A x * B x ∂μ| ≤
        (∫ x, f x * r x ^ γ * A x ^ 2 ∂μ) ^ (1 / (2 : ℝ)) *
          (∫ x, f x * r x ^ (-γ) * B x ^ 2 ∂μ) ^ (1 / (2 : ℝ)) := by
  let g₁ : α → ℝ := fun x ↦ √(f x * r x ^ γ) * |A x|
  let g₂ : α → ℝ := fun x ↦ √(f x * r x ^ (-γ)) * |B x|
  have hg₁_sq : ∀ x : α, g₁ x ^ 2 = f x * r x ^ γ * A x ^ 2 := fun x ↦ by
    dsimp only [g₁]
    rw [mul_pow, Real.sq_sqrt (mul_nonneg (hf0 x) (Real.rpow_nonneg (hr0 x) _)), sq_abs]
  have hg₂_sq : ∀ x : α, g₂ x ^ 2 = f x * r x ^ (-γ) * B x ^ 2 := fun x ↦ by
    dsimp only [g₂]
    rw [mul_pow, Real.sq_sqrt (mul_nonneg (hf0 x) (Real.rpow_nonneg (hr0 x) _)), sq_abs]
  have hg₁_mem : MemLp g₁ 2 μ := (memLp_two_iff_integrable_sq
    ((continuous_sqrt.comp_aestronglyMeasurable
      (hf_meas.mul (hr_meas.aemeasurable.pow_const γ).aestronglyMeasurable)).mul
      hA_meas.norm)).mpr (hA.congr (ae_of_all _ fun x ↦ (hg₁_sq x).symm))
  have hg₂_mem : MemLp g₂ 2 μ := (memLp_two_iff_integrable_sq
    ((continuous_sqrt.comp_aestronglyMeasurable
      (hf_meas.mul (hr_meas.aemeasurable.pow_const (-γ)).aestronglyMeasurable)).mul
      hB_meas.norm)).mpr (hB.congr (ae_of_all _ fun x ↦ (hg₂_sq x).symm))
  have hpt : ∀ x : α, ‖f x * A x * B x‖ ≤ g₁ x * g₂ x := fun x ↦ by
    by_cases hAx : A x = 0
    · simp [g₁, hAx]
    · have hrx : 0 < r x := hr_pos x hAx
      have hrpow : √(r x ^ γ) * √(r x ^ (-γ)) = 1 := by
        rw [← Real.sqrt_mul (Real.rpow_nonneg hrx.le _), ← Real.rpow_add hrx, add_neg_cancel,
          Real.rpow_zero, Real.sqrt_one]
      dsimp only [g₁, g₂]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hf0 x),
        Real.sqrt_mul (hf0 x), Real.sqrt_mul (hf0 x)]
      exact le_of_eq (by
        calc f x * |A x| * |B x|
            = (√(f x) * √(f x)) * (√(r x ^ γ) * √(r x ^ (-γ))) * |A x| * |B x| := by
                rw [Real.mul_self_sqrt (hf0 x), hrpow]; ring
          _ = (√(f x) * √(r x ^ γ) * |A x|) * (√(f x) * √(r x ^ (-γ)) * |B x|) := by ring)
  have hint : Integrable (fun x ↦ f x * A x * B x) μ :=
    (hg₁_mem.integrable_mul hg₂_mem).mono' ((hf_meas.mul hA_meas).mul hB_meas) (ae_of_all _ hpt)
  have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) (p := 2) (q := 2) (f := g₁) (g := g₂)
    (by rw [Real.holderConjugate_iff]; norm_num)
    (ae_of_all _ fun x ↦ mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _))
    (ae_of_all _ fun x ↦ mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _))
    (by norm_num; exact hg₁_mem) (by norm_num; exact hg₂_mem)
  rw [show (∫ x, g₁ x ^ (2 : ℝ) ∂μ) = ∫ x, f x * r x ^ γ * A x ^ 2 ∂μ by
        congr 1; funext x; rw [Real.rpow_two, hg₁_sq x],
      show (∫ x, g₂ x ^ (2 : ℝ) ∂μ) = ∫ x, f x * r x ^ (-γ) * B x ^ 2 ∂μ by
        congr 1; funext x; rw [Real.rpow_two, hg₂_sq x]] at hcs
  refine ⟨hint, ?_⟩
  rw [← Real.norm_eq_abs]
  exact (norm_integral_le_integral_norm _).trans
    ((integral_mono hint.norm (hg₁_mem.integrable_mul hg₂_mem) hpt).trans hcs)

private lemma lfd_crossTerm_prod_cs {γ : ℝ} (hγ : γ ∈ Icc (0 : ℝ) 1) {ε κ₀ : ℝ}
    (hε : 0 < ε) (hκ₀ : 0 < κ₀) {f : E3 → ℝ}
    (hf : IsNormalizedDensity f) (hf0 : ∀ v, 0 ≤ f v)
    (hkap : ∀ v, κ₀ ≤ 1 - ε * f v)
    (hf4 : Integrable (fun v ↦ ‖v‖ ^ 4 * f v) volume) (hf_L2 : MemLp f 2 volume)
    (hdiss_int : Integrable (lfdDissipationIntegrand γ ε f) (volume.prod volume))
    {i j : Fin 3} (hij : i ≠ j) :
    Integrable (fun p : E3 × E3 ↦
        f p.1 * (1 - ε * f p.1) * f p.2 * p.1 i * p.1 j * lfdCrossTerm ε f i j p.1 p.2)
      (volume.prod volume) ∧
      |∫ p, f p.1 * (1 - ε * f p.1) * f p.2 * p.1 i * p.1 j * lfdCrossTerm ε f i j p.1 p.2
          ∂(volume.prod volume)| ≤
        (2 * κ₀⁻¹ * lfdDissipation γ ε f) ^ (1 / (2 : ℝ)) *
          ((1 / 3 : ℝ) * landauFourthMomentKernel γ f) ^ (1 / (2 : ℝ)) := by
  have hf_meas := hf.integrable.aestronglyMeasurable
  have hf1_nn : ∀ v, 0 ≤ 1 - ε * f v := fun v ↦ hκ₀.le.trans (hkap v)
  have hf1_le1 : ∀ v, 1 - ε * f v ≤ 1 := fun v ↦ by nlinarith [hf0 v]
  have hw_meas : AEStronglyMeasurable (fun p : E3 × E3 ↦ f p.1 * (1 - ε * f p.1) * f p.2)
      (volume.prod volume) :=
    (((hf_meas.mul (aestronglyMeasurable_const.sub
        (hf_meas.const_mul ε))).comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_fst).mul
      (hf_meas.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd))
  have hB_meas : AEStronglyMeasurable (fun p : E3 × E3 ↦ p.1 i * p.1 j) (volume.prod volume) :=
    (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_fst).mul
      ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp continuous_fst)).aestronglyMeasurable
  have hint_s := integrable_landauFourthMomentKernel hγ hf hf0 hf4 hf_L2
  have hB_pt : ∀ p : E3 × E3,
      (f p.1 * (1 - ε * f p.1) * f p.2) * ‖p.1 - p.2‖ ^ (-γ) * (p.1 i * p.1 j) ^ 2 ≤
        (1 / 3 : ℝ) * (f p.1 * f p.2 * ‖p.1 - p.2‖ ^ (-γ) * ‖p.1‖ ^ 4) := fun p ↦ by
    have hpre1 : f p.1 * (1 - ε * f p.1) * f p.2 ≤ f p.1 * f p.2 := by
      have h1 := hf1_le1 p.1
      have h0 := mul_nonneg (hf0 p.1) (hf0 p.2)
      nlinarith
    have hpre2 : (f p.1 * (1 - ε * f p.1) * f p.2) * ‖p.1 - p.2‖ ^ (-γ) ≤
        f p.1 * f p.2 * ‖p.1 - p.2‖ ^ (-γ) :=
      mul_le_mul_of_nonneg_right hpre1 (Real.rpow_nonneg (norm_nonneg _) _)
    have hpre_nn : 0 ≤ f p.1 * f p.2 * ‖p.1 - p.2‖ ^ (-γ) :=
      mul_nonneg (mul_nonneg (hf0 p.1) (hf0 p.2)) (Real.rpow_nonneg (norm_nonneg _) _)
    rw [mul_pow]
    calc (f p.1 * (1 - ε * f p.1) * f p.2) * ‖p.1 - p.2‖ ^ (-γ) * ((p.1 i) ^ 2 * (p.1 j) ^ 2)
        ≤ (f p.1 * f p.2 * ‖p.1 - p.2‖ ^ (-γ)) * ((p.1 i) ^ 2 * (p.1 j) ^ 2) :=
          mul_le_mul_of_nonneg_right hpre2 (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      _ ≤ (f p.1 * f p.2 * ‖p.1 - p.2‖ ^ (-γ)) * ((1 / 3 : ℝ) * ‖p.1‖ ^ 4) :=
          mul_le_mul_of_nonneg_left (coord_sq_mul_coord_sq_le_third_norm_pow_four p.1 hij) hpre_nn
      _ = (1 / 3 : ℝ) * (f p.1 * f p.2 * ‖p.1 - p.2‖ ^ (-γ) * ‖p.1‖ ^ 4) := by ring
  have hint_B : Integrable (fun p : E3 × E3 ↦
      (f p.1 * (1 - ε * f p.1) * f p.2) * ‖p.1 - p.2‖ ^ (-γ) * (p.1 i * p.1 j) ^ 2)
      (volume.prod volume) := by
    refine (hint_s.const_mul (1 / 3 : ℝ)).mono'
      ((hw_meas.mul ((continuous_fst.sub continuous_snd).norm.measurable.pow_const
        (-γ)).aestronglyMeasurable).mul (hB_meas.pow 2)) (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg
      (mul_nonneg (mul_nonneg (hf0 p.1) (hf1_nn p.1)) (hf0 p.2))
      (Real.rpow_nonneg (norm_nonneg _) _)) (sq_nonneg _))]
    exact hB_pt p
  have hint_w_q := integrable_lfdCrossTerm_sq hγ.1 ε hf_meas hf0 hf1_nn hdiss_int hij
  have hA_pt : ∀ p : E3 × E3,
      (f p.1 * (1 - ε * f p.1) * f p.2) * ‖p.1 - p.2‖ ^ γ * lfdCrossTerm ε f i j p.1 p.2 ^ 2 ≤
        κ₀⁻¹ * (f p.1 * (1 - ε * f p.1) * f p.2 * (1 - ε * f p.2) * ‖p.1 - p.2‖ ^ γ *
          lfdCrossTerm ε f i j p.1 p.2 ^ 2) := fun p ↦ by
    have hrest : 0 ≤ f p.1 * (1 - ε * f p.1) * f p.2 * ‖p.1 - p.2‖ ^ γ *
        lfdCrossTerm ε f i j p.1 p.2 ^ 2 :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (hf0 p.1) (hf1_nn p.1)) (hf0 p.2))
        (Real.rpow_nonneg (norm_nonneg _) _)) (sq_nonneg _)
    calc (f p.1 * (1 - ε * f p.1) * f p.2) * ‖p.1 - p.2‖ ^ γ * lfdCrossTerm ε f i j p.1 p.2 ^ 2
        = κ₀⁻¹ * (κ₀ * (f p.1 * (1 - ε * f p.1) * f p.2 * ‖p.1 - p.2‖ ^ γ *
            lfdCrossTerm ε f i j p.1 p.2 ^ 2)) := by field_simp [hκ₀.ne']
      _ ≤ κ₀⁻¹ * ((1 - ε * f p.2) * (f p.1 * (1 - ε * f p.1) * f p.2 * ‖p.1 - p.2‖ ^ γ *
            lfdCrossTerm ε f i j p.1 p.2 ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hkap p.2) hrest)
            (inv_nonneg.mpr hκ₀.le)
      _ = κ₀⁻¹ * (f p.1 * (1 - ε * f p.1) * f p.2 * (1 - ε * f p.2) * ‖p.1 - p.2‖ ^ γ *
            lfdCrossTerm ε f i j p.1 p.2 ^ 2) := by ring
  have hint_A : Integrable (fun p : E3 × E3 ↦
      (f p.1 * (1 - ε * f p.1) * f p.2) * ‖p.1 - p.2‖ ^ γ * lfdCrossTerm ε f i j p.1 p.2 ^ 2)
      (volume.prod volume) := by
    refine (hint_w_q.const_mul κ₀⁻¹).mono'
      ((hw_meas.mul ((continuous_fst.sub continuous_snd).norm.measurable.pow_const
        γ).aestronglyMeasurable).mul ((aestronglyMeasurable_lfdCrossTerm ε hf_meas i j).pow 2))
      (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg
      (mul_nonneg (mul_nonneg (hf0 p.1) (hf1_nn p.1)) (hf0 p.2))
      (Real.rpow_nonneg (norm_nonneg _) _)) (sq_nonneg _))]
    exact hA_pt p
  obtain ⟨hint_raw, hcs_raw⟩ := sq_integral_mul_le_of_rpow_split hw_meas
    (fun p ↦ mul_nonneg (mul_nonneg (hf0 p.1) (hf1_nn p.1)) (hf0 p.2))
    (continuous_fst.sub continuous_snd).norm.aestronglyMeasurable (fun _ ↦ norm_nonneg _)
    (fun p hq ↦ norm_pos_iff.mpr fun hsub ↦ hq (by
      rw [sub_eq_zero.mp hsub, lfdCrossTerm_def]; ring))
    (aestronglyMeasurable_lfdCrossTerm ε hf_meas i j) hB_meas hint_A hint_B
  dsimp only [Function.comp_apply, Pi.mul_apply, Pi.sub_apply] at hint_raw hcs_raw
  rw [show (fun p : E3 × E3 ↦
        f p.1 * (1 - ε * f p.1) * f p.2 * p.1 i * p.1 j * lfdCrossTerm ε f i j p.1 p.2) =
      fun p ↦ (f p.1 * (1 - ε * f p.1) * f p.2) *
        lfdCrossTerm ε f i j p.1 p.2 * (p.1 i * p.1 j) by funext p; ring]
  refine ⟨hint_raw, hcs_raw.trans ?_⟩
  have h1_le : ∫ p, (f p.1 * (1 - ε * f p.1) * f p.2) * ‖p.1 - p.2‖ ^ γ *
        lfdCrossTerm ε f i j p.1 p.2 ^ 2 ∂(volume.prod volume) ≤
      2 * κ₀⁻¹ * lfdDissipation γ ε f := by
    have hmono := integral_mono hint_A (hint_w_q.const_mul κ₀⁻¹) hA_pt
    rw [integral_const_mul] at hmono
    have hbd := integral_lfdCrossTerm_sq_le hγ.1 ε hf_meas hf0 hf1_nn hdiss_int hij
    nlinarith [inv_nonneg.mpr hκ₀.le]
  have h2_le : ∫ p, (f p.1 * (1 - ε * f p.1) * f p.2) * ‖p.1 - p.2‖ ^ (-γ) *
        (p.1 i * p.1 j) ^ 2 ∂(volume.prod volume) ≤ (1 / 3 : ℝ) * landauFourthMomentKernel γ f := by
    rw [landauFourthMomentKernel_def, ← integral_const_mul]
    exact integral_mono hint_B (hint_s.const_mul (1 / 3 : ℝ)) hB_pt
  have hA_nn : 0 ≤ ∫ p, (f p.1 * (1 - ε * f p.1) * f p.2) * ‖p.1 - p.2‖ ^ γ *
      lfdCrossTerm ε f i j p.1 p.2 ^ 2 ∂(volume.prod volume) :=
    integral_nonneg fun p ↦ mul_nonneg (mul_nonneg
      (mul_nonneg (mul_nonneg (hf0 p.1) (hf1_nn p.1)) (hf0 p.2))
      (Real.rpow_nonneg (norm_nonneg _) _)) (sq_nonneg _)
  have hB_nn : 0 ≤ ∫ p, (f p.1 * (1 - ε * f p.1) * f p.2) * ‖p.1 - p.2‖ ^ (-γ) *
      (p.1 i * p.1 j) ^ 2 ∂(volume.prod volume) :=
    integral_nonneg fun p ↦ mul_nonneg (mul_nonneg
      (mul_nonneg (mul_nonneg (hf0 p.1) (hf1_nn p.1)) (hf0 p.2))
      (Real.rpow_nonneg (norm_nonneg _) _)) (sq_nonneg _)
  gcongr
  exact Real.rpow_nonneg (mul_nonneg (mul_nonneg (by norm_num) (inv_nonneg.mpr hκ₀.le))
    (lfdDissipation_nonneg (γ := γ) (ε := ε) hf0 hf1_nn)) _

/-- Double-integral identity for LFD directional temperature differences:
`I_j(f) - I_i(f) = ∬ f(v) * (1 - ε * f(v)) * f(w) * v_i * v_j * r_{i,j}^f(v, w) dv dw`
for `i ≠ j`. -/
theorem lfd_dirTemp_sub_eq_double_integral {γ : ℝ} (hγ : γ ∈ Icc (0 : ℝ) 1) {ε κ₀ : ℝ}
    (hε : 0 < ε) (hκ₀ : 0 < κ₀) {f : E3 → ℝ}
    (hf : IsNormalizedDensity f) (hf_pos : ∀ v, 0 < f v) (hf_cd : ContDiff ℝ 1 f)
    (hkap : ∀ v, κ₀ ≤ 1 - ε * f v)
    (hf4 : Integrable (fun v ↦ ‖v‖ ^ 4 * f v) volume) (hf_L2 : MemLp f 2 volume)
    (hd : Integrable (fun v ↦ ‖∇ f v‖) volume)
    (hv3d : Integrable (fun v ↦ ‖v‖ ^ 3 * ‖∇ f v‖) volume)
    (hdiss_int : Integrable (lfdDissipationIntegrand γ ε f) (volume.prod volume))
    {i j : Fin 3} (hij : i ≠ j) :
    dirTemp f j - dirTemp f i =
      ∫ p, f p.1 * (1 - ε * f p.1) * f p.2 * p.1 i * p.1 j * lfdCrossTerm ε f i j p.1 p.2
        ∂(volume.prod volume) := by
  have hf0 : ∀ v, 0 ≤ f v := fun v ↦ (hf_pos v).le
  have hint_prod := (lfd_crossTerm_prod_cs hγ hε hκ₀ hf hf0 hkap hf4 hf_L2 hdiss_int hij).1
  have h1 : Integrable (fun v : E3 ↦ f v * (v j) ^ 2) volume :=
    (hf.integrable_coord_mul_coord hf0 j j).congr (ae_of_all _ fun v ↦ by dsimp only; ring)
  have h2 : Integrable (fun v : E3 ↦ f v * (v i) ^ 2) volume :=
    (hf.integrable_coord_mul_coord hf0 i i).congr (ae_of_all _ fun v ↦ by dsimp only; ring)
  have hint_ang : Integrable
      (fun v : E3 ↦ (v i) ^ 2 * v j * ∇ f v j - v i * (v j) ^ 2 * ∇ f v i) volume :=
    ((integrable_coord_cube_mul_grad hv3d i i j j).sub
      (integrable_coord_cube_mul_grad hv3d i j j i)).congr
      (ae_of_all _ fun v ↦ by simp only [Pi.sub_apply]; ring)
  have hint_diff : Integrable (fun v : E3 ↦ ((v j) ^ 2 - (v i) ^ 2) * f v) volume :=
    (h1.sub h2).congr (ae_of_all _ fun v ↦ by simp only [Pi.sub_apply]; ring)
  have hev_eq : (fun R : ℝ ↦ ∫ v, radialCutoff R v *
      ((v i) ^ 2 * v j * ∇ f v j - v i * (v j) ^ 2 * ∇ f v i)) =ᶠ[atTop]
      fun R : ℝ ↦ ∫ v, radialCutoff R v * (((v j) ^ 2 - (v i) ^ 2) * f v) := by
    filter_upwards [Ioi_mem_atTop (0 : ℝ)] with R hR
    simpa [mul_assoc] using integral_radialCutoff_angular_grad hR hf_cd hij
  have hang_eq : ∫ v, ((v i) ^ 2 * v j * ∇ f v j - v i * (v j) ^ 2 * ∇ f v i) =
      ∫ v, ((v j) ^ 2 - (v i) ^ 2) * f v :=
    tendsto_nhds_unique ((tendsto_integral_radialCutoff_mul hint_ang).congr' hev_eq)
      (tendsto_integral_radialCutoff_mul hint_diff)
  have hrhs_diff : ∫ v, ((v j) ^ 2 - (v i) ^ 2) * f v = dirTemp f j - dirTemp f i := by
    rw [show (fun v : E3 ↦ ((v j) ^ 2 - (v i) ^ 2) * f v) =
        fun v ↦ f v * (v j) ^ 2 - f v * (v i) ^ 2 by funext v; ring,
      integral_sub h1 h2, dirTemp_def, dirTemp_def]
  have hlhs_cross : (fun v : E3 ↦ (v i) ^ 2 * v j * ∇ f v j - v i * (v j) ^ 2 * ∇ f v i) =
      fun v ↦ ∫ w, f v * (1 - ε * f v) * f w * v i * v j * lfdCrossTerm ε f i j v w :=
    funext fun v ↦ by
      have hpt : (v i) ^ 2 * v j * ∇ f v j - v i * (v j) ^ 2 * ∇ f v i =
          (f v * (1 - ε * f v) * v i * v j) *
            (v i * (∇ f v j / (f v * (1 - ε * f v))) -
              v j * (∇ f v i / (f v * (1 - ε * f v)))) := by
        have h1f : 1 - f v * ε ≠ 0 := by linarith [hκ₀.trans_le (hkap v)]
        field_simp [(hf_pos v).ne', (hκ₀.trans_le (hkap v)).ne', h1f]
      rw [hpt, integral_mul_lfdCrossTerm hε hκ₀ hf hf_pos hf_cd hkap hd hv3d hij v,
        ← integral_const_mul]
      congr 1; funext w; ring
  rw [← hrhs_diff, ← hang_eq, hlhs_cross, ← integral_prod _ hint_prod]

/-- LFD directional temperature difference bound:
`|I_j(f) - I_i(f)| ≤ √(2 / 3) * κ₀ ^ (-1 / 2) * D_{γ,LFD}(f) ^ (1 / 2) * s_γ(f) ^ (1 / 2)`
for `i ≠ j`. -/
theorem lfd_abs_dirTemp_sub_le {γ : ℝ} (hγ : γ ∈ Icc (0 : ℝ) 1) {ε κ₀ : ℝ}
    (hε : 0 < ε) (hκ₀ : 0 < κ₀) {f : E3 → ℝ}
    (hf : IsNormalizedDensity f) (hf_pos : ∀ v, 0 < f v) (hf_cd : ContDiff ℝ 1 f)
    (hkap : ∀ v, κ₀ ≤ 1 - ε * f v)
    (hf4 : Integrable (fun v ↦ ‖v‖ ^ 4 * f v) volume) (hf_L2 : MemLp f 2 volume)
    (hd : Integrable (fun v ↦ ‖∇ f v‖) volume)
    (hv3d : Integrable (fun v ↦ ‖v‖ ^ 3 * ‖∇ f v‖) volume)
    (hdiss_int : Integrable (lfdDissipationIntegrand γ ε f) (volume.prod volume))
    {i j : Fin 3} (hij : i ≠ j) :
    |dirTemp f j - dirTemp f i| ≤
      √(2 / 3) * κ₀ ^ (-(1 / 2 : ℝ)) * (lfdDissipation γ ε f) ^ (1 / 2 : ℝ) *
        (landauFourthMomentKernel γ f) ^ (1 / 2 : ℝ) := by
  have hf0 : ∀ v, 0 ≤ f v := fun v ↦ (hf_pos v).le
  have hf1_nn : ∀ v, 0 ≤ 1 - ε * f v := fun v ↦ hκ₀.le.trans (hkap v)
  rw [lfd_dirTemp_sub_eq_double_integral hγ hε hκ₀ hf hf_pos hf_cd hkap hf4 hf_L2 hd hv3d
    hdiss_int hij]
  refine (lfd_crossTerm_prod_cs hγ hε hκ₀ hf hf0 hkap hf4 hf_L2 hdiss_int hij).2.trans_eq ?_
  rw [Real.mul_rpow (by positivity) (lfdDissipation_nonneg (γ := γ) (ε := ε) hf0 hf1_nn),
    Real.mul_rpow (by positivity) (inv_nonneg.mpr hκ₀.le),
    Real.mul_rpow (by positivity) (landauFourthMomentKernel_nonneg (γ := γ) hf0),
    ← Real.rpow_neg_one, ← Real.rpow_mul hκ₀.le]
  simp_rw [← Real.sqrt_eq_rpow]
  have h12 : (-1 : ℝ) * (1 / 2 : ℝ) = -(1 / 2 : ℝ) := by norm_num
  rw [h12]
  calc (√2 * κ₀ ^ (-(1 / 2 : ℝ)) * √(lfdDissipation γ ε f)) *
        (√(1 / 3 : ℝ) * √(landauFourthMomentKernel γ f))
      = (√2 * √(1 / 3 : ℝ)) * κ₀ ^ (-(1 / 2 : ℝ)) * √(lfdDissipation γ ε f) *
          √(landauFourthMomentKernel γ f) := by ring
    _ = √(2 / 3) * κ₀ ^ (-(1 / 2 : ℝ)) * √(lfdDissipation γ ε f) *
          √(landauFourthMomentKernel γ f) := by
          rw [← Real.sqrt_mul (by positivity)]; norm_num

/-- LFD directional temperature deviation bound:
`(I_i(f) - 1)² ≤ (8 / 27) * κ₀⁻¹ * D_{γ,LFD}(f) * s_γ(f)`. -/
theorem lfd_dirTemp_sub_one_sq_le {γ : ℝ} (hγ : γ ∈ Icc (0 : ℝ) 1) {ε κ₀ : ℝ}
    (hε : 0 < ε) (hκ₀ : 0 < κ₀) {f : E3 → ℝ}
    (hf : IsNormalizedDensity f) (hf_pos : ∀ v, 0 < f v) (hf_cd : ContDiff ℝ 1 f)
    (hkap : ∀ v, κ₀ ≤ 1 - ε * f v)
    (hf4 : Integrable (fun v ↦ ‖v‖ ^ 4 * f v) volume) (hf_L2 : MemLp f 2 volume)
    (hd : Integrable (fun v ↦ ‖∇ f v‖) volume)
    (hv3d : Integrable (fun v ↦ ‖v‖ ^ 3 * ‖∇ f v‖) volume)
    (hdiss_int : Integrable (lfdDissipationIntegrand γ ε f) (volume.prod volume))
    (i : Fin 3) :
    (dirTemp f i - 1) ^ 2 ≤
      (8 / 27 : ℝ) * κ₀⁻¹ * lfdDissipation γ ε f * landauFourthMomentKernel γ f := by
  have hf0 : ∀ v, 0 ≤ f v := fun v ↦ (hf_pos v).le
  have hf1_nn : ∀ v, 0 ≤ 1 - ε * f v := fun v ↦ hκ₀.le.trans (hkap v)
  have hD_nn := lfdDissipation_nonneg (γ := γ) (ε := ε) hf0 hf1_nn
  have hs_nn := landauFourthMomentKernel_nonneg (γ := γ) hf0
  have hsum : dirTemp f i + dirTemp f (i + 1) + dirTemp f (i + 2) = 3 := by
    have h3 := sum_dirTemp_eq_three hf hf0
    simp only [Fin.sum_univ_three] at h3; fin_cases i <;> simp_all <;> linarith
  have hsq_le : ∀ {a b : Fin 3} (hne : a ≠ b),
      (dirTemp f a - dirTemp f b) ^ 2 ≤
        (2 / 3 : ℝ) * κ₀⁻¹ * lfdDissipation γ ε f * landauFourthMomentKernel γ f := by
    intro a b hne
    have habs := lfd_abs_dirTemp_sub_le hγ hε hκ₀ hf hf_pos hf_cd hkap hf4 hf_L2 hd hv3d
      hdiss_int hne
    rw [show (dirTemp f a - dirTemp f b) ^ 2 = |dirTemp f b - dirTemp f a| ^ 2 by rw [sq_abs]; ring]
    refine (pow_le_pow_left₀ (abs_nonneg _) habs 2).trans_eq ?_
    have hk_sq : (κ₀ ^ (-(1 / 2 : ℝ))) ^ (2 : ℕ) = κ₀⁻¹ := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hκ₀.le,
        show (-(1 / 2 : ℝ)) * (2 : ℕ) = -1 by norm_num, Real.rpow_neg_one]
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), hk_sq]
    simp_rw [← Real.sqrt_eq_rpow]; rw [Real.sq_sqrt hD_nn, Real.sq_sqrt hs_nn]
  have h1 := hsq_le (by fin_cases i <;> decide : i ≠ i + 1)
  have h2 := hsq_le (by fin_cases i <;> decide : i ≠ i + 2)
  have h3d : 3 * (dirTemp f i - 1) =
      (dirTemp f i - dirTemp f (i + 1)) + (dirTemp f i - dirTemp f (i + 2)) := by linarith
  have h9 : 9 * (dirTemp f i - 1) ^ 2 ≤
      2 * ((dirTemp f i - dirTemp f (i + 1)) ^ 2 + (dirTemp f i - dirTemp f (i + 2)) ^ 2) := by
    rw [show 9 * (dirTemp f i - 1) ^ 2 = (3 * (dirTemp f i - 1)) ^ 2 by ring, h3d]
    nlinarith [sq_nonneg ((dirTemp f i - dirTemp f (i + 1)) - (dirTemp f i - dirTemp f (i + 2)))]
  linarith

/-- LFD threshold coercivity (`\eqref{conddplfd}`): if
`D_{γ,LFD}(f) * s_γ(f) * κ₀⁻¹ ≤ 27 / 32`, then `1 / 2 ≤ I_i(f)` for every `i : Fin 3`. -/
theorem lfd_half_le_dirTemp_of_le {γ : ℝ} (hγ : γ ∈ Icc (0 : ℝ) 1) {ε κ₀ : ℝ}
    (hε : 0 < ε) (hκ₀ : 0 < κ₀) {f : E3 → ℝ}
    (hf : IsNormalizedDensity f) (hf_pos : ∀ v, 0 < f v) (hf_cd : ContDiff ℝ 1 f)
    (hkap : ∀ v, κ₀ ≤ 1 - ε * f v)
    (hf4 : Integrable (fun v ↦ ‖v‖ ^ 4 * f v) volume) (hf_L2 : MemLp f 2 volume)
    (hd : Integrable (fun v ↦ ‖∇ f v‖) volume)
    (hv3d : Integrable (fun v ↦ ‖v‖ ^ 3 * ‖∇ f v‖) volume)
    (hdiss_int : Integrable (lfdDissipationIntegrand γ ε f) (volume.prod volume))
    (hcond : lfdDissipation γ ε f * landauFourthMomentKernel γ f * κ₀⁻¹ ≤ 27 / 32)
    (i : Fin 3) :
    (1 / 2 : ℝ) ≤ dirTemp f i := by
  have hsq := lfd_dirTemp_sub_one_sq_le hγ hε hκ₀ hf hf_pos hf_cd hkap hf4 hf_L2 hd hv3d
    hdiss_int i
  have habs : |dirTemp f i - 1| ≤ 1 / 2 := by
    nlinarith [sq_abs (dirTemp f i - 1), abs_nonneg (dirTemp f i - 1)]
  linarith [(abs_le.mp habs).1]

end PropositionTwo

end Papers.arxiv_2401_02877
