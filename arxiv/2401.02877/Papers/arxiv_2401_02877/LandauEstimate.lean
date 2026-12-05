module

public import Papers.arxiv_2401_02877.Defs
public import Papers.arxiv_2401_02877.KernelCalculus

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.Gradient

/-!
# Quantitative Fisher-Information Estimates for the Hard-Potential Landau Operator

Formalization of Theorem 1 and Remark 1 (Sections 1 and 2) of Laurent Desvillettes,
*Some remarks about the Link between the Fisher information and Landau or Landau-Fermi-Dirac
entropy dissipation* (`arXiv:2401.02877`):

1. **Singular kernel functionals** and upper bounds `\eqref{aa3}`,
   `\eqref{aa2}` (`landauSigmaSup_le`, `landauFourthMomentKernel_le`).
2. **Moment-integrated cross-term identities** `\eqref{prin1}`, `\eqref{prin2}`, `\eqref{prin2bis}`
   (`integral_mul_landauCrossTerm`, `integral_coord_mul_landauCrossTerm`).
3. **Directional temperature difference and threshold coercivity**:
   `dirTemp_sub_eq_double_integral`, `abs_dirTemp_sub_le`, `dirTemp_sub_one_sq_le`,
   `half_le_dirTemp_of_le`, `integral_coord_relFisher_le`, `relFisherInfo_le_kernel_form`.
4. **Main Theorem 1 (`\label{main}`, `\eqref{resth}`) and Remark 1**:
   `relFisherInfo_le_of_offDiag_cov_eq_zero`, `relFisherInfo_le_landauDissipation`,
   `fourth_moment_mul_one_add_le_weightedLp_two_six`, `relFisherInfo_le_weightedLp_two_six`.

## Source correspondence & errata

- `main.tex` (`arXiv:2401.02877`), Sections 1 and 2.
- In `\label{sec2}` (line 331 of `main.tex`), integrating
  `(v_i^2 v_j \partial_j f - v_i v_j^2 \partial_i f)` by parts yields
  `I_j(f) - I_i(f) = \iint f(v) f(w) v_i v_j q_{i,j}^f(v,w)\,dv\,dw` rather than
  `I_i(f) - I_j(f)`; subsequent steps take absolute values `|I_j(f) - I_i(f)|` unaffected by sign.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real Set Filter
open scoped Gradient InnerProductSpace RealInnerProductSpace Topology

namespace Papers.arxiv_2401_02877

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Singular Kernel Functionals and Bounds (`\eqref{aa2}`,
`\eqref{aa3}`) -/

section KernelFunctionals

/-- Supremum velocity-weighted singular kernel functional:
`σ_γ(f) = sup_{v ∈ ℝ³} ∫ w, f(w) * ‖v - w‖^(-γ) * ‖w‖²`. -/
def landauSigmaSup (γ : ℝ) (f : E3 → ℝ) : ℝ :=
  sSup (Set.range fun v : E3 ↦ ∫ w, f w * ‖v - w‖ ^ (-γ) * ‖w‖ ^ 2)

/-- Unfolding lemma for `landauSigmaSup`. -/
theorem landauSigmaSup_def (γ : ℝ) (f : E3 → ℝ) :
    landauSigmaSup γ f =
      sSup (Set.range fun v : E3 ↦ ∫ w, f w * ‖v - w‖ ^ (-γ) * ‖w‖ ^ 2) := rfl

/-- Nonnegativity of `landauSigmaSup` when `f ≥ 0`. -/
theorem landauSigmaSup_nonneg {γ : ℝ} {f : E3 → ℝ} (hf0 : ∀ v, 0 ≤ f v) :
    0 ≤ landauSigmaSup γ f := by
  rw [landauSigmaSup_def]
  exact Real.sSup_nonneg (by
    rintro _ ⟨v, rfl⟩
    exact integral_nonneg fun w ↦ mul_nonneg (mul_nonneg (hf0 w)
      (Real.rpow_nonneg (norm_nonneg (v - w)) _)) (sq_nonneg _))

/-- Pointwise upper bound by `landauSigmaSup` when the range is bounded above. -/
theorem integral_mul_norm_sub_rpow_neg_mul_norm_sq_le_landauSigmaSup
    {γ : ℝ} {f : E3 → ℝ}
    (hbdd : BddAbove (Set.range fun v : E3 ↦ ∫ w, f w * ‖v - w‖ ^ (-γ) * ‖w‖ ^ 2))
    (v : E3) :
    ∫ w, f w * ‖v - w‖ ^ (-γ) * ‖w‖ ^ 2 ≤ landauSigmaSup γ f := by
  rw [landauSigmaSup_def]; exact le_csSup hbdd ⟨v, rfl⟩

/-- Integrability of `w ↦ f w * ‖v - w‖ ^ (-γ) * ‖w‖ ^ 2` for `γ ∈ [0, 1]`. -/
theorem integrable_mul_norm_sub_rpow_neg_mul_norm_sq {γ : ℝ} (hγ : γ ∈ Icc (0 : ℝ) 1)
    {f : E3 → ℝ} (hf : IsNormalizedDensity f)
    (hg_L2 : MemLp (fun v ↦ ‖v‖ ^ 2 * f v) 2 volume) (v : E3) :
    Integrable (fun w ↦ f w * ‖v - w‖ ^ (-γ) * ‖w‖ ^ 2) volume :=
  (integrable_mul_norm_sub_rpow_neg hγ hf.integrable_norm_sq hg_L2 v).congr
    (ae_of_all _ fun w ↦ by dsimp only; ring)

private lemma integral_mul_norm_sub_rpow_neg_mul_norm_sq_le {γ : ℝ} (hγ : γ ∈ Icc (0 : ℝ) 1)
    {f : E3 → ℝ} (hf : IsNormalizedDensity f) (hf0 : ∀ v, 0 ≤ f v)
    (hg_L2 : MemLp (fun v ↦ ‖v‖ ^ 2 * f v) 2 volume) (v : E3) :
    ∫ w, f w * ‖v - w‖ ^ (-γ) * ‖w‖ ^ 2 ≤
      3 + 2 * √Real.pi * (eLpNorm (fun v ↦ ‖v‖ ^ 2 * f v) 2 volume).toReal := by
  rw [show (fun w : E3 ↦ f w * ‖v - w‖ ^ (-γ) * ‖w‖ ^ 2) =
      fun w ↦ (‖w‖ ^ 2 * f w) * ‖v - w‖ ^ (-γ) by funext w; ring]
  have hbd := integral_mul_norm_sub_rpow_neg_le hγ
    (fun w ↦ mul_nonneg (sq_nonneg _) (hf0 w)) hf.integrable_norm_sq hg_L2 v
  rwa [hf.2.2] at hbd

/-- Boundedness above of the family defining `landauSigmaSup` for `γ ∈ [0, 1]`. -/
theorem bddAbove_range_integral_mul_norm_sub_rpow_neg_mul_norm_sq
    {γ : ℝ} (hγ : γ ∈ Icc (0 : ℝ) 1) {f : E3 → ℝ}
    (hf : IsNormalizedDensity f) (hf0 : ∀ v, 0 ≤ f v)
    (hg_L2 : MemLp (fun v ↦ ‖v‖ ^ 2 * f v) 2 volume) :
    BddAbove (Set.range fun v : E3 ↦ ∫ w, f w * ‖v - w‖ ^ (-γ) * ‖w‖ ^ 2) :=
  ⟨_, fun _ ⟨v, hv⟩ ↦ by
    subst hv; exact integral_mul_norm_sub_rpow_neg_mul_norm_sq_le hγ hf hf0 hg_L2 v⟩

/-- Estimate `\eqref{aa3}`: `σ_γ(f) ≤ 3 + 2 √π ‖|·|² f‖_{L²(ℝ³)}` for `γ ∈ [0, 1]`. -/
theorem landauSigmaSup_le {γ : ℝ} (hγ : γ ∈ Icc (0 : ℝ) 1) {f : E3 → ℝ}
    (hf : IsNormalizedDensity f) (hf0 : ∀ v, 0 ≤ f v)
    (hg_L2 : MemLp (fun v ↦ ‖v‖ ^ 2 * f v) 2 volume) :
    landauSigmaSup γ f ≤
      3 + 2 * √Real.pi * (eLpNorm (fun v ↦ ‖v‖ ^ 2 * f v) 2 volume).toReal := by
  rw [landauSigmaSup_def]
  exact csSup_le (Set.range_nonempty _)
    fun _ ⟨v, hv⟩ ↦ by
      subst hv; exact integral_mul_norm_sub_rpow_neg_mul_norm_sq_le hγ hf hf0 hg_L2 v

/-- Fourth-moment singular kernel functional:
`s_γ(f) = ∬ f(v) * f(w) * ‖v - w‖^(-γ) * ‖v‖⁴ dv dw`. -/
def landauFourthMomentKernel (γ : ℝ) (f : E3 → ℝ) : ℝ :=
  ∫ p : E3 × E3, f p.1 * f p.2 * ‖p.1 - p.2‖ ^ (-γ) * ‖p.1‖ ^ 4 ∂(volume.prod volume)

/-- Unfolding lemma for `landauFourthMomentKernel`. -/
theorem landauFourthMomentKernel_def (γ : ℝ) (f : E3 → ℝ) :
    landauFourthMomentKernel γ f =
      ∫ p : E3 × E3, f p.1 * f p.2 * ‖p.1 - p.2‖ ^ (-γ) * ‖p.1‖ ^ 4
        ∂(volume.prod volume) := rfl

/-- Nonnegativity of `landauFourthMomentKernel` when `f ≥ 0`. -/
theorem landauFourthMomentKernel_nonneg {γ : ℝ} {f : E3 → ℝ} (hf0 : ∀ v, 0 ≤ f v) :
    0 ≤ landauFourthMomentKernel γ f := by
  rw [landauFourthMomentKernel_def]
  exact integral_nonneg fun p ↦ mul_nonneg (mul_nonneg (mul_nonneg (hf0 p.1) (hf0 p.2))
    (Real.rpow_nonneg (norm_nonneg (p.1 - p.2)) _)) (pow_nonneg (norm_nonneg p.1) 4)

private lemma integrable_norm_pow_four_mul_integral_rpow_neg {γ : ℝ} (hγ : γ ∈ Icc (0 : ℝ) 1)
    {f : E3 → ℝ} (hf : IsNormalizedDensity f) (hf0 : ∀ v, 0 ≤ f v)
    (hf4 : Integrable (fun v ↦ ‖v‖ ^ 4 * f v) volume) (hf_L2 : MemLp f 2 volume) :
    Integrable (fun v : E3 ↦ (f v * ‖v‖ ^ 4) * ∫ w : E3, f w * ‖v - w‖ ^ (-γ)) volume := by
  have hf_meas := hf.integrable.aestronglyMeasurable
  have hmeas_inner : AEStronglyMeasurable
      (fun p : E3 × E3 ↦ f p.1 * ‖p.1‖ ^ 4 * (f p.2 * ‖p.1 - p.2‖ ^ (-γ)))
      (volume.prod volume) :=
    (((hf_meas.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).mul
      (continuous_fst.norm.aestronglyMeasurable.pow 4)).mul
      ((hf_meas.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd).mul
        ((continuous_fst.sub continuous_snd).norm.measurable.pow_const (-γ)).aestronglyMeasurable))
  refine (hf4.const_mul (1 + 2 * √Real.pi * (eLpNorm f 2 volume).toReal)).mono'
    (hmeas_inner.integral_prod_right'.congr
      (ae_of_all _ fun v ↦ by dsimp only; rw [integral_const_mul])) (ae_of_all _ fun v ↦ ?_)
  have hbd := integral_mul_norm_sub_rpow_neg_le hγ hf0 hf.integrable hf_L2 v
  rw [hf.1] at hbd
  have hnn_int : 0 ≤ ∫ w : E3, f w * ‖v - w‖ ^ (-γ) :=
    integral_nonneg fun w ↦ mul_nonneg (hf0 w) (Real.rpow_nonneg (norm_nonneg (v - w)) _)
  rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (hf0 v) (pow_nonneg (norm_nonneg v) 4)) hnn_int)]
  exact (mul_le_mul_of_nonneg_left hbd
    (mul_nonneg (hf0 v) (pow_nonneg (norm_nonneg v) 4))).trans_eq (by ring)

/-- Product-space integrability of `p ↦ f p.1 * f p.2 * ‖p.1 - p.2‖ ^ (-γ) * ‖p.1‖ ^ 4`
for `γ ∈ [0, 1]`. -/
theorem integrable_landauFourthMomentKernel {γ : ℝ} (hγ : γ ∈ Icc (0 : ℝ) 1) {f : E3 → ℝ}
    (hf : IsNormalizedDensity f) (hf0 : ∀ v, 0 ≤ f v)
    (hf4 : Integrable (fun v ↦ ‖v‖ ^ 4 * f v) volume) (hf_L2 : MemLp f 2 volume) :
    Integrable (fun p : E3 × E3 ↦ f p.1 * f p.2 * ‖p.1 - p.2‖ ^ (-γ) * ‖p.1‖ ^ 4)
      (volume.prod volume) := by
  have hf_meas := hf.integrable.aestronglyMeasurable
  have hmeas_p : AEStronglyMeasurable
      (fun p : E3 × E3 ↦ f p.1 * f p.2 * ‖p.1 - p.2‖ ^ (-γ) * ‖p.1‖ ^ 4)
      (volume.prod volume) :=
    (((hf_meas.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).mul
      (hf_meas.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)).mul
      ((continuous_fst.sub continuous_snd).norm.measurable.pow_const (-γ)).aestronglyMeasurable).mul
      (continuous_fst.norm.aestronglyMeasurable.pow 4)
  rw [integrable_prod_iff hmeas_p]
  refine ⟨ae_of_all _ fun v ↦ ((integrable_mul_norm_sub_rpow_neg hγ hf.integrable hf_L2 v).const_mul
    (f v * ‖v‖ ^ 4)).congr (ae_of_all _ fun w ↦ by dsimp only; ring),
    (integrable_norm_pow_four_mul_integral_rpow_neg hγ hf hf0 hf4 hf_L2).congr
      (ae_of_all _ fun v ↦ ?_)⟩
  dsimp only
  simp_rw [show (fun w : E3 ↦ ‖f v * f w * ‖v - w‖ ^ (-γ) * ‖v‖ ^ 4‖) =
      fun w ↦ (f v * ‖v‖ ^ 4) * (f w * ‖v - w‖ ^ (-γ)) by
    funext w
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (hf0 v) (hf0 w))
      (Real.rpow_nonneg (norm_nonneg (v - w)) _)) (pow_nonneg (norm_nonneg v) 4))]
    ring]
  rw [integral_const_mul]

/-- Estimate `\eqref{aa2}`:
`s_γ(f) ≤ (∫ v, ‖v‖⁴ * f v) * (1 + 2 √π ‖f‖_{L²(ℝ³)})` for `γ ∈ [0, 1]`. -/
theorem landauFourthMomentKernel_le {γ : ℝ} (hγ : γ ∈ Icc (0 : ℝ) 1) {f : E3 → ℝ}
    (hf : IsNormalizedDensity f) (hf0 : ∀ v, 0 ≤ f v)
    (hf4 : Integrable (fun v ↦ ‖v‖ ^ 4 * f v) volume) (hf_L2 : MemLp f 2 volume) :
    landauFourthMomentKernel γ f ≤
      (∫ v, ‖v‖ ^ 4 * f v) * (1 + 2 * √Real.pi * (eLpNorm f 2 volume).toReal) := by
  rw [landauFourthMomentKernel_def,
    integral_prod _ (integrable_landauFourthMomentKernel hγ hf hf0 hf4 hf_L2),
    show (fun v : E3 ↦ ∫ w : E3, f v * f w * ‖v - w‖ ^ (-γ) * ‖v‖ ^ 4) =
        fun v ↦ (f v * ‖v‖ ^ 4) * ∫ w : E3, f w * ‖v - w‖ ^ (-γ) by
      funext v; rw [show (fun w : E3 ↦ f v * f w * ‖v - w‖ ^ (-γ) * ‖v‖ ^ 4) =
        fun w ↦ (f v * ‖v‖ ^ 4) * (f w * ‖v - w‖ ^ (-γ)) by funext w; ring, integral_const_mul],
    ← integral_mul_const]
  refine integral_mono (integrable_norm_pow_four_mul_integral_rpow_neg hγ hf hf0 hf4 hf_L2)
    (hf4.mul_const _) fun v ↦ ?_
  have hbd := integral_mul_norm_sub_rpow_neg_le hγ hf0 hf.integrable hf_L2 v
  rw [hf.1] at hbd
  exact (mul_le_mul_of_nonneg_left hbd
    (mul_nonneg (hf0 v) (pow_nonneg (norm_nonneg v) 4))).trans_eq (by ring)

end KernelFunctionals

/-! ### 2. Moment-Integrated Cross-Term Identities (`\eqref{prin1}`, `\eqref{prin2}`,
`\eqref{prin2bis}`) -/

section CrossTermMoments

private lemma aem_coord_grad (f : E3 → ℝ) (l : Fin 3) :
    AEStronglyMeasurable (fun w : E3 ↦ ∇ f w l) volume :=
  ((EuclideanSpace.proj (𝕜 := ℝ) l).continuous.measurable.comp
    (TauCeti.measurable_gradient f)).aestronglyMeasurable

private lemma grad_coord_eq_fderiv (g : E3 → ℝ) (w : E3) (j : Fin 3) :
    ∇ g w j = fderiv ℝ g w (EuclideanSpace.single j 1) := by
  rw [← inner_gradient_left, EuclideanSpace.inner_single_right, one_mul,
    starRingEnd_apply, star_trivial]

private lemma integrable_coord_grad_of_norm {f : E3 → ℝ}
    (hd : Integrable (fun w ↦ ‖∇ f w‖) volume) (l : Fin 3) :
    Integrable (fun w ↦ ∇ f w l) volume :=
  hd.mono' (aem_coord_grad f l) (ae_of_all _ fun w ↦ PiLp.norm_apply_le (∇ f w) l)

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
    · linarith [pow_le_one₀ (norm_nonneg w) h1 (n := k), pow_nonneg (norm_nonneg w) 3]
    · linarith [pow_le_pow_right₀ h1.le hk]
  linarith [mul_le_mul_of_nonneg_right hwk (norm_nonneg (∇ f w))]

private lemma integrable_coord_mul_grad {f : E3 → ℝ}
    (hvd : Integrable (fun w ↦ ‖w‖ * ‖∇ f w‖) volume) (k l : Fin 3) :
    Integrable (fun w ↦ w k * ∇ f w l) volume :=
  hvd.mono' ((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.aestronglyMeasurable.mul
    (aem_coord_grad f l)) (ae_of_all _ fun w ↦ by
      rw [Real.norm_eq_abs, abs_mul, ← Real.norm_eq_abs, ← Real.norm_eq_abs]
      exact mul_le_mul (PiLp.norm_apply_le w k) (PiLp.norm_apply_le (∇ f w) l)
        (norm_nonneg _) (norm_nonneg _))

private lemma integrable_coord_sq_mul_grad {f : E3 → ℝ}
    (hv2d : Integrable (fun w ↦ ‖w‖ ^ 2 * ‖∇ f w‖) volume) (a b c : Fin 3) :
    Integrable (fun w ↦ w a * w b * ∇ f w c) volume :=
  hv2d.mono' ((((EuclideanSpace.proj (𝕜 := ℝ) a).continuous.aestronglyMeasurable.mul
    (EuclideanSpace.proj (𝕜 := ℝ) b).continuous.aestronglyMeasurable).mul
    (aem_coord_grad f c))) (ae_of_all _ fun w ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, ← Real.norm_eq_abs, ← Real.norm_eq_abs,
        ← Real.norm_eq_abs, show ‖w‖ ^ 2 * ‖∇ f w‖ = (‖w‖ * ‖w‖) * ‖∇ f w‖ by ring]
      exact mul_le_mul (mul_le_mul (PiLp.norm_apply_le w a) (PiLp.norm_apply_le w b)
        (norm_nonneg _) (norm_nonneg _)) (PiLp.norm_apply_le (∇ f w) c) (norm_nonneg _)
        (mul_nonneg (norm_nonneg w) (norm_nonneg w)))

private lemma grad_coord_proj (k l : Fin 3) (w : E3) :
    ∇ (fun u : E3 ↦ u k) w l = if l = k then 1 else 0 := by
  have h : (fun u : E3 ↦ u k) = (EuclideanSpace.proj (𝕜 := ℝ) k : E3 →L[ℝ] ℝ) := rfl
  rw [grad_coord_eq_fderiv, h, ContinuousLinearMap.fderiv, EuclideanSpace.coe_proj]
  simp [PiLp.single_apply, eq_comm]

private lemma integral_coord_mul_grad_eq_neg_delta {f : E3 → ℝ}
    (hf : IsNormalizedDensity f) (hf0 : ∀ w, 0 ≤ f w) (hf_cd : ContDiff ℝ 1 f)
    (hvd : Integrable (fun w ↦ ‖w‖ * ‖∇ f w‖) volume) (k l : Fin 3) :
    ∫ w, w k * ∇ f w l = if l = k then -1 else 0 := by
  have hdφf : Integrable (fun w : E3 ↦ ∇ (fun u : E3 ↦ u k) w l * f w) volume := by
    simp_rw [grad_coord_proj]; split_ifs with hlk
    · simpa [hlk] using hf.integrable
    · simp
  rw [integral_mul_coord_grad_eq_neg (φ := fun u : E3 ↦ u k)
    (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff hf_cd l
    (hf.integrable_coord_mul hf0 k) hdφf (integrable_coord_mul_grad hvd k l)]
  simp_rw [grad_coord_proj]; split_ifs <;> simp [hf.1]

private lemma integral_coord_sq_mul_grad_of_ne {f : E3 → ℝ}
    (hf : IsNormalizedDensity f) (hf0 : ∀ w, 0 ≤ f w) (hf_cd : ContDiff ℝ 1 f)
    (hv2d : Integrable (fun w ↦ ‖w‖ ^ 2 * ‖∇ f w‖) volume) {i j : Fin 3} (hij : i ≠ j) :
    ∫ w, (w i) ^ 2 * ∇ f w j = 0 := by
  have hdφ : ∀ w : E3, ∇ (fun u : E3 ↦ (u i) ^ 2) w j = 0 := fun w ↦ by
    rw [grad_coord_eq_fderiv]
    change (fderiv ℝ (fun u : E3 ↦ (EuclideanSpace.proj (𝕜 := ℝ) i u) ^ 2) w)
      (EuclideanSpace.single j 1) = 0
    rw [(((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt (x := w)).pow 2).fderiv]; simp [hij]
  rw [integral_mul_coord_grad_eq_neg (φ := fun u : E3 ↦ (u i) ^ 2)
    ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.pow 2) hf_cd j
    ((hf.integrable_coord_mul_coord hf0 i i).congr (ae_of_all _ fun w ↦ by dsimp only; ring))
    (by simp_rw [hdφ, zero_mul]; exact integrable_zero E3 ℝ volume)
    ((integrable_coord_sq_mul_grad hv2d i i j).congr (ae_of_all _ fun w ↦ by dsimp only; ring))]
  simp [hdφ]

private lemma integral_coord_mul_coord_mul_grad_of_ne {f : E3 → ℝ}
    (hf : IsNormalizedDensity f) (hf0 : ∀ w, 0 ≤ f w) (hf_cd : ContDiff ℝ 1 f)
    (hv2d : Integrable (fun w ↦ ‖w‖ ^ 2 * ‖∇ f w‖) volume) {i j : Fin 3} (hij : i ≠ j) :
    ∫ w, w i * w j * ∇ f w i = 0 := by
  have hdφ : ∀ w : E3, ∇ (fun u : E3 ↦ u i * u j) w i = w j := fun w ↦ by
    rw [grad_coord_eq_fderiv]
    change (fderiv ℝ (⇑(EuclideanSpace.proj (𝕜 := ℝ) i) * ⇑(EuclideanSpace.proj (𝕜 := ℝ) j)) w)
      (EuclideanSpace.single i 1) = w j
    rw [(((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt (x := w)).mul
      ((EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt (x := w))).fderiv]; simp [hij.symm]
  rw [integral_mul_coord_grad_eq_neg (φ := fun u : E3 ↦ u i * u j)
    ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.mul (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff)
    hf_cd i
    ((hf.integrable_coord_mul_coord hf0 i j).congr (ae_of_all _ fun w ↦ by dsimp only; ring))
    (by simp_rw [hdφ]; exact hf.integrable_coord_mul hf0 j)
    (integrable_coord_sq_mul_grad hv2d i j i)]
  simp_rw [hdφ]; rw [hf.integral_coord_eq_zero hf0 j, neg_zero]

/-- Identity `\eqref{prin1}`: for `i ≠ j` and `f > 0`,
`v_i (∂_j f / f)(v) - v_j (∂_i f / f)(v) = ∫ w, f(w) * q_{i,j}^f(v, w)`. -/
theorem integral_mul_landauCrossTerm {f : E3 → ℝ}
    (hf : IsNormalizedDensity f) (hf_pos : ∀ w, 0 < f w) (hf_cd : ContDiff ℝ 1 f)
    (hd : Integrable (fun w ↦ ‖∇ f w‖) volume)
    (hv3d : Integrable (fun w ↦ ‖w‖ ^ 3 * ‖∇ f w‖) volume)
    {i j : Fin 3} (hij : i ≠ j) (v : E3) :
    v i * (∇ f v j / f v) - v j * (∇ f v i / f v) =
      ∫ w, f w * landauCrossTerm f i j v w := by
  have hf0 : ∀ w, 0 ≤ f w := fun w ↦ (hf_pos w).le
  have hvd : Integrable (fun w ↦ ‖w‖ * ‖∇ f w‖) volume := by
    simpa using integrable_norm_pow_mul_grad hd hv3d 1 (by decide)
  let c₀ : ℝ := v i * (∇ f v j / f v) - v j * (∇ f v i / f v)
  have h0 : Integrable (fun w : E3 ↦ c₀ * f w) volume := hf.integrable.const_mul c₀
  have h1 : Integrable (fun w : E3 ↦
      -(∇ f v j / f v) * (w i * f w) + (∇ f v i / f v) * (w j * f w)) volume :=
    ((hf.integrable_coord_mul hf0 i).const_mul (-(∇ f v j / f v))).add
      ((hf.integrable_coord_mul hf0 j).const_mul (∇ f v i / f v))
  have h2 : Integrable (fun w : E3 ↦ (-v i) * ∇ f w j + v j * ∇ f w i) volume :=
    ((integrable_coord_grad_of_norm hd j).const_mul (-v i)).add
      ((integrable_coord_grad_of_norm hd i).const_mul (v j))
  have h3 : Integrable (fun w : E3 ↦ w i * ∇ f w j - w j * ∇ f w i) volume :=
    (integrable_coord_mul_grad hvd i j).sub (integrable_coord_mul_grad hvd j i)
  have h0_eq : ∫ w : E3, c₀ * f w = c₀ := by rw [integral_const_mul, hf.1, mul_one]
  have h1_eq : ∫ w : E3, (-(∇ f v j / f v) * (w i * f w) + (∇ f v i / f v) * (w j * f w)) = 0 := by
    rw [integral_add ((hf.integrable_coord_mul hf0 i).const_mul _)
      ((hf.integrable_coord_mul hf0 j).const_mul _),
      integral_const_mul, integral_const_mul, hf.integral_coord_eq_zero hf0 i,
      hf.integral_coord_eq_zero hf0 j]; ring
  have h2_eq : ∫ w : E3, ((-v i) * ∇ f w j + v j * ∇ f w i) = 0 := by
    rw [integral_add ((integrable_coord_grad_of_norm hd j).const_mul _)
      ((integrable_coord_grad_of_norm hd i).const_mul _),
      integral_const_mul, integral_const_mul,
      integral_coord_grad_eq_zero hf_cd hf.integrable j (integrable_coord_grad_of_norm hd j),
      integral_coord_grad_eq_zero hf_cd hf.integrable i (integrable_coord_grad_of_norm hd i)]; ring
  have h3_eq : ∫ w : E3, (w i * ∇ f w j - w j * ∇ f w i) = 0 := by
    rw [integral_sub (integrable_coord_mul_grad hvd i j) (integrable_coord_mul_grad hvd j i),
      integral_coord_mul_grad_eq_neg_delta hf hf0 hf_cd hvd i j,
      integral_coord_mul_grad_eq_neg_delta hf hf0 hf_cd hvd j i]
    simp [hij, hij.symm]
  rw [show (fun w : E3 ↦ f w * landauCrossTerm f i j v w) =
      fun w ↦ c₀ * f w + (-(∇ f v j / f v) * (w i * f w) + (∇ f v i / f v) * (w j * f w)) +
        ((-v i) * ∇ f w j + v j * ∇ f w i) + (w i * ∇ f w j - w j * ∇ f w i) by
      funext w; rw [landauCrossTerm_def]; dsimp only [c₀]; field_simp [(hf_pos w).ne']; ring]
  have h01 : Integrable (fun w : E3 ↦ c₀ * f w +
      (-(∇ f v j / f v) * (w i * f w) + (∇ f v i / f v) * (w j * f w))) volume := h0.add h1
  have h012 : Integrable (fun w : E3 ↦ c₀ * f w +
      (-(∇ f v j / f v) * (w i * f w) + (∇ f v i / f v) * (w j * f w)) +
      ((-v i) * ∇ f w j + v j * ∇ f w i)) volume := h01.add h2
  rw [integral_add h012 h3, integral_add h01 h2, integral_add h0 h1, h0_eq, h1_eq, h2_eq, h3_eq]
  ring

/-- Identities `\eqref{prin2}` and `\eqref{prin2bis}`: for `i ≠ j`, `f > 0`, and vanishing
off-diagonal covariance `∫ w, f(w) * w_i * w_j = 0`,
`I_i(f) * (∂_j f / f(v) + v_j) = (I_i(f) - 1) * v_j - ∫ w, w_i * f(w) * q_{i,j}^f(v, w)`. -/
theorem integral_coord_mul_landauCrossTerm {f : E3 → ℝ}
    (hf : IsNormalizedDensity f) (hf_pos : ∀ w, 0 < f w) (hf_cd : ContDiff ℝ 1 f)
    (hoff : ∀ a b : Fin 3, a ≠ b → ∫ w, f w * w a * w b = 0)
    (hd : Integrable (fun w ↦ ‖∇ f w‖) volume)
    (hv3d : Integrable (fun w ↦ ‖w‖ ^ 3 * ‖∇ f w‖) volume)
    {i j : Fin 3} (hij : i ≠ j) (v : E3) :
    dirTemp f i * (∇ f v j / f v + v j) =
      (dirTemp f i - 1) * v j - ∫ w, w i * f w * landauCrossTerm f i j v w := by
  have hf0 : ∀ w, 0 ≤ f w := fun w ↦ (hf_pos w).le
  have hvd : Integrable (fun w ↦ ‖w‖ * ‖∇ f w‖) volume := by
    simpa using integrable_norm_pow_mul_grad hd hv3d 1 (by decide)
  have hv2d := integrable_norm_pow_mul_grad hd hv3d 2 (by decide)
  let c₀ : ℝ := v i * (∇ f v j / f v) - v j * (∇ f v i / f v)
  let c₁ : ℝ := -(∇ f v j / f v)
  let c₂ : ℝ := ∇ f v i / f v
  have hi2 : Integrable (fun w : E3 ↦ f w * (w i) ^ 2) volume :=
    (hf.integrable_coord_mul_coord hf0 i i).congr (ae_of_all _ fun w ↦ by dsimp only; ring)
  have hwi2d : Integrable (fun w : E3 ↦ (w i) ^ 2 * ∇ f w j) volume :=
    (integrable_coord_sq_mul_grad hv2d i i j).congr (ae_of_all _ fun w ↦ by dsimp only; ring)
  have h0 : Integrable (fun w : E3 ↦ c₀ * (w i * f w) + c₁ * (f w * (w i) ^ 2)) volume :=
    ((hf.integrable_coord_mul hf0 i).const_mul c₀).add (hi2.const_mul c₁)
  have h1 : Integrable (fun w : E3 ↦ c₂ * (f w * w i * w j)) volume :=
    (hf.integrable_coord_mul_coord hf0 i j).const_mul c₂
  have h2 : Integrable (fun w : E3 ↦ (-v i) * (w i * ∇ f w j) + v j * (w i * ∇ f w i)) volume :=
    ((integrable_coord_mul_grad hvd i j).const_mul (-v i)).add
      ((integrable_coord_mul_grad hvd i i).const_mul (v j))
  have h3 : Integrable (fun w : E3 ↦ (w i) ^ 2 * ∇ f w j - w i * w j * ∇ f w i) volume :=
    hwi2d.sub (integrable_coord_sq_mul_grad hv2d i j i)
  have h0_eq : ∫ w : E3, (c₀ * (w i * f w) + c₁ * (f w * (w i) ^ 2)) = c₁ * dirTemp f i := by
    rw [integral_add ((hf.integrable_coord_mul hf0 i).const_mul c₀) (hi2.const_mul c₁),
      integral_const_mul, integral_const_mul, hf.integral_coord_eq_zero hf0 i, ← dirTemp_def]; ring
  have h1_eq : ∫ w : E3, c₂ * (f w * w i * w j) = 0 := by
    rw [integral_const_mul, hoff i j hij, mul_zero]
  have h2_eq : ∫ w : E3, ((-v i) * (w i * ∇ f w j) + v j * (w i * ∇ f w i)) = -v j := by
    rw [integral_add ((integrable_coord_mul_grad hvd i j).const_mul _)
      ((integrable_coord_mul_grad hvd i i).const_mul _),
      integral_const_mul, integral_const_mul,
      integral_coord_mul_grad_eq_neg_delta hf hf0 hf_cd hvd i j,
      integral_coord_mul_grad_eq_neg_delta hf hf0 hf_cd hvd i i]
    simp [hij.symm]
  have h3_eq : ∫ w : E3, ((w i) ^ 2 * ∇ f w j - w i * w j * ∇ f w i) = 0 := by
    rw [integral_sub hwi2d (integrable_coord_sq_mul_grad hv2d i j i),
      integral_coord_sq_mul_grad_of_ne hf hf0 hf_cd hv2d hij,
      integral_coord_mul_coord_mul_grad_of_ne hf hf0 hf_cd hv2d hij, sub_zero]
  have hint_eq : ∫ w, w i * f w * landauCrossTerm f i j v w =
      -dirTemp f i * (∇ f v j / f v) - v j := by
    rw [show (fun w : E3 ↦ w i * f w * landauCrossTerm f i j v w) =
        fun w ↦ (c₀ * (w i * f w) + c₁ * (f w * (w i) ^ 2)) + c₂ * (f w * w i * w j) +
          ((-v i) * (w i * ∇ f w j) + v j * (w i * ∇ f w i)) +
          ((w i) ^ 2 * ∇ f w j - w i * w j * ∇ f w i) by
        funext w; rw [landauCrossTerm_def]; dsimp only [c₀, c₁, c₂]
        field_simp [(hf_pos w).ne']; ring]
    have h01 : Integrable (fun w : E3 ↦ (c₀ * (w i * f w) + c₁ * (f w * (w i) ^ 2)) +
        c₂ * (f w * w i * w j)) volume := h0.add h1
    have h012 : Integrable (fun w : E3 ↦ (c₀ * (w i * f w) + c₁ * (f w * (w i) ^ 2)) +
        c₂ * (f w * w i * w j) +
        ((-v i) * (w i * ∇ f w j) + v j * (w i * ∇ f w i))) volume := h01.add h2
    rw [integral_add h012 h3, integral_add h01 h2, integral_add h0 h1,
      h0_eq, h1_eq, h2_eq, h3_eq]
    dsimp only [c₁]; ring
  rw [hint_eq]; ring

end CrossTermMoments

/-! ### 3. Directional Temperature Difference and Threshold Coercivity (`\eqref{uti}`,
`\eqref{aa1}`) -/

section CoercivityEstimates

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

private lemma aestronglyMeasurable_landauCrossTerm {f : E3 → ℝ}
    (hf_meas : AEStronglyMeasurable f volume) (i j : Fin 3) :
    AEStronglyMeasurable (fun p : E3 × E3 ↦ landauCrossTerm f i j p.1 p.2)
      (volume.prod volume) := by
  have hf1 := hf_meas.comp_quasiMeasurePreserving
    (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure E3)) (ν := (volume : Measure E3)))
  have hf2 := hf_meas.comp_quasiMeasurePreserving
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
  simp_rw [landauCrossTerm_def]
  exact (((hp1 i).sub (hp2 i)).mul
      (((hgr1 j).aemeasurable.div hf1.aemeasurable).aestronglyMeasurable.sub
        ((hgr2 j).aemeasurable.div hf2.aemeasurable).aestronglyMeasurable)).sub
    (((hp1 j).sub (hp2 j)).mul
      (((hgr1 i).aemeasurable.div hf1.aemeasurable).aestronglyMeasurable.sub
        ((hgr2 i).aemeasurable.div hf2.aemeasurable).aestronglyMeasurable))

private lemma sq_integral_mul_le_of_rpow_split {α : Type*} [MeasurableSpace α]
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

private lemma crossTerm_prod_cs {γ : ℝ} (hγ : γ ∈ Icc (0 : ℝ) 1)
    {f : E3 → ℝ} (hf : IsNormalizedDensity f) (hf0 : ∀ v, 0 ≤ f v)
    (hf4 : Integrable (fun v ↦ ‖v‖ ^ 4 * f v) volume) (hf_L2 : MemLp f 2 volume)
    (hdiss_int : Integrable (landauDissipationIntegrand γ f) (volume.prod volume))
    {i j : Fin 3} (hij : i ≠ j) :
    Integrable (fun p : E3 × E3 ↦ f p.1 * f p.2 * p.1 i * p.1 j * landauCrossTerm f i j p.1 p.2)
      (volume.prod volume) ∧
      |∫ p, f p.1 * f p.2 * p.1 i * p.1 j * landauCrossTerm f i j p.1 p.2
          ∂(volume.prod volume)| ≤
        (2 * landauDissipation γ f) ^ (1 / (2 : ℝ)) *
          ((1 / 3 : ℝ) * landauFourthMomentKernel γ f) ^ (1 / (2 : ℝ)) := by
  have hf_meas := hf.integrable.aestronglyMeasurable
  have hf1 := hf_meas.comp_quasiMeasurePreserving
    (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure E3)) (ν := (volume : Measure E3)))
  have hf2 := hf_meas.comp_quasiMeasurePreserving
    (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure E3)) (ν := (volume : Measure E3)))
  have hint_s := integrable_landauFourthMomentKernel hγ hf hf0 hf4 hf_L2
  have hB_meas : AEStronglyMeasurable (fun p : E3 × E3 ↦ p.1 i * p.1 j) (volume.prod volume) :=
    (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_fst).mul
      ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp continuous_fst)).aestronglyMeasurable
  have hB_pt : ∀ p : E3 × E3,
      (f p.1 * f p.2) * ‖p.1 - p.2‖ ^ (-γ) * (p.1 i * p.1 j) ^ 2 ≤
        (1 / 3 : ℝ) * (f p.1 * f p.2 * ‖p.1 - p.2‖ ^ (-γ) * ‖p.1‖ ^ 4) := fun p ↦ by
    have hpre_nn : 0 ≤ f p.1 * f p.2 * ‖p.1 - p.2‖ ^ (-γ) :=
      mul_nonneg (mul_nonneg (hf0 p.1) (hf0 p.2))
        (Real.rpow_nonneg (norm_nonneg (p.1 - p.2)) (-γ))
    rw [mul_pow]
    calc f p.1 * f p.2 * ‖p.1 - p.2‖ ^ (-γ) * ((p.1 i) ^ 2 * (p.1 j) ^ 2)
        ≤ f p.1 * f p.2 * ‖p.1 - p.2‖ ^ (-γ) * ((1 / 3 : ℝ) * ‖p.1‖ ^ 4) :=
          mul_le_mul_of_nonneg_left (coord_sq_mul_coord_sq_le_third_norm_pow_four p.1 hij) hpre_nn
      _ = (1 / 3 : ℝ) * (f p.1 * f p.2 * ‖p.1 - p.2‖ ^ (-γ) * ‖p.1‖ ^ 4) := by ring
  have hint_B : Integrable (fun p : E3 × E3 ↦
      (f p.1 * f p.2) * ‖p.1 - p.2‖ ^ (-γ) * (p.1 i * p.1 j) ^ 2) (volume.prod volume) := by
    refine (hint_s.const_mul (1 / 3 : ℝ)).mono'
      (((hf1.mul hf2).mul ((continuous_fst.sub continuous_snd).norm.measurable.pow_const
        (-γ)).aestronglyMeasurable).mul (hB_meas.pow 2)) (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (hf0 p.1) (hf0 p.2))
      (Real.rpow_nonneg (norm_nonneg (p.1 - p.2)) _)) (sq_nonneg _))]
    exact hB_pt p
  obtain ⟨hint_raw, hcs_raw⟩ := sq_integral_mul_le_of_rpow_split (hf1.mul hf2)
    (fun p ↦ mul_nonneg (hf0 p.1) (hf0 p.2))
    (continuous_fst.sub continuous_snd).norm.aestronglyMeasurable (fun _ ↦ norm_nonneg _)
    (fun p hq ↦ norm_pos_iff.mpr fun hsub ↦ hq (by
      rw [sub_eq_zero.mp hsub, landauCrossTerm_def]; ring))
    (aestronglyMeasurable_landauCrossTerm hf_meas i j) hB_meas
    (integrable_landauCrossTerm_sq hγ.1 hf_meas hf0 hdiss_int hij) hint_B
  dsimp only [Function.comp_apply, Pi.mul_apply, Pi.sub_apply] at hint_raw hcs_raw
  rw [show (fun p : E3 × E3 ↦ f p.1 * f p.2 * p.1 i * p.1 j * landauCrossTerm f i j p.1 p.2) =
      fun p ↦ (f p.1 * f p.2) * landauCrossTerm f i j p.1 p.2 * (p.1 i * p.1 j) by funext p; ring]
  refine ⟨hint_raw, hcs_raw.trans ?_⟩
  have h1_le := integral_landauCrossTerm_sq_le hγ.1 hf_meas hf0 hdiss_int hij
  have h2_le : ∫ p, (f p.1 * f p.2) * ‖p.1 - p.2‖ ^ (-γ) * (p.1 i * p.1 j) ^ 2
      ∂(volume.prod volume) ≤ (1 / 3 : ℝ) * landauFourthMomentKernel γ f := by
    rw [landauFourthMomentKernel_def, ← integral_const_mul]
    exact integral_mono hint_B (hint_s.const_mul (1 / 3 : ℝ)) hB_pt
  have h1_nn : 0 ≤ ∫ x : E3 × E3, f x.1 * f x.2 * ‖x.1 - x.2‖ ^ γ *
      landauCrossTerm f i j x.1 x.2 ^ 2 ∂volume.prod volume :=
    integral_nonneg fun x ↦ mul_nonneg (mul_nonneg (mul_nonneg (hf0 x.1) (hf0 x.2))
      (Real.rpow_nonneg (norm_nonneg (x.1 - x.2)) _)) (sq_nonneg _)
  have h2_nn : 0 ≤ ∫ x : E3 × E3, f x.1 * f x.2 * ‖x.1 - x.2‖ ^ (-γ) *
      (x.1 i * x.1 j) ^ 2 ∂volume.prod volume :=
    integral_nonneg fun x ↦ mul_nonneg (mul_nonneg (mul_nonneg (hf0 x.1) (hf0 x.2))
      (Real.rpow_nonneg (norm_nonneg (x.1 - x.2)) _)) (sq_nonneg _)
  exact mul_le_mul (Real.rpow_le_rpow h1_nn h1_le (by positivity))
    (Real.rpow_le_rpow h2_nn h2_le (by positivity)) (Real.rpow_nonneg h2_nn _)
    (Real.rpow_nonneg (mul_nonneg (by positivity) (landauDissipation_nonneg (γ := γ) hf0)) _)

/-- Double-integral identity for directional temperature differences:
`I_j(f) - I_i(f) = ∬ f(v) * f(w) * v_i * v_j * q_{i,j}^f(v, w) dv dw` for `i ≠ j`. -/
theorem dirTemp_sub_eq_double_integral {γ : ℝ} (hγ : γ ∈ Icc (0 : ℝ) 1) {f : E3 → ℝ}
    (hf : IsNormalizedDensity f) (hf_pos : ∀ v, 0 < f v) (hf_cd : ContDiff ℝ 1 f)
    (hf4 : Integrable (fun v ↦ ‖v‖ ^ 4 * f v) volume) (hf_L2 : MemLp f 2 volume)
    (hd : Integrable (fun v ↦ ‖∇ f v‖) volume)
    (hv3d : Integrable (fun v ↦ ‖v‖ ^ 3 * ‖∇ f v‖) volume)
    (hdiss_int : Integrable (landauDissipationIntegrand γ f) (volume.prod volume))
    {i j : Fin 3} (hij : i ≠ j) :
    dirTemp f j - dirTemp f i =
      ∫ p, f p.1 * f p.2 * p.1 i * p.1 j * landauCrossTerm f i j p.1 p.2
        ∂(volume.prod volume) := by
  have hf0 : ∀ v, 0 ≤ f v := fun v ↦ (hf_pos v).le
  have hint_prod := (crossTerm_prod_cs hγ hf hf0 hf4 hf_L2 hdiss_int hij).1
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
      fun v ↦ ∫ w, f v * f w * v i * v j * landauCrossTerm f i j v w := funext fun v ↦ by
    have hpt : (v i) ^ 2 * v j * ∇ f v j - v i * (v j) ^ 2 * ∇ f v i =
        (f v * v i * v j) * (v i * (∇ f v j / f v) - v j * (∇ f v i / f v)) := by
      field_simp [(hf_pos v).ne']
    rw [hpt, integral_mul_landauCrossTerm hf hf_pos hf_cd hd hv3d hij v, ← integral_const_mul]
    congr 1; funext w; ring
  rw [← hrhs_diff, ← hang_eq, hlhs_cross, ← integral_prod _ hint_prod]

/-- Directional temperature difference bound:
`|I_j(f) - I_i(f)| ≤ √(2 / 3) * D_γ(f)^(1 / 2) * s_γ(f)^(1 / 2)` for `i ≠ j`. -/
theorem abs_dirTemp_sub_le {γ : ℝ} (hγ : γ ∈ Icc (0 : ℝ) 1) {f : E3 → ℝ}
    (hf : IsNormalizedDensity f) (hf_pos : ∀ v, 0 < f v) (hf_cd : ContDiff ℝ 1 f)
    (hf4 : Integrable (fun v ↦ ‖v‖ ^ 4 * f v) volume) (hf_L2 : MemLp f 2 volume)
    (hd : Integrable (fun v ↦ ‖∇ f v‖) volume)
    (hv3d : Integrable (fun v ↦ ‖v‖ ^ 3 * ‖∇ f v‖) volume)
    (hdiss_int : Integrable (landauDissipationIntegrand γ f) (volume.prod volume))
    {i j : Fin 3} (hij : i ≠ j) :
    |dirTemp f j - dirTemp f i| ≤
      √(2 / 3) * (landauDissipation γ f) ^ (1 / 2 : ℝ) *
        (landauFourthMomentKernel γ f) ^ (1 / 2 : ℝ) := by
  have hf0 : ∀ v, 0 ≤ f v := fun v ↦ (hf_pos v).le
  rw [dirTemp_sub_eq_double_integral hγ hf hf_pos hf_cd hf4 hf_L2 hd hv3d hdiss_int hij]
  refine (crossTerm_prod_cs hγ hf hf0 hf4 hf_L2 hdiss_int hij).2.trans_eq ?_
  rw [Real.mul_rpow (by positivity) (landauDissipation_nonneg (γ := γ) hf0),
    Real.mul_rpow (by positivity) (landauFourthMomentKernel_nonneg (γ := γ) hf0)]
  simp_rw [← Real.sqrt_eq_rpow]
  calc (√2 * √(landauDissipation γ f)) * (√(1 / 3 : ℝ) * √(landauFourthMomentKernel γ f))
      = (√2 * √(1 / 3 : ℝ)) * √(landauDissipation γ f) * √(landauFourthMomentKernel γ f) := by ring
    _ = √(2 / 3) * √(landauDissipation γ f) * √(landauFourthMomentKernel γ f) := by
          rw [← Real.sqrt_mul (by positivity)]; norm_num

/-- Deviation bound for each directional temperature:
`(I_i(f) - 1)² ≤ (8 / 27) * D_γ(f) * s_γ(f)`. -/
theorem dirTemp_sub_one_sq_le {γ : ℝ} (hγ : γ ∈ Icc (0 : ℝ) 1) {f : E3 → ℝ}
    (hf : IsNormalizedDensity f) (hf_pos : ∀ v, 0 < f v) (hf_cd : ContDiff ℝ 1 f)
    (hf4 : Integrable (fun v ↦ ‖v‖ ^ 4 * f v) volume) (hf_L2 : MemLp f 2 volume)
    (hd : Integrable (fun v ↦ ‖∇ f v‖) volume)
    (hv3d : Integrable (fun v ↦ ‖v‖ ^ 3 * ‖∇ f v‖) volume)
    (hdiss_int : Integrable (landauDissipationIntegrand γ f) (volume.prod volume))
    (i : Fin 3) :
    (dirTemp f i - 1) ^ 2 ≤
      (8 / 27 : ℝ) * landauDissipation γ f * landauFourthMomentKernel γ f := by
  have hf0 : ∀ v, 0 ≤ f v := fun v ↦ (hf_pos v).le
  have hD_nn := landauDissipation_nonneg (γ := γ) hf0
  have hs_nn := landauFourthMomentKernel_nonneg (γ := γ) hf0
  have hsum : dirTemp f i + dirTemp f (i + 1) + dirTemp f (i + 2) = 3 := by
    have h3 := sum_dirTemp_eq_three hf hf0
    simp only [Fin.sum_univ_three] at h3; fin_cases i <;> simp_all <;> linarith
  have hsq_le : ∀ {a b : Fin 3} (hne : a ≠ b),
      (dirTemp f a - dirTemp f b) ^ 2 ≤
        (2 / 3 : ℝ) * landauDissipation γ f * landauFourthMomentKernel γ f := by
    intro a b hne
    have habs := abs_dirTemp_sub_le hγ hf hf_pos hf_cd hf4 hf_L2 hd hv3d hdiss_int hne
    rw [show (dirTemp f a - dirTemp f b) ^ 2 = |dirTemp f b - dirTemp f a| ^ 2 by rw [sq_abs]; ring]
    refine (pow_le_pow_left₀ (abs_nonneg _) habs 2).trans_eq ?_
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    simp_rw [← Real.sqrt_eq_rpow]; rw [Real.sq_sqrt hD_nn, Real.sq_sqrt hs_nn]
  have h1 := hsq_le (by fin_cases i <;> decide : i ≠ i + 1)
  have h2 := hsq_le (by fin_cases i <;> decide : i ≠ i + 2)
  have hid : dirTemp f i - 1 =
      ((dirTemp f i - dirTemp f (i + 1)) + (dirTemp f i - dirTemp f (i + 2))) / 3 := by linarith
  rw [hid]
  nlinarith [sq_nonneg ((dirTemp f i - dirTemp f (i + 1)) - (dirTemp f i - dirTemp f (i + 2)))]

/-- Threshold coercivity: if `D_γ(f) * s_γ(f) ≤ 27 / 32`, then
`1 / 2 ≤ I_i(f)` for every coordinate `i : Fin 3`. -/
theorem half_le_dirTemp_of_le {γ : ℝ} (hγ : γ ∈ Icc (0 : ℝ) 1) {f : E3 → ℝ}
    (hf : IsNormalizedDensity f) (hf_pos : ∀ v, 0 < f v) (hf_cd : ContDiff ℝ 1 f)
    (hf4 : Integrable (fun v ↦ ‖v‖ ^ 4 * f v) volume) (hf_L2 : MemLp f 2 volume)
    (hd : Integrable (fun v ↦ ‖∇ f v‖) volume)
    (hv3d : Integrable (fun v ↦ ‖v‖ ^ 3 * ‖∇ f v‖) volume)
    (hdiss_int : Integrable (landauDissipationIntegrand γ f) (volume.prod volume))
    (hcond : landauDissipation γ f * landauFourthMomentKernel γ f ≤ 27 / 32)
    (i : Fin 3) :
    (1 / 2 : ℝ) ≤ dirTemp f i := by
  have hsq := dirTemp_sub_one_sq_le hγ hf hf_pos hf_cd hf4 hf_L2 hd hv3d hdiss_int i
  have habs : |dirTemp f i - 1| ≤ 1 / 2 := by
    nlinarith [sq_abs (dirTemp f i - 1), abs_nonneg (dirTemp f i - 1)]
  linarith [(abs_le.mp habs).1]

private lemma integrable_coord_relFisher_of_relFisher {f : E3 → ℝ}
    (hf_meas : AEStronglyMeasurable f volume) (hf0 : ∀ v, 0 ≤ f v)
    (hfisher : Integrable (fun v ↦ ‖(f v)⁻¹ • ∇ f v + v‖ ^ 2 * f v) volume) (j : Fin 3) :
    Integrable (fun v ↦ (∇ f v j / f v + v j) ^ 2 * f v) volume := by
  refine hfisher.mono' (((((aem_coord_grad f j).aemeasurable.div
    hf_meas.aemeasurable).aestronglyMeasurable.add
    (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.aestronglyMeasurable).pow 2).mul hf_meas)
    (ae_of_all _ fun v ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hf0 v))]
  refine mul_le_mul_of_nonneg_right ?_ (hf0 v)
  have hcoord : ∇ f v j / f v + v j = ((f v)⁻¹ • ∇ f v + v) j := by
    simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, inv_mul_eq_div]
  rw [hcoord, ← sq_abs, ← Real.norm_eq_abs]
  exact pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le _ j) 2

private lemma aestronglyMeasurable_landauCrossTerm_right {f : E3 → ℝ}
    (hf_meas : AEStronglyMeasurable f volume) (i j : Fin 3) (v : E3) :
    AEStronglyMeasurable (fun w : E3 ↦ landauCrossTerm f i j v w) volume := by
  have hwk : ∀ k : Fin 3, AEStronglyMeasurable (fun w : E3 ↦ w k) volume := fun k ↦
    (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.aestronglyMeasurable
  simp_rw [landauCrossTerm_def]
  exact ((aestronglyMeasurable_const.sub (hwk i)).mul
      (aestronglyMeasurable_const.sub
        ((aem_coord_grad f j).aemeasurable.div hf_meas.aemeasurable).aestronglyMeasurable)).sub
    ((aestronglyMeasurable_const.sub (hwk j)).mul
      (aestronglyMeasurable_const.sub
        ((aem_coord_grad f i).aemeasurable.div hf_meas.aemeasurable).aestronglyMeasurable))

/-- Coordinate Fisher-information estimate `\eqref{uti}` for `i ≠ j` under vanishing
off-diagonal covariance. -/
theorem integral_coord_relFisher_le {γ : ℝ} (hγ : γ ∈ Icc (0 : ℝ) 1) {f : E3 → ℝ}
    (hf : IsNormalizedDensity f) (hf_pos : ∀ v, 0 < f v) (hf_cd : ContDiff ℝ 1 f)
    (hoff : ∀ a b : Fin 3, a ≠ b → ∫ w, f w * w a * w b = 0)
    (hg_L2 : MemLp (fun v ↦ ‖v‖ ^ 2 * f v) 2 volume)
    (hd : Integrable (fun v ↦ ‖∇ f v‖) volume)
    (hv3d : Integrable (fun v ↦ ‖v‖ ^ 3 * ‖∇ f v‖) volume)
    (hfisher : Integrable (fun v ↦ ‖(f v)⁻¹ • ∇ f v + v‖ ^ 2 * f v) volume)
    (hdiss_int : Integrable (landauDissipationIntegrand γ f) (volume.prod volume))
    {i j : Fin 3} (hij : i ≠ j) :
    dirTemp f i ^ 2 * ∫ v, (∇ f v j / f v + v j) ^ 2 * f v ≤
      2 * (dirTemp f i - 1) ^ 2 * dirTemp f j +
        2 * (∫ p, f p.1 * f p.2 * ‖p.1 - p.2‖ ^ γ * landauCrossTerm f i j p.1 p.2 ^ 2
              ∂(volume.prod volume)) * landauSigmaSup γ f := by
  have hf0 : ∀ v, 0 ≤ f v := fun v ↦ (hf_pos v).le
  have hf_meas := hf.integrable.aestronglyMeasurable
  have hint_q := integrable_landauCrossTerm_sq hγ.1 hf_meas hf0 hdiss_int hij
  have hbdd := bddAbove_range_integral_mul_norm_sub_rpow_neg_mul_norm_sq hγ hf hf0 hg_L2
  have hint_vj2 : Integrable (fun v : E3 ↦ f v * (v j) ^ 2) volume :=
    (hf.integrable_coord_mul_coord hf0 j j).congr (ae_of_all _ fun v ↦ by dsimp only; ring)
  have hint_inner : Integrable
      (fun v : E3 ↦ f v * ∫ w, f w * ‖v - w‖ ^ γ * landauCrossTerm f i j v w ^ 2) volume := by
    refine ((integrable_prod_iff hint_q.aestronglyMeasurable).mp hint_q).2.congr
      (ae_of_all _ fun v ↦ ?_)
    dsimp only
    rw [show (fun w : E3 ↦ ‖f v * f w * ‖v - w‖ ^ γ * landauCrossTerm f i j v w ^ 2‖) =
        fun w ↦ f v * (f w * ‖v - w‖ ^ γ * landauCrossTerm f i j v w ^ 2) by
      funext w
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (hf0 v) (hf0 w))
        (Real.rpow_nonneg (norm_nonneg (v - w)) _)) (sq_nonneg _))]
      ring]
    rw [integral_const_mul]
  have hae_slice : ∀ᵐ v : E3 ∂volume,
      Integrable (fun w ↦ f w * ‖v - w‖ ^ γ * landauCrossTerm f i j v w ^ 2) volume := by
    filter_upwards [((integrable_prod_iff hint_q.aestronglyMeasurable).mp hint_q).1] with v hv
    refine (hv.const_mul (f v)⁻¹).congr (ae_of_all _ fun w ↦ ?_)
    dsimp only; field_simp [(hf_pos v).ne']
  have hae_pt : ∀ᵐ v : E3 ∂volume, dirTemp f i ^ 2 * ((∇ f v j / f v + v j) ^ 2 * f v) ≤
      2 * (dirTemp f i - 1) ^ 2 * (f v * (v j) ^ 2) +
        2 * landauSigmaSup γ f *
          (f v * ∫ w, f w * ‖v - w‖ ^ γ * landauCrossTerm f i j v w ^ 2) := by
    filter_upwards [hae_slice] with v ha₁_int
    have hprin := integral_coord_mul_landauCrossTerm hf hf_pos hf_cd hoff hd hv3d hij v
    have hwi_le : ∀ w : E3, (w i) ^ 2 ≤ ‖w‖ ^ 2 := fun w ↦ by
      rw [← sq_abs, ← Real.norm_eq_abs]
      exact pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le w i) 2
    have ha₂_int : Integrable (fun w ↦ f w * ‖v - w‖ ^ (-γ) * (w i) ^ 2) volume := by
      refine (integrable_mul_norm_sub_rpow_neg_mul_norm_sq hγ hf hg_L2 v).mono'
        ((hf_meas.mul ((continuous_const.sub continuous_id).norm.measurable.pow_const
          (-γ)).aestronglyMeasurable).mul
          ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.aestronglyMeasurable.pow 2))
        (ae_of_all _ fun w ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (hf0 w)
        (Real.rpow_nonneg (norm_nonneg (v - w)) _)) (sq_nonneg _))]
      exact mul_le_mul_of_nonneg_left (hwi_le w)
        (mul_nonneg (hf0 w) (Real.rpow_nonneg (norm_nonneg (v - w)) _))
    have hcs_slice := (sq_integral_mul_le_of_rpow_split hf_meas hf0
      (r := fun w ↦ ‖v - w‖) (A := fun w ↦ landauCrossTerm f i j v w) (B := fun w ↦ w i)
      ((continuous_const.sub continuous_id).norm.aestronglyMeasurable) (fun _ ↦ norm_nonneg _)
      (fun w hq ↦ norm_pos_iff.mpr fun hsub ↦ hq (by
        rw [sub_eq_zero.mp hsub, landauCrossTerm_def]; ring))
      (aestronglyMeasurable_landauCrossTerm_right hf_meas i j v)
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.aestronglyMeasurable ha₁_int ha₂_int).2
    dsimp only [Pi.sub_apply, id_eq] at hcs_slice
    have h2_le_sig : ∫ w, f w * ‖v - w‖ ^ (-γ) * (w i) ^ 2 ≤ landauSigmaSup γ f :=
      (integral_mono ha₂_int (integrable_mul_norm_sub_rpow_neg_mul_norm_sq hγ hf hg_L2 v) fun w ↦
        mul_le_mul_of_nonneg_left (hwi_le w)
          (mul_nonneg (hf0 w) (Real.rpow_nonneg (norm_nonneg (v - w)) _))).trans
        (integral_mul_norm_sub_rpow_neg_mul_norm_sq_le_landauSigmaSup hbdd v)
    have hsq_cs : (∫ w, w i * f w * landauCrossTerm f i j v w) ^ 2 ≤
        (∫ w, f w * ‖v - w‖ ^ γ * landauCrossTerm f i j v w ^ 2) * landauSigmaSup γ f := by
      rw [show (fun w : E3 ↦ w i * f w * landauCrossTerm f i j v w) =
          fun w ↦ f w * landauCrossTerm f i j v w * w i by funext w; ring, ← sq_abs]
      have h1_nn : 0 ≤ ∫ w, f w * ‖v - w‖ ^ γ * landauCrossTerm f i j v w ^ 2 :=
        integral_nonneg fun w ↦ mul_nonneg (mul_nonneg (hf0 w)
          (Real.rpow_nonneg (norm_nonneg (v - w)) _)) (sq_nonneg _)
      have h2_nn : 0 ≤ ∫ w, f w * ‖v - w‖ ^ (-γ) * (w i) ^ 2 :=
        integral_nonneg fun w ↦ mul_nonneg (mul_nonneg (hf0 w)
          (Real.rpow_nonneg (norm_nonneg (v - w)) _)) (sq_nonneg _)
      refine (pow_le_pow_left₀ (abs_nonneg _) hcs_slice 2).trans ?_
      rw [mul_pow]; simp_rw [← Real.sqrt_eq_rpow]; rw [Real.sq_sqrt h1_nn, Real.sq_sqrt h2_nn]
      exact mul_le_mul_of_nonneg_left h2_le_sig h1_nn
    have hstep : dirTemp f i ^ 2 * (∇ f v j / f v + v j) ^ 2 ≤
        2 * (dirTemp f i - 1) ^ 2 * (v j) ^ 2 +
          2 * landauSigmaSup γ f * ∫ w, f w * ‖v - w‖ ^ γ * landauCrossTerm f i j v w ^ 2 := by
      have hsq_id : dirTemp f i ^ 2 * (∇ f v j / f v + v j) ^ 2 =
          ((dirTemp f i - 1) * v j - ∫ w, w i * f w * landauCrossTerm f i j v w) ^ 2 := by
        rw [← mul_pow, hprin]
      nlinarith [sq_nonneg ((dirTemp f i - 1) * v j + ∫ w, w i * f w * landauCrossTerm f i j v w)]
    calc dirTemp f i ^ 2 * ((∇ f v j / f v + v j) ^ 2 * f v)
        = (dirTemp f i ^ 2 * (∇ f v j / f v + v j) ^ 2) * f v := by ring
      _ ≤ (2 * (dirTemp f i - 1) ^ 2 * (v j) ^ 2 +
            2 * landauSigmaSup γ f * ∫ w, f w * ‖v - w‖ ^ γ * landauCrossTerm f i j v w ^ 2) *
            f v := mul_le_mul_of_nonneg_right hstep (hf0 v)
      _ = _ := by ring
  rw [← integral_const_mul]
  refine (integral_mono_ae
    ((integrable_coord_relFisher_of_relFisher hf_meas hf0 hfisher j).const_mul _)
    ((hint_vj2.const_mul (2 * (dirTemp f i - 1) ^ 2)).add
      (hint_inner.const_mul (2 * landauSigmaSup γ f))) hae_pt).trans_eq ?_
  simp only [Pi.add_apply]
  rw [integral_add (hint_vj2.const_mul _) (hint_inner.const_mul _),
    integral_const_mul, integral_const_mul, ← dirTemp_def, integral_prod _ hint_q,
    show ∫ v : E3, f v * ∫ w, f w * ‖v - w‖ ^ γ * landauCrossTerm f i j v w ^ 2 =
        ∫ v : E3, ∫ w : E3, f v * f w * ‖v - w‖ ^ γ * landauCrossTerm f i j v w ^ 2 by
      congr 1; funext v; rw [← integral_const_mul]; congr 1; funext w; ring]
  ring

/-- Kernel-functional Fisher-information estimate `\eqref{aa1}` under vanishing off-diagonal
covariance and `D_γ(f) * s_γ(f) ≤ 27 / 32`:
`relFisherInfo f ≤ (64 / 9 * s_γ(f) + 16 * σ_γ(f)) * D_γ(f)`. -/
theorem relFisherInfo_le_kernel_form {γ : ℝ} (hγ : γ ∈ Icc (0 : ℝ) 1) {f : E3 → ℝ}
    (hf : IsNormalizedDensity f) (hf_pos : ∀ v, 0 < f v) (hf_cd : ContDiff ℝ 1 f)
    (hoff : ∀ a b : Fin 3, a ≠ b → ∫ w, f w * w a * w b = 0)
    (hf4 : Integrable (fun v ↦ ‖v‖ ^ 4 * f v) volume) (hf_L2 : MemLp f 2 volume)
    (hg_L2 : MemLp (fun v ↦ ‖v‖ ^ 2 * f v) 2 volume)
    (hd : Integrable (fun v ↦ ‖∇ f v‖) volume)
    (hv3d : Integrable (fun v ↦ ‖v‖ ^ 3 * ‖∇ f v‖) volume)
    (hfisher : Integrable (fun v ↦ ‖(f v)⁻¹ • ∇ f v + v‖ ^ 2 * f v) volume)
    (hdiss_int : Integrable (landauDissipationIntegrand γ f) (volume.prod volume))
    (hcond : landauDissipation γ f * landauFourthMomentKernel γ f ≤ 27 / 32) :
    relFisherInfo f ≤
      (64 / 9 * landauFourthMomentKernel γ f + 16 * landauSigmaSup γ f) *
        landauDissipation γ f := by
  have hf0 : ∀ v, 0 ≤ f v := fun v ↦ (hf_pos v).le
  have hf_meas := hf.integrable.aestronglyMeasurable
  have hsig_nn := landauSigmaSup_nonneg (γ := γ) hf0
  have hcoord_bd : ∀ j : Fin 3, ∫ v, (∇ f v j / f v + v j) ^ 2 * f v ≤
      (64 / 27 : ℝ) * dirTemp f j * landauFourthMomentKernel γ f * landauDissipation γ f +
        8 * (∫ p, f p.1 * f p.2 * ‖p.1 - p.2‖ ^ γ * landauCrossTerm f j (j + 1) p.1 p.2 ^ 2
              ∂(volume.prod volume)) * landauSigmaSup γ f := by
    intro j
    have hij : j + 1 ≠ j := by fin_cases j <;> decide
    have huti := integral_coord_relFisher_le hγ hf hf_pos hf_cd hoff hg_L2 hd hv3d
      hfisher hdiss_int hij
    have hhalf := half_le_dirTemp_of_le hγ hf hf_pos hf_cd hf4 hf_L2 hd hv3d hdiss_int hcond (j + 1)
    have hsq_half : (1 / 4 : ℝ) ≤ dirTemp f (j + 1) ^ 2 := by nlinarith
    have h_int_nn : 0 ≤ ∫ v, (∇ f v j / f v + v j) ^ 2 * f v :=
      integral_nonneg fun v ↦ mul_nonneg (sq_nonneg _) (hf0 v)
    have h4 : ∫ v, (∇ f v j / f v + v j) ^ 2 * f v ≤
        8 * (dirTemp f (j + 1) - 1) ^ 2 * dirTemp f j +
          8 * (∫ p, f p.1 * f p.2 * ‖p.1 - p.2‖ ^ γ *
                landauCrossTerm f (j + 1) j p.1 p.2 ^ 2 ∂(volume.prod volume)) *
            landauSigmaSup γ f := by nlinarith
    have hdev := dirTemp_sub_one_sq_le hγ hf hf_pos hf_cd hf4 hf_L2 hd hv3d hdiss_int (j + 1)
    have hswap_q : (∫ p, f p.1 * f p.2 * ‖p.1 - p.2‖ ^ γ *
          landauCrossTerm f (j + 1) j p.1 p.2 ^ 2 ∂(volume.prod volume)) =
        ∫ p, f p.1 * f p.2 * ‖p.1 - p.2‖ ^ γ *
          landauCrossTerm f j (j + 1) p.1 p.2 ^ 2 ∂(volume.prod volume) := by
      congr 1; funext p; rw [landauCrossTerm_swap_idx, neg_sq]
    have hTj_nn := dirTemp_nonneg hf0 j
    rw [hswap_q] at h4; nlinarith
  have hdecomp : relFisherInfo f = ∑ j : Fin 3, ∫ v, (∇ f v j / f v + v j) ^ 2 * f v := by
    rw [relFisherInfo_def, ← integral_finsetSum Finset.univ
      (fun j _ ↦ integrable_coord_relFisher_of_relFisher hf_meas hf0 hfisher j)]
    congr 1; funext v
    rw [EuclideanSpace.norm_sq_eq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, inv_mul_eq_div, Real.norm_eq_abs, sq_abs]
  rw [hdecomp]
  refine (Finset.sum_le_sum fun j _ ↦ hcoord_bd j).trans_eq ?_
  have hT3 := sum_dirTemp_eq_three hf hf0
  have hD3 := landauDissipation_eq_half_sum_crossTerm hγ.1 hf_meas hf0 hdiss_int
  simp only [Fin.sum_univ_three, Fin.reduceAdd] at hT3 hD3 ⊢
  have hsumQ : (∫ p, f p.1 * f p.2 * ‖p.1 - p.2‖ ^ γ * landauCrossTerm f 0 1 p.1 p.2 ^ 2
        ∂(volume.prod volume)) +
      (∫ p, f p.1 * f p.2 * ‖p.1 - p.2‖ ^ γ * landauCrossTerm f 1 2 p.1 p.2 ^ 2
        ∂(volume.prod volume)) +
      (∫ p, f p.1 * f p.2 * ‖p.1 - p.2‖ ^ γ * landauCrossTerm f 2 0 p.1 p.2 ^ 2
        ∂(volume.prod volume)) = 2 * landauDissipation γ f := by linarith
  linear_combination (64 / 27 * landauFourthMomentKernel γ f * landauDissipation γ f) * hT3 +
    (8 * landauSigmaSup γ f) * hsumQ

end CoercivityEstimates

/-! ### 4. Main Theorem 1 (`\label{main}`, `\eqref{resth}`) and Remark 1 -/

section MainTheoremAndRemark

/-- Diagonal-covariance case of Theorem 1 (`\eqref{resth}`): when `γ ∈ [0, 1]`, `f > 0` is a
normalized `C¹` density with vanishing off-diagonal covariance `∫ v, f v * v i * v j = 0` (`i ≠ j`)
and `(∫ v, ‖v‖⁴ * f v) * (1 + 2 √π ‖f‖_{L²}) * D_γ(f) ≤ 27 / 32`,
`relFisherInfo f` is bounded by
`(64 / 9 * (∫ v, ‖v‖⁴ * f v) * (1 + 2 √π ‖f‖_{L²}) + 48 + 32 √π ‖|·|² f‖_{L²}) * D_γ(f)`. -/
theorem relFisherInfo_le_of_offDiag_cov_eq_zero {γ : ℝ} (hγ : γ ∈ Icc (0 : ℝ) 1) {f : E3 → ℝ}
    (hf : IsNormalizedDensity f) (hf_pos : ∀ v, 0 < f v) (hf_cd : ContDiff ℝ 1 f)
    (hoff : ∀ a b : Fin 3, a ≠ b → ∫ w, f w * w a * w b = 0)
    (hf4 : Integrable (fun v ↦ ‖v‖ ^ 4 * f v) volume) (hf_L2 : MemLp f 2 volume)
    (hg_L2 : MemLp (fun v ↦ ‖v‖ ^ 2 * f v) 2 volume)
    (hd : Integrable (fun v ↦ ‖∇ f v‖) volume)
    (hv3d : Integrable (fun v ↦ ‖v‖ ^ 3 * ‖∇ f v‖) volume)
    (hfisher : Integrable (fun v ↦ ‖(f v)⁻¹ • ∇ f v + v‖ ^ 2 * f v) volume)
    (hdiss_int : Integrable (landauDissipationIntegrand γ f) (volume.prod volume))
    (hsmall : (∫ v, ‖v‖ ^ 4 * f v) * (1 + 2 * √Real.pi * (eLpNorm f 2 volume).toReal) *
      landauDissipation γ f ≤ 27 / 32) :
    relFisherInfo f ≤
      (64 / 9 * ((∫ v, ‖v‖ ^ 4 * f v) * (1 + 2 * √Real.pi * (eLpNorm f 2 volume).toReal)) +
        48 + 32 * √Real.pi * (eLpNorm (fun v ↦ ‖v‖ ^ 2 * f v) 2 volume).toReal) *
      landauDissipation γ f := by
  have hf0 : ∀ v, 0 ≤ f v := fun v ↦ (hf_pos v).le
  have hD_nn := landauDissipation_nonneg (γ := γ) hf0
  have hs_le := landauFourthMomentKernel_le hγ hf hf0 hf4 hf_L2
  have hsig_le := landauSigmaSup_le hγ hf hf0 hg_L2
  have hcond : landauDissipation γ f * landauFourthMomentKernel γ f ≤ 27 / 32 := by
    rw [mul_comm]; exact (mul_le_mul_of_nonneg_right hs_le hD_nn).trans hsmall
  have hker := relFisherInfo_le_kernel_form hγ hf hf_pos hf_cd hoff hf4 hf_L2 hg_L2 hd hv3d
    hfisher hdiss_int hcond
  nlinarith

/-- **Theorem 1** (`\label{main}`, `\eqref{resth}`): for `γ ∈ [0, 1]` and any normalized `C¹`
positive density `f > 0` satisfying the smallness condition
`(∫ v, ‖v‖⁴ * f v) * (1 + 2 √π ‖f‖_{L²}) * D_γ(f) ≤ 27 / 32`, `relFisherInfo f` is bounded by
`(64 / 9 * (∫ v, ‖v‖⁴ * f v) * (1 + 2 √π ‖f‖_{L²}) + 48 + 32 √π ‖|·|² f‖_{L²}) * D_γ(f)`. -/
theorem relFisherInfo_le_landauDissipation {γ : ℝ} (hγ : γ ∈ Icc (0 : ℝ) 1) {f : E3 → ℝ}
    (hf : IsNormalizedDensity f) (hf_pos : ∀ v, 0 < f v) (hf_cd : ContDiff ℝ 1 f)
    (hf4 : Integrable (fun v ↦ ‖v‖ ^ 4 * f v) volume) (hf_L2 : MemLp f 2 volume)
    (hg_L2 : MemLp (fun v ↦ ‖v‖ ^ 2 * f v) 2 volume)
    (hd : Integrable (fun v ↦ ‖∇ f v‖) volume)
    (hv3d : Integrable (fun v ↦ ‖v‖ ^ 3 * ‖∇ f v‖) volume)
    (hfisher : Integrable (fun v ↦ ‖(f v)⁻¹ • ∇ f v + v‖ ^ 2 * f v) volume)
    (hdiss_int : Integrable (landauDissipationIntegrand γ f) (volume.prod volume))
    (hsmall : (∫ v, ‖v‖ ^ 4 * f v) * (1 + 2 * √Real.pi * (eLpNorm f 2 volume).toReal) *
      landauDissipation γ f ≤ 27 / 32) :
    relFisherInfo f ≤
      (64 / 9 * ((∫ v, ‖v‖ ^ 4 * f v) * (1 + 2 * √Real.pi * (eLpNorm f 2 volume).toReal)) +
        48 + 32 * √Real.pi * (eLpNorm (fun v ↦ ‖v‖ ^ 2 * f v) 2 volume).toReal) *
      landauDissipation γ f := by
  have hf0 : ∀ v, 0 ≤ f v := fun v ↦ (hf_pos v).le
  have hf_meas := hf.integrable.aestronglyMeasurable
  obtain ⟨U, hU_off⟩ := exists_linearIsometryEquiv_offDiag_cov_eq_zero_of_nonneg hf0
    hf.integrable_norm_sq
  let g : E3 → ℝ := fun x ↦ f (U x)
  have hgrad_g : ∀ x : E3, ∇ g x = U.symm (∇ f (U x)) := fun x ↦
    gradient_comp_linearIsometryEquiv U (hf_cd.differentiable one_ne_zero (U x))
  have hgd : Integrable (fun x ↦ ‖∇ g x‖) volume := by
    rw [show (fun x : E3 ↦ ‖∇ g x‖) =
        (fun v : E3 ↦ ‖∇ f v‖) ∘ U.toHomeomorph.toMeasurableEquiv by
      funext x; simp [hgrad_g x, U.symm.norm_map]]
    exact U.measurePreserving.integrable_comp_of_integrable hd
  have hgv3d : Integrable (fun x ↦ ‖x‖ ^ 3 * ‖∇ g x‖) volume := by
    rw [show (fun x : E3 ↦ ‖x‖ ^ 3 * ‖∇ g x‖) =
        (fun v : E3 ↦ ‖v‖ ^ 3 * ‖∇ f v‖) ∘ U.toHomeomorph.toMeasurableEquiv by
      funext x; simp [hgrad_g x, U.symm.norm_map, U.norm_map]]
    exact U.measurePreserving.integrable_comp_of_integrable hv3d
  have hg_small : (∫ x, ‖x‖ ^ 4 * g x) * (1 + 2 * √Real.pi * (eLpNorm g 2 volume).toReal) *
      landauDissipation γ g ≤ 27 / 32 := by
    rwa [integral_norm_pow_four_mul_comp_linearIsometryEquiv U,
      toReal_eLpNorm_two_comp_linearIsometryEquiv U hf_meas,
      landauDissipation_comp_linearIsometryEquiv γ U]
  have hres := relFisherInfo_le_of_offDiag_cov_eq_zero hγ
    (isNormalizedDensity_comp_linearIsometryEquiv U hf) (fun x ↦ hf_pos (U x))
    (hf_cd.comp U.contDiff) hU_off (integrable_norm_pow_four_mul_comp_linearIsometryEquiv U hf4)
    (memLp_two_comp_linearIsometryEquiv U hf_L2)
    (memLp_norm_sq_mul_comp_linearIsometryEquiv U hg_L2)
    hgd hgv3d (integrable_relFisherInfo_comp_linearIsometryEquiv U hfisher)
    (integrable_landauDissipationIntegrand_comp_linearIsometryEquiv γ U hdiss_int) hg_small
  rwa [relFisherInfo_comp_linearIsometryEquiv U,
    integral_norm_pow_four_mul_comp_linearIsometryEquiv U,
    toReal_eLpNorm_two_comp_linearIsometryEquiv U hf_meas,
    toReal_eLpNorm_norm_sq_mul_comp_linearIsometryEquiv U hf_meas,
    landauDissipation_comp_linearIsometryEquiv γ U] at hres

private lemma memLp_japanese_three_mul {f : E3 → ℝ} (hf_w : MemWeightedLp 2 6 f) :
    MemLp (fun v : E3 ↦ (1 + ‖v‖ ^ 2) ^ (3 : ℕ) * f v) 2 volume := by
  rw [memLp_two_iff_integrable_sq (f := fun v : E3 ↦ (1 + ‖v‖ ^ 2) ^ (3 : ℕ) * f v)
    ((((continuous_const.add (continuous_norm.pow 2)).measurable.pow_const
      3).aestronglyMeasurable).mul hf_w.1)]
  refine ((memWeightedLp_iff 2 6 f).mp hf_w).2.congr (ae_of_all _ fun v ↦ ?_)
  dsimp only
  rw [show (2 : ℝ) * 6 / 2 = ((6 : ℕ) : ℝ) by norm_num,
    Real.rpow_natCast, Real.rpow_two, sq_abs]; ring

private lemma l2_norm_japanese_three_mul {f : E3 → ℝ} :
    (∫ v : E3, ((1 + ‖v‖ ^ 2) ^ (3 : ℕ) * f v) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) =
      weightedLpNorm 2 6 f := by
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_sq (weightedLpNorm_nonneg 2 6 f), weightedLpNorm_two_six_sq]
  refine congrArg Real.sqrt (integral_congr_ae (ae_of_all _ fun v ↦ ?_))
  dsimp only
  rw [Real.rpow_two]; ring

private lemma one_le_pi_div_four_mul_weightedLpNorm_two_six {f : E3 → ℝ}
    (hf : IsNormalizedDensity f) (hf0 : ∀ v, 0 ≤ f v) (hf_w : MemWeightedLp 2 6 f) :
    (1 : ℝ) ≤ (Real.pi / 4) * weightedLpNorm 2 6 f := by
  let w₁ : E3 → ℝ := fun v ↦ (1 + ‖v‖ ^ 2) ^ (-3 : ℝ)
  have hw₁_meas : AEStronglyMeasurable w₁ volume :=
    ((continuous_const.add (continuous_norm.pow 2)).measurable.pow_const
      (-3 : ℝ)).aestronglyMeasurable
  have hw₁_mem : MemLp w₁ 2 volume := by
    rw [memLp_two_iff_integrable_sq hw₁_meas]
    exact integrable_one_add_norm_sq_rpow_neg_six.congr (ae_of_all _ fun v ↦ by
      dsimp only [w₁]
      rw [show (-6 : ℝ) = (-3 : ℝ) * ((2 : ℕ) : ℝ) by norm_num,
        Real.rpow_mul (by positivity : (0 : ℝ) ≤ 1 + ‖v‖ ^ 2), Real.rpow_natCast])
  have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := volume) (p := 2) (q := 2)
    (f := w₁) (g := fun v : E3 ↦ (1 + ‖v‖ ^ 2) ^ (3 : ℕ) * f v)
    (by rw [Real.holderConjugate_iff]; norm_num)
    (ae_of_all _ fun v ↦ Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 1 + ‖v‖ ^ 2) (-3 : ℝ))
    (ae_of_all _ fun v ↦ mul_nonneg (pow_nonneg (by positivity : (0 : ℝ) ≤ 1 + ‖v‖ ^ 2) 3) (hf0 v))
    (by norm_num; exact hw₁_mem) (by norm_num; exact memLp_japanese_three_mul hf_w)
  have hprod : (fun v : E3 ↦ w₁ v * ((1 + ‖v‖ ^ 2) ^ (3 : ℕ) * f v)) = f := funext fun v ↦ by
    dsimp only [w₁]; rw [← mul_assoc, ← Real.rpow_natCast (1 + ‖v‖ ^ 2) 3,
      ← Real.rpow_add (by positivity : (0 : ℝ) < 1 + ‖v‖ ^ 2)]
    norm_num
  have hw₁_sq : (∫ v, w₁ v ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) ≤ Real.pi / 4 := by
    rw [show (fun v : E3 ↦ w₁ v ^ (2 : ℝ)) = fun v ↦ (1 + ‖v‖ ^ 2) ^ (-6 : ℝ) by
        funext v; dsimp only [w₁]
        rw [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 1 + ‖v‖ ^ 2)]; norm_num,
      integral_one_add_norm_sq_rpow_neg_six, ← Real.sqrt_eq_rpow]
    calc √(7 / 128 * Real.pi ^ 2) ≤ √((Real.pi / 4) ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith [sq_nonneg Real.pi])
      _ = Real.pi / 4 := Real.sqrt_sq (by positivity)
  rw [hprod, hf.1, l2_norm_japanese_three_mul] at hcs
  exact hcs.trans (mul_le_mul_of_nonneg_right hw₁_sq (weightedLpNorm_nonneg 2 6 f))

/-- Weighted `L²₆` moment-product estimate in **Remark 1**:
`(∫ v, ‖v‖⁴ * f v) * (1 + 2 √π ‖f‖_{L²(ℝ³)}) ≤ (2 π √π + π² / 4) * ‖f‖_{L²₆(ℝ³)}²`. -/
theorem fourth_moment_mul_one_add_le_weightedLp_two_six {f : E3 → ℝ}
    (hf : IsNormalizedDensity f) (hf0 : ∀ v, 0 ≤ f v) (hf_w : MemWeightedLp 2 6 f) :
    (∫ v, ‖v‖ ^ 4 * f v) * (1 + 2 * √Real.pi * (eLpNorm f 2 volume).toReal) ≤
      (2 * Real.pi * √Real.pi + Real.pi ^ 2 / 4) * weightedLpNorm 2 6 f ^ 2 := by
  have hw_nn := weightedLpNorm_nonneg 2 6 f
  have hpi_nn : 0 ≤ Real.pi := Real.pi_pos.le
  let u₁ : E3 → ℝ := fun v ↦ ‖v‖ ^ 4 * (1 + ‖v‖ ^ 2) ^ (-3 : ℝ)
  have hu₁_meas : AEStronglyMeasurable u₁ volume :=
    (continuous_norm.aestronglyMeasurable.pow 4).mul
      (((continuous_const.add (continuous_norm.pow 2)).measurable.pow_const
        (-3 : ℝ)).aestronglyMeasurable)
  have hu₁_pt : ∀ v : E3, u₁ v ^ (2 : ℝ) ≤ (1 + ‖v‖ ^ 2) ^ (-2 : ℝ) := fun v ↦ by
    have hpos : 0 < 1 + ‖v‖ ^ 2 := by positivity
    dsimp only [u₁]
    rw [Real.rpow_two, mul_pow, ← Real.rpow_natCast ((1 + ‖v‖ ^ 2) ^ (-3 : ℝ)) 2,
      ← Real.rpow_mul hpos.le, show (-3 : ℝ) * ↑(2 : ℕ) = -6 by norm_num]
    have h4le : (‖v‖ ^ 4) ^ 2 ≤ (1 + ‖v‖ ^ 2) ^ (4 : ℝ) := by
      rw [show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast,
        show (‖v‖ ^ 4) ^ 2 = (‖v‖ ^ 2) ^ 4 by ring]
      exact pow_le_pow_left₀ (sq_nonneg _) (by linarith [sq_nonneg ‖v‖]) 4
    calc (‖v‖ ^ 4) ^ 2 * (1 + ‖v‖ ^ 2) ^ (-6 : ℝ)
        ≤ (1 + ‖v‖ ^ 2) ^ (4 : ℝ) * (1 + ‖v‖ ^ 2) ^ (-6 : ℝ) :=
          mul_le_mul_of_nonneg_right h4le (Real.rpow_nonneg hpos.le _)
      _ = (1 + ‖v‖ ^ 2) ^ (-2 : ℝ) := by rw [← Real.rpow_add hpos]; norm_num
  have hu₁_mem : MemLp u₁ 2 volume := by
    rw [memLp_two_iff_integrable_sq hu₁_meas]
    exact integrable_one_add_norm_sq_rpow_neg_two.mono' (hu₁_meas.pow 2) (ae_of_all _ fun v ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _), ← Real.rpow_two]; exact hu₁_pt v)
  have hcs4 := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := volume) (p := 2) (q := 2)
    (f := u₁) (g := fun v : E3 ↦ (1 + ‖v‖ ^ 2) ^ (3 : ℕ) * f v)
    (by rw [Real.holderConjugate_iff]; norm_num)
    (ae_of_all _ fun v ↦ mul_nonneg (pow_nonneg (norm_nonneg v) 4)
      (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 1 + ‖v‖ ^ 2) (-3 : ℝ)))
    (ae_of_all _ fun v ↦ mul_nonneg (pow_nonneg (by positivity : (0 : ℝ) ≤ 1 + ‖v‖ ^ 2) 3) (hf0 v))
    (by norm_num; exact hu₁_mem) (by norm_num; exact memLp_japanese_three_mul hf_w)
  have hprod4 : (fun v : E3 ↦ u₁ v * ((1 + ‖v‖ ^ 2) ^ (3 : ℕ) * f v)) = fun v ↦ ‖v‖ ^ 4 * f v :=
    funext fun v ↦ by
      dsimp only [u₁]; rw [mul_assoc, ← mul_assoc _ ((1 + ‖v‖ ^ 2) ^ (3 : ℕ)),
        ← Real.rpow_natCast (1 + ‖v‖ ^ 2) 3,
        ← Real.rpow_add (by positivity : (0 : ℝ) < 1 + ‖v‖ ^ 2)]
      norm_num
  have hu₁_sq : (∫ v, u₁ v ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) ≤ Real.pi := by
    rw [← show (Real.pi ^ 2) ^ (1 / (2 : ℝ)) = Real.pi by
      rw [← Real.sqrt_eq_rpow, Real.sqrt_sq hpi_nn]]
    refine Real.rpow_le_rpow (integral_nonneg fun x ↦ by rw [Real.rpow_two]; exact sq_nonneg _) ?_
      (by positivity)
    rw [← integral_one_add_norm_sq_rpow_neg_two]
    exact integral_mono ((memLp_two_iff_integrable_sq hu₁_meas).mp hu₁_mem |>.congr
      (ae_of_all _ fun v ↦ (Real.rpow_two (u₁ v)).symm))
      integrable_one_add_norm_sq_rpow_neg_two hu₁_pt
  rw [hprod4, l2_norm_japanese_three_mul] at hcs4
  have h4_le := hcs4.trans (mul_le_mul_of_nonneg_right hu₁_sq hw_nn)
  have h1_le := one_le_pi_div_four_mul_weightedLpNorm_two_six hf hf0 hf_w
  have hlp2 := toReal_eLpNorm_two_le_weightedLpNorm_two_six hf_w
  have h2_le : 1 + 2 * √Real.pi * (eLpNorm f 2 volume).toReal ≤
      (Real.pi / 4 + 2 * √Real.pi) * weightedLpNorm 2 6 f := by nlinarith [Real.sqrt_nonneg Real.pi]
  exact (mul_le_mul h4_le h2_le (by positivity) (mul_nonneg hpi_nn hw_nn)).trans_eq (by ring)

/-- **Remark 1** simplified weighted-`L²₆` Fisher estimate: if `γ ∈ [0, 1]`, `f > 0` is a
normalized `C¹` density with `‖f‖_{L²₆}² * D_γ(f) ≤ 0.062`, then
`relFisherInfo f ≤ 200 * weightedLpNorm 2 6 f ^ 2 * landauDissipation γ f`. -/
theorem relFisherInfo_le_weightedLp_two_six {γ : ℝ} (hγ : γ ∈ Icc (0 : ℝ) 1) {f : E3 → ℝ}
    (hf : IsNormalizedDensity f) (hf_pos : ∀ v, 0 < f v) (hf_cd : ContDiff ℝ 1 f)
    (hf4 : Integrable (fun v ↦ ‖v‖ ^ 4 * f v) volume)
    (hf_w : MemWeightedLp 2 6 f)
    (hd : Integrable (fun v ↦ ‖∇ f v‖) volume)
    (hv3d : Integrable (fun v ↦ ‖v‖ ^ 3 * ‖∇ f v‖) volume)
    (hfisher : Integrable (fun v ↦ ‖(f v)⁻¹ • ∇ f v + v‖ ^ 2 * f v) volume)
    (hdiss_int : Integrable (landauDissipationIntegrand γ f) (volume.prod volume))
    (hsmall_w : weightedLpNorm 2 6 f ^ 2 * landauDissipation γ f ≤ 0.062) :
    relFisherInfo f ≤ 200 * weightedLpNorm 2 6 f ^ 2 * landauDissipation γ f := by
  have hf0 : ∀ v, 0 ≤ f v := fun v ↦ (hf_pos v).le
  have hD_nn := landauDissipation_nonneg (γ := γ) hf0
  have hpi_gt : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi_lt : Real.pi < 3.141593 := Real.pi_lt_d6
  have hsqrt_pi : √Real.pi < 1.77246 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.77246)]
    exact Real.sqrt_lt_sqrt Real.pi_pos.le (by norm_num at hpi_lt ⊢; linarith)
  have hconst_lt : 2 * Real.pi * √Real.pi + Real.pi ^ 2 / 4 < 13.605 := by
    nlinarith [Real.sqrt_nonneg Real.pi]
  have hterm1 : (∫ v, ‖v‖ ^ 4 * f v) * (1 + 2 * √Real.pi * (eLpNorm f 2 volume).toReal) ≤
      13.605 * weightedLpNorm 2 6 f ^ 2 :=
    (fourth_moment_mul_one_add_le_weightedLp_two_six hf hf0 hf_w).trans
      (mul_le_mul_of_nonneg_right hconst_lt.le (sq_nonneg _))
  have hsmall : (∫ v, ‖v‖ ^ 4 * f v) * (1 + 2 * √Real.pi * (eLpNorm f 2 volume).toReal) *
      landauDissipation γ f ≤ 27 / 32 := by
    calc (∫ v, ‖v‖ ^ 4 * f v) * (1 + 2 * √Real.pi * (eLpNorm f 2 volume).toReal) *
          landauDissipation γ f
        ≤ (13.605 * weightedLpNorm 2 6 f ^ 2) * landauDissipation γ f :=
          mul_le_mul_of_nonneg_right hterm1 hD_nn
      _ = 13.605 * (weightedLpNorm 2 6 f ^ 2 * landauDissipation γ f) := by ring
      _ ≤ 13.605 * 0.062 := mul_le_mul_of_nonneg_left hsmall_w (by norm_num)
      _ ≤ 27 / 32 := by norm_num
  have hthm := relFisherInfo_le_landauDissipation hγ hf hf_pos hf_cd hf4
    (memLp_two_of_memWeightedLp_two_six hf_w) (memLp_norm_sq_mul_of_memWeightedLp_two_six hf_w)
    hd hv3d hfisher hdiss_int hsmall
  have h1_le_w := one_le_pi_div_four_mul_weightedLpNorm_two_six hf hf0 hf_w
  have hlp2_sq := toReal_eLpNorm_norm_sq_mul_le_weightedLpNorm_two_six hf_w
  have hterm2 : (48 : ℝ) ≤ 48 * ((Real.pi / 4) * weightedLpNorm 2 6 f) ^ 2 := by
    nlinarith [sq_nonneg ((Real.pi / 4) * weightedLpNorm 2 6 f - 1)]
  have hterm3 : 32 * √Real.pi * (eLpNorm (fun v ↦ ‖v‖ ^ 2 * f v) 2 volume).toReal ≤
      32 * √Real.pi * ((Real.pi / 4) * weightedLpNorm 2 6 f) * weightedLpNorm 2 6 f := by
    have h1 : (eLpNorm (fun v ↦ ‖v‖ ^ 2 * f v) 2 volume).toReal ≤
        ((Real.pi / 4) * weightedLpNorm 2 6 f) * weightedLpNorm 2 6 f := by
      nlinarith [ENNReal.toReal_nonneg (a := eLpNorm (fun v ↦ ‖v‖ ^ 2 * f v) 2 volume)]
    nlinarith [Real.sqrt_nonneg Real.pi]
  have hcoeff : 64 / 9 * 13.605 + 48 * (Real.pi / 4) ^ 2 +
      32 * √Real.pi * (Real.pi / 4) ≤ 200 := by nlinarith [Real.sqrt_nonneg Real.pi]
  have hlin : 64 / 9 * ((∫ v, ‖v‖ ^ 4 * f v) * (1 + 2 * √Real.pi * (eLpNorm f 2 volume).toReal)) +
      48 + 32 * √Real.pi * (eLpNorm (fun v ↦ ‖v‖ ^ 2 * f v) 2 volume).toReal ≤
      200 * weightedLpNorm 2 6 f ^ 2 := by nlinarith [sq_nonneg (weightedLpNorm 2 6 f)]
  exact hthm.trans (mul_le_mul_of_nonneg_right hlin hD_nn)

end MainTheoremAndRemark

end Papers.arxiv_2401_02877
