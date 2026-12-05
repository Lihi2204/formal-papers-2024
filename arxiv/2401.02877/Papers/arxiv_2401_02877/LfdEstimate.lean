module

public import Papers.arxiv_2401_02877.Defs
public import Papers.arxiv_2401_02877.KernelCalculus
public import Papers.arxiv_2401_02877.LandauEstimate
public import Papers.arxiv_2401_02877.LfdKernelBounds

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.Gradient

/-!
# Quantitative Fisher-Information Estimates for the Landau--Fermi--Dirac Operator

Formalization of Proposition 2 (`\label{main2}`, `\eqref{rlfd_LFD}`) and the log-moment and
coordinate Fisher-functional estimates (Section 4) of Laurent Desvillettes,
*Some remarks about the Link between the Fisher information and Landau or Landau-Fermi-Dirac
entropy dissipation* (`arXiv:2401.02877`):

1. **Log-moment identity and bound**:
   `Papers.arxiv_2401_02877.lfdLogMoment_eq_double_integral`,
   `Papers.arxiv_2401_02877.abs_lfdLogMoment_le`.
2. **Coordinate and total LFD Fisher-functional estimates** (`\label{main2}`, `\eqref{rlfd_LFD}`):
   `Papers.arxiv_2401_02877.integral_coord_lfdFisher_le`,
   `Papers.arxiv_2401_02877.lfdFisherFunctional_le_kernel_form`,
   `Papers.arxiv_2401_02877.lfdFisherFunctional_le_of_offDiag_cov_eq_zero`,
   `Papers.arxiv_2401_02877.lfdFisherFunctional_le_lfdDissipation`.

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

section PropositionTwo

private lemma lfdLogMoment_cs {γ : ℝ} (hγ : γ ∈ Icc (0 : ℝ) 1) {ε κ₀ : ℝ}
    (hκ₀ : 0 < κ₀) {f : E3 → ℝ}
    (hf : IsNormalizedDensity f) (hf_pos : ∀ v, 0 < f v)
    (hkap : ∀ v, κ₀ ≤ 1 - ε * f v) (hf_L2 : MemLp f 2 volume)
    (hdiss_int : Integrable (lfdDissipationIntegrand γ ε f) (volume.prod volume))
    {i j : Fin 3} (hij : i ≠ j) :
    Integrable (fun p : E3 × E3 ↦ f p.1 * f p.2 * p.2 i * lfdCrossTerm ε f i j p.1 p.2)
      (volume.prod volume) ∧
      |∫ p, f p.1 * f p.2 * p.2 i * lfdCrossTerm ε f i j p.1 p.2 ∂(volume.prod volume)| ≤
        √2 * κ₀⁻¹ * (lfdDissipation γ ε f) ^ (1 / 2 : ℝ) *
          (lfdSigmaKernel γ f) ^ (1 / 2 : ℝ) := by
  have hf0 : ∀ v, 0 ≤ f v := fun v ↦ (hf_pos v).le
  have hf_meas := hf.integrable.aestronglyMeasurable
  have hf1_nn : ∀ v, 0 ≤ 1 - ε * f v := fun v ↦ hκ₀.le.trans (hkap v)
  have hf1 := hf_meas.comp_quasiMeasurePreserving
    (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure E3)) (ν := (volume : Measure E3)))
  have hf2 := hf_meas.comp_quasiMeasurePreserving
    (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure E3)) (ν := (volume : Measure E3)))
  have hint_sig := integrable_lfdSigmaKernel hγ hf hf0 hf_L2
  have hB_meas : AEStronglyMeasurable (fun p : E3 × E3 ↦ p.2 i) (volume.prod volume) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_snd).aestronglyMeasurable
  have hB_pt : ∀ p : E3 × E3,
      (f p.1 * f p.2) * ‖p.1 - p.2‖ ^ (-γ) * (p.2 i) ^ 2 ≤
        f p.1 * f p.2 * ‖p.1 - p.2‖ ^ (-γ) * ‖p.2‖ ^ 2 := fun p ↦ by
    have hpre_nn : 0 ≤ f p.1 * f p.2 * ‖p.1 - p.2‖ ^ (-γ) :=
      mul_nonneg (mul_nonneg (hf0 p.1) (hf0 p.2)) (Real.rpow_nonneg (norm_nonneg _) _)
    have hwi : (p.2 i) ^ 2 ≤ ‖p.2‖ ^ 2 := by
      rw [← sq_abs, ← Real.norm_eq_abs]
      exact pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le _ i) 2
    exact mul_le_mul_of_nonneg_left hwi hpre_nn
  have hint_B : Integrable (fun p : E3 × E3 ↦
      (f p.1 * f p.2) * ‖p.1 - p.2‖ ^ (-γ) * (p.2 i) ^ 2) (volume.prod volume) := by
    refine hint_sig.mono'
      (((hf1.mul hf2).mul ((continuous_fst.sub continuous_snd).norm.measurable.pow_const
        (-γ)).aestronglyMeasurable).mul (hB_meas.pow 2)) (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (hf0 p.1) (hf0 p.2))
      (Real.rpow_nonneg (norm_nonneg _) _)) (sq_nonneg _))]
    exact hB_pt p
  have hint_A := integrable_lfdCrossTerm_sq_unweighted hγ.1 hκ₀ hf_meas hf_pos hkap hdiss_int hij
  obtain ⟨hint_raw, hcs_raw⟩ := sq_integral_mul_le_of_rpow_split (hf1.mul hf2)
    (fun p ↦ mul_nonneg (hf0 p.1) (hf0 p.2))
    (continuous_fst.sub continuous_snd).norm.aestronglyMeasurable (fun _ ↦ norm_nonneg _)
    (fun p hq ↦ norm_pos_iff.mpr fun hsub ↦ hq (by
      rw [sub_eq_zero.mp hsub, lfdCrossTerm_def]; ring))
    (aestronglyMeasurable_lfdCrossTerm ε hf_meas i j) hB_meas hint_A hint_B
  dsimp only [Function.comp_apply, Pi.mul_apply, Pi.sub_apply] at hint_raw hcs_raw
  rw [show (fun p : E3 × E3 ↦ f p.1 * f p.2 * p.2 i * lfdCrossTerm ε f i j p.1 p.2) =
      fun p ↦ (f p.1 * f p.2) * lfdCrossTerm ε f i j p.1 p.2 * p.2 i by funext p; ring]
  refine ⟨hint_raw, hcs_raw.trans ?_⟩
  have h1_le : ∫ p, f p.1 * f p.2 * ‖p.1 - p.2‖ ^ γ * lfdCrossTerm ε f i j p.1 p.2 ^ 2
        ∂(volume.prod volume) ≤ 2 * κ₀ ^ (-(2 : ℝ)) * lfdDissipation γ ε f :=
    integral_lfdCrossTerm_sq_unweighted_le hγ.1 hκ₀ hf_meas hf_pos hkap hdiss_int hij
  have h2_le : ∫ p, (f p.1 * f p.2) * ‖p.1 - p.2‖ ^ (-γ) * (p.2 i) ^ 2
      ∂(volume.prod volume) ≤ lfdSigmaKernel γ f := by
    rw [lfdSigmaKernel_def]; exact integral_mono hint_B hint_sig hB_pt
  have hA_nn : 0 ≤ ∫ p, f p.1 * f p.2 * ‖p.1 - p.2‖ ^ γ * lfdCrossTerm ε f i j p.1 p.2 ^ 2
      ∂(volume.prod volume) :=
    integral_nonneg fun p ↦ mul_nonneg (mul_nonneg (mul_nonneg (hf0 p.1) (hf0 p.2))
      (Real.rpow_nonneg (norm_nonneg _) _)) (sq_nonneg _)
  have hB_nn : 0 ≤ ∫ p, (f p.1 * f p.2) * ‖p.1 - p.2‖ ^ (-γ) * (p.2 i) ^ 2
      ∂(volume.prod volume) :=
    integral_nonneg fun p ↦ mul_nonneg (mul_nonneg (mul_nonneg (hf0 p.1) (hf0 p.2))
      (Real.rpow_nonneg (norm_nonneg _) _)) (sq_nonneg _)
  have hprod_le : (∫ p, f p.1 * f p.2 * ‖p.1 - p.2‖ ^ γ * lfdCrossTerm ε f i j p.1 p.2 ^ 2
        ∂(volume.prod volume)) ^ (1 / (2 : ℝ)) *
      (∫ p, (f p.1 * f p.2) * ‖p.1 - p.2‖ ^ (-γ) * (p.2 i) ^ 2
        ∂(volume.prod volume)) ^ (1 / (2 : ℝ)) ≤
      (2 * κ₀ ^ (-(2 : ℝ)) * lfdDissipation γ ε f) ^ (1 / (2 : ℝ)) *
        (lfdSigmaKernel γ f) ^ (1 / (2 : ℝ)) := by
    gcongr
    exact Real.rpow_nonneg
      (mul_nonneg (by positivity) (lfdDissipation_nonneg (γ := γ) (ε := ε) hf0 hf1_nn)) _
  refine hprod_le.trans_eq ?_
  rw [Real.mul_rpow (by positivity) (lfdDissipation_nonneg (γ := γ) (ε := ε) hf0 hf1_nn),
    Real.mul_rpow (by positivity) (Real.rpow_nonneg hκ₀.le _),
    ← Real.rpow_mul hκ₀.le, show (-(2 : ℝ)) * (1 / 2 : ℝ) = -1 by norm_num,
    Real.rpow_neg_one, ← Real.sqrt_eq_rpow]

/-- Double-integral identity for the first moment of `log (1 - ε * f)`:
`ε⁻¹ * ∫ w, Real.log (1 - ε * f w) * w j =
-∫ p, f p.1 * f p.2 * p.2 i * lfdCrossTerm ε f i j p.1 p.2 ∂(volume.prod volume)` for `i ≠ j`. -/
theorem lfdLogMoment_eq_double_integral {γ : ℝ} (hγ : γ ∈ Icc (0 : ℝ) 1) {ε κ₀ : ℝ}
    (hε : 0 < ε) (hκ₀ : 0 < κ₀) {f : E3 → ℝ}
    (hf : IsNormalizedDensity f) (hf_pos : ∀ v, 0 < f v) (hf_cd : ContDiff ℝ 1 f)
    (hkap : ∀ v, κ₀ ≤ 1 - ε * f v)
    (hoff : ∀ a b : Fin 3, a ≠ b → ∫ w, f w * w a * w b = 0)
    (hf_L2 : MemLp f 2 volume)
    (hd : Integrable (fun v ↦ ‖∇ f v‖) volume)
    (hv3d : Integrable (fun v ↦ ‖v‖ ^ 3 * ‖∇ f v‖) volume)
    (hdiss_int : Integrable (lfdDissipationIntegrand γ ε f) (volume.prod volume))
    {i j : Fin 3} (hij : i ≠ j) :
    (ε⁻¹ * ∫ w, Real.log (1 - ε * f w) * w j) =
      -∫ p, f p.1 * f p.2 * p.2 i * lfdCrossTerm ε f i j p.1 p.2 ∂(volume.prod volume) := by
  have hf0 : ∀ v, 0 ≤ f v := fun v ↦ (hf_pos v).le
  have hint_prod := (lfdLogMoment_cs hγ hκ₀ hf hf_pos hkap hf_L2 hdiss_int hij).1
  have hL_cd := contDiff_negInvLogOneSub hκ₀ hf_cd hkap
  have hL_int := integrable_negInvLogOneSub hε hκ₀ hf hf0 hkap
  have hdL := integrable_grad_negInvLogOneSub hε hκ₀ hf_cd hkap hd
  have hzero_dL : ∫ v : E3, ∇ (negInvLogOneSub ε f) v j = 0 :=
    integral_coord_grad_eq_zero hL_cd hL_int j (hdL j)
  have hprin2 : ∀ v : E3, f v * (dirTemp f i * ∇ f v j / (f v * (1 - ε * f v))) =
      dirTemp f i * ∇ (negInvLogOneSub ε f) v j := fun v ↦ by
    rw [grad_negInvLogOneSub hε hκ₀ hf_cd hkap]
    field_simp [(hf_pos v).ne', (hκ₀.trans_le (hkap v)).ne']
  have hident : ∀ v : E3, dirTemp f i * ∇ (negInvLogOneSub ε f) v j =
      f v * (lfdLogIntegral ε f * v j) -
        f v * (ε⁻¹ * ∫ w, Real.log (1 - ε * f w) * w j) -
        f v * ∫ w, w i * f w * lfdCrossTerm ε f i j v w := fun v ↦ by
    have hp := integral_coord_mul_lfdCrossTerm hε hκ₀ hf hf_pos hf_cd hkap hoff hd hv3d hij v
    have hmul := congrArg (fun x : ℝ ↦ f v * x) hp
    dsimp only at hmul
    have h1 : f v * (dirTemp f i * (∇ f v j / (f v * (1 - ε * f v)) - lfdLogIntegral ε f * v j)) =
        dirTemp f i * ∇ (negInvLogOneSub ε f) v j -
          f v * (dirTemp f i * lfdLogIntegral ε f * v j) := by
      calc f v * (dirTemp f i * (∇ f v j / (f v * (1 - ε * f v)) - lfdLogIntegral ε f * v j))
          = f v * (dirTemp f i * ∇ f v j / (f v * (1 - ε * f v))) -
              f v * (dirTemp f i * lfdLogIntegral ε f * v j) := by ring
        _ = dirTemp f i * ∇ (negInvLogOneSub ε f) v j -
              f v * (dirTemp f i * lfdLogIntegral ε f * v j) := by rw [hprin2 v]
    linarith
  have h_vj_int : Integrable (fun v : E3 ↦ f v * (lfdLogIntegral ε f * v j)) volume :=
    ((hf.integrable_coord_mul hf0 j).const_mul (lfdLogIntegral ε f)).congr
      (ae_of_all _ fun v ↦ by dsimp only; ring)
  have h_c_int : Integrable (fun v : E3 ↦ f v * (ε⁻¹ * ∫ w, Real.log (1 - ε * f w) * w j)) volume :=
    hf.integrable.mul_const _
  have h_vjc : Integrable
      (fun v : E3 ↦ f v * (lfdLogIntegral ε f * v j) -
        f v * (ε⁻¹ * ∫ w, Real.log (1 - ε * f w) * w j)) volume :=
    h_vj_int.sub h_c_int
  have h_in_int :
      Integrable (fun v : E3 ↦ f v * ∫ w, w i * f w * lfdCrossTerm ε f i j v w) volume := by
    have hmeas_prod : AEStronglyMeasurable
        (fun p : E3 × E3 ↦ f p.1 * (p.2 i * f p.2 * lfdCrossTerm ε f i j p.1 p.2))
        (volume.prod volume) :=
      hint_prod.aestronglyMeasurable.congr
        (ae_of_all _ fun p ↦ show f p.1 * f p.2 * p.2 i * lfdCrossTerm ε f i j p.1 p.2 =
          f p.1 * (p.2 i * f p.2 * lfdCrossTerm ε f i j p.1 p.2) by ring)
    have hmeas_all : AEStronglyMeasurable
        (fun v : E3 ↦ f v * ∫ w, w i * f w * lfdCrossTerm ε f i j v w) volume :=
      (AEStronglyMeasurable.integral_prod_right' hmeas_prod).congr
        (ae_of_all _ fun v ↦ by dsimp only; exact integral_const_mul _ _)
    refine ((integrable_prod_iff hint_prod.aestronglyMeasurable).mp hint_prod).2.mono'
      hmeas_all (ae_of_all _ fun v ↦ ?_)
    dsimp only
    rw [norm_mul, Real.norm_of_nonneg (hf0 v)]
    calc f v * ‖∫ w, w i * f w * lfdCrossTerm ε f i j v w‖
        ≤ f v * ∫ w, ‖w i * f w * lfdCrossTerm ε f i j v w‖ :=
          mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (hf0 v)
      _ = ∫ w, f v * ‖w i * f w * lfdCrossTerm ε f i j v w‖ := (integral_const_mul _ _).symm
      _ = ∫ w, ‖f v * f w * w i * lfdCrossTerm ε f i j v w‖ := by
          congr 1; funext w
          rw [show f v * f w * w i * lfdCrossTerm ε f i j v w =
              f v * (w i * f w * lfdCrossTerm ε f i j v w) by ring]
          simp only [norm_mul, Real.norm_of_nonneg (hf0 v)]
  have hint_all := congrArg (fun g : E3 → ℝ ↦ ∫ v, g v) (funext hident)
  dsimp only at hint_all
  rw [integral_const_mul, hzero_dL, mul_zero,
    integral_sub h_vjc h_in_int, integral_sub h_vj_int h_c_int,
    show ∫ v : E3, f v * (lfdLogIntegral ε f * v j) =
      lfdLogIntegral ε f * ∫ v : E3, v j * f v by
      rw [← integral_const_mul]; congr 1; funext v; ring,
    hf.integral_coord_eq_zero hf0 j, mul_zero, zero_sub, integral_mul_const, hf.1, one_mul,
    show ∫ v : E3, f v * ∫ w, w i * f w * lfdCrossTerm ε f i j v w =
      ∫ v : E3, ∫ w : E3, f v * f w * w i * lfdCrossTerm ε f i j v w by
      congr 1; funext v; rw [← integral_const_mul]; congr 1; funext w; ring,
    ← integral_prod _ hint_prod] at hint_all
  linarith

/-- Log-moment bound:
`|ε⁻¹ * ∫ w, Real.log (1 - ε * f w) * w j| ≤
√2 * κ₀⁻¹ * D_{γ,LFD}(f) ^ (1 / 2) * Σ_γ(f) ^ (1 / 2)` for `i ≠ j`. -/
theorem abs_lfdLogMoment_le {γ : ℝ} (hγ : γ ∈ Icc (0 : ℝ) 1) {ε κ₀ : ℝ}
    (hε : 0 < ε) (hκ₀ : 0 < κ₀) {f : E3 → ℝ}
    (hf : IsNormalizedDensity f) (hf_pos : ∀ v, 0 < f v) (hf_cd : ContDiff ℝ 1 f)
    (hkap : ∀ v, κ₀ ≤ 1 - ε * f v)
    (hoff : ∀ a b : Fin 3, a ≠ b → ∫ w, f w * w a * w b = 0)
    (hf_L2 : MemLp f 2 volume)
    (hd : Integrable (fun v ↦ ‖∇ f v‖) volume)
    (hv3d : Integrable (fun v ↦ ‖v‖ ^ 3 * ‖∇ f v‖) volume)
    (hdiss_int : Integrable (lfdDissipationIntegrand γ ε f) (volume.prod volume))
    {i j : Fin 3} (hij : i ≠ j) :
    |ε⁻¹ * ∫ w, Real.log (1 - ε * f w) * w j| ≤
      √2 * κ₀⁻¹ * (lfdDissipation γ ε f) ^ (1 / 2 : ℝ) *
        (lfdSigmaKernel γ f) ^ (1 / 2 : ℝ) := by
  rw [lfdLogMoment_eq_double_integral hγ hε hκ₀ hf hf_pos hf_cd hkap hoff hf_L2 hd hv3d
    hdiss_int hij, abs_neg]
  exact (lfdLogMoment_cs hγ hκ₀ hf hf_pos hkap hf_L2 hdiss_int hij).2

private lemma integrable_coord_lfdFisher_of_lfdFisher {ε : ℝ} {f : E3 → ℝ}
    (hf_meas : AEStronglyMeasurable f volume) (hf0 : ∀ v, 0 ≤ f v)
    (hfisher : Integrable
      (fun v ↦ ‖(f v * (1 - ε * f v))⁻¹ • ∇ f v - lfdLogIntegral ε f • v‖ ^ 2 * f v) volume)
    (j : Fin 3) :
    Integrable (fun v ↦ (∇ f v j / (f v * (1 - ε * f v)) - lfdLogIntegral ε f * v j) ^ 2 * f v)
      volume := by
  have hg_meas : AEStronglyMeasurable (fun v : E3 ↦ f v * (1 - ε * f v)) volume :=
    hf_meas.mul (aestronglyMeasurable_const.sub (hf_meas.const_mul ε))
  refine hfisher.mono' (((((aem_coord_grad f j).aemeasurable.div
    hg_meas.aemeasurable).aestronglyMeasurable.sub
    ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.aestronglyMeasurable.const_mul _)).pow 2).mul
    hf_meas) (ae_of_all _ fun v ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hf0 v))]
  refine mul_le_mul_of_nonneg_right ?_ (hf0 v)
  have hcoord : ∇ f v j / (f v * (1 - ε * f v)) - lfdLogIntegral ε f * v j =
      ((f v * (1 - ε * f v))⁻¹ • ∇ f v - lfdLogIntegral ε f • v) j := by
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, inv_mul_eq_div]
  rw [hcoord, ← sq_abs, ← Real.norm_eq_abs]
  exact pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le _ j) 2

private lemma aestronglyMeasurable_lfdCrossTerm_right (ε : ℝ) {f : E3 → ℝ}
    (hf_meas : AEStronglyMeasurable f volume) (i j : Fin 3) (v : E3) :
    AEStronglyMeasurable (fun w : E3 ↦ lfdCrossTerm ε f i j v w) volume := by
  have hg_meas : AEStronglyMeasurable (fun w : E3 ↦ f w * (1 - ε * f w)) volume :=
    hf_meas.mul (aestronglyMeasurable_const.sub (hf_meas.const_mul ε))
  have hwk : ∀ k : Fin 3, AEStronglyMeasurable (fun w : E3 ↦ w k) volume := fun k ↦
    (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.aestronglyMeasurable
  simp_rw [lfdCrossTerm_def]
  exact ((aestronglyMeasurable_const.sub (hwk i)).mul
      (aestronglyMeasurable_const.sub
        ((aem_coord_grad f j).aemeasurable.div hg_meas.aemeasurable).aestronglyMeasurable)).sub
    ((aestronglyMeasurable_const.sub (hwk j)).mul
      (aestronglyMeasurable_const.sub
        ((aem_coord_grad f i).aemeasurable.div hg_meas.aemeasurable).aestronglyMeasurable))

/-- Coordinate LFD Fisher-functional estimate (`\label{sec4}`, line 627) for `i ≠ j` under
vanishing off-diagonal covariance and `1 / 2 ≤ I_i(f)`. -/
theorem integral_coord_lfdFisher_le {γ : ℝ} (hγ : γ ∈ Icc (0 : ℝ) 1) {ε κ₀ : ℝ}
    (hε : 0 < ε) (hκ₀ : 0 < κ₀) {f : E3 → ℝ}
    (hf : IsNormalizedDensity f) (hf_pos : ∀ v, 0 < f v) (hf_cd : ContDiff ℝ 1 f)
    (hkap : ∀ v, κ₀ ≤ 1 - ε * f v)
    (hoff : ∀ a b : Fin 3, a ≠ b → ∫ w, f w * w a * w b = 0)
    (hf_L2 : MemLp f 2 volume) (hg_L2 : MemLp (fun v ↦ ‖v‖ ^ 2 * f v) 2 volume)
    (hd : Integrable (fun v ↦ ‖∇ f v‖) volume)
    (hv3d : Integrable (fun v ↦ ‖v‖ ^ 3 * ‖∇ f v‖) volume)
    (hfisher : Integrable
      (fun v ↦ ‖(f v * (1 - ε * f v))⁻¹ • ∇ f v - lfdLogIntegral ε f • v‖ ^ 2 * f v) volume)
    (hdiss_int : Integrable (lfdDissipationIntegrand γ ε f) (volume.prod volume))
    {i j : Fin 3} (hTi_half : (1 / 2 : ℝ) ≤ dirTemp f i) (hij : i ≠ j) :
    ∫ v, (∇ f v j / (f v * (1 - ε * f v)) - lfdLogIntegral ε f * v j) ^ 2 * f v ≤
      12 * (dirTemp f i - 1) ^ 2 * lfdLogIntegral ε f ^ 2 * dirTemp f j +
        24 * κ₀ ^ (-(2 : ℝ)) * lfdDissipation γ ε f * lfdSigmaKernel γ f +
        12 * (∫ p, f p.1 * f p.2 * ‖p.1 - p.2‖ ^ γ * lfdCrossTerm ε f i j p.1 p.2 ^ 2
              ∂(volume.prod volume)) * landauSigmaSup γ f := by
  have hf0 : ∀ v, 0 ≤ f v := fun v ↦ (hf_pos v).le
  have hf1_nn : ∀ v, 0 ≤ 1 - ε * f v := fun v ↦ hκ₀.le.trans (hkap v)
  have hf_meas := hf.integrable.aestronglyMeasurable
  have hint_q := integrable_lfdCrossTerm_sq_unweighted hγ.1 hκ₀ hf_meas hf_pos hkap hdiss_int hij
  have hbdd := bddAbove_range_integral_mul_norm_sub_rpow_neg_mul_norm_sq hγ hf hf0 hg_L2
  have hlog_bd :=
    abs_lfdLogMoment_le hγ hε hκ₀ hf hf_pos hf_cd hkap hoff hf_L2 hd hv3d hdiss_int hij
  have hlog_sq : (ε⁻¹ * ∫ w, Real.log (1 - ε * f w) * w j) ^ 2 ≤
      2 * κ₀ ^ (-(2 : ℝ)) * lfdDissipation γ ε f * lfdSigmaKernel γ f := by
    rw [← sq_abs]
    refine (pow_le_pow_left₀ (abs_nonneg _) hlog_bd 2).trans_eq ?_
    have hk_sq : (κ₀⁻¹) ^ (2 : ℕ) = κ₀ ^ (-(2 : ℝ)) := by
      rw [Real.rpow_neg hκ₀.le, show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast, inv_pow]
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), hk_sq]
    simp_rw [← Real.sqrt_eq_rpow]
    rw [Real.sq_sqrt (lfdDissipation_nonneg (γ := γ) (ε := ε) hf0 hf1_nn),
      Real.sq_sqrt (lfdSigmaKernel_nonneg (γ := γ) hf0)]
  have hint_vj2 : Integrable (fun v : E3 ↦ f v * (v j) ^ 2) volume :=
    (hf.integrable_coord_mul_coord hf0 j j).congr (ae_of_all _ fun v ↦ by dsimp only; ring)
  have hint_inner : Integrable
      (fun v : E3 ↦ f v * ∫ w, f w * ‖v - w‖ ^ γ * lfdCrossTerm ε f i j v w ^ 2) volume := by
    refine ((integrable_prod_iff hint_q.aestronglyMeasurable).mp hint_q).2.congr
      (ae_of_all _ fun v ↦ ?_)
    dsimp only
    simp_rw [show (fun w : E3 ↦ ‖f v * f w * ‖v - w‖ ^ γ * lfdCrossTerm ε f i j v w ^ 2‖) =
        fun w ↦ f v * (f w * ‖v - w‖ ^ γ * lfdCrossTerm ε f i j v w ^ 2) by
      funext w
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (hf0 v) (hf0 w))
        (Real.rpow_nonneg (norm_nonneg _) _)) (sq_nonneg _))]
      ring]
    rw [integral_const_mul]
  have hae_slice : ∀ᵐ v : E3 ∂volume,
      Integrable (fun w ↦ f w * ‖v - w‖ ^ γ * lfdCrossTerm ε f i j v w ^ 2) volume := by
    filter_upwards [((integrable_prod_iff hint_q.aestronglyMeasurable).mp hint_q).1] with v hv
    refine (hv.const_mul (f v)⁻¹).congr (ae_of_all _ fun w ↦ ?_)
    dsimp only; field_simp [(hf_pos v).ne']
  have hae_pt : ∀ᵐ v : E3 ∂volume,
      dirTemp f i ^ 2 *
          ((∇ f v j / (f v * (1 - ε * f v)) - lfdLogIntegral ε f * v j) ^ 2 * f v) ≤
        3 * (dirTemp f i - 1) ^ 2 * lfdLogIntegral ε f ^ 2 * (f v * (v j) ^ 2) +
          (6 * κ₀ ^ (-(2 : ℝ)) * lfdDissipation γ ε f * lfdSigmaKernel γ f) * f v +
          3 * landauSigmaSup γ f *
            (f v * ∫ w, f w * ‖v - w‖ ^ γ * lfdCrossTerm ε f i j v w ^ 2) := by
    filter_upwards [hae_slice] with v ha₁_int
    have hprin := integral_coord_mul_lfdCrossTerm hε hκ₀ hf hf_pos hf_cd hkap hoff hd hv3d hij v
    have hwi_le : ∀ w : E3, (w i) ^ 2 ≤ ‖w‖ ^ 2 := fun w ↦ by
      rw [← sq_abs, ← Real.norm_eq_abs]
      exact pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le w i) 2
    have ha₂_int : Integrable (fun w ↦ f w * ‖v - w‖ ^ (-γ) * (w i) ^ 2) volume := by
      refine (integrable_mul_norm_sub_rpow_neg_mul_norm_sq hγ hf hg_L2 v).mono'
        ((hf_meas.mul ((continuous_const.sub continuous_id).norm.measurable.pow_const
          (-γ)).aestronglyMeasurable).mul
          ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.aestronglyMeasurable.pow 2))
        (ae_of_all _ fun w ↦ ?_)
      have hpre_nn : 0 ≤ f w * ‖v - w‖ ^ (-γ) :=
        mul_nonneg (hf0 w) (Real.rpow_nonneg (norm_nonneg _) _)
      rw [Real.norm_of_nonneg (mul_nonneg hpre_nn (sq_nonneg _))]
      exact mul_le_mul_of_nonneg_left (hwi_le w) hpre_nn
    have hcs_slice := (sq_integral_mul_le_of_rpow_split hf_meas hf0
      (r := fun w ↦ ‖v - w‖) (A := fun w ↦ lfdCrossTerm ε f i j v w) (B := fun w ↦ w i)
      ((continuous_const.sub continuous_id).norm.aestronglyMeasurable) (fun _ ↦ norm_nonneg _)
      (fun w hq ↦ norm_pos_iff.mpr fun hsub ↦ hq (by
        change v - w = 0 at hsub
        rw [sub_eq_zero.mp hsub, lfdCrossTerm_def]; ring))
      (aestronglyMeasurable_lfdCrossTerm_right ε hf_meas i j v)
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.aestronglyMeasurable ha₁_int ha₂_int).2
    dsimp only [Pi.sub_apply, id_eq] at hcs_slice
    have h2_le_sig : ∫ w, f w * ‖v - w‖ ^ (-γ) * (w i) ^ 2 ≤ landauSigmaSup γ f :=
      (integral_mono ha₂_int (integrable_mul_norm_sub_rpow_neg_mul_norm_sq hγ hf hg_L2 v) fun w ↦
        mul_le_mul_of_nonneg_left (hwi_le w)
          (mul_nonneg (hf0 w) (Real.rpow_nonneg (norm_nonneg _) _))).trans
        (integral_mul_norm_sub_rpow_neg_mul_norm_sq_le_landauSigmaSup hbdd v)
    have hsq_cs : (∫ w, w i * f w * lfdCrossTerm ε f i j v w) ^ 2 ≤
        (∫ w, f w * ‖v - w‖ ^ γ * lfdCrossTerm ε f i j v w ^ 2) * landauSigmaSup γ f := by
      rw [show (fun w : E3 ↦ w i * f w * lfdCrossTerm ε f i j v w) =
          fun w ↦ f w * lfdCrossTerm ε f i j v w * w i by funext w; ring, ← sq_abs]
      have h1_nn : 0 ≤ ∫ w, f w * ‖v - w‖ ^ γ * lfdCrossTerm ε f i j v w ^ 2 :=
        integral_nonneg fun w ↦ mul_nonneg (mul_nonneg (hf0 w)
          (Real.rpow_nonneg (norm_nonneg _) _)) (sq_nonneg _)
      have h2_nn : 0 ≤ ∫ w, f w * ‖v - w‖ ^ (-γ) * (w i) ^ 2 :=
        integral_nonneg fun w ↦ mul_nonneg (mul_nonneg (hf0 w)
          (Real.rpow_nonneg (norm_nonneg _) _)) (sq_nonneg _)
      refine (pow_le_pow_left₀ (abs_nonneg _) hcs_slice 2).trans ?_
      rw [mul_pow]; simp_rw [← Real.sqrt_eq_rpow]; rw [Real.sq_sqrt h1_nn, Real.sq_sqrt h2_nn]
      exact mul_le_mul_of_nonneg_left h2_le_sig h1_nn
    have h3sq : ∀ a b c : ℝ, (a - b - c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := fun a b c ↦ by
      nlinarith [sq_nonneg (a + b), sq_nonneg (a + c), sq_nonneg (b - c)]
    have hstep : dirTemp f i ^ 2 *
          (∇ f v j / (f v * (1 - ε * f v)) - lfdLogIntegral ε f * v j) ^ 2 ≤
        3 * (dirTemp f i - 1) ^ 2 * lfdLogIntegral ε f ^ 2 * (v j) ^ 2 +
          6 * κ₀ ^ (-(2 : ℝ)) * lfdDissipation γ ε f * lfdSigmaKernel γ f +
          3 * landauSigmaSup γ f * ∫ w, f w * ‖v - w‖ ^ γ * lfdCrossTerm ε f i j v w ^ 2 := by
      have hsq_id : dirTemp f i ^ 2 *
            (∇ f v j / (f v * (1 - ε * f v)) - lfdLogIntegral ε f * v j) ^ 2 =
          (-(dirTemp f i - 1) * lfdLogIntegral ε f * v j -
            (ε⁻¹ * ∫ w, Real.log (1 - ε * f w) * w j) -
            ∫ w, w i * f w * lfdCrossTerm ε f i j v w) ^ 2 := by
        rw [← mul_pow, hprin]
      have ha_sq : (-(dirTemp f i - 1) * lfdLogIntegral ε f * v j) ^ 2 =
          (dirTemp f i - 1) ^ 2 * lfdLogIntegral ε f ^ 2 * (v j) ^ 2 := by ring
      have h3_cs : 3 * (∫ w, w i * f w * lfdCrossTerm ε f i j v w) ^ 2 ≤
          3 * landauSigmaSup γ f * ∫ w, f w * ‖v - w‖ ^ γ * lfdCrossTerm ε f i j v w ^ 2 := by
        linarith [hsq_cs, mul_comm (∫ w, f w * ‖v - w‖ ^ γ * lfdCrossTerm ε f i j v w ^ 2)
          (landauSigmaSup γ f)]
      have htri := h3sq (-(dirTemp f i - 1) * lfdLogIntegral ε f * v j)
        (ε⁻¹ * ∫ w, Real.log (1 - ε * f w) * w j) (∫ w, w i * f w * lfdCrossTerm ε f i j v w)
      linarith
    calc dirTemp f i ^ 2 *
          ((∇ f v j / (f v * (1 - ε * f v)) - lfdLogIntegral ε f * v j) ^ 2 * f v)
        = (dirTemp f i ^ 2 *
            (∇ f v j / (f v * (1 - ε * f v)) - lfdLogIntegral ε f * v j) ^ 2) * f v := by ring
      _ ≤ (3 * (dirTemp f i - 1) ^ 2 * lfdLogIntegral ε f ^ 2 * (v j) ^ 2 +
            6 * κ₀ ^ (-(2 : ℝ)) * lfdDissipation γ ε f * lfdSigmaKernel γ f +
            3 * landauSigmaSup γ f * ∫ w, f w * ‖v - w‖ ^ γ * lfdCrossTerm ε f i j v w ^ 2) *
            f v := mul_le_mul_of_nonneg_right hstep (hf0 v)
      _ = _ := by ring
  have h_int_bound : dirTemp f i ^ 2 *
      ∫ v, (∇ f v j / (f v * (1 - ε * f v)) - lfdLogIntegral ε f * v j) ^ 2 * f v ≤
      3 * (dirTemp f i - 1) ^ 2 * lfdLogIntegral ε f ^ 2 * dirTemp f j +
        6 * κ₀ ^ (-(2 : ℝ)) * lfdDissipation γ ε f * lfdSigmaKernel γ f +
        3 * (∫ p, f p.1 * f p.2 * ‖p.1 - p.2‖ ^ γ * lfdCrossTerm ε f i j p.1 p.2 ^ 2
              ∂(volume.prod volume)) * landauSigmaSup γ f := by
    rw [← integral_const_mul]
    have hterm1_int : Integrable (fun v : E3 ↦
        3 * (dirTemp f i - 1) ^ 2 * lfdLogIntegral ε f ^ 2 * (f v * (v j) ^ 2)) volume :=
      hint_vj2.const_mul (3 * (dirTemp f i - 1) ^ 2 * lfdLogIntegral ε f ^ 2)
    have hterm2_int : Integrable (fun v : E3 ↦
        (6 * κ₀ ^ (-(2 : ℝ)) * lfdDissipation γ ε f * lfdSigmaKernel γ f) * f v) volume :=
      hf.integrable.const_mul (6 * κ₀ ^ (-(2 : ℝ)) * lfdDissipation γ ε f * lfdSigmaKernel γ f)
    have hterm3_int : Integrable (fun v : E3 ↦
        3 * landauSigmaSup γ f *
          (f v * ∫ w, f w * ‖v - w‖ ^ γ * lfdCrossTerm ε f i j v w ^ 2)) volume :=
      hint_inner.const_mul (3 * landauSigmaSup γ f)
    have hterm12_int : Integrable (fun v : E3 ↦
        3 * (dirTemp f i - 1) ^ 2 * lfdLogIntegral ε f ^ 2 * (f v * (v j) ^ 2) +
          (6 * κ₀ ^ (-(2 : ℝ)) * lfdDissipation γ ε f * lfdSigmaKernel γ f) * f v) volume :=
      hterm1_int.add hterm2_int
    refine (integral_mono_ae
      ((integrable_coord_lfdFisher_of_lfdFisher hf_meas hf0 hfisher j).const_mul _)
      (hterm12_int.add hterm3_int) hae_pt).trans_eq ?_
    dsimp only [Pi.add_apply]
    rw [integral_add hterm12_int hterm3_int, integral_add hterm1_int hterm2_int,
      integral_const_mul, integral_const_mul, integral_const_mul, hf.1, mul_one, ← dirTemp_def,
      integral_prod _ hint_q,
      show ∫ v : E3, f v * ∫ w, f w * ‖v - w‖ ^ γ * lfdCrossTerm ε f i j v w ^ 2 =
          ∫ v : E3, ∫ w : E3, f v * f w * ‖v - w‖ ^ γ * lfdCrossTerm ε f i j v w ^ 2 by
        congr 1; funext v; rw [← integral_const_mul]; congr 1; funext w; ring]
    ring
  have hsq_half : (1 / 4 : ℝ) ≤ dirTemp f i ^ 2 := by nlinarith [sq_nonneg (dirTemp f i - 1 / 2)]
  have h_int_nn : 0 ≤ ∫ v, (∇ f v j / (f v * (1 - ε * f v)) - lfdLogIntegral ε f * v j) ^ 2 * f v :=
    integral_nonneg fun v ↦ mul_nonneg (sq_nonneg _) (hf0 v)
  nlinarith

/-- Kernel-functional LFD Fisher estimate (`\label{sec4}`, line 632) under vanishing off-diagonal
covariance and `D_{γ,LFD}(f) * s_γ(f) * κ₀⁻¹ ≤ 27 / 32`. -/
theorem lfdFisherFunctional_le_kernel_form {γ : ℝ} (hγ : γ ∈ Icc (0 : ℝ) 1) {ε κ₀ : ℝ}
    (hε : 0 < ε) (hκ₀ : 0 < κ₀) {f : E3 → ℝ}
    (hf : IsNormalizedDensity f) (hf_pos : ∀ v, 0 < f v) (hf_cd : ContDiff ℝ 1 f)
    (hkap : ∀ v, κ₀ ≤ 1 - ε * f v)
    (hoff : ∀ a b : Fin 3, a ≠ b → ∫ w, f w * w a * w b = 0)
    (hf4 : Integrable (fun v ↦ ‖v‖ ^ 4 * f v) volume) (hf_L2 : MemLp f 2 volume)
    (hg_L2 : MemLp (fun v ↦ ‖v‖ ^ 2 * f v) 2 volume)
    (hd : Integrable (fun v ↦ ‖∇ f v‖) volume)
    (hv3d : Integrable (fun v ↦ ‖v‖ ^ 3 * ‖∇ f v‖) volume)
    (hfisher : Integrable
      (fun v ↦ ‖(f v * (1 - ε * f v))⁻¹ • ∇ f v - lfdLogIntegral ε f • v‖ ^ 2 * f v) volume)
    (hdiss_int : Integrable (lfdDissipationIntegrand γ ε f) (volume.prod volume))
    (hcond : lfdDissipation γ ε f * landauFourthMomentKernel γ f * κ₀⁻¹ ≤ 27 / 32) :
    lfdFisherFunctional ε f ≤
      (32 / 3 * κ₀⁻¹ * lfdLogIntegral ε f ^ 2 * landauFourthMomentKernel γ f +
        72 * κ₀ ^ (-(2 : ℝ)) * lfdSigmaKernel γ f +
        24 * κ₀ ^ (-(2 : ℝ)) * landauSigmaSup γ f) * lfdDissipation γ ε f := by
  have hf0 : ∀ v, 0 ≤ f v := fun v ↦ (hf_pos v).le
  have hf1_nn : ∀ v, 0 ≤ 1 - ε * f v := fun v ↦ hκ₀.le.trans (hkap v)
  have hf_meas := hf.integrable.aestronglyMeasurable
  have hsig_nn := landauSigmaSup_nonneg (γ := γ) hf0
  have hcoord_bd : ∀ j : Fin 3,
      ∫ v, (∇ f v j / (f v * (1 - ε * f v)) - lfdLogIntegral ε f * v j) ^ 2 * f v ≤
        (32 / 9 : ℝ) * κ₀⁻¹ * lfdLogIntegral ε f ^ 2 * dirTemp f j *
            landauFourthMomentKernel γ f * lfdDissipation γ ε f +
          24 * κ₀ ^ (-(2 : ℝ)) * lfdDissipation γ ε f * lfdSigmaKernel γ f +
          12 * (∫ p, f p.1 * f p.2 * ‖p.1 - p.2‖ ^ γ * lfdCrossTerm ε f j (j + 1) p.1 p.2 ^ 2
                ∂(volume.prod volume)) * landauSigmaSup γ f := by
    intro j
    have hij : j + 1 ≠ j := by fin_cases j <;> decide
    have hhalf := lfd_half_le_dirTemp_of_le hγ hε hκ₀ hf hf_pos hf_cd hkap hf4 hf_L2 hd hv3d
      hdiss_int hcond (j + 1)
    have huti := integral_coord_lfdFisher_le hγ hε hκ₀ hf hf_pos hf_cd hkap hoff hf_L2 hg_L2 hd
      hv3d hfisher hdiss_int hhalf hij
    have hdev := lfd_dirTemp_sub_one_sq_le hγ hε hκ₀ hf hf_pos hf_cd hkap hf4 hf_L2 hd hv3d
      hdiss_int (j + 1)
    have hswap_q : (∫ p, f p.1 * f p.2 * ‖p.1 - p.2‖ ^ γ *
          lfdCrossTerm ε f (j + 1) j p.1 p.2 ^ 2 ∂(volume.prod volume)) =
        ∫ p, f p.1 * f p.2 * ‖p.1 - p.2‖ ^ γ *
          lfdCrossTerm ε f j (j + 1) p.1 p.2 ^ 2 ∂(volume.prod volume) := by
      congr 1; funext p; rw [lfdCrossTerm_swap_idx, neg_sq]
    have hTj_nn := dirTemp_nonneg hf0 j
    have hK2_nn : 0 ≤ lfdLogIntegral ε f ^ 2 := sq_nonneg _
    have h12 : 12 * (dirTemp f (j + 1) - 1) ^ 2 * lfdLogIntegral ε f ^ 2 * dirTemp f j ≤
        (32 / 9 : ℝ) * κ₀⁻¹ * lfdLogIntegral ε f ^ 2 * dirTemp f j *
          landauFourthMomentKernel γ f * lfdDissipation γ ε f := by
      have hm := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hdev (by norm_num : (0 : ℝ) ≤ 12))
        (mul_nonneg hK2_nn hTj_nn)
      linarith
    rw [hswap_q] at huti; linarith
  have hdecomp : lfdFisherFunctional ε f =
      ∑ j : Fin 3, ∫ v, (∇ f v j / (f v * (1 - ε * f v)) - lfdLogIntegral ε f * v j) ^ 2 * f v := by
    rw [lfdFisherFunctional_def, ← integral_finsetSum Finset.univ
      (fun j _ ↦ integrable_coord_lfdFisher_of_lfdFisher hf_meas hf0 hfisher j)]
    congr 1; funext v
    rw [EuclideanSpace.norm_sq_eq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Real.norm_eq_abs, sq_abs, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    congr 2; field_simp [(hf_pos v).ne', (hκ₀.trans_le (hkap v)).ne']
  rw [hdecomp]
  have hsum_le : ∑ j : Fin 3,
      ∫ v, (∇ f v j / (f v * (1 - ε * f v)) - lfdLogIntegral ε f * v j) ^ 2 * f v ≤
      (32 / 3 : ℝ) * κ₀⁻¹ * lfdLogIntegral ε f ^ 2 * landauFourthMomentKernel γ f *
          lfdDissipation γ ε f +
        72 * κ₀ ^ (-(2 : ℝ)) * lfdDissipation γ ε f * lfdSigmaKernel γ f +
        12 * (∑ j : Fin 3, ∫ p, f p.1 * f p.2 * ‖p.1 - p.2‖ ^ γ *
          lfdCrossTerm ε f j (j + 1) p.1 p.2 ^ 2 ∂(volume.prod volume)) * landauSigmaSup γ f := by
    refine (Finset.sum_le_sum fun j _ ↦ hcoord_bd j).trans_eq ?_
    have hT3 := sum_dirTemp_eq_three hf hf0
    simp only [Fin.sum_univ_three] at hT3 ⊢
    linear_combination ((32 / 9 : ℝ) * κ₀⁻¹ * lfdLogIntegral ε f ^ 2 *
      landauFourthMomentKernel γ f * lfdDissipation γ ε f) * hT3
  have hsumQ : ∑ j : Fin 3, ∫ p, f p.1 * f p.2 * ‖p.1 - p.2‖ ^ γ *
        lfdCrossTerm ε f j (j + 1) p.1 p.2 ^ 2 ∂(volume.prod volume) ≤
      2 * κ₀ ^ (-(2 : ℝ)) * lfdDissipation γ ε f := by
    have hD_w := lfdDissipation_eq_half_sum_crossTerm hγ.1 ε hf_meas hf0 hf1_nn hdiss_int
    have hpt_sum : ∀ p : E3 × E3,
        ∑ j : Fin 3, f p.1 * f p.2 * ‖p.1 - p.2‖ ^ γ * lfdCrossTerm ε f j (j + 1) p.1 p.2 ^ 2 ≤
          κ₀ ^ (-(2 : ℝ)) * (2 * lfdDissipationIntegrand γ ε f p) := fun p ↦ by
      rw [lfdDissipationIntegrand_eq_crossTerm hγ.1 ε f p, Real.rpow_neg hκ₀.le,
        show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
      have hκ_sq : κ₀ ^ 2 ≤ (1 - ε * f p.1) * (1 - ε * f p.2) := by
        rw [sq]; exact mul_le_mul (hkap p.1) (hkap p.2) hκ₀.le (hf1_nn p.1)
      have hrest : 0 ≤ f p.1 * f p.2 * ‖p.1 - p.2‖ ^ γ *
          ∑ j : Fin 3, lfdCrossTerm ε f j (j + 1) p.1 p.2 ^ 2 :=
        mul_nonneg (mul_nonneg (mul_nonneg (hf0 p.1) (hf0 p.2))
          (Real.rpow_nonneg (norm_nonneg _) _)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      rw [← Finset.mul_sum]
      calc f p.1 * f p.2 * ‖p.1 - p.2‖ ^ γ * ∑ j : Fin 3, lfdCrossTerm ε f j (j + 1) p.1 p.2 ^ 2
          = (κ₀ ^ 2)⁻¹ * (κ₀ ^ 2 * (f p.1 * f p.2 * ‖p.1 - p.2‖ ^ γ *
              ∑ j : Fin 3, lfdCrossTerm ε f j (j + 1) p.1 p.2 ^ 2)) := by field_simp [hκ₀.ne']
        _ ≤ (κ₀ ^ 2)⁻¹ * (((1 - ε * f p.1) * (1 - ε * f p.2)) *
              (f p.1 * f p.2 * ‖p.1 - p.2‖ ^ γ *
              ∑ j : Fin 3, lfdCrossTerm ε f j (j + 1) p.1 p.2 ^ 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hκ_sq hrest) (by positivity)
        _ = (κ₀ ^ 2)⁻¹ * (2 * ((1 / 2) * f p.1 * (1 - ε * f p.1) * f p.2 * (1 - ε * f p.2) *
              ‖p.1 - p.2‖ ^ γ * ∑ j : Fin 3, lfdCrossTerm ε f j (j + 1) p.1 p.2 ^ 2)) := by ring
    have hint_j : ∀ j : Fin 3, Integrable (fun p : E3 × E3 ↦
        f p.1 * f p.2 * ‖p.1 - p.2‖ ^ γ * lfdCrossTerm ε f j (j + 1) p.1 p.2 ^ 2)
        (volume.prod volume) := fun j ↦
      integrable_lfdCrossTerm_sq_unweighted hγ.1 hκ₀ hf_meas hf_pos hkap hdiss_int
        (by fin_cases j <;> decide)
    rw [← integral_finsetSum Finset.univ (fun j _ ↦ hint_j j)]
    refine (integral_mono (integrable_finsetSum Finset.univ fun j _ ↦ hint_j j)
      ((hdiss_int.const_mul 2).const_mul (κ₀ ^ (-(2 : ℝ)))) hpt_sum).trans_eq ?_
    rw [integral_const_mul, integral_const_mul, lfdDissipation_def]; ring
  nlinarith

/-- Diagonal-covariance case of Proposition 2 (`\eqref{rlfd_LFD}`). -/
theorem lfdFisherFunctional_le_of_offDiag_cov_eq_zero {γ : ℝ} (hγ : γ ∈ Icc (0 : ℝ) 1) {ε κ₀ : ℝ}
    (hε : 0 < ε) (hκ₀ : 0 < κ₀) {f : E3 → ℝ}
    (hf : IsNormalizedDensity f) (hf_pos : ∀ v, 0 < f v) (hf_cd : ContDiff ℝ 1 f)
    (hkap : ∀ v, κ₀ ≤ 1 - ε * f v)
    (hoff : ∀ a b : Fin 3, a ≠ b → ∫ w, f w * w a * w b = 0)
    (hf4 : Integrable (fun v ↦ ‖v‖ ^ 4 * f v) volume) (hf_L2 : MemLp f 2 volume)
    (hg_L2 : MemLp (fun v ↦ ‖v‖ ^ 2 * f v) 2 volume)
    (hd : Integrable (fun v ↦ ‖∇ f v‖) volume)
    (hv3d : Integrable (fun v ↦ ‖v‖ ^ 3 * ‖∇ f v‖) volume)
    (hfisher : Integrable
      (fun v ↦ ‖(f v * (1 - ε * f v))⁻¹ • ∇ f v - lfdLogIntegral ε f • v‖ ^ 2 * f v) volume)
    (hdiss_int : Integrable (lfdDissipationIntegrand γ ε f) (volume.prod volume))
    (hsmall : (∫ v, ‖v‖ ^ 4 * f v) * (1 + 2 * √Real.pi * (eLpNorm f 2 volume).toReal) *
      κ₀⁻¹ * lfdDissipation γ ε f ≤ 27 / 32) :
    lfdFisherFunctional ε f ≤
      (32 / 3 * κ₀⁻¹ * ((∫ v, ‖v‖ ^ 4 * f v) * (1 + 2 * √Real.pi * (eLpNorm f 2 volume).toReal)) +
        216 * (1 + 2 * √Real.pi * (eLpNorm f 2 volume).toReal) +
        24 * (3 + 2 * √Real.pi * (eLpNorm (fun v ↦ ‖v‖ ^ 2 * f v) 2 volume).toReal)) *
      κ₀ ^ (-(2 : ℝ)) * lfdDissipation γ ε f := by
  have hf0 : ∀ v, 0 ≤ f v := fun v ↦ (hf_pos v).le
  have hf1_nn : ∀ v, 0 ≤ 1 - ε * f v := fun v ↦ hκ₀.le.trans (hkap v)
  have hD_nn := lfdDissipation_nonneg (γ := γ) (ε := ε) hf0 hf1_nn
  have hs_le := landauFourthMomentKernel_le hγ hf hf0 hf4 hf_L2
  have hsig_le := landauSigmaSup_le hγ hf hf0 hg_L2
  have hSig_le := lfdSigmaKernel_le hγ hf hf0 hf_L2
  have hK_le := abs_lfdLogIntegral_le hε hκ₀ hf hf0 hkap
  have hK_sq : lfdLogIntegral ε f ^ 2 ≤ κ₀ ^ (-(2 : ℝ)) := by
    rw [← sq_abs]
    refine (pow_le_pow_left₀ (abs_nonneg _) hK_le 2).trans_eq ?_
    rw [Real.rpow_neg hκ₀.le, show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast, inv_pow]
  have hcond : lfdDissipation γ ε f * landauFourthMomentKernel γ f * κ₀⁻¹ ≤ 27 / 32 := by
    have h1 : landauFourthMomentKernel γ f * (κ₀⁻¹ * lfdDissipation γ ε f) ≤ 27 / 32 := by
      have hm := mul_le_mul_of_nonneg_right hs_le (mul_nonneg (inv_nonneg.mpr hκ₀.le) hD_nn)
      linarith
    linarith
  have hker := lfdFisherFunctional_le_kernel_form hγ hε hκ₀ hf hf_pos hf_cd hkap hoff hf4 hf_L2
    hg_L2 hd hv3d hfisher hdiss_int hcond
  have hs_nn := landauFourthMomentKernel_nonneg (γ := γ) hf0
  have hK2_s : lfdLogIntegral ε f ^ 2 * landauFourthMomentKernel γ f ≤
      κ₀ ^ (-(2 : ℝ)) * ((∫ v, ‖v‖ ^ 4 * f v) * (1 + 2 * √Real.pi * (eLpNorm f 2 volume).toReal)) :=
    mul_le_mul hK_sq hs_le hs_nn (Real.rpow_nonneg hκ₀.le _)
  have hk2_nn : 0 ≤ κ₀ ^ (-(2 : ℝ)) := Real.rpow_nonneg hκ₀.le _
  have hterm1 : 32 / 3 * κ₀⁻¹ * lfdLogIntegral ε f ^ 2 * landauFourthMomentKernel γ f ≤
      32 / 3 * κ₀⁻¹ * ((∫ v, ‖v‖ ^ 4 * f v) * (1 + 2 * √Real.pi * (eLpNorm f 2 volume).toReal)) *
        κ₀ ^ (-(2 : ℝ)) := by
    have hm := mul_le_mul_of_nonneg_left hK2_s (by positivity : (0 : ℝ) ≤ 32 / 3 * κ₀⁻¹)
    linarith
  have hterm2 : 72 * κ₀ ^ (-(2 : ℝ)) * lfdSigmaKernel γ f ≤
      216 * (1 + 2 * √Real.pi * (eLpNorm f 2 volume).toReal) * κ₀ ^ (-(2 : ℝ)) := by
    have hm := mul_le_mul_of_nonneg_left hSig_le (by positivity : (0 : ℝ) ≤ 72 * κ₀ ^ (-(2 : ℝ)))
    linarith
  have hterm3 : 24 * κ₀ ^ (-(2 : ℝ)) * landauSigmaSup γ f ≤
      24 * (3 + 2 * √Real.pi * (eLpNorm (fun v ↦ ‖v‖ ^ 2 * f v) 2 volume).toReal) *
        κ₀ ^ (-(2 : ℝ)) := by
    have hm := mul_le_mul_of_nonneg_left hsig_le (by positivity : (0 : ℝ) ≤ 24 * κ₀ ^ (-(2 : ℝ)))
    linarith
  have htot := add_le_add (add_le_add hterm1 hterm2) hterm3
  have hfin := hker.trans (mul_le_mul_of_nonneg_right htot hD_nn)
  linarith

/-- **Proposition 2** (`\label{main2}`, `\eqref{rlfd_LFD}`): for `γ ∈ [0, 1]`, `0 < ε`, `0 < κ₀`,
and any normalized `C¹` positive density `f > 0` satisfying `κ₀ ≤ 1 - ε * f(v)` and
`(∫ v, ‖v‖⁴ * f v) * (1 + 2 √π ‖f‖_{L²}) * κ₀⁻¹ * D_{γ,LFD}(f) ≤ 27 / 32`,
`lfdFisherFunctional ε f` is bounded by
`[(32 / 3) * κ₀⁻¹ * (∫ v, ‖v‖⁴ * f v) * (1 + 2 √π ‖f‖_{L²}) + 216 * (1 + 2 √π ‖f‖_{L²}) +
24 * (3 + 2 √π ‖|·|² f‖_{L²})] * κ₀⁻² * D_{γ,LFD}(f)`. -/
theorem lfdFisherFunctional_le_lfdDissipation {γ : ℝ} (hγ : γ ∈ Icc (0 : ℝ) 1) {ε κ₀ : ℝ}
    (hε : 0 < ε) (hκ₀ : 0 < κ₀) {f : E3 → ℝ}
    (hf : IsNormalizedDensity f) (hf_pos : ∀ v, 0 < f v) (hf_cd : ContDiff ℝ 1 f)
    (hkap : ∀ v, κ₀ ≤ 1 - ε * f v)
    (hf4 : Integrable (fun v ↦ ‖v‖ ^ 4 * f v) volume) (hf_L2 : MemLp f 2 volume)
    (hg_L2 : MemLp (fun v ↦ ‖v‖ ^ 2 * f v) 2 volume)
    (hd : Integrable (fun v ↦ ‖∇ f v‖) volume)
    (hv3d : Integrable (fun v ↦ ‖v‖ ^ 3 * ‖∇ f v‖) volume)
    (hfisher : Integrable
      (fun v ↦ ‖(f v * (1 - ε * f v))⁻¹ • ∇ f v - lfdLogIntegral ε f • v‖ ^ 2 * f v) volume)
    (hdiss_int : Integrable (lfdDissipationIntegrand γ ε f) (volume.prod volume))
    (hsmall : (∫ v, ‖v‖ ^ 4 * f v) * (1 + 2 * √Real.pi * (eLpNorm f 2 volume).toReal) *
      κ₀⁻¹ * lfdDissipation γ ε f ≤ 27 / 32) :
    lfdFisherFunctional ε f ≤
      (32 / 3 * κ₀⁻¹ * ((∫ v, ‖v‖ ^ 4 * f v) * (1 + 2 * √Real.pi * (eLpNorm f 2 volume).toReal)) +
        216 * (1 + 2 * √Real.pi * (eLpNorm f 2 volume).toReal) +
        24 * (3 + 2 * √Real.pi * (eLpNorm (fun v ↦ ‖v‖ ^ 2 * f v) 2 volume).toReal)) *
      κ₀ ^ (-(2 : ℝ)) * lfdDissipation γ ε f := by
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
      κ₀⁻¹ * lfdDissipation γ ε g ≤ 27 / 32 := by
    rwa [integral_norm_pow_four_mul_comp_linearIsometryEquiv U,
      toReal_eLpNorm_two_comp_linearIsometryEquiv U hf_meas,
      lfdDissipation_comp_linearIsometryEquiv γ ε U]
  have hres := lfdFisherFunctional_le_of_offDiag_cov_eq_zero hγ hε hκ₀
    (isNormalizedDensity_comp_linearIsometryEquiv U hf) (fun x ↦ hf_pos (U x))
    (hf_cd.comp U.contDiff) (fun x ↦ hkap (U x)) hU_off
    (integrable_norm_pow_four_mul_comp_linearIsometryEquiv U hf4)
    (memLp_two_comp_linearIsometryEquiv U hf_L2)
    (memLp_norm_sq_mul_comp_linearIsometryEquiv U hg_L2)
    hgd hgv3d (integrable_lfdFisherFunctional_comp_linearIsometryEquiv ε U hfisher)
    (integrable_lfdDissipationIntegrand_comp_linearIsometryEquiv γ ε U hdiss_int) hg_small
  rwa [lfdFisherFunctional_comp_linearIsometryEquiv ε U,
    integral_norm_pow_four_mul_comp_linearIsometryEquiv U,
    toReal_eLpNorm_two_comp_linearIsometryEquiv U hf_meas,
    toReal_eLpNorm_norm_sq_mul_comp_linearIsometryEquiv U hf_meas,
    lfdDissipation_comp_linearIsometryEquiv γ ε U] at hres

end PropositionTwo

end Papers.arxiv_2401_02877
